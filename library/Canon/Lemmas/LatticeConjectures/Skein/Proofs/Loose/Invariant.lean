/-
Invariants of ribbon graphs in a region of a manifold.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Ambient
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# Invariants of ribbon graphs in a region

A function on the ribbon graphs of a manifold with values in a module is an invariant on a
region when it is unchanged by the loose moves whose stages stay in the region and satisfies the
skein relations whose cube and graphs lie in the region. An invariant on the whole manifold is
the same thing as a linear map on the skein module.

## Main definitions

* `LatticeConjectures.Skein.IsRegionInvariant`: invariance on a region.
* `LatticeConjectures.Skein.IsRegionInvariant.lift`: the linear map on the skein module of an
  invariant on the whole manifold.

## Main results

* `LatticeConjectures.Skein.IsRegionInvariant.map_isotopic`: an invariant is unchanged by chains
  of loose moves in its region.
* `LatticeConjectures.Skein.isRegionInvariant_mk`: the class in the skein module is an invariant
  on every region.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C} {U U' : Set M} {f : InManifold C o → X}

variable (k) in
/-- **An invariant of ribbon graphs on a region** `U`: a function on the ribbon graphs of the
manifold which takes one value on graphs joined by a loose move with stages in `U`, and which
satisfies every skein relation whose cube and whose graphs lie in `U`. -/
structure IsRegionInvariant (θ : 𝟭 C ≅ 𝟭 C) (U : Set M) (f : InManifold C o → X) : Prop where
  map_move : ∀ T T', IsLooseMove U T T' → f T = f T'
  map_relation : ∀ (n : ℕ) (c : Fin n → k) (T : Fin n → InManifold C o) (β : ℝ × ℝ × ℝ → M)
    (A B : FreeMonoidalCategory (C × Bool)) (D : Fin n → RibbonDiagramB C A B),
    IsRelationInstance θ o c T β D → (∀ i, (T i).support ⊆ U) → β '' Icc 0 1 ⊆ U →
      ∑ i, c i • f (T i) = 0

omit [CompleteSpace E] in
/-- An invariant takes one value on the graphs of a chain of loose moves in its region. -/
theorem IsRegionInvariant.map_isotopic (hf : IsRegionInvariant k θ U f) {T T' : InManifold C o}
    (h : IsLooseIsotopic U T T') : f T = f T' := by
  induction h with
  | rel _ _ h => exact hf.map_move _ _ h
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

omit [CompleteSpace E] in
/-- An invariant on a region is one on every smaller region. -/
theorem IsRegionInvariant.mono (hf : IsRegionInvariant k θ U f) (h : U' ⊆ U) :
    IsRegionInvariant k θ U' f :=
  ⟨fun T T' hT => hf.map_move T T' (hT.mono h), fun n c T β A B D hD hT hβ =>
    hf.map_relation n c T β A B D hD (fun i => (hT i).trans h) (hβ.trans h)⟩

omit [CompleteSpace E] in
/-- A linear map turns invariants into invariants. -/
theorem IsRegionInvariant.map_linear (hf : IsRegionInvariant k θ U f) {Y : Type*}
    [AddCommGroup Y] [Module k Y] (φ : X →ₗ[k] Y) : IsRegionInvariant k θ U (φ ∘ f) :=
  ⟨fun T T' hT => congrArg φ (hf.map_move T T' hT), fun n c T β A B D hD hT hβ => by
    simp only [Function.comp_apply, ← map_smul, ← map_sum]
    rw [hf.map_relation n c T β A B D hD hT hβ, map_zero]⟩

omit [CompleteSpace E] in
/-- The class in the skein module is an invariant on every region. -/
theorem isRegionInvariant_mk :
    IsRegionInvariant k θ U (skeinModule.mk k θ : InManifold C o → skeinModule k θ o) :=
  ⟨fun _ _ h => skeinModule.mk_eq_of_isotopic h.isotopic,
    fun _ _ _ _ _ _ _ h _ _ => skeinModule.sum_smul_mk_eq_zero h⟩

/-- The linear map on the skein module given by an invariant on the whole manifold. -/
def IsRegionInvariant.lift (hf : IsRegionInvariant k θ univ f) : skeinModule k θ o →ₗ[k] X :=
  skeinModule.lift k θ f (fun _ _ h => hf.map_isotopic (isotopic_iff_isLooseIsotopic.1 h))
    fun n c T β A B D h => hf.map_relation n c T β A B D h (fun _ => subset_univ _) (subset_univ _)

/-- The linear map of an invariant takes its values on the classes of the graphs. -/
@[simp]
theorem IsRegionInvariant.lift_mk (hf : IsRegionInvariant k θ univ f) (T : InManifold C o) :
    hf.lift (skeinModule.mk k θ T) = f T :=
  skeinModule.lift_mk _ _ _ T

end LatticeConjectures.Skein
