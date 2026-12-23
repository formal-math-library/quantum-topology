/-
The perverse sheaf of a splitting of a space with trivial group, over every ring.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.TrivialGroup
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CleanStalk

/-!
# Spaces with trivial group

When the group of the space is trivial the framed Lagrangians of a splitting meet in one point, and
there transversally.  So the hypercohomology of the perverse sheaf has rank one, in degree zero,
over every commutative ring.

## Main results

* `FurtherTheory.LagrangianFloer.nonempty_hypercohomology_equiv_stalk`: hypercohomology on a point.
* `FurtherTheory.LagrangianFloer.hypercohomology_of_subsingleton`
-/

open CategoryTheory Limits TopologicalSpace Opposite FarTopology.SkeinFloer TopCat.Sheaf.Microlocal
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k]

/-- On a space with one point hypercohomology is the cohomology of the stalk. -/
theorem nonempty_hypercohomology_equiv_stalk {X : TopCat.{0}} [Subsingleton X] (x : X)
    (K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))) (i : ℤ) :
    Nonempty ((ClassicalLanglands.hypercohomology k X i).obj K ≃ₗ[k]
      ((stalkFunctor k x).obj K.obj).homology i) := by
  have hfl : ∀ j, TopCat.Sheaf.IsFlasque (K.obj.X j) := fun j => ⟨fun {U V} f => by
    rcases Opens.eq_bot_or_top V.unop with hV | hV
    · have hT := TopCat.Sheaf.isTerminalOfEqEmpty (K.obj.X j) hV
      exact ((IsZero.iff_id_eq_zero _).2 (hT.hom_ext _ _)).epi _
    · obtain rfl : U = V := unop_injective ((top_le_iff.1 (hV ▸ f.unop.le)).trans hV.symm)
      rw [Subsingleton.elim f (𝟙 U)]
      exact ((K.obj.X j).presheaf.map_id U).symm ▸ inferInstance⟩
  obtain ⟨e⟩ := ClassicalLanglands.nonempty_hypercohomologyIso_of_isFlasque K hfl i
  exact ⟨(e ≪≫ (HomologicalComplex.homologyFunctor _ _ i).mapIso
    ((NatIso.mapHomologicalComplex (globalSectionsIsoStalk k x) _).app K.obj)).toLinearEquiv⟩

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  (h : Manifold3.IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
  [Subsingleton (FundamentalGroup Y μ.base.1)]

include h in
/-- The matrices at the points of the intersection are the identity. -/
theorem mem_inter_iff_of_subsingleton {x : SurfaceTuple g} :
    x ∈ μ.framedPair.fst ∩ μ.framedPair.snd ↔ ∀ s, matrixAt x s = 1 := by
  refine ⟨fun hx s => ?_, fun hx => mem_inter_of_rep h μ 1 hx⟩
  obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h ⟨x, hx⟩
  exact (hη s).trans (by rw [Subsingleton.elim (μ.spaceGenerator s) 1, map_one]; rfl)

include h in
/-- The Lagrangians meet transversally. -/
theorem isCleanAt_of_subsingleton {x : SurfaceTuple g} (hx : ∀ s, matrixAt x s = 1) :
    IsCleanAt μ.framedPair 0 x := by
  have h₀ : commutatorMap (1 : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)) = 0 :=
    LinearMap.ext fun A => funext fun γ => by
      rw [commutatorMap_apply, Subsingleton.elim γ 1, map_one]
      simp
  have := isCleanAt_framedPair h μ 1 (fun σ _ => ⟨0, fun γ => ?_⟩) hx
  · rwa [h₀, LinearMap.range_zero, finrank_bot] at this
  · rw [Subsingleton.elim γ 1, map_one, map_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

variable {A : LagrangianPair μ.framedPair.halfDim} {ι : A.ambient → SurfaceTuple g}
  {s₀ : ∀ x, A.fst.spin.fibre x} {s₁ : ∀ x, A.snd.spin.fibre x}
  (H : IsEmbeddedPair (L := μ.framedPair) ι s₀ s₁) {X : TopCat.{0}} {j : X → A.ambient}
  {hj : IsIntersection A j} {K : CochainComplex.Plus (X.Sheaf (ModuleCat.{0} k))}
  (hK : IsPerverseSheafOfPair k hj K)
include h H hK

/-- **Trivial group**: the hypercohomology of the perverse sheaf of the framed Lagrangians has rank
one, in degree zero. -/
theorem hypercohomology_of_subsingleton :
    Nonempty ((ClassicalLanglands.hypercohomology k X 0).obj K ≃ₗ[k] k) ∧
      ∀ i ≠ 0, Subsingleton ((ClassicalLanglands.hypercohomology k X i).obj K) := by
  have hx (x : X) : ∀ s, matrixAt (ι (j x)) s = 1 := by
    have hx := hj.range_eq ▸ Set.mem_range_self (f := j) x
    exact (mem_inter_iff_of_subsingleton h μ).1
      ⟨(H.mem_fst_iff _).1 hx.1, (H.mem_snd_iff _).1 hx.2⟩
  have : Subsingleton X := ⟨fun x y => hj.isEmbedding.injective
    (H.isSmoothEmbedding.isEmbedding.injective (funext fun s => Matrix.of.injective
      ((hx x s).trans (hx y s).symm)))⟩
  obtain ⟨x⟩ : Nonempty X := by
    have h₁ := (mem_inter_iff_of_subsingleton h μ (x := fun _ => (1 : Matrix _ _ ℂ))).2 fun _ => rfl
    obtain ⟨a, ha⟩ := H.range_eq ▸ μ.framedPair.fst_subset h₁.1
    obtain ⟨x, -⟩ := hj.range_eq.symm ▸ (show a ∈ A.fst.carrier ∩ A.snd.carrier from
      ⟨(H.mem_fst_iff a).2 (ha ▸ h₁.1), (H.mem_snd_iff a).2 (ha ▸ h₁.2)⟩)
    exact ⟨x⟩
  obtain ⟨⟨a⟩, ha⟩ := H.homology_stalk hK (isCleanAt_of_subsingleton h μ (hx x))
  obtain ⟨e⟩ := nonempty_hypercohomology_equiv_stalk x K 0
  refine ⟨⟨e.trans a⟩, fun i hi => ?_⟩
  obtain ⟨e⟩ := nonempty_hypercohomology_equiv_stalk x K i
  have := ModuleCat.subsingleton_of_isZero (ha i (by simpa using hi))
  exact e.toEquiv.subsingleton

end FurtherTheory.LagrangianFloer

end
