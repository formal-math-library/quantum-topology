/-
The values of Spin^c structures on a map to the circle, and the dimensions of hat homology.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Algebra
import Canon.Lemmas.HeegaardFloer.PolynomialHomology
import Mathlib.Algebra.Module.ZMod

/-!
# Values on a map to the circle and dimensions of hat homology

A three-manifold whose maps to the circle are all powers of one map `θ`, up to homotopy, has one
value of the first Chern class for each `Spin^c` structure, that on the class dual to `θ`.  The
zero surgery on a knot is such a manifold.  The `Spin^c` structures are told apart by these values,
and compared by the dimensions of their hat homology.

## Main definitions

* `FurtherTheorems.ZeroSurgery.IsCircleGenerator`: the map `θ`.
* `FurtherTheorems.ZeroSurgery.HasCircleValue`: the value of a `Spin^c` structure on it.
* `FurtherTheorems.ZeroSurgery.hatDim`: the dimension of the hat homology of a `Spin^c` structure.

## Main results

* `FurtherTheorems.ZeroSurgery.hatDim_eq_of_linearEquiv`: the dimension for isomorphic homology.
* `FurtherTheorems.ZeroSurgery.hatDim_le_card`: at most one dimension for each generator.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Module

noncomputable section

namespace FurtherTheorems.ZeroSurgery

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A smooth map to the unit circle of which every map to the circle is a power, up to homotopy. -/
structure IsCircleGenerator (θ : M → ℂ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ
  norm_eq_one : ∀ x, ‖θ x‖ = 1
  exists_zpow : ∀ η : C(M, Circle), ∃ (m : ℤ) (u : C(M, ℝ)), ∀ x,
    (η x : ℂ) = θ x ^ m * Circle.exp (u x)

variable [T2Space M] [IsManifold (𝓡 3) ∞ M]

/-- The first Chern class of `s` takes the value `k` on the class dual to `θ`: on every domain of
every diagram to which `θ` is dual. -/
def HasCircleValue [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) (θ : M → ℂ)
    (s : Manifold.VectorFieldClass (𝓡 3) M) (k : ℤ) : Prop :=
  ∀ {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ : M → ℤ},
    HasChernPairing.IsDual H₁ H₂ α β φ θ → HasChernPairing o H₁ H₂ α β φ s k

variable {o : Manifold.Orientation (𝓡 3) M}

/-- The differential of the hat complex of `D` on the generators of the `Spin^c` structure `s`. -/
def hatDifferential (D : AnalyticDiagram o) (J : D.StructurePath)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    (D.spinGenerators s →₀ ZMod 2) →ₗ[ZMod 2] (D.spinGenerators s →₀ ZMod 2) :=
  Plus.hatMap fun x y => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)

/-- The dimension of the hat homology of the `Spin^c` structure `s`. -/
def hatDim (D : AnalyticDiagram o) (J : D.StructurePath) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    ℕ :=
  finrank (ZMod 2) (differentialHomology (hatDifferential D J s))

/-- The homology of an endomorphism that commutes with `U`, as a module over `F₂[U]`, is its
homology. -/
theorem nonempty_differentialHomology_addEquiv {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] {U δ : Module.End (ZMod 2) V} (h : Commute U δ)
    {δ' : W →ₗ[ZMod 2] W} (e : V ≃ₗ[ZMod 2] W) (he : ∀ v, δ' (e v) = e (δ v)) :
    Nonempty (differentialHomology δ' ≃+ polynomialHomology U δ) := by
  have hc : ∀ w : LinearMap.ker δ', δ (e.symm w) = 0 := fun w => e.injective <| by
    rw [← he, e.apply_symm_apply, map_zero]
    exact w.2
  have hz : ∀ w : LinearMap.ker δ', PolynomialHomology.cycleClass h _ (hc w) = 0 ↔
      (w : W) ∈ LinearMap.range δ' := fun w => by
    rw [PolynomialHomology.cycleClass_eq_zero h]
    refine ⟨fun ⟨v, hv⟩ => ⟨e v, by rw [he, hv, e.apply_symm_apply]⟩, fun ⟨v, hv⟩ => ?_⟩
    exact ⟨e.symm v, e.injective (by rw [← he, e.apply_symm_apply, e.apply_symm_apply, hv])⟩
  let F : LinearMap.ker δ' →+ polynomialHomology U δ := AddMonoidHom.mk'
    (fun w => PolynomialHomology.cycleClass h _ (hc w)) fun v w =>
      Eq.trans (by congr 1; exact map_add e.symm _ _)
        (FloerAnalysis.PolynomialHomology.cycleClass_add h _ _ (hc v) (hc w))
  let G : differentialHomology δ' →+ polynomialHomology U δ :=
    QuotientAddGroup.lift _ F fun w hw => (hz w).2 hw
  refine ⟨AddEquiv.ofBijective G ⟨(injective_iff_map_eq_zero G).2 fun a ha => ?_, fun c => ?_⟩⟩
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    exact (Submodule.Quotient.mk_eq_zero _).2 ((hz w).1 ha)
  · obtain ⟨v, hv, rfl⟩ := PolynomialHomology.exists_cycleClass_eq h c
    refine ⟨Submodule.Quotient.mk ⟨e v, by rw [LinearMap.mem_ker, he, hv, map_zero]⟩, ?_⟩
    change PolynomialHomology.cycleClass h (e.symm (e v)) (by rwa [e.symm_apply_apply]) = _
    congr 1
    exact e.symm_apply_apply v

/-- A `Spin^c` structure has finitely many generators. -/
theorem finite_spinGenerators (D : AnalyticDiagram o) (s : Manifold.VectorFieldClass (𝓡 3) M) :
    Finite (D.spinGenerators s) :=
  have := AnalyticBridge.finite_generator D
  Finite.of_injective (Subtype.val : D.spinGenerators s → D.Generator) Subtype.val_injective

/-- The hat homology as a module over `F₂[U]` is that of the hat complex. -/
theorem nonempty_hatHomology_addEquiv (D : AnalyticDiagram o) (J : D.StructurePath)
    (s : Manifold.VectorFieldClass (𝓡 3) M) :
    Nonempty (differentialHomology (hatDifferential D J s) ≃+
      D.homology J Flavour.hat (D.spinGenerators s)) := by
  have := finite_spinGenerators D s
  have h : Commute (lowerLevel (ZMod 2) (D.spinGenerators s) Flavour.hat.levels)
      (levelDifferential (fun x y : D.spinGenerators s =>
        levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.hat.levels) := by
    first
      | have h0 : lowerLevel (ZMod 2) (D.spinGenerators s) Flavour.hat.levels = 0 := by
          first
            | refine Finsupp.lhom_ext fun p r => ?_
              obtain ⟨x, i, hi⟩ := p
              obtain rfl : i = 0 := hi
              simp [lowerLevel, Flavour.levels]
            | refine LinearMap.ext fun v => Finsupp.ext fun q => ?_
              obtain ⟨y, k, hk⟩ := q
              obtain rfl : k = 0 := hk
              simp [lowerLevel, Flavour.levels]
        rw [h0]
        exact Commute.zero_left _
      | have hc : ∀ (x y : D.spinGenerators s) (n : ℤ), n < 0 →
            levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
              D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct) n = 0 :=
          fun _ _ _ hn => if_pos hn
        have hfin : (Flavour.hat.levels).Finite := Set.finite_singleton (0 : ℤ)
        have := hfin.to_subtype
        refine LinearMap.ext fun v => ?_
        first
          | have key := fun hs => lowerLevel_levelMap Flavour.hat hs hc v
          | have key := fun hs => Plus.lowerLevel_levelMap Flavour.hat hs hc v
          | have key := fun hs => FlavourLevels.lowerLevel_levelMap Flavour.hat hs hc v
        refine key ?_
        repeat intro _
        exact Set.toFinite _
  exact nonempty_differentialHomology_addEquiv h (Plus.hatEquiv _)
    fun v => Plus.hatMap_hatEquiv _ v

/-- **Isomorphic hat homology has one dimension.** -/
theorem hatDim_eq_of_linearEquiv {M' : Type} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} {D : AnalyticDiagram o} {J : D.StructurePath}
    {s : Manifold.VectorFieldClass (𝓡 3) M} {D' : AnalyticDiagram o'} {J' : D'.StructurePath}
    {s' : Manifold.VectorFieldClass (𝓡 3) M'}
    (f : D.homology J Flavour.hat (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
      D'.homology J' Flavour.hat (D'.spinGenerators s')) : hatDim D J s = hatDim D' J' s' := by
  obtain ⟨e⟩ := nonempty_hatHomology_addEquiv D J s
  obtain ⟨e'⟩ := nonempty_hatHomology_addEquiv D' J' s'
  let F := (e.trans f.toAddEquiv).trans e'.symm
  exact (F.toLinearEquiv fun c x => ZMod.map_smul F c x).finrank_eq

/-- **There is at most one dimension for each generator.** -/
theorem hatDim_le_card (D : AnalyticDiagram o) (J : D.StructurePath)
    (s : Manifold.VectorFieldClass (𝓡 3) M) : hatDim D J s ≤ Nat.card (D.spinGenerators s) := by
  have := finite_spinGenerators D s
  have := Fintype.ofFinite (D.spinGenerators s)
  refine (Submodule.finrank_quotient_le _).trans ((Submodule.finrank_le _).trans_eq ?_)
  rw [finrank_finsupp_self, Nat.card_eq_fintype_card]

end FurtherTheorems.ZeroSurgery

end
