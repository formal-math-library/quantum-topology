/-
Functions that are constant on the fibres of a surjective morphism to a normal variety.
-/
import Canon.Lemmas.FurtherTheory.AnalyticPoints
import Canon.Lemmas.QuantumRep.AnalyticSections.NormalSections
import Canon.Lemmas.StatementNotions.GenusOne.FibreFunctions

/-!
# Functions that are constant on the fibres of a morphism

Let a morphism of integral complex schemes be onto on complex points, and let the target be normal.
A regular function on the preimage of an affine open set comes from this set if it is constant on
the fibres over the points of a nonempty open set.

## Main results

* `TwistedPicard.exists_app_eq`
-/

open CategoryTheory AlgebraicGeometry Scheme.ValuedPoints StatementNotions StatementNotions.SchemePoints
open FurtherTheory QuantumRep.AnalyticSections

noncomputable section

namespace TwistedPicard

/-- The functions on an open set as an algebra over the base field. -/
@[reducible]
def constAlgebra {X : Over (Spec (CommRingCat.of ℂ))} (U : X.left.Opens) : Algebra ℂ Γ(X.left, U) :=
  (constHom U).toAlgebra

attribute [local instance] constAlgebra

/-- The functions on an affine open set are finitely generated. -/
theorem finiteType_constAlgebra {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    {U : X.left.Opens} (hU : IsAffineOpen U) : Algebra.FiniteType ℂ Γ(X.left, U) := by
  obtain ⟨n, π, hπ, hC⟩ := exists_presentation hU
  exact .of_surjective (⟨π, DFunLike.congr_fun hC⟩ : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(X.left, U)) hπ

/-- A nonempty open set has a complex point. -/
theorem exists_mem_pointsIn {X : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
    {U : X.left.Opens} (hU : (U : Set X.left).Nonempty) : (pointsIn U).Nonempty := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  have := finiteType_constAlgebra hV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  by_contra h
  have h1 := Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := (1 : Γ(X.left, V))) fun f => (h ⟨pointOfHom hV f.toRingHom f.comp_algebraMap,
      pointsIn_mono hVU (pointOfHom_mem hV _ _)⟩).elim
  exact not_isNilpotent_one h1

variable {X Y : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType X.hom]
  [LocallyOfFiniteType Y.hom] [IsIntegral X.left] [IsIntegral Y.left]

/-- **A function that is constant on the fibres** of a surjective morphism to a normal variety comes
from this variety. -/
theorem exists_app_eq (hX : ∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) (φ : Y ⟶ X)
    (hφ : Function.Surjective (AnalyticPoints.map φ)) {U₀ : X.left.Opens}
    (hU₀ : (U₀ : Set X.left).Nonempty) {W : X.left.Opens} (hW : IsAffineOpen W)
    (hW₀ : (W : Set X.left).Nonempty) (g : Γ(Y.left, φ.left ⁻¹ᵁ W))
    (hg : ∀ y y' : analyticPoints Y, AnalyticPoints.map φ y = AnalyticPoints.map φ y' →
      AnalyticPoints.map φ y ∈ pointsIn (W ⊓ U₀) → evalOrZero g y = evalOrZero g y') :
    ∃ a : Γ(X.left, W), φ.left.app W a = g := by
  obtain ⟨x, hx⟩ := exists_mem_pointsIn (X := X) (U := W ⊓ U₀)
    (nonempty_preirreducible_inter W.2 U₀.2 hW₀ hU₀)
  obtain ⟨y, rfl⟩ := hφ x
  obtain ⟨V, hV, hyV, hVW⟩ := exists_isAffineOpen_mem_and_subset (U := φ.left ⁻¹ᵁ (W ⊓ U₀))
    (mem_pointsIn_iff.1 (AnalyticPoints.map_mem_pointsIn.1 hx))
  have hVW' : V ≤ φ.left ⁻¹ᵁ W := hVW.trans fun _ h => h.1
  have : Nonempty V := ⟨⟨_, hyV⟩⟩
  have : Nonempty W := hW₀.to_subtype
  have := finiteType_constAlgebra hV
  have := finiteType_constAlgebra hW
  have : IsNoetherianRing Γ(X.left, W) := Algebra.FiniteType.isNoetherianRing ℂ _
  have := isIntegrallyClosed_of_stalks hX hW
  -- the map of functions
  let c : Γ(X.left, W) →ₐ[ℂ] Γ(Y.left, V) :=
    { (φ.left.appLE W V hVW').hom with
      commutes' := fun r => by
        have h := Scheme.Hom.appLE_comp_appLE φ.left X.hom ⊤ W V (le_preimage_top W) hVW'
        simp only [Over.w] at h
        exact (ConcreteCategory.congr_hom h ((Scheme.ΓSpecIso (.of ℂ)).inv r)) }
  let r : Γ(Y.left, φ.left ⁻¹ᵁ W) →+* Γ(Y.left, V) := (Y.left.presheaf.map (homOfLE hVW').op).hom
  have hr : Function.Injective r := map_injective_of_isIntegral _ _
  have hc (a : Γ(X.left, W)) {y : analyticPoints Y} (hy : y ∈ pointsIn V)
      (hφy : AnalyticPoints.map φ y ∈ pointsIn W) :
      evalHom y hy (c a) = evalHom (AnalyticPoints.map φ y) hφy a :=
    (evalHom_res hVW' y hy _).trans (AnalyticPoints.evalHom_map φ y hφy a).symm
  obtain ⟨_, ⟨b, rfl⟩, hb, a, ha⟩ := ShortProofs.GoodLocus.exists_fraction_of_forall_eq c.range
    (r g) fun g₁ g₂ h => by
      let y (f : Γ(Y.left, V) →ₐ[ℂ] ℂ) : analyticPoints Y :=
        pointOfHom hV f.toRingHom f.comp_algebraMap
      have hy (f) : y f ∈ pointsIn V := pointOfHom_mem hV _ _
      have hφy (f) : AnalyticPoints.map φ (y f) ∈ pointsIn (W ⊓ U₀) := pointsIn_mono hVW (hy f)
      have hφW (f) : AnalyticPoints.map φ (y f) ∈ pointsIn W := pointsIn_mono inf_le_left (hφy f)
      have hyf (f) : evalHom (y f) (hy f) = f.toRingHom := evalHom_pointOfHom hV _ _ _
      have h1 : AnalyticPoints.map φ (y g₁) = AnalyticPoints.map φ (y g₂) := by
        refine toHom_injective ?_
        rw [← eq_specMap_evalHom hW _ (hφW g₁), ← eq_specMap_evalHom hW _ (hφW g₂)]
        congr 3
        ext a
        rw [← hc a (hy g₁), ← hc a (hy g₂), hyf, hyf]
        exact h _ ⟨a, rfl⟩
      have h2 (f : Γ(Y.left, V) →ₐ[ℂ] ℂ) : evalOrZero g (y f) = f (r g) := by
        have h3 : y f ∈ pointsIn (φ.left ⁻¹ᵁ W) := hφW f
        rw [evalOrZero_of_mem _ h3, ← evalHom_res hVW' _ (hy f), hyf]
        rfl
      rw [← h2, ← h2]
      exact hg _ _ h1 (hφy g₁)
  replace ha : c a = c b * r g := ha
  replace hb : c b ≠ 0 := hb
  by_cases h : b ∣ a
  · obtain ⟨a', rfl⟩ := h
    refine ⟨a', hr (mul_left_cancel₀ hb ?_)⟩
    rw [← ha, map_mul]
    rfl
  obtain ⟨J, hJ, -, π, hπ, u, hu, s, hs⟩ := GenusOne.exists_isPrime_mul_eq_mul (a := a) (b := b)
    (D := 1) GenusOne.dvd_of_eval_scaleRoots_of_isIntegrallyClosed
    (fun h => hb (by rw [h, map_zero])) (fun i => by rwa [one_pow, one_mul])
  have h1 : φ.left.app W (π * s) * g = φ.left.app W u := hr (mul_left_cancel₀ hb (by
    have h2 := congrArg c hs
    rw [map_mul, map_mul, map_mul, ha] at h2
    rw [map_mul, mul_left_comm]
    change c (π * s) * (c b * r g) = c b * c u
    rw [map_mul, mul_assoc, h2, mul_comm]))
  have h2 := (Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := ℂ)
    (x := Ideal.Quotient.mk J u) fun f => ?_).eq_zero
  · exact (hu (Ideal.Quotient.eq_zero_iff_mem.1 h2)).elim
  let f' : Γ(X.left, W) →ₐ[ℂ] ℂ := f.comp (Ideal.Quotient.mkₐ ℂ J)
  obtain ⟨y, hy⟩ := hφ (pointOfHom hW f'.toRingHom f'.comp_algebraMap)
  have hyW : AnalyticPoints.map φ y ∈ pointsIn W := hy ▸ pointOfHom_mem hW _ _
  have hv (a : Γ(X.left, W)) : evalHom y hyW (φ.left.app W a) = f' a := by
    rw [← AnalyticPoints.evalHom_map φ y hyW]
    have := evalHom_pointOfHom hW f'.toRingHom f'.comp_algebraMap (pointOfHom_mem hW _ _)
    simp only [hy]
    exact DFunLike.congr_fun this a
  have h3 := congrArg (evalHom y hyW) h1
  rw [map_mul, hv, hv, map_mul] at h3
  have hπ' : f' π = 0 := by
    change f (Ideal.Quotient.mk J π) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hπ, map_zero]
  rw [hπ', zero_mul, zero_mul] at h3
  exact h3.symm

end TwistedPicard
