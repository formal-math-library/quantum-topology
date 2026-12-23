import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FreeChart

/-!
# A general fibre of a map from a curve to the line

For a suitable scalar `c` the zeros of the pulled back function `t - c` lie in an affine preimage
on which the quotient by it has the dimension of the degree.

## Main definitions

* `GromovWitten.fibreFunction`: the pulled back function `t - c`.
* `GromovWitten.IsFibreChart`: an affine open with the properties of the statement above.

## Main results

* `GromovWitten.exists_isFibreChart`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ClassicalLanglands (restrictFun restrictFun_restrictFun)
open Scheme.Modules (baseToSections)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace GromovWitten

variable {k : Type} [Field k] {C : Scheme.{0}} (φ : C ⟶ (projectiveLine k).left)

/-- The function `t - c` pulled back to the preimage of the first chart. -/
def fibreFunction (c : k) : Γ(C, φ ⁻¹ᵁ standardChart k 0) :=
  φ.app (standardChart k 0) (coordinateRatio k 0 1 - chartConstant k 0 c)

/-- The constants pull back to constants. -/
theorem app_baseToSections (V : (projectiveLine k).left.Opens) (a : k) :
    φ.app V (baseToSections (projectiveLine k).hom V a) =
      baseToSections (φ ≫ (projectiveLine k).hom) (φ ⁻¹ᵁ V) a := by
  simp only [baseToSections, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply]
  exact ConcreteCategory.congr_hom (φ.naturality (homOfLE (le_top : V ≤ ⊤)).op) _

/-- The open `W` of the curve is affine and lies over the first chart, the zeros of `t - c` lie
in it and the quotient by `t - c` has dimension `d`. -/
structure IsFibreChart (c : k) (d : ℕ) (W : C.Opens) : Prop where
  /-- The open is affine. -/
  isAffineOpen : IsAffineOpen W
  /-- The open lies over the first chart. -/
  le : W ≤ φ ⁻¹ᵁ standardChart k 0
  /-- The zeros of `t - c` lie in the open. -/
  cover : φ ⁻¹ᵁ standardChart k 0 ≤ W ⊔ C.basicOpen (fibreFunction φ c)
  /-- The quotient has dimension `d`. -/
  exists_quotient : ∃ Λ : Γ(C, W) →+ (Fin d → k), Function.Surjective Λ ∧
    (∀ m, Λ m = 0 ↔ ∃ m', restrictFun le (fibreFunction φ c) * m' = m) ∧
    ∀ a m, Λ (baseToSections (φ ≫ (projectiveLine k).hom) W a * m) = a • Λ m

/-- A general fibre lies in a fibre chart. -/
theorem exists_isFibreChart [IsAlgClosed k] [IsProper φ] [NoetherianSpace C]
    (hdim : topologicalKrullDim C ≤ 1) {η : (projectiveLine k).left}
    (hη : IsGenericPoint η Set.univ) :
    ∃ (c : k) (W : C.Opens), IsFibreChart φ c (φ.finrank η) W := by
  obtain ⟨h, hh, hηV, haff, ⟨hfree, hfin⟩, hd⟩ := exists_free_chart φ hdim hη
  obtain ⟨c, hc⟩ := exists_chartEval_ne_zero k hh
  have := isIntegral_projectiveLine k hη
  have hV0 : (projectiveLine k).left.basicOpen h ≤ standardChart k 0 :=
    (projectiveLine k).left.basicOpen_le h
  have hle : φ ⁻¹ᵁ (projectiveLine k).left.basicOpen h ≤ φ ⁻¹ᵁ standardChart k 0 :=
    φ.preimage_mono hV0
  let R := Γ((projectiveLine k).left, (projectiveLine k).left.basicOpen h)
  let M := Γ(C, φ ⁻¹ᵁ (projectiveLine k).left.basicOpen h)
  let := (φ.app ((projectiveLine k).left.basicOpen h)).hom.toAlgebra
  let ρ : Γ((projectiveLine k).left, standardChart k 0) →+* R := restrictFun hV0
  let τ : R := ρ (coordinateRatio k 0 1 - chartConstant k 0 c)
  have hτ : restrictFun hle (fibreFunction φ c) = algebraMap R M τ :=
    (ConcreteCategory.congr_hom (φ.naturality (homOfLE hV0).op) _).symm
  let := ((projectiveLine k).left.presheaf.map (homOfLE hV0).op).hom.toAlgebra
  have : IsLocalization.Away h R := (isAffineOpen_standardChart k 0).isLocalization_basicOpen h
  let e : R →+* k := IsLocalization.Away.lift h (isUnit_iff_ne_zero.2 hc)
  have he : ∀ x, e (ρ x) = chartEval k c x := fun x => IsLocalization.Away.lift_eq h _ x
  have hker : RingHom.ker e = Ideal.span {τ} := by
    refine le_antisymm (fun x hx => ?_) ((Ideal.span_singleton_le_iff_mem _).2 ?_)
    · obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj h x
      have ha' : ρ a ∈ Ideal.span {τ} := by
        have h0 : chartEval k c a = 0 := by
          rw [← he, show ρ a = algebraMap _ R a from rfl, ← ha, map_mul, RingHom.mem_ker.1 hx,
            zero_mul]
        have := Ideal.mem_map_of_mem ρ (sub_chartEval_mem_span k c a)
        rwa [h0, map_zero, sub_zero, Ideal.map_span, Set.image_singleton] at this
      have hu : IsUnit (algebraMap Γ((projectiveLine k).left, standardChart k 0) R h ^ n) :=
        (IsLocalization.Away.algebraMap_isUnit h).pow n
      rw [← Ideal.mul_unit_mem_iff_mem _ hu]
      rw [show x * _ = ρ a from ha]
      exact ha'
    · rw [RingHom.mem_ker, he, map_sub, chartEval_ratio, chartEval_constant, sub_self]
  have : Nonempty ((projectiveLine k).left.basicOpen h) := ⟨⟨η, hηV⟩⟩
  have hd' : Module.finrank R M = φ.finrank η := hd
  let b := Module.finBasisOfFinrankEq R M hd'
  refine ⟨c, _, haff, hle, fun x hx => ?_,
    AddMonoidHom.mk' (fun m i => e (b.equivFun m i)) (fun m m' => funext fun i => by simp),
    fun v => ?_, fun m => ⟨fun hm => ?_, ?_⟩, fun a m => ?_⟩
  · by_cases hxW : x ∈ φ ⁻¹ᵁ (projectiveLine k).left.basicOpen h
    · exact Or.inl hxW
    refine Or.inr ?_
    rw [fibreFunction, ← φ.preimage_basicOpen]
    by_contra hxb
    apply hxW
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (sub_chartEval_mem_span k c h)
    have hu : IsUnit (chartConstant k 0 (chartEval k c h)) :=
      (isUnit_iff_ne_zero.2 hc).map _
    refine (projectiveLine k).left.mem_basicOpen h (φ x) hx |>.2 ?_
    have hnu : ¬IsUnit ((projectiveLine k).left.presheaf.germ _ (φ x) hx
        (coordinateRatio k 0 1 - chartConstant k 0 c)) := fun hu' =>
      hxb (((projectiveLine k).left.mem_basicOpen _ (φ x) hx).2 hu')
    rw [show h = q * (coordinateRatio k 0 1 - chartConstant k 0 c) +
      chartConstant k 0 (chartEval k c h) by rw [hq]; ring, map_add, map_mul]
    by_contra hnu'
    have hmem := sub_mem
      ((IsLocalRing.mem_maximalIdeal _).2 hnu')
      ((IsLocalRing.maximalIdeal _).mul_mem_left
        ((projectiveLine k).left.presheaf.germ _ (φ x) hx q)
        ((IsLocalRing.mem_maximalIdeal _).2 hnu))
    rw [add_sub_cancel_left] at hmem
    exact (IsLocalRing.mem_maximalIdeal _).1 hmem
      (hu.map ((projectiveLine k).left.presheaf.germ _ (φ x) hx).hom)
  · choose r hr using fun i => (⟨baseToSections (projectiveLine k).hom _ (v i), by
      rw [← Scheme.Modules.baseToSections_res (projectiveLine k).hom hV0]
      exact (he _).trans (chartEval_constant k c (v i))⟩ : ∃ r : R, e r = v i)
    refine ⟨b.equivFun.symm r, funext fun i => ?_⟩
    show e (b.equivFun (b.equivFun.symm r) i) = v i
    rw [LinearEquiv.apply_symm_apply, hr]
  · have hdiv : ∀ i, ∃ q, τ * q = b.equivFun m i := fun i => by
      have : b.equivFun m i ∈ Ideal.span {τ} := hker ▸ congrFun hm i
      obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 this
      exact ⟨q, (mul_comm _ _).trans hq⟩
    choose q hq using hdiv
    refine ⟨b.equivFun.symm q, ?_⟩
    rw [hτ, ← Algebra.smul_def]
    refine b.equivFun.injective (funext fun i => ?_)
    rw [map_smul, LinearEquiv.apply_symm_apply, Pi.smul_apply, smul_eq_mul, hq]
  · rintro ⟨m', rfl⟩
    rw [hτ, ← Algebra.smul_def]
    refine funext fun i => ?_
    show e (b.equivFun (τ • m') i) = 0
    rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul,
      RingHom.mem_ker.1 (hker.ge (Ideal.mem_span_singleton_self τ)), zero_mul]
  · refine funext fun i => ?_
    show e (b.equivFun _ i) = a * e (b.equivFun m i)
    rw [← app_baseToSections, show φ.app _ _ = algebraMap R M
      (baseToSections (projectiveLine k).hom _ a) from rfl, ← Algebra.smul_def, map_smul,
      Pi.smul_apply, smul_eq_mul, map_mul,
      ← Scheme.Modules.baseToSections_res (projectiveLine k).hom hV0]
    exact congrArg (· * _) ((he _).trans (chartEval_constant k c a))

end GromovWitten

end
