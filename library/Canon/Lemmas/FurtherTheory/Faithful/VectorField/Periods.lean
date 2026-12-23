/-
Abel's theorem with periods on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Abel
import Mathlib.Algebra.Module.PID
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Abel's theorem with periods

The functional of a divisor of degree zero on the holomorphic one-forms depends on the choice of a
chain that the divisor bounds.  If it has integral values on the forms with integral periods, then
it is the integral over a cycle, and the divisor is that of a meromorphic function.

## Main results

* `FurtherTheory.Faithful.exists_integral_coordinates`: real characters of a finitely generated
  group in integral coordinates.
* `FurtherTheory.Faithful.exists_integral_differentials`: the differentials with integral periods.
* `FurtherTheory.Faithful.hasMultiplier_one_of_integral`: Abel's theorem.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

/-- **Integral coordinates of real characters** of a finitely generated group: finitely many
integral characters `f i` and elements `g i` such that every real character is the sum of the `f i`
with its values at the `g i` as coefficients. -/
theorem exists_integral_coordinates (Γ : Type*) [Group Γ] [Group.FG Γ] :
    ∃ (r : ℕ) (g : Fin r → Γ) (f : Fin r → Γ →* Multiplicative ℤ),
      ∀ (α : Γ →* Multiplicative ℝ) (γ : Γ),
        (α γ).toAdd = ∑ i, ((f i γ).toAdd : ℝ) * (α (g i)).toAdd := by
  have h1 : Group.FG (Abelianization Γ) := inferInstanceAs (Group.FG (Γ ⧸ commutator Γ))
  have : Module.Finite ℤ (Additive (Abelianization Γ)) :=
    Module.Finite.iff_addGroup_fg.2 (GroupFG.iff_add_fg.1 h1)
  set T := Submodule.torsion ℤ (Additive (Abelianization Γ)) with hT
  have : Module.Free ℤ (Additive (Abelianization Γ) ⧸ T) := inferInstance
  set b := Module.finBasis ℤ (Additive (Abelianization Γ) ⧸ T) with hb
  set c : Γ → Additive (Abelianization Γ) ⧸ T := fun γ =>
    T.mkQ (Additive.ofMul (Abelianization.of γ)) with hc
  have hcm : ∀ γ δ, c (γ * δ) = c γ + c δ := fun γ δ => by
    simp only [hc, map_mul, ofMul_mul, map_add]
  have hcs : Function.Surjective c := (T.mkQ_surjective.comp Additive.ofMul.surjective).comp
    QuotientGroup.mk_surjective
  choose g hg using fun i => hcs (b i)
  refine ⟨_, g, fun i => MonoidHom.mk' (fun γ => Multiplicative.ofAdd (b.repr (c γ) i))
    fun γ δ => by rw [hcm, map_add, Finsupp.add_apply, ofAdd_add], fun α γ => ?_⟩
  set a : Additive (Abelianization Γ) →ₗ[ℤ] ℝ :=
    (MonoidHom.toAdditiveLeft (Abelianization.lift α)).toIntLinearMap with ha
  have haT : T ≤ LinearMap.ker a := fun x hx => by
    obtain ⟨n, hn⟩ := hx
    have h2 : (n : ℤ) • a x = 0 := by rw [← map_smul, show (n : ℤ) • x = 0 from hn, map_zero]
    exact (smul_eq_zero.1 h2).resolve_left (nonZeroDivisors.coe_ne_zero n)
  have key : ∀ δ, T.liftQ a haT (c δ) = (α δ).toAdd := fun δ => rfl
  rw [← key γ, ← b.sum_repr (c γ), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, ← hg i, key]
  simp

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}

/-- **The differentials with integral real periods** span all differentials over the real numbers:
finitely many of them, with the real periods along certain elements as coefficients. -/
theorem exists_integral_differentials [Group.FG Γ] (h : IsProperCocompact ι) :
    ∃ (r : ℕ) (g : Fin r → Γ) (θ : Fin r → differentials ι),
      (∀ i γ, ∃ m : ℤ, (primitive (θ i) (moebius (ι γ) I)).re = m) ∧
      ∀ φ : differentials ι,
        φ = ∑ i, (((primitive φ (moebius (ι (g i)) I)).re : ℝ) : ℂ) • θ i := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨r, g, f, hgf⟩ := exists_integral_coordinates Γ
  choose θ hθ using fun i => exists_re_periods h
    ((AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)).comp (f i))
  have hθ : ∀ i γ, (primitive (θ i) (moebius (ι γ) I)).re = ((f i γ).toAdd : ℤ) := hθ
  refine ⟨r, g, θ, fun i γ => ⟨_, hθ i γ⟩, fun φ =>
    sub_eq_zero.1 (eq_zero_of_re_periods h fun δ => ?_)⟩
  have hδ := moebius_mem (ι δ) hI
  let L : differentials ι →ₗ[ℂ] ℂ :=
    { toFun := fun θ => primitive θ (moebius (ι δ) I)
      map_add' := fun θ θ' => primitive_add θ θ' hδ
      map_smul' := fun a θ => primitive_smul a θ hδ }
  let α : Γ →* Multiplicative ℝ := MonoidHom.mk'
    (fun γ => Multiplicative.ofAdd (primitive φ (moebius (ι γ) I)).re) fun γ δ => by
      rw [map_mul, moebius_mul _ _ hI, primitive_moebius φ γ (moebius_mem _ hI), add_re, ofAdd_add]
  show (L (φ - ∑ i, (((primitive φ (moebius (ι (g i)) I)).re : ℝ) : ℂ) • θ i)).re = 0
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_re, re_sum, re_ofReal_mul]
  rw [show (L φ).re = (α δ).toAdd from rfl, hgf α δ, ← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show (L (θ i)).re = ((f i δ).toAdd : ℤ) from hθ i δ, mul_comm]
  exact sub_self _

/-- **Abel's theorem with periods**: two pairs of points are the zeros and the poles of a
meromorphic function on the quotient when the sum of the integrals between them is integral on all
holomorphic one-forms with integral periods. -/
theorem hasMultiplier_one_of_integral [Group.FG Γ] (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {p₁ p₂ q₁ q₂ : ℂ}
    (hp₁ : p₁ ∈ upperHalfPlaneSet) (hp₂ : p₂ ∈ upperHalfPlaneSet) (hq₁ : q₁ ∈ upperHalfPlaneSet)
    (hq₂ : q₂ ∈ upperHalfPlaneSet)
    (hint : ∀ θ : differentials ι,
      (∀ γ, ∃ m : ℤ, (primitive θ (moebius (ι γ) I)).re = m) →
        ∃ m : ℤ, ((primitive θ q₁ - primitive θ p₁) + (primitive θ q₂ - primitive θ p₂)).re = m) :
    HasMultiplier ι (orbitDivisor ι q₁ - orbitDivisor ι p₁ + orbitDivisor ι q₂ -
      orbitDivisor ι p₂) 1 := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨r, g, θ, hθ, hsum⟩ := exists_integral_differentials h
  choose m hm using fun i => hint (θ i) (hθ i)
  -- the integrals as linear functionals
  let L : ∀ z ∈ upperHalfPlaneSet, differentials ι →ₗ[ℂ] ℂ := fun z hz =>
    { toFun := fun θ => primitive θ z
      map_add' := fun θ θ' => primitive_add θ θ' hz
      map_smul' := fun a θ => primitive_smul a θ hz }
  let E : differentials ι →ₗ[ℂ] ℂ := L q₁ hq₁ - L p₁ hp₁ + (L q₂ hq₂ - L p₂ hp₂)
  let α : differentials ι → Γ →* Multiplicative ℝ := fun θ => MonoidHom.mk'
    (fun γ => Multiplicative.ofAdd (primitive θ (moebius (ι γ) I)).re) fun γ δ => by
      rw [map_mul, moebius_mul _ _ hI, primitive_moebius θ γ (moebius_mem _ hI), add_re, ofAdd_add]
  have hm : ∀ i, (E (θ i)).re = m i := hm
  set γ : Γ := ((List.finRange r).map fun i => g i ^ m i).prod with hγ
  have hE : ∀ φ : differentials ι, (E φ).re = (α φ γ).toAdd := fun φ => by
    have h1 : (E φ).re = ∑ i, (α φ (g i)).toAdd * m i := by
      conv_lhs => rw [hsum φ]
      simp only [map_sum, map_smul, smul_eq_mul, re_sum, re_ofReal_mul, hm]
      rfl
    rw [h1, hγ, map_list_prod, List.map_map, ← List.ofFn_eq_map, List.prod_ofFn, toAdd_prod]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.comp_apply, map_zpow, toAdd_zpow, zsmul_eq_mul, mul_comm]
  -- the point moved by the cycle
  have hq := moebius_mem (ι γ⁻¹) hq₁
  have h0 : ∀ φ : differentials ι, (primitive φ (moebius (ι γ⁻¹) q₁) - primitive φ p₁) +
      (primitive φ q₂ - primitive φ p₂) = 0 := fun φ => by
    have h1 : ∀ φ : differentials ι, (E φ + primitive φ (moebius (ι γ⁻¹) I)).re = 0 := fun φ => by
      rw [add_re, hE, show (primitive φ (moebius (ι γ⁻¹) I)).re = (α φ γ⁻¹).toAdd from rfl, map_inv,
        toAdd_inv, add_neg_cancel]
    have h2 := h1 (I • φ)
    rw [map_smul, primitive_smul I φ (moebius_mem _ hI), smul_eq_mul, ← mul_add, I_mul_re,
      neg_eq_zero] at h2
    rw [primitive_moebius φ γ⁻¹ hq₁]
    refine Eq.trans ?_ (Complex.ext (h1 φ) h2 : E φ + primitive φ (moebius (ι γ⁻¹) I) = 0)
    show _ = primitive φ q₁ - primitive φ p₁ + (primitive φ q₂ - primitive φ p₂) + _
    ring
  have key := hasMultiplier_one hfree h hp₁ hp₂ hq hq₂ h0
  rwa [← orbitDivisor_congr hq₁ hq ⟨γ⁻¹, rfl⟩] at key

end FurtherTheory.Faithful
