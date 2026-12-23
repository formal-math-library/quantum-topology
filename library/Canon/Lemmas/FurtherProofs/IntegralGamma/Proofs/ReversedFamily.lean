/-
The potential family of a link with reversed components.
-/
import Canon.Lemmas.Lescop.TwistFamily
import Mathlib.Tactic.LinearCombination

/-!
# Reversing components in a potential family

When components of a link are reversed, the sums of its parts are read in the inverse variables of
these components, and the sums of the parts with more than one component change their sign with
every reversed component.  Lescop's coefficients `ζ` stay the same.

## Main results

* `Lescop.PotentialFamily.exists_reverse`
-/

noncomputable section

open AddMonoidAlgebra Finset Function

namespace Lescop

variable {κ : Type*} {e : Matrix κ κ ℤ} {s : κ → ℤ}

/-- The change of exponents when components are reversed. -/
def signExponent (s : κ → ℤ) : (κ → ℚ) →+ (κ → ℚ) :=
  AddMonoidHom.mk' (fun v i => (s i : ℚ) * v i) fun _ _ => funext fun _ => mul_add _ _ _

theorem signExponent_apply (s : κ → ℤ) (v : κ → ℚ) (i : κ) :
    signExponent s v i = (s i : ℚ) * v i :=
  rfl

/-- The change of sign of the sum of a part when components are reversed. -/
def partSign (s : κ → ℤ) (J : Finset κ) : ℤ :=
  if J.card = 1 then 1 else ∏ i ∈ J, s i

/-- A bracket is odd. -/
theorem bracket_sign {c : ℤ} (hc : c * c = 1) (v : κ → ℚ) :
    bracket (fun i => (c : ℚ) * v i) = c • bracket v := by
  rcases mul_self_eq_one_iff.1 hc with rfl | rfl
  · simp
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_smul, one_smul]
    rw [bracket, bracket, neg_sub, show (fun i => -v i) = -v from rfl, smul_neg, neg_neg]

variable [DecidableEq κ]

theorem partSign_smul_denominator (hs : ∀ i, s i * s i = 1) {i : κ} {J : Finset κ} (hi : i ∉ J)
    (hJ : J.Nonempty) : partSign s (insert i J) • denominator J =
      (s i * partSign s J) • mapDomainRingHom ℤ (signExponent s) (denominator J) := by
  have hc : (insert i J).card ≠ 1 := by
    rw [card_insert_of_notMem hi]
    have := hJ.card_pos
    omega
  rw [partSign, if_neg hc, prod_insert hi, partSign, denominator]
  split_ifs with h
  · obtain ⟨j, rfl⟩ := card_eq_one.1 h
    have hv : signExponent s (indicatorVector {j}) =
        fun k => (s j : ℚ) * indicatorVector {j} k := funext fun k => by
      by_cases hk : k = j
      · rw [signExponent_apply, hk]
      · simp [signExponent_apply, indicatorVector, hk]
    rw [mapDomainRingHom_apply, mapDomain_bracket, hv, bracket_sign (hs j), prod_singleton, mul_one,
      mul_smul]
  · rw [map_one]

/-- **Reversing components.** -/
theorem PotentialFamily.exists_reverse (F : PotentialFamily e) (hs : ∀ i, s i * s i = 1)
    {e' : Matrix κ κ ℤ} (he : ∀ i j, i ≠ j → e' i j = s i * e i j * s j) :
    ∃ G : PotentialFamily e', ∀ J,
      G.poly J = partSign s J • mapDomain (signExponent s) (F.poly J) := by
  have h1 : ∀ i, partSign s {i} = 1 := fun i => if_pos (card_singleton i)
  refine ⟨⟨fun J => partSign s J • mapDomain (signExponent s) (F.poly J), fun J v hv i hi => ?_,
    fun i => ?_, fun i => ?_, fun J i hi hJ => ?_⟩, fun J => rfl⟩
  · have hv' := Finsupp.support_smul hv
    rw [AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff] at hv'
    classical
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (Finsupp.mapDomain_support hv')
    rw [signExponent_apply, F.supported J w hw i hi, mul_zero]
  · rw [h1, one_smul, sum_coeff_mapDomain, F.total]
  · rw [h1, one_smul, mapDomain_mapDomain]
    conv_rhs => rw [← F.symmetric i, mapDomain_mapDomain]
    exact congrArg (fun f => mapDomain f (F.poly {i})) (funext fun v => (map_neg _ v).symm)
  · have h := congrArg (mapDomainRingHom ℤ (signExponent s)) (F.torres J i hi hJ)
    have h2 : mapDomainRingHom ℤ (signExponent s) (setZero i (F.poly (insert i J))) =
        setZero i (mapDomain (signExponent s) (F.poly (insert i J))) := by
      rw [mapDomainRingHom_apply, setZero, setZero, mapDomain_mapDomain, mapDomain_mapDomain]
      refine congrArg (fun f => mapDomain f _) (funext fun v => funext fun j => ?_)
      by_cases hj : j = i
      · subst hj
        simp [signExponent_apply]
      · simp [signExponent_apply, hj]
    have h3 : bracket (linkVector e' i J) =
        s i • bracket (signExponent s (linkVector e i J)) := by
      rw [← bracket_sign (hs i)]
      refine congrArg bracket (funext fun j => ?_)
      by_cases hj : j ∈ J
      · simp only [signExponent_apply, linkVector, hj, if_true, he i j fun h => hi (h ▸ hj)]
        push_cast
        ring
      · simp [signExponent_apply, linkVector, hj]
    rw [map_mul, map_mul, h2, mapDomainRingHom_apply ℤ (signExponent s) (bracket _),
      mapDomain_bracket] at h
    rw [setZero, mapDomain_zsmul, ← setZero, smul_mul_assoc, ← mul_smul_comm,
      partSign_smul_denominator hs hi hJ, mul_smul_comm, h, h3, smul_mul_smul_comm]
    rfl

omit [DecidableEq κ] in
/-- The coefficients of the exponential series of a reversed sum. -/
theorem expCoeff_mapDomain_signExponent [Fintype κ] (s : κ → ℤ) (c : ℤ)
    (p : AddMonoidAlgebra ℤ (κ → ℚ)) (α : κ → ℕ) :
    expCoeff (c • mapDomain (signExponent s) p) α =
      c * (∏ i, (s i : ℚ) ^ α i) * expCoeff p α := by
  simp only [expCoeff, coeff_smul]
  rw [Finsupp.sum_smul_index' (by simp), AddMonoidAlgebra.mapDomain, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_mapDomain_index (by simp) fun v a b => by simp; ring, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun v _ => ?_
  have : ∏ i, signExponent s v i ^ α i / ((α i).factorial : ℚ) =
      (∏ i, (s i : ℚ) ^ α i) * ∏ i, v i ^ α i / ((α i).factorial : ℚ) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by rw [signExponent_apply, mul_pow, mul_div_assoc]
  rw [this, smul_eq_mul]
  push_cast
  ring

/-- **Reversing components keeps `ζ`.** -/
theorem linkZeta_reverse [Fintype κ] (hs : ∀ i, s i * s i = 1) (J : Finset κ)
    (p : AddMonoidAlgebra ℤ (κ → ℚ)) :
    linkZeta J (partSign s J • mapDomain (signExponent s) p) = linkZeta J p := by
  have hs' : ∀ i, (s i : ℚ) * s i = 1 := fun i => by exact_mod_cast hs i
  rw [linkZeta, linkZeta, expCoeff_mapDomain_signExponent, expCoeff_mapDomain_signExponent,
    partSign]
  split_ifs with h
  · have : ∏ i, (s i : ℚ) ^ (if i ∈ J then 2 else 0) = 1 := prod_eq_one fun i _ => by
      split_ifs
      · rw [sq, hs']
      · exact pow_zero _
    rw [this]
    simp
  · have : ∏ i, (s i : ℚ) ^ (if i ∈ J then 1 else 0) = ∏ i ∈ J, (s i : ℚ) := by
      simp only [pow_ite, pow_one, pow_zero]
      rw [prod_ite_mem, univ_inter]
    rw [this, Int.cast_prod, ← prod_mul_distrib, prod_eq_one fun i _ => hs' i, one_mul]

end Lescop

end
