/-
The hook of a knot complex as a label of counts.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.KnotFloer.SurgeryFormula.HookModel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.ClassComparison

/-!
# A label read in the model of `A⁺ₛ`

The coefficients of the model on the hook are counts on the generators of the knot complex, graded
by the degrees at the bottom of the columns.  The factor of a class map of level at most `s` gives
counts from the class into this label that commute with the differentials; after them the
coefficients of the inclusion at `w` and at `z` are those of the class map, and they are bijective
on hat homology when the class map is on the homology of the hook.

## Main results

* `KnotFloer.SurgeryFormula.coeffCounts_comp`: the coefficients of a composite over `F₂[U]`.
* `KnotFloer.SurgeryFormula.isGradedBy_hookDifferential`: the grading of the label.
* `KnotFloer.SurgeryFormula.convolve_hookFactor_comm`: a class map gives a chain map into it.
* `KnotFloer.SurgeryFormula.convolve_hookFactor_hookInclusion`: the coefficients at `w` and `z`.
* `KnotFloer.SurgeryFormula.isHatBijective_hookFactor`: bijectivity on hat homology.
-/

noncomputable section

open Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
  FurtherProofs.RationalSurgery.FloerAnalysis.GradedTower

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula

variable {G G₀ X Y Z : Type*}

/-- The coefficient ring, polynomials in one variable over the field with two elements. -/
@[reducible] private def FU : Type := MvPolynomial (Fin 1) (ZMod 2)

/-- **The coefficients of a composite** over `F₂[U]` are the composite of the coefficients. -/
theorem coeffCounts_comp [Finite Y] (f : (Y →₀ FU) →ₗ[FU] (Z →₀ FU))
    (g : (X →₀ FU) →ₗ[FU] (Y →₀ FU)) (x : X) (z : Z) (j : ℤ) :
    coeffCounts (f ∘ₗ g) (Equiv.refl Z) (fun _ => 0) x z j =
      convolve (coeffCounts g (Equiv.refl Y) fun _ => 0)
        (coeffCounts f (Equiv.refl Z) fun _ => 0) x z j := by
  classical
  have := Fintype.ofFinite Y
  simp only [coeffCounts, convolve, finsum_eq_sum_of_fintype, Equiv.refl_apply, add_zero]
  rcases lt_or_ge j 0 with hj | hj
  · rw [if_neg (by omega), Finset.Icc_eq_empty (by omega)]
    simp
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n := ⟨_, (Int.toNat_of_nonneg hj).symm⟩
  rw [if_pos hj, Int.toNat_natCast, LinearMap.comp_apply]
  conv_lhs => rw [← Finsupp.univ_sum_single (g (single x 1))]
  simp only [map_sum, Finsupp.finsetSum_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [show single y (g (single x 1) y) = g (single x 1) y • single y (1 : FU) by simp, map_smul,
    Finsupp.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul, Finsupp.antidiagonal_single,
    Finset.sum_map, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_nbij' (fun k : ℕ => (k : ℤ)) Int.toNat ?_ ?_ ?_ ?_ ?_
  · exact fun k hk => Finset.mem_Icc.2 (by simp only [Finset.mem_range] at hk; omega)
  · exact fun k hk => Finset.mem_range.2 (by simp only [Finset.mem_Icc] at hk; omega)
  · exact fun k _ => Int.toNat_natCast k
  · exact fun k hk => Int.toNat_of_nonneg (Finset.mem_Icc.1 hk).1
  · intro k hk
    simp only [Finset.mem_range] at hk
    rw [if_pos (Int.natCast_nonneg k), if_pos (by omega), Int.toNat_natCast,
      show ((n : ℤ) - k).toNat = n - k by omega]
    rfl

/-- An entry of a constant part is the coefficient of the power zero. -/
private theorem constantPart_apply (h : (X →₀ FU) →ₗ[FU] (Y →₀ FU)) (u : X) (v : Y) :
    constantPart h (single u 1) v = (h (single u 1) v).coeff (single 0 (0 : ℕ)) := by
  rw [constantPart_single, constantTerms, Finsupp.mapRange.addMonoidHom_apply, mapRange_apply,
    single_zero]
  rfl

variable (C : KnotComplex G) (s : ℤ)

/-- An entry of the differential of the label. -/
theorem hookDifferential_single_apply (x y : G) :
    hookDifferential s C (single x 1) y =
      (MvPolynomial.monomial (hookExponent C.alexander s x) 1 *
        C.differential (single x 1) y).divMonomial (hookExponent C.alexander s y) := by
  rw [hookDifferential, hookFactor_single, LinearMap.comp_apply,
    show hookInclusion C.alexander s (single x 1) =
      MvPolynomial.monomial (hookExponent C.alexander s x) (1 : ZMod 2) • single x (1 : FU) by
        rw [hookInclusion, linearCombination_single, one_smul]
        simp,
    map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- **The grading of the label**: the degree at the bottom of each column. -/
theorem isGradedBy_hookDifferential :
    IsGradedBy (coeffCounts (hookDifferential s C) (Equiv.refl G) fun _ => 0)
      fun v => C.maslov v - 2 * ((C.alexander v - s).toNat : ℤ) := by
  classical
  refine ⟨fun x y j hj => coeffCounts_neg _ _ x y j hj, fun x y j hj => ?_⟩
  simp only [coeffCounts, Equiv.refl_apply, add_zero] at hj
  split_ifs at hj with h
  · rw [hookDifferential_single_apply, MvPolynomial.coeff_divMonomial,
      MvPolynomial.coeff_monomial_mul'] at hj
    split_ifs at hj with hk
    · rw [one_mul] at hj
      have := C.maslov_differential x y _ (MvPolynomial.mem_support_iff.2 hj)
      have hk0 := hk 0
      simp only [hookExponent, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.add_apply,
        single_eq_same] at this hk0
      omega
    · exact absurd rfl hj
  · exact absurd rfl hj

variable {C s} {f : (X →₀ FU) →ₗ[FU] (G →₀ FU)} (hf : HasLevelLE f C.alexander s)

include hf

/-- The coefficients of a class map are those of its factor, moved by the hook. -/
theorem coeffCounts_eq_hookFactor (e₀ : G₀ ≃ G) (e : G → ℤ) (x : X) (y : G₀) (j : ℤ) :
    coeffCounts f e₀ e x y j =
      coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) (fun _ => 0) x (e₀ y)
        (j + e (e₀ y) - ((C.alexander (e₀ y) - s).toNat : ℤ)) := by
  classical
  conv_lhs => rw [← hookInclusion_comp_hookFactor hf]
  simp only [coeffCounts, LinearMap.comp_apply, hookInclusion_apply, Equiv.refl_apply, add_zero,
    MvPolynomial.coeff_monomial_mul', one_mul, hookExponent, Finsupp.single_le_iff,
    single_eq_same, ← single_tsub]
  split_ifs <;> try omega
  · congr 2
    omega
  all_goals rfl

/-- **A class map gives a chain map into the label.** -/
theorem convolve_hookFactor_comm [Finite G] [Finite X] {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
    {c : X → X → ℤ → ZMod 2} (hneg : ∀ x y j, j < 0 → c x y j = 0)
    (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f) (x : X) (v : G) (j : ℤ) :
    convolve c (coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) fun _ => 0) x v j =
      convolve (coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) fun _ => 0)
        (coeffCounts (hookDifferential s C) (Equiv.refl G) fun _ => 0) x v j := by
  have hc : c = coeffCounts δ (Equiv.refl X) fun _ => 0 := funext₃ fun x y k => by
    simp only [coeffCounts, Equiv.refl_apply, add_zero]
    split_ifs with h
    · conv_lhs => rw [← Int.toNat_of_nonneg h]
      exact hδ x y _
    · exact hneg x y k (by omega)
  rw [hc, ← coeffCounts_comp, ← coeffCounts_comp, hookFactor_comm hf hfd]

/-- **The coefficients of a class map are those of the inclusion after its factor**, read with
any offset at most that of the hook, as at `w` and at `z`. -/
theorem convolve_hookFactor_hookInclusion [Finite G] (e₀ : G₀ ≃ G) {e : G → ℤ}
    (he : ∀ v, e v ≤ ((C.alexander v - s).toNat : ℤ)) (x : X) (y : G₀) (j : ℤ) :
    convolve (coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) fun _ => 0)
        (coeffCounts (hookInclusion C.alexander s) e₀ e) x y j = coeffCounts f e₀ e x y j := by
  classical
  set g := coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) fun _ => 0 with hg
  set m := ((C.alexander (e₀ y) - s).toNat : ℤ) with hm
  have hsum : ∀ v k, coeffCounts (hookInclusion C.alexander s) e₀ e v y k =
      if v = e₀ y ∧ k + e (e₀ y) = m then 1 else 0 := fun v k => by
    simp only [coeffCounts, hookInclusion_apply, single_apply, mul_ite, mul_one, mul_zero]
    by_cases hv : v = e₀ y
    · subst hv
      simp only [if_true, MvPolynomial.coeff_monomial, hookExponent, true_and,
        (single_injective (0 : Fin 1)).eq_iff, hm]
      split_ifs <;> first | rfl | omega
    · simp [hv]
  have := Fintype.ofFinite G
  rw [coeffCounts_eq_hookFactor hf e₀ e x y j, ← hm, ← hg]
  simp only [convolve, finsum_eq_sum_of_fintype, hsum]
  rw [Finset.sum_eq_single (e₀ y) (fun v _ hv => Finset.sum_eq_zero fun k _ => by simp [hv])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [true_and, mul_ite, mul_one, mul_zero]
  have hle := he (e₀ y)
  rcases lt_or_ge (j + e (e₀ y) - m) 0 with hk | hk
  · rw [Finset.sum_eq_zero fun k hk' => if_neg fun h => by
      simp only [Finset.mem_Icc] at hk'
      omega]
    exact (coeffCounts_neg _ _ _ _ _ hk).symm
  · rw [Finset.sum_eq_single (j + e (e₀ y) - m) (fun k _ hne => if_neg (by omega))
      (fun h => absurd (Finset.mem_Icc.2 ⟨hk, by omega⟩) h), if_pos (by omega)]

/-- **Bijective on hat homology** into the label: when the class map is bijective on the homology
of the hook. -/
theorem isHatBijective_hookFactor [Finite G] [Finite X] {δ : (X →₀ FU) →ₗ[FU] (X →₀ FU)}
    {c : X → X → ℤ → ZMod 2} (hneg : ∀ x y j, j < 0 → c x y j = 0)
    (hδ : ∀ x y (j : ℕ), c x y j = (δ (single x 1) y).coeff (single 0 j))
    (hfd : f ∘ₗ δ = C.differential ∘ₗ f)
    (hb : Function.Bijective
      (homologyMap (hookPart f C.alexander s) (hookPart_comm hf hfd))) :
    IsHatBijective c (coeffCounts (hookDifferential s C) (Equiv.refl G) fun _ => 0)
      (coeffCounts (hookFactor C.alexander s f) (Equiv.refl G) fun _ => 0) := by
  refine isHatBijective_of_hat hneg (coeffCounts_neg _ _) (coeffCounts_neg _ _) (Equiv.refl X)
    (Equiv.refl G) (fun u v => ?_) (fun u v => ?_) (fun u v => ?_) (hookPart_comm hf hfd) hb
  · rw [constantPart_apply]
    exact (hδ u v 0).symm
  · rw [constantPart_apply]
    simp [coeffCounts]
  · rw [hookPart_eq_constantPart, constantPart_apply]
    simp [coeffCounts]

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
