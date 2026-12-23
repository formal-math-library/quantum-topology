import Canon.Lemmas.FurtherTheorems.IndexFour.Pair
import Canon.Lemmas.SmallIndexSubfactors.Reducible
import Canon.Lemmas.Subfactor.Normalizer.OnSpace

/-!
# Reducible subfactors of index four

A reducible inclusion `N ≤ M` of factors of type II₁ of index four has two equivalent corners, each
of which is a copy of `N`. So `M` is the algebra of the `2 × 2` matrices over `N`, and `N` lies in
it as `{a ⊕ θ a}` for an automorphism `θ`.

## Main results

* `FurtherTheorems.IndexFour.exists_matrix_of_corners`: an algebra with two equivalent corners.
* `FurtherTheorems.IndexFour.exists_isCyclicPair`: the structure of the inclusion.
-/

namespace FurtherTheorems.IndexFour

section Corners

variable {A B : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]

/-- If a star-algebra is cut by a projection into two equivalent corners, each of which is filled
by the image of `A`, then it is the algebra of the `2 × 2` matrices over `A`. -/
theorem exists_matrix_of_corners (ι : A →⋆ₐ[ℂ] B) {v : B} (hv : v * star v * v = v)
    (h1 : star v * v + v * star v = 1) (hc : ∀ a, ι a * (star v * v) = star v * v * ι a)
    (hp : ∀ x, ∃ a, star v * v * x * (star v * v) = ι a * (star v * v))
    (hp0 : ∀ a, ι a * (star v * v) = 0 → a = 0)
    (hq : ∀ x, ∃ a, v * star v * x * (v * star v) = ι a * (v * star v))
    (hq0 : ∀ a, ι a * (v * star v) = 0 → a = 0) :
    ∃ (θ : A ≃⋆ₐ[ℂ] A) (Ψ : B ≃⋆ₐ[ℂ] Matrix (Fin 2) (Fin 2) A),
      ∀ a, Ψ (ι a) = Matrix.diagonal ![a, θ a] := by
  obtain ⟨p, hpv⟩ : ∃ p, p = star v * v := ⟨_, rfl⟩
  rw [← hpv] at h1 hc hp hp0
  have hvp : v * p = v := by rw [hpv, ← mul_assoc, hv]
  have hps : star p = p := by rw [hpv, star_mul, star_star]
  have hpp : p * p = p := by
    calc p * p = star v * (v * p) := by rw [← mul_assoc, ← hpv]
      _ = p := by rw [hvp, hpv]
  have hpv0 : p * v = 0 := by
    have h2 := congrArg (· * v) h1
    simp only [add_mul, hv, one_mul] at h2
    exact add_eq_right.1 h2
  have hvp0 : star v * p = 0 := by simpa [hps] using congrArg star hpv0
  let w : Fin 2 → B := ![p, v]
  have hw : ∀ i j, star (w i) * w j = if i = j then p else 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [w, hps, hpp, hpv0, hvp0, hpv.symm]
  have hwp : ∀ i, w i * p = w i := by
    intro i
    fin_cases i <;> simp [w, hpp, hvp]
  have hpw : ∀ i, p * star (w i) = star (w i) := fun i => by
    simpa [hps] using congrArg star (hwp i)
  have hw1 : ∑ i, w i * star (w i) = 1 := by
    simp [w, Fin.sum_univ_two, hps, hpp, h1]
  -- the matrices over `A` act on the two corners
  let Φ₀ : Matrix (Fin 2) (Fin 2) A → B := fun X => ∑ i, ∑ j, w i * ι (X i j) * star (w j)
  have hΦ : ∀ X i j, star (w i) * Φ₀ X * w j = ι (X i j) * p := by
    intro X i j
    calc star (w i) * Φ₀ X * w j
        = ∑ k, ∑ l, star (w i) * w k * ι (X k l) * (star (w l) * w j) := by
          simp only [Φ₀, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = p * ι (X i j) * p := by
          simp only [hw, ite_mul, zero_mul, mul_ite, mul_zero]
          simp
      _ = ι (X i j) * p := by rw [← hc, mul_assoc, hpp]
  have hext : ∀ x y : B, (∀ i j, star (w i) * x * w j = star (w i) * y * w j) → x = y := by
    intro x y hxy
    calc x = (∑ i, w i * star (w i)) * x * ∑ j, w j * star (w j) := by rw [hw1, one_mul, mul_one]
      _ = ∑ i, ∑ j, w i * (star (w i) * x * w j) * star (w j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, w i * (star (w i) * y * w j) * star (w j) := by simp only [hxy]
      _ = (∑ i, w i * star (w i)) * y * ∑ j, w j * star (w j) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
      _ = y := by rw [hw1, one_mul, mul_one]
  have hιp : ∀ a b, ι (a * b) * p = ι a * p * (ι b * p) := fun a b => by
    rw [map_mul, mul_assoc (ι a) p, ← mul_assoc p, ← hc, mul_assoc (ι b) p, hpp, mul_assoc]
  let Φ : Matrix (Fin 2) (Fin 2) A →⋆ₐ[ℂ] B :=
    { toFun := Φ₀
      map_one' := hext _ _ fun i j => by
        rw [hΦ, mul_one, hw, Matrix.one_apply]
        split_ifs <;> simp
      map_mul' := fun X Y => hext _ _ fun i j => by
        calc star (w i) * Φ₀ (X * Y) * w j
            = ∑ k, ι (X i k) * p * (ι (Y k j) * p) := by
              rw [hΦ, Matrix.mul_apply, map_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun k _ => hιp _ _
          _ = star (w i) * Φ₀ X * (∑ k, w k * star (w k)) * Φ₀ Y * w j := by
              simp only [← hΦ, Finset.mul_sum, Finset.sum_mul, mul_assoc]
          _ = star (w i) * (Φ₀ X * Φ₀ Y) * w j := by rw [hw1, mul_one, mul_assoc (star (w i))]
      map_zero' := hext _ _ fun i j => by rw [hΦ]; simp
      map_add' := fun X Y => hext _ _ fun i j => by
        rw [mul_add, add_mul, hΦ, hΦ, hΦ, Matrix.add_apply, map_add, add_mul]
      commutes' := fun c => hext _ _ fun i j => by
        rw [hΦ, Matrix.algebraMap_matrix_apply, ← Algebra.commutes, mul_assoc, hw]
        split_ifs
        · rw [AlgHomClass.commutes]
        · rw [map_zero, zero_mul, mul_zero]
      map_star' := fun X => hext _ _ fun i j => by
        have h2 := congrArg star (hΦ X j i)
        rw [star_mul, star_mul, star_mul, star_star, hps, ← map_star, ← hc] at h2
        rw [hΦ, mul_assoc, h2]
        rfl }
  have hΦb : Function.Bijective Φ := by
    refine ⟨(injective_iff_map_eq_zero Φ).2 fun X hX => ?_, fun x => ?_⟩
    · ext i j
      refine hp0 _ ?_
      rw [← hΦ, show Φ₀ X = 0 from hX, mul_zero, zero_mul]
    · choose a ha using fun i j => hp (star (w i) * x * w j)
      refine ⟨Matrix.of a, hext _ _ fun i j => ?_⟩
      rw [show Φ (Matrix.of a) = Φ₀ (Matrix.of a) from rfl, hΦ, Matrix.of_apply, ← ha, mul_assoc p,
        mul_assoc (star (w i) * x), hwp, ← mul_assoc, ← mul_assoc, hpw]
  let Ψ := (StarAlgEquiv.ofBijective Φ hΦb).symm
  have hΨ : ∀ x i j, star (w i) * x * w j = ι (Ψ x i j) * p := fun x i j => by
    rw [← hΦ]
    exact congrArg (fun y => star (w i) * y * w j)
      ((StarAlgEquiv.ofBijective Φ hΦb).apply_symm_apply x).symm
  have hinj : ∀ a b, ι a * p = ι b * p → a = b := fun a b hab =>
    sub_eq_zero.1 (hp0 _ (by rw [map_sub, sub_mul, hab, sub_self]))
  have h00 : ∀ a, Ψ (ι a) 0 0 = a := fun a => hinj _ _ (by
    rw [← hΨ]
    show star p * ι a * p = _
    rw [hps, ← hc, mul_assoc, hpp])
  have h01 : ∀ a, Ψ (ι a) 0 1 = 0 := fun a => hp0 _ (by
    rw [← hΨ]
    show star p * ι a * v = _
    rw [hps, ← hc, mul_assoc, hpv0, mul_zero])
  have h10 : ∀ a, Ψ (ι a) 1 0 = 0 := fun a => hp0 _ (by
    rw [← hΨ]
    show star v * ι a * p = _
    rw [mul_assoc, hc, ← mul_assoc, hvp0, zero_mul])
  let θ₀ : A →⋆ₐ[ℂ] A :=
    { toFun := fun a => Ψ (ι a) 1 1
      map_one' := by rw [map_one, map_one, Matrix.one_apply_eq]
      map_mul' := fun a b => by
        rw [map_mul, map_mul, Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add]
      map_zero' := by rw [map_zero, map_zero, Matrix.zero_apply]
      map_add' := fun a b => by rw [map_add, map_add, Matrix.add_apply]
      commutes' := fun c => by
        rw [AlgHomClass.commutes, AlgHomClass.commutes, Matrix.algebraMap_matrix_apply, if_pos rfl]
      map_star' := fun a => by rw [map_star, map_star, Matrix.star_apply] }
  have hθ : ∀ a, star v * ι a * v = ι (θ₀ a) * p := fun a => hΨ (ι a) 1 1
  have hqc : ∀ a, ι a * (v * star v) = v * star v * ι a := fun a => by
    rw [eq_sub_of_add_eq' h1, mul_sub, sub_mul, hc, mul_one, one_mul]
  have hqv : star v * (v * star v) = star v := by
    simpa only [star_mul, star_star, mul_assoc] using congrArg star hv
  have hθ₀ : Function.Bijective θ₀ := by
    refine ⟨(injective_iff_map_eq_zero θ₀).2 fun a ha => hq0 _ ?_, fun b => ?_⟩
    · have h2 := hθ a
      rw [ha, map_zero, zero_mul] at h2
      calc ι a * (v * star v) = ι a * (v * (star v * (v * star v))) := by rw [hqv]
        _ = ι a * (v * star v) * (v * star v) := by simp only [mul_assoc]
        _ = v * (star v * ι a * v) * star v := by rw [hqc]; simp only [mul_assoc]
        _ = 0 := by rw [h2, mul_zero, zero_mul]
    · obtain ⟨a, ha⟩ := hq (v * ι b * star v)
      refine ⟨a, hinj _ _ ?_⟩
      calc ι (θ₀ a) * p = star v * (ι a * (v * star v)) * v := by
            rw [← hθ, mul_assoc, mul_assoc, mul_assoc (ι a), hv]
        _ = star v * (v * star v) * (v * ι b * star v) * (v * star v * v) := by
            rw [← ha]; simp only [mul_assoc]
        _ = star v * v * ι b * (star v * v) := by rw [hqv, hv]; simp only [mul_assoc]
        _ = ι b * p := by rw [← hpv, ← hc, mul_assoc, hpp]
  refine ⟨StarAlgEquiv.ofBijective θ₀ hθ₀, Ψ, fun a => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00 a
  · exact h01 a
  · exact h10 a
  · rfl

end Corners

open SmallIndexSubfactors Subfactor VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

/-- **Reducible subfactors of index four.** A reducible inclusion of factors of type II₁ of index
four is the inclusion of `{a ⊕ θ a}` in the `2 × 2` matrices over `N`, for an automorphism `θ` of
`N`. -/
theorem exists_isCyclicPair (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (h4 : jonesIndex N M = 4) (hred : ¬ IsIrreducible N M) :
    ∃ θ : N.toStarSubalgebra ≃⋆ₐ[ℂ] N.toStarSubalgebra, IsCyclicPair θ N M := by
  obtain ⟨c, hc0, hidx, k, ⟨D⟩⟩ := exists_corner_decomposition hN hM hNM (by rw [h4]; simp)
  obtain rfl : c = 4 := by
    rw [h4] at hidx
    have h := congrArg ENNReal.toReal hidx
    rw [ENNReal.toReal_ofReal hc0.le] at h
    simpa using h.symm
  have hk := D.two_le hNM hred
  have hk2 : (k : ℝ) ^ 2 ≤ 4 := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (r := fun _ : Fin k => (1 : ℝ))
      (f := D.t) (g := fun i => (D.t i)⁻¹) (fun i _ => (D.t_pos i).le)
      (fun i _ => (inv_pos.2 (D.t_pos i)).le)
      (fun i _ => by rw [one_pow, mul_inv_cancel₀ (D.t_pos i).ne'])
    rw [D.sum_t, one_mul] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h.trans ((Finset.sum_le_sum fun i _ => D.inv_le i).trans D.sum_s.le)
  obtain rfl : k = 2 := by
    have h : k ^ 2 ≤ 4 := by exact_mod_cast hk2
    nlinarith
  have ht := D.sum_t
  have hs := D.sum_s
  rw [Fin.sum_univ_two] at ht hs
  have h0 := D.one_le 0
  have h1 := D.one_le 1
  have hp0 := D.t_pos 0
  have hp1 := D.t_pos 1
  have ht0 : D.t 0 = 1 / 2 := by
    have h := D.inv_le 0
    have h' := D.inv_le 1
    have h2 : (D.t 0)⁻¹ + (D.t 1)⁻¹ ≤ 4 := (add_le_add h h').trans hs.le
    rw [inv_add_inv hp0.ne' hp1.ne', ht, div_le_iff₀ (mul_pos hp0 hp1)] at h2
    nlinarith [sq_nonneg (D.t 0 - D.t 1)]
  have ht1 : D.t 1 = 1 / 2 := by linarith
  have hcorner : ∀ i, ∀ x ∈ M, ∃ a ∈ N, D.p i * x * D.p i = a * D.p i := by
    have hts : ∀ i, D.t i * D.s i = 1 := by
      intro i
      rw [ht0] at h0
      rw [ht1] at h1
      fin_cases i
      · show D.t 0 * D.s 0 = 1
        rw [ht0]; linarith
      · show D.t 1 * D.s 1 = 1
        rw [ht1]; linarith
    intro i x hx
    have hpp := (D.isStarProjection i).isIdempotentElem.eq
    exact D.corner i (hts i) _ (mul_mem (mul_mem (D.mem i) hx) (D.mem i))
      (by rw [← mul_assoc, ← mul_assoc, hpp]) (by rw [mul_assoc, hpp])
  obtain ⟨τ, hτ⟩ := hM.2.2
  have hE := hτ.isExpectation_traceExpectation hNM
  have hfaith : ∀ i, ∀ a ∈ N, a * D.p i = 0 → a = 0 := by
    intro i a ha hap
    have h := hE.map_mul_left ha (D.mem i)
    rw [hap, expectation_eq_trace_smul_one hN.1 hτ hE
      (fun x hx => hτ.traceExpectation_trace hNM hx) (D.mem i) (D.comm i), D.trace_p τ hτ,
      ← zero_mul (D.p i), hE.map_mul_left (zero_mem N) (D.mem i), zero_mul, mul_smul_comm,
      mul_one] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (Complex.ofReal_ne_zero.2 (D.t_pos i).ne')
  obtain ⟨v, hvM, hvp, hv0, hv1⟩ := hτ.exists_partialIsometry_of_trace_eq hM.1 (D.mem 0) (D.mem 1)
    (D.isStarProjection 0) (D.isStarProjection 1) (by rw [D.trace_p τ hτ, D.trace_p τ hτ, ht0, ht1])
  have hsum : star v * v + v * star v = 1 := by
    rw [hv0, hv1, ← Fin.sum_univ_two, D.sum_p]
  have hcorner' : ∀ i, ∀ x : M.toStarSubalgebra, ∃ a : N.toStarSubalgebra,
      D.p i * (x : H →L[ℂ] H) * D.p i = a * D.p i := fun i x => by
    obtain ⟨a, ha, h⟩ := hcorner i x x.2
    exact ⟨⟨a, ha⟩, h⟩
  have hfaith' : ∀ i, ∀ a : N.toStarSubalgebra, (a : H →L[ℂ] H) * D.p i = 0 → a = 0 :=
    fun i a ha => Subtype.ext (hfaith i a a.2 ha)
  rw [← hv0] at hvp
  have hc : ∀ a ∈ N, a * (star v * v) = star v * v * a := hv0 ▸ D.comm 0
  have hcorner0 := hcorner' 0
  have hcorner1 := hcorner' 1
  have hfaith0 := hfaith' 0
  have hfaith1 := hfaith' 1
  rw [← hv0] at hcorner0 hfaith0
  rw [← hv1] at hcorner1 hfaith1
  obtain ⟨θ, Ψ, hΨ⟩ := exists_matrix_of_corners (StarSubalgebra.inclusion hNM)
    (v := (⟨v, hvM⟩ : M.toStarSubalgebra)) (Subtype.ext ((mul_assoc v _ _).trans hvp))
    (Subtype.ext hsum) (fun a => Subtype.ext (hc a a.2))
    (fun x => (hcorner0 x).imp fun a ha => Subtype.ext ha)
    (fun a ha => hfaith0 a (congrArg Subtype.val ha))
    (fun x => (hcorner1 x).imp fun a ha => Subtype.ext ha)
    (fun a ha => hfaith1 a (congrArg Subtype.val ha))
  refine ⟨θ, Ψ, fun x => ⟨fun hx => ⟨⟨x, hx⟩, hΨ ⟨x, hx⟩⟩, ?_⟩⟩
  rintro ⟨a, ha⟩
  rw [Ψ.injective (ha.trans (hΨ a).symm)]
  exact a.2

end FurtherTheorems.IndexFour
