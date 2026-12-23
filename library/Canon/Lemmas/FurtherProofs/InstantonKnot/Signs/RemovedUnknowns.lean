/-
Operators with unknowns which are determined by equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknown
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSigns

/-!
# Removing unknowns and equations

Let an invertible operator have as many further unknowns as further equations.  If the values of the
equations on solutions are never negative multiples of the unknowns, then they can be removed
together.

## Main results

* `FurtherProofs.InstantonKnot.isInvertible_of_corner`: invertible operators with further unknowns
  and equations.
* `FurtherProofs.InstantonKnot.Orients.eq_withoutBorder`: the sign without them.
-/

open Set
open private isInvertible_of_injective from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknown

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {𝒟 : Set (E →L[ℝ] F)}
  {σ : BorderFunction E F}

omit [CompleteSpace E] in
/-- Further unknowns and equations do not matter. -/
private theorem sub_mem_of_corner_eq {m n : ℕ} {S S' : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)}
    (h : corner S' = corner S) : S' - S ∈ approximable (E × (Fin m → ℝ)) (F × (Fin n → ℝ)) := by
  refine mem_approximable_coprod (mem_approximable_prod ?_
    (mem_approximable_of_finiteDimensional _ (.inr inferInstance)))
      (mem_approximable_of_finiteDimensional _ (.inl inferInstance))
  convert zero_mem (approximable E F)
  exact ContinuousLinearMap.ext fun x => sub_eq_zero.2 (DFunLike.congr_fun h x)

/-- An invertible operator stays invertible with as many unknowns as equations if it stays
injective. -/
theorem isInvertible_of_corner [CompleteSpace F] {m : ℕ}
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin m → ℝ)} (hS : (corner S).IsInvertible)
    (h : ∀ x, S x = 0 → x = 0) : S.IsInvertible :=
  isInvertible_of_injective (S := (corner S).prodMap (.id ℝ (Fin m → ℝ)))
    (hS.prodMap (isInvertible_id _)) (sub_mem_of_corner_eq rfl) h

/-- The unknowns of `S` lose their influence, and the equations become the unknowns. -/
private def removing {m : ℕ} (S : E × (Fin m → ℝ) →L[ℝ] F × (Fin m → ℝ)) (r : ℝ) :
    E × (Fin m → ℝ) →L[ℝ] F × (Fin m → ℝ) :=
  (ContinuousLinearMap.id ℝ F).prodMap ((1 - r) • .id ℝ (Fin m → ℝ)) ∘L S ∘L
    (ContinuousLinearMap.id ℝ E).prodMap ((1 - r) • .id ℝ (Fin m → ℝ)) +
      r • (0 : E →L[ℝ] F).prodMap (.id ℝ (Fin m → ℝ))

/-- **Further unknowns and equations can be removed** if the values of the equations on solutions
are never negative multiples of the unknowns. -/
theorem Orients.eq_withoutBorder [CompleteSpace F] (hσ : Orients 𝒟 σ) {m n : ℕ} (hmn : m = n)
    {S : E × (Fin m → ℝ) →L[ℝ] F × (Fin n → ℝ)} (hc : corner S ∈ 𝒟) (hS : S.IsInvertible)
    (h0 : ∀ x, corner S x = 0 → x = 0)
    (h : ∀ z c, 0 ≤ c → (S z).1 = 0 → (∀ i, (S z).2 (Fin.cast hmn i) = -(c * z.2 i)) → z.2 = 0) :
    σ (withoutBorder (corner S)) = σ S := by
  subst hmn
  have h1 (r : ℝ) (z) : removing S r z = ((S (z.1, (1 - r) • z.2)).1,
      (1 - r) • (S (z.1, (1 - r) • z.2)).2 + r • z.2) := by
    refine Prod.ext ?_ rfl
    exact (congrArg (_ + ·) (smul_zero r)).trans (add_zero _)
  have h2 (r : ℝ) : removing S r - S ∈ approximable (E × (Fin m → ℝ)) (F × (Fin m → ℝ)) := by
    refine sub_mem_of_corner_eq (ContinuousLinearMap.ext fun x => ?_)
    rw [corner_apply, corner_apply, h1, smul_zero]
  have h3 (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : (removing S r).IsInvertible := by
    refine isInvertible_of_injective hS (h2 r) fun z hz => ?_
    rw [h1] at hz
    obtain ⟨h4, h5⟩ := Prod.mk.inj hz
    have h6 : z.2 = 0 := by
      rcases hr.2.eq_or_lt with rfl | hr1
      · simpa using h5
      · have h7 : 0 < 1 - r := sub_pos.2 hr1
        refine (smul_eq_zero_iff_right h7.ne').1 (h (z.1, (1 - r) • z.2) (r / (1 - r) ^ 2)
          (div_nonneg hr.1 (sq_nonneg _)) h4 fun i => ?_)
        have h8 := congrFun h5 i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h8 ⊢
        change (S (z.1, (1 - r) • z.2)).2 i = _
        field_simp
        linarith
    refine Prod.ext (h0 _ ?_) h6
    rw [corner_apply, ← h4, h6, smul_zero]
  have h4 (z) : removing S 1 z = (corner S z.1, z.2) := by
    rw [h1, sub_self, zero_smul, zero_smul, zero_add, one_smul]
    rfl
  have h5 : removing S 0 = S := ContinuousLinearMap.ext fun z => by
    rw [h1, sub_zero, one_smul, one_smul, zero_smul, add_zero]
  have h6 : (corner S).IsInvertible := by
    refine ⟨.ofBijective (corner S) (LinearMap.ker_eq_bot'.2 h0) (LinearMap.range_eq_top.2
      fun y => ?_), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
    obtain ⟨z, hz⟩ := (h3 1 (right_mem_Icc.2 zero_le_one)).surjective (y, 0)
    exact ⟨z.1, congrArg Prod.fst ((h4 z).symm.trans hz)⟩
  have h7 : padded (removing S 1) = padded (withoutBorder (corner S)) := by
    refine ContinuousLinearMap.ext fun ⟨x, t⟩ => ?_
    have h8 : padded (withoutBorder (corner S)) (x, t) = (corner S x, t) :=
      Prod.ext rfl ((Tail.cons 0).apply_symm_apply t)
    obtain ⟨p, rfl⟩ := (Tail.cons m).surjective t
    rw [h8, padded_cons, h4]
  have h8 : Continuous (removing S) := by
    have h9 : Continuous fun r : ℝ => (1 - r) • ContinuousLinearMap.id ℝ (Fin m → ℝ) := by fun_prop
    exact ((continuous_const.prod_mapL ℝ h9).clm_comp (continuous_const.clm_comp
      (continuous_const.prod_mapL ℝ h9))).add (continuous_id.smul continuous_const)
  have h9 := relSign_eq_one_of_path h8.continuousOn h3 fun r _ => by
    rw [h5]
    exact h2 r
  rw [h5, ← sign_eq_relSign hS (h3 1 (right_mem_Icc.2 zero_le_one)) (h2 1), sign, h7, ← sign] at h9
  rw [hσ.eq_mul_sign (S' := withoutBorder (corner S)) hc hc hS (isInvertible_withoutBorder h6), h9,
    mul_one]

end FurtherProofs.InstantonKnot
