import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# The laws of a standard form

A standard form of a von Neumann algebra consists of a faithful normal representation, a
conjugation `J` and a self-dual cone. This file studies which of its laws are needed.

## Main results

* `FurtherNotions.StandardFormLaws.right_eq_of_mem_commutant`: the law that the conjugation takes a
  central element to its adjoint follows from the other laws (Ando and Haagerup).
-/

universe u v

open scoped InnerProductSpace ComplexOrder

namespace FurtherNotions.StandardFormLaws

section Cone

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A self-adjoint operator whose fourth power preserves a self-dual cone and whose sixth power
turns it into its negative is zero. -/
theorem eq_zero_of_neg_mem {C : Set E} (hC : C = {ξ | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ})
    {s : E →L[ℂ] E} (hs : IsSelfAdjoint s) (h4 : ∀ ξ ∈ C, s (s (s (s ξ))) ∈ C)
    (h6 : ∀ ξ ∈ C, -s (s (s (s (s (s ξ))))) ∈ C) : s = 0 := by
  have hadj : ∀ u w : E, ⟪s u, w⟫_ℂ = ⟪u, s w⟫_ℂ := fun u w => by
    conv_lhs => rw [← hs.star_eq, ContinuousLinearMap.star_eq_adjoint]
    exact ContinuousLinearMap.adjoint_inner_left s w u
  have hsq : ∀ v, s (s v) = 0 → s v = 0 := fun v h => by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hadj, h, inner_zero_right]
  have hcone : ∀ ξ ∈ C, s ξ = 0 := by
    intro ξ hξ
    have h1 : 0 ≤ ⟪s (s (s (s ξ))), -s (s (s (s (s (s ξ)))))⟫_ℂ := by
      have h := h4 ξ hξ
      rw [hC] at h
      exact h _ (h6 ξ hξ)
    rw [inner_neg_right, ← hadj, Left.nonneg_neg_iff] at h1
    have h0 : 0 ≤ ⟪s (s (s (s (s ξ)))), s (s (s (s (s ξ))))⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]
      exact RCLike.ofReal_nonneg.2 (sq_nonneg _)
    have h2 : s (s (s (s (s ξ)))) = 0 := inner_self_eq_zero.1 (le_antisymm h1 h0)
    exact hsq _ (hsq _ (hsq _ (hsq _ h2)))
  refine ContinuousLinearMap.ext fun v => TomitaTakesaki.eq_zero_of_inner_selfDual hC fun η hη => ?_
  rw [hadj, hcone η hη, inner_zero_right]

end Cone

section Centre

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H} {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] {rep : M.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)} {J : E ≃ₗᵢ⋆[ℂ] E}
  {right : M.toStarSubalgebra →⋆ₐ[ℂ] (E →L[ℂ] E)ᵐᵒᵖ} {C : Set E}

/-- **The conjugation of a standard form takes a central element to its adjoint.** The law is a
consequence of the others: the conjugation exchanges the algebra with its commutant, and the cone
is self-dual and preserved by `a J a J`. -/
theorem right_eq_of_mem_commutant
    (hrange : ∀ z, z ∈ Set.centralizer (Set.centralizer (Set.range rep)) → z ∈ Set.range rep)
    (hJ : ∀ ξ, J (J ξ) = ξ) (hC : C = {ξ | ∀ η ∈ C, 0 ≤ ⟪ξ, η⟫_ℂ})
    (hright : ∀ y ξ, (right y).unop ξ = J (rep (star y) (J ξ)))
    (hcomm : ∀ z, z ∈ Set.centralizer (Set.range rep) ↔ ∃ y, (right y).unop = z)
    (hcone : ∀ (a : M.toStarSubalgebra) ξ, ξ ∈ C → rep a ((right (star a)).unop ξ) ∈ C)
    (c : M.toStarSubalgebra) (hc : (c : H →L[ℂ] H) ∈ M.commutant) : (right c).unop = rep c := by
  have hcen : ∀ c : M.toStarSubalgebra, (c : H →L[ℂ] H) ∈ M.commutant → ∀ y, c * y = y * c :=
    fun c hc y => Subtype.ext (VonNeumannAlgebra.mem_commutant_iff.1 hc y y.2).symm
  have key : ∀ c : M.toStarSubalgebra, (∀ y, c * y = y * c) → IsSelfAdjoint c →
      (right c).unop = rep c := by
    intro c hc hcs
    have hrc : ∀ ξ, (right c).unop ξ = J (rep c (J ξ)) := fun ξ => by rw [hright, hcs.star_eq]
    obtain ⟨d, hd⟩ : (right c).unop ∈ Set.range rep := by
      refine hrange _ fun z hz => ?_
      obtain ⟨y, rfl⟩ := (hcomm z).1 hz
      rw [← MulOpposite.unop_mul, ← MulOpposite.unop_mul, ← map_mul, ← map_mul, hc y]
    set s : E →L[ℂ] E := rep (c - d) with hsdef
    have hs : IsSelfAdjoint s := by
      rw [hsdef, map_sub, hd]
      refine IsSelfAdjoint.sub (hcs.map rep) ?_
      rw [IsSelfAdjoint, ← MulOpposite.unop_star, ← map_star, hcs.star_eq]
    have hJs : ∀ v, J (s (J v)) = -s v := fun v => by
      rw [hsdef, map_sub, hd, sub_apply, sub_apply, map_sub, ← hrc, hrc (J v), hJ, hJ, neg_sub]
    have hsJ : ∀ v, s (J v) = -J (s v) := fun v => by rw [← hJ (s (J v)), hJs, map_neg]
    have hright' : ∀ (a : M.toStarSubalgebra) ξ, (right (star a)).unop ξ = J (rep a (J ξ)) :=
      fun a ξ => by rw [hright, star_star]
    have hmul : ∀ (a b : M.toStarSubalgebra) ξ, rep (a * b) ξ = rep a (rep b ξ) := fun a b ξ => by
      rw [map_mul]
      rfl
    have hs0 : s = 0 := by
      refine eq_zero_of_neg_mem hC hs (fun ξ hξ => ?_) fun ξ hξ => ?_
      · have h := hcone ((c - d) * (c - d)) ξ hξ
        simpa only [hright', hmul, ← hsdef, hsJ, map_neg, neg_neg, hJ] using h
      · have h := hcone ((c - d) * ((c - d) * (c - d))) ξ hξ
        simpa only [hright', hmul, ← hsdef, hsJ, map_neg, neg_neg, hJ] using h
    rw [eq_comm, ← sub_eq_zero, ← hd, ← map_sub]
    exact hs0
  have hc1 := hcen c hc
  have hc2 : ∀ y, star c * y = y * star c := fun y => by
    have h := congrArg star (hc1 (star y))
    rwa [star_mul, star_mul, star_star, eq_comm] at h
  have h1 := key (c + star c) (fun y => by rw [add_mul, mul_add, hc1, hc2])
    (IsSelfAdjoint.add_star_self c)
  have h2 := key (Complex.I • (star c - c))
    (fun y => by rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hc1, hc2])
    (by rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
      neg_smul, ← smul_neg, neg_sub])
  have h3 : (2 : ℂ) • c = (c + star c) + Complex.I • Complex.I • (star c - c) := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul, neg_sub, two_smul]
    abel
  have h4 : (2 : ℂ) • (right c).unop = (2 : ℂ) • rep c := by
    rw [← MulOpposite.unop_smul, ← map_smul, ← map_smul, h3, map_add right (c + star c),
      map_add rep (c + star c), MulOpposite.unop_add, h1, map_smul right Complex.I,
      map_smul rep Complex.I, MulOpposite.unop_smul, h2]
  exact smul_right_injective _ two_ne_zero h4

end Centre

end FurtherNotions.StandardFormLaws
