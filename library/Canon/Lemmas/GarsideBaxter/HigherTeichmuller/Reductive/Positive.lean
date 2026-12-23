/-
Positive representations are reductive.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Endpoints
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.PositiveMap
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Reductive.Irreducible

/-!
# Positive representations are reductive

For a cocompact torsion-free Fuchsian group every element other than `1` has an axis, and some
axis avoids the ends of a given one.  So a positive representation is irreducible and sends each
such element to a class with distinct real eigenvalues of one sign; hence it is reductive.

## Main statements

* `GarsideBaxter.HigherTeichmuller.isAdReductive_of_isPositiveRep`
-/

open Matrix FockGoncharov Projectivization GarsideBaxter.Anosov
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace GarsideBaxter.HigherTeichmuller

variable {Γ : Type*} [Group Γ] {ρ₀ : Γ →* PSL(2, ℝ)} {C : Set SL(2, ℝ)}

/-- The axis of an element other than `1`, with a point of the arc between its ends. -/
theorem exists_axis_of_ne_one (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) {γ : Γ} (hγ : γ ≠ 1) :
    ∃ (M : SL(2, ℝ)) (a b x₀ : ℙ ℝ (Fin 2 → ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧
      IsAttracting ρ₀ γ a ∧ IsAttracting ρ₀ γ⁻¹ b ∧ x₀ ∈ geodesicEndpoints ρ₀ ∧
      M • a = a ∧ M • b = b ∧ x₀ ≠ a ∧ x₀ ≠ b ∧ IsInPositiveOrder ![b, x₀, M • x₀, a] := by
  obtain ⟨-, -, -, -, -, -, ⟨M, l, va, hva, hM, hl, hMva, -⟩, -⟩ :=
    exists_axis_frame h₀ hC hcov htf hγ
  obtain ⟨P, hP, hPa⟩ := exists_isAxisFrame hva hl hMva
  obtain ⟨W, hW, hW0, -⟩ := hP.inv
  obtain ⟨v, hv, hmem, hv1, hlo, -⟩ :=
    exists_endpoint_slope hC hcov P (show (1 : ℝ) < 2 by norm_num)
  set r := ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v
  have hvr : mk ℝ v hv = P • slopePoint (r 0 / r 1) := by
    rw [eq_comm, ← eq_inv_smul_iff, smul_mk_eq, slopePoint]
    exact (mk_eq_of_eq_smul _ _ (r 1) (funext fun i => by
      fin_cases i
      exacts [(mul_div_cancel₀ (r 0) hv1).symm, (mul_one (r 1)).symm])).symm
  have hr : 0 < r 0 / r 1 := one_pos.trans hlo
  have h3 : IsInPositiveOrder ![P • slopeInfty, P • slopePoint 0, mk ℝ v hv] := by
    rw [hvr]
    convert isInPositiveOrder_slopes P (t := ![r 0 / r 1]) (Subsingleton.strictMono _)
      (fun i => by simpa using hr) using 1
    funext i
    fin_cases i <;> rfl
  have hPW := mulVec_ne_zero (P * W) (v := ![1, 0]) fun h => one_ne_zero (congrFun h 0)
  refine ⟨M, _, _, mk ℝ v hv, hM, ⟨M, l, va, hva, hM, hl, hMva, hPa.symm⟩,
    ⟨M⁻¹, l, _, hPW, by rw [map_inv, ← hM]; rfl, hl, ?_, ?_⟩, hmem, hP.smul_infty,
    by rw [hP.smul_slopePoint, mul_zero], fun h => ?_, fun h => ?_, ?_⟩
  · rw [Matrix.mulVec_mulVec, hW.2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul]
    congr 1
    ext i
    fin_cases i <;> simp [axisMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← hW0]
    exact (smul_mk_eq _ _ _).symm
  · exact slopePoint_ne_slopeInfty _ (MulAction.injective P (hvr.symm.trans h))
  · exact hr.ne' (slopePoint_injective (MulAction.injective P (hvr.symm.trans h)))
  · convert isInPositiveOrder_cons_last (isInPositiveOrder_cons_last
      (isInPositiveOrder_cons_last (hP.isInPositiveOrder_smul h3))) using 1
    funext i
    fin_cases i <;> rfl

/-- **Positive representations are reductive.** -/
theorem isAdReductive_of_isPositiveRep (h₀ : IsDiscreteFaithful ρ₀) (hC : IsCompact C)
    (hcov : ∀ e : SL(2, ℝ), ∃ (γ : Γ) (M : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ ∧ M⁻¹ * e ∈ C)
    (htf : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) [Group.FG Γ] [Nontrivial Γ] {m : ℕ}
    {ρ : Γ →* RealPGL m} (hρ : IsPositiveRep ρ₀ ρ) : IsAdReductive ρ := by
  classical
  obtain ⟨Ψ, hequiv, hpos⟩ := isPositiveRep_iff.1 hρ
  have hinv : ∀ {γ : Γ}, γ ≠ 1 → γ⁻¹ ≠ 1 := fun h => inv_ne_one.2 h
  -- two axes with four different ends
  obtain ⟨γ, hγ⟩ := exists_ne (1 : Γ)
  obtain ⟨M, a, b, x₀, hM, ha, hb, hx₀, hMa, hMb, hxa, hxb, hord⟩ :=
    exists_axis_of_ne_one h₀ hC hcov htf hγ
  obtain ⟨η, hη, hη'⟩ : ∃ η, η ≠ 1 ∧ IsAttracting ρ₀ η x₀ := hx₀
  obtain ⟨M', a', b', x₀', hM', ha', hb', hx₀', hMa', hMb', -, -, hord'⟩ :=
    exists_axis_of_ne_one h₀ hC hcov htf hη
  obtain rfl : a' = x₀ := ha'.unique hη'
  have hb'ne : b' ≠ a ∧ b' ≠ b := by
    have key : M • b' ≠ b' := fun hfix => by
      have h := hb'.smul_eq_of_smul_eq h₀ hC hcov (by rwa [inv_inv]) hM hfix
      rcases eq_or_eq_of_smul_eq ha hb hM h with h | h
      exacts [hxa h, hxb h]
    exact ⟨fun h => key (h ▸ hMa), fun h => key (h ▸ hMb)⟩
  obtain ⟨T, hT⟩ := Group.fg_def.1 (inferInstance : Group.FG Γ)
  let S : Finset Γ := insert γ (insert η (T.erase 1))
  have hS1 : ∀ s ∈ S, s ≠ 1 := fun s hs => by
    simp only [S, Finset.mem_insert, Finset.mem_erase] at hs
    rcases hs with rfl | rfl | hs
    exacts [hγ, hη, hs.1]
  have hS : Subgroup.closure (S : Set Γ) = ⊤ := by
    refine top_unique (hT ▸ (Subgroup.closure_le _).2 fun t ht => ?_)
    rcases eq_or_ne t 1 with rfl | h1
    · exact one_mem _
    · exact Subgroup.subset_closure (by simp [S, h1, Finset.mem_coe.1 ht])
  refine isAdReductive_of_irreducible ρ S hS (fun U hU => ?_) fun s hs => ?_
  · obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ γ)
    obtain ⟨A', hA'⟩ := QuotientGroup.mk_surjective (ρ η)
    exact eq_bot_or_eq_top_of_axes hequiv hpos hM hM' hA hA' ⟨γ, hγ, ha⟩ ⟨γ⁻¹, hinv hγ, hb⟩
      ⟨η, hη, hη'⟩ hMa hMb hord ⟨η, hη, ha'⟩ ⟨η⁻¹, hinv hη, hb'⟩ hx₀' hMa' hMb' hord'
      (ha.ne hb) hxa hxb hb'ne.1 hb'ne.2 (hU γ (by simp [S]) A hA) (hU η (by simp [S]) A' hA')
  · obtain ⟨N, p, q, y, hN, hp, hq, hy, hNp, hNq, -, -, hordN⟩ :=
      exists_axis_of_ne_one h₀ hC hcov htf (hS1 s hs)
    obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (ρ s)
    obtain ⟨g, d, -, -, hd, hsign, hanti, -⟩ := exists_arcFrame hequiv hpos hN hA
      ⟨s, hS1 s hs, hp⟩ ⟨s⁻¹, hinv (hS1 s hs), hq⟩ hy hNp hNq hordN
    refine ⟨A, g⁻¹, d, hA, ?_, fun i j h => hanti.injective (congrArg (|·|) h), hsign⟩
    rw [← hd]
    simp [mul_assoc]

end GarsideBaxter.HigherTeichmuller
