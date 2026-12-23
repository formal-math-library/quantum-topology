/-
The motions near all punctures but the first, on the disc that is turned about.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.CutMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.FreeRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.InnerMotions

/-!
# Inner motions of a disc turned about

A disc is turned about such that its first puncture is at infinity.  In the new coordinate the
dilations and translations near the other punctures are quadratic there.  So their velocities are
combinations of the variations at these punctures, up to admitted sections.

## Main result

* `KnotContact.FramedTarget.HasEndSpeeds.innerMotion_mem_turned`
-/

open Set Filter Topology
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Gluing (bump eventually_bump_eq eventually_bump_eq_zero contDiff_bump)
open LinkCoordinates (turnedPoint sub_inv_ne)

/-- A property near infinity and the punctures holds at one distance from these. -/
private theorem exists_pos_forall {k : ℕ} {x : Fin k → ℝ} {p : ℂ → Prop}
    (h1 : ∀ i, ∀ᶠ z in 𝓝 (x i : ℂ), p z) (h2 : ∀ᶠ z in cobounded ℂ, p z) :
    ∃ η > 0, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - x i‖ ≤ η) → p z := by
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 h2
  have h3 (i : Fin k) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ z : ℂ, ‖z - x i‖ ≤ η → p z := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h1 i)
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη z hz
    exact h (mem_closedBall_iff_norm.2 (hz.trans hη.2.le))
  have h4 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η * R < 1 :=
    (((continuous_mul_const R).tendsto' 0 0 (zero_mul R)).eventually_lt_const
      one_pos).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, h5, h6, h7⟩ := ((eventually_all.2 h3).and (h4.and self_mem_nhdsWithin)).exists
  exact ⟨η, h7, fun z hz => hz.elim (fun h => hR (lt_of_mul_lt_mul_left (h6.trans_le h) h7.le).le)
    fun ⟨i, hi⟩ => h5 i z hi⟩

private theorem divNat_modNat {k : ℕ} (q : Fin k × Fin 2) :
    (finProdFinEquiv q).divNat = q.1 ∧ (finProdFinEquiv q).modNat = q.2 := by
  have h := finProdFinEquiv.symm_apply_apply q
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

section Quadratic

open FramedTarget (field_mem_boundarySections)

variable {T : FramedTarget} {L : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u U : ℂ → Phase}
  {ends : Fin k → ℂ → Phase} {r : Vec} {κ : Option (Fin k) → ℝ} {χ : ℂ → ℝ}

/-- **Quadratic motions** that are cut off about a puncture are combinations of the variations
there, up to admitted sections. -/
theorem FramedTarget.HasEndSpeeds.cut_automorphismField_mem (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex) (hχ : ContDiff ℝ ∞ χ) {i : Fin k}
    (h1 : ∀ j, ∀ᶠ z in 𝓝 (x j : ℂ), χ z = if i = j then 1 else 0) (h2 : χ =ᶠ[cobounded ℂ] 0)
    (a b c : ℝ) :
    T.motionField x u (fun z => χ z • automorphismField a b c z) -
      (((b + 2 * c * x i) * κ (some i)) • T.endVariation x u (finProdFinEquiv (i, 0)) +
        (a + b * x i + c * x i ^ 2) • T.endVariation x u (finProdFinEquiv (i, 1))) ∈
          (T.problem x u r).sections := by
  have hp := contDiff_automorphismField a b c
  have hη : T.motionField x u (fun z => χ z • automorphismField a b c z) ∈
      T.boundarySections x u :=
    field_mem_boundarySections hu hT ((contDiffOn_fderivWithin hu.contDiffOn).clm_apply
      (hχ.smul hp).contDiffOn) fun s hs => h.fderivWithin_mem hs (by
        simp [automorphismField, ← Complex.ofReal_pow])
  let q (t : ℝ) (e : Option (Fin k)) : ℝ := if some i = e then t else 0
  have hq (e : Option (Fin k)) (z : ℂ) (hz : χ z = if some i = e then 1 else 0) :
      T.motionField x u (fun z => χ z • automorphismField a b c z) z -
        automorphismField (q a e) (q b e) (q c e) z • T.translationField x u z = 0 := by
    rw [FramedTarget.motionField, hu.field_fderivWithin hT, ← sub_smul, hz]
    by_cases he : some i = e <;> simp [q, he, automorphismField]
  have h3 := h.sub_mem_sections hu hT hη (a := q a) (b := q b) (c := q c) fun e => by
    cases e with
    | none =>
      obtain ⟨R, hR⟩ := exists_forall_exp_top h2
      exact (isExpDecaying_zero _).congr (R := R) fun w _ hw => hq none _ (by
        simpa [endPoint_none] using hR w hw)
    | some j =>
      obtain ⟨R, hR⟩ := exists_forall_exp (h1 j)
      exact (isExpDecaying_zero _).congr (R := R) fun w _ hw => hq (some j) _ (by
        simpa [endPoint] using hR w hw)
  rw [FramedTarget.endCombination, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun j _ hj => by simp [divNat_modNat, q, hj.symm]) (by simp)] at h3
  simpa [divNat_modNat, q, Fin.sum_univ_two] using h3

end Quadratic

variable {k : ℕ} {x : Fin (k + 1) → ℝ} {ρ : ℝ}

section Cutoff

variable (hρ : 0 < ρ) (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) (i : Fin k)

include hρ hx

/-- The cutoff at a puncture, in the new coordinate near infinity. -/
private theorem eventually_cut_cobounded :
    (fun z : ℂ => bump (x i.succ) ρ (x 0 - z⁻¹)) =ᶠ[cobounded ℂ] 0 := by
  have h1 : Tendsto (fun z : ℂ => x 0 - z⁻¹) (cobounded ℂ) (𝓝 (x 0 : ℂ)) := by
    simpa using (tendsto_inv₀_cobounded (α := ℂ)).const_sub (x 0 : ℂ)
  exact (h1.eventually (eventually_bump_eq hρ hx i.succ 0)).mono fun z hz => by simpa using hz

/-- The cutoff at a puncture, in the new coordinate near the punctures. -/
private theorem eventually_cut (j : Fin (k + 1)) : ∀ᶠ z in 𝓝 (turnedPoint x j : ℂ),
    bump (x i.succ) ρ (x 0 - z⁻¹) = if i.castSucc = j then 1 else 0 := by
  have h0 (i : Fin k) : x 0 - x i.succ ≠ 0 := abs_pos.1
    ((mul_pos four_pos hρ).trans (hx 0 i.succ i.succ_ne_zero.symm))
  induction j using Fin.lastCases with
  | last =>
    have h1 : Tendsto (fun z : ℂ => x 0 - z⁻¹) (𝓝[≠] 0) (cobounded ℂ) :=
      (tendsto_const_sub_cobounded _).comp tendsto_inv₀_nhdsNE_zero
    have h2 := eventually_nhdsWithin_iff.1 (h1.eventually (eventually_bump_eq_zero hρ (x i.succ)))
    simp only [turnedPoint, Fin.snoc_last, Complex.ofReal_zero, i.castSucc_ne_last, if_false]
    refine h2.mono fun z hz => ?_
    by_cases hz0 : z = 0
    · have h3 := (eventually_bump_eq hρ hx i.succ 0).self_of_nhds
      simpa [hz0] using h3
    · exact hz hz0
  | cast j =>
    have h1 : ContinuousAt (fun z : ℂ => x 0 - z⁻¹) (turnedPoint x j.castSucc : ℂ) :=
      continuousAt_const.sub (continuousAt_inv₀ (Complex.ofReal_ne_zero.2
        (by simpa [turnedPoint] using h0 j)))
    have h2 : (x 0 : ℂ) - (turnedPoint x j.castSucc : ℂ)⁻¹ = x j.succ := by simp [turnedPoint]
    rw [ContinuousAt, h2] at h1
    simpa using h1.eventually (eventually_bump_eq hρ hx i.succ j.succ)

private theorem contDiff_cut : ContDiff ℝ ∞ fun z : ℂ => bump (x i.succ) ρ (x 0 - z⁻¹) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : z = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hz ▸ ?_)
    exact (by simpa [i.castSucc_ne_last] using eventually_cut hρ hx i (Fin.last k) :
      ∀ᶠ z : ℂ in 𝓝 0, bump (x i.succ) ρ (x 0 - z⁻¹) = 0)
  · exact (contDiff_bump hρ).contDiffAt.comp z (contDiffAt_const.sub (contDiffAt_inv ℝ hz))

end Cutoff

variable {T : FramedTarget} {L : Set Phase} {u U U' : ℂ → Phase}
  {ends ends' : Fin (k + 1) → ℂ → Phase} {r r' : Vec} {κ : Option (Fin (k + 1)) → ℝ}

/-- The motions near a puncture are quadratic in the new coordinate. -/
private theorem sq_mul_innerMotion (i : Fin k) (l : Fin 2) (z : ℂ) :
    z ^ 2 * innerMotion x κ ρ (finProdFinEquiv (i, l)) (x 0 - z⁻¹) =
      bump (x i.succ) ρ (x 0 - z⁻¹) • automorphismField 0
        (if l = 0 then -(κ (some i.succ))⁻¹ else 0)
        (if l = 0 then (κ (some i.succ))⁻¹ * (x 0 - x i.succ) else 1) z := by
  rw [innerMotion, (divNat_modNat (i, l)).1, (divNat_modNat (i, l)).2, mul_smul_comm]
  congr 1
  fin_cases l
  · have h1 : z ^ 2 * z⁻¹ = z := by rw [sq, mul_self_mul_inv]
    simp [automorphismField]
    linear_combination (-(κ (some i.succ) : ℂ)⁻¹) * h1
  · simp [automorphismField]

/-- **Inner motions of a disc turned about.** -/
theorem FramedTarget.HasEndSpeeds.innerMotion_mem_turned (h : T.HasEndSpeeds x u r κ)
    (hu : IsDisc L T.acs x u U ends) (hT : T.IsComplex)
    (h' : T.HasEndSpeeds (turnedPoint x) (fun z => u (x 0 - z⁻¹)) r' (turnedSpeeds κ))
    (hu' : IsDisc L T.acs (turnedPoint x) (fun z => u (x 0 - z⁻¹)) U' ends') (hρ : 0 < ρ)
    (hx : ∀ i j, i ≠ j → 4 * ρ < |x i - x j|) :
    let v : ℂ → Phase := fun z => u (x 0 - z⁻¹)
    let e j := T.motionField (turnedPoint x) v fun z => z ^ 2 * innerMotion x κ ρ j (x 0 - z⁻¹)
    (∃ η > 0, ∀ j, ∀ z : ℂ, (1 ≤ η * ‖z‖ ∨ ∃ i, ‖z - turnedPoint x i‖ ≤ η) →
      dbarOperator (turnedPoint x) (T.potential v) (e j) z = 0) ∧
    (∀ j, dbarOperator (turnedPoint x) (T.potential v) (e j) ∈ discTargets (turnedPoint x) ∧
      ContDiffOn ℝ ∞ (e j) (puncturedHalf (turnedPoint x))) ∧
    (∃ M : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ, 0 < M.det ∧
      ∀ j : Fin (k * 2), T.endVariation (turnedPoint x) v (finProdFinEquiv
        ((Fin.last k).succAbove j.divNat, j.modNat)) - ∑ i, M i j • e i ∈
          (T.problem (turnedPoint x) v r').sections) ∧
    ∀ j, ∀ z ∈ puncturedHalf (turnedPoint x),
      e j z = T.motionField x u (innerMotion x κ ρ j) (x 0 - z⁻¹) ∧
      dbarOperator (turnedPoint x) (T.potential v) (e j) z = ((starRingEnd ℂ) z ^ 2)⁻¹ •
        dbarOperator x (T.potential u) (T.motionField x u (innerMotion x κ ρ j)) (x 0 - z⁻¹) := by
  intro v e
  change IsDisc L T.acs (turnedPoint x) v U' ends' at hu'
  change T.HasEndSpeeds (turnedPoint x) v r' (turnedSpeeds κ) at h'
  have hp (a b c : ℝ) : Differentiable ℂ (automorphismField a b c) := by
    unfold automorphismField
    fun_prop
  have he (i : Fin k) (l : Fin 2) : e (finProdFinEquiv (i, l)) = T.motionField (turnedPoint x) v
      fun z => bump (x i.succ) ρ (x 0 - z⁻¹) • automorphismField 0
        (if l = 0 then -(κ (some i.succ))⁻¹ else 0)
        (if l = 0 then (κ (some i.succ))⁻¹ * (x 0 - x i.succ) else 1) z := by
    simp only [e, sq_mul_innerMotion]
  have h0 (i : Fin k) (l : Fin 2) {z : ℂ} {a : ℝ}
      (hz : ∀ᶠ w in 𝓝 z, bump (x i.succ) ρ (x 0 - w⁻¹) = a) :
      dbarOperator (turnedPoint x) (T.potential v) (e (finProdFinEquiv (i, l))) z = 0 := by
    by_cases hz' : z ∈ puncturedHalf (turnedPoint x)
    · rw [he, hu'.dbarOperator_cut hT hz' ((contDiff_cut hρ hx i).differentiable (by simp) z)
        (hp _ _ _ z), EventuallyEq.fderiv_eq (f₁ := fun w : ℂ => bump (x i.succ) ρ (x 0 - w⁻¹))
          (f := fun _ => a) hz]
      simp
    · exact if_neg hz'
  have h1 (j : Fin (k * 2)) (z : ℂ) (hz : z ∈ puncturedHalf (turnedPoint x)) :
      e j z = T.motionField x u (innerMotion x κ ρ j) (x 0 - z⁻¹) := by
    have hz0 := (sub_inv_ne hz.2).1
    simp only [e, FramedTarget.motionField, hu'.field_fderivWithin hT, hu.field_fderivWithin hT]
    rw [hu.translationField_comp (u := v) hT (isHalfPlaneMap_turn x) (fun _ _ => rfl) hz, smul_smul]
    congr 1
    simp
    field_simp
  refine ⟨?_, ?_, ?_, fun j z hz => ⟨h1 j z hz, ?_⟩⟩
  · refine exists_pos_forall (p := fun z => ∀ j, dbarOperator (turnedPoint x) (T.potential v)
      (e j) z = 0) (fun i => ?_) ?_ |>.imp fun η hη => ⟨hη.1, fun j z hz => hη.2 z hz j⟩
    · refine eventually_all.2 fun j => ?_
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
      exact (eventually_cut hρ hx j i).eventually_nhds.mono fun z hz => h0 j l hz
    · refine eventually_all.2 fun j => ?_
      obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
      obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1
        (eventually_cut_cobounded hρ hx j)
      refine hasBasis_cobounded_norm.eventually_iff.2
        ⟨R + 1, trivial, fun z hz => h0 j l (a := 0) ?_⟩
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds
        ((lt_add_one R).trans_le hz))] with w hw using hR hw.le
  · intro j
    obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [he]
    exact ⟨hu'.dbarOperator_cut_mem hT (contDiff_cut hρ hx j) (eventually_cut hρ hx j)
      (eventually_cut_cobounded hρ hx j) (hp _ _ _), hu'.contDiffOn_field_fderivWithin hT
        ((contDiff_cut hρ hx j).smul (contDiff_automorphismField _ _ _))⟩
  · have hd (i : Fin k) : x 0 - x i.succ ≠ 0 := sub_ne_zero.2 (hu.strictMono i.succ_pos).ne
    let g : Fin (k * 2) ≃ Fin 2 × Fin k := finProdFinEquiv.symm.trans (Equiv.prodComm _ _)
    let M : Matrix (Fin (k * 2)) (Fin (k * 2)) ℝ := (Matrix.blockDiagonal fun i : Fin k =>
      !![1, -(2 * κ (some i.succ) * (x 0 - x i.succ)); 0, (x 0 - x i.succ) ^ 2]).submatrix g g
    refine ⟨M, ?_, fun j => ?_⟩
    · rw [Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
      refine Finset.prod_pos fun i _ => ?_
      have := hd i
      rw [Matrix.det_fin_two_of, mul_zero, sub_zero, one_mul]
      positivity
    obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective j
    have h2 (l : Fin 2) := h'.cut_automorphismField_mem hu' hT (contDiff_cut hρ hx i)
      (eventually_cut hρ hx i) (eventually_cut_cobounded hρ hx i) 0
        (if l = 0 then -(κ (some i.succ))⁻¹ else 0)
        (if l = 0 then (κ (some i.succ))⁻¹ * (x 0 - x i.succ) else 1)
    have hs : turnedPoint x i.castSucc = (x 0 - x i.succ)⁻¹ := by simp [turnedPoint]
    have hκ : turnedSpeeds κ (some i.castSucc) = κ (some i.succ) := by simp [turnedSpeeds]
    have hκ0 := h.ne_zero (some i.succ)
    have hdi := hd i
    simp only [← he, hs, hκ] at h2
    have hsum : ∑ j, M j (finProdFinEquiv (i, l)) • e j =
        M (finProdFinEquiv (i, 0)) (finProdFinEquiv (i, l)) • e (finProdFinEquiv (i, 0)) +
          M (finProdFinEquiv (i, 1)) (finProdFinEquiv (i, l)) • e (finProdFinEquiv (i, 1)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ hj => by simp [M, g, Matrix.blockDiagonal_apply, hj]) (by simp), Fin.sum_univ_two]
    rw [hsum, (divNat_modNat (i, l)).1, (divNat_modNat (i, l)).2, Fin.succAbove_last_apply]
    let S := discSectionSpace (turnedPoint x) (T.boundaryFrame v) r'
    have h3 := h2 0
    have h4 := h2 1
    simp only [if_true, one_ne_zero, if_false] at h3 h4
    rw [show (-(κ (some i.succ))⁻¹ + 2 * ((κ (some i.succ))⁻¹ * (x 0 - x i.succ)) *
        (x 0 - x i.succ)⁻¹) * κ (some i.succ) = 1 by field_simp; ring,
      show 0 + -(κ (some i.succ))⁻¹ * (x 0 - x i.succ)⁻¹ + (κ (some i.succ))⁻¹ *
        (x 0 - x i.succ) * (x 0 - x i.succ)⁻¹ ^ 2 = 0 by field_simp; ring] at h3
    fin_cases l
    · refine (congrArg (· ∈ S) ?_).mp (S.neg_mem h3)
      simp [M, g, Matrix.blockDiagonal_apply]
    · refine (congrArg (· ∈ S) ?_).mp (S.add_mem (S.smul_mem (-(x 0 - x i.succ) ^ 2) h4)
        (S.smul_mem (2 * κ (some i.succ) * (x 0 - x i.succ)) h3))
      simp [M, g, Matrix.blockDiagonal_apply]
      match_scalars <;> field_simp
      ring
  · rw [hu.dbarOperator_comp hT (isHalfPlaneMap_turn x) (fun _ _ => rfl)
      (hu.contDiffOn_field_fderivWithin hT ?_) (h1 j) hz]
    · simp
      rfl
    · exact (contDiff_bump hρ).smul (by split_ifs <;> fun_prop)

end KnotContact

end
