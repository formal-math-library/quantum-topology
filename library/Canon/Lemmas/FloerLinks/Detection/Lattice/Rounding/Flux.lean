/-
Lemmas only: the slope of a sector bounds what it loses to added sheets.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.Rounding.Finer

/-!
# The flux through added sheets

The smooth step rises at least four times as fast as the product of itself and its complement.
So the indicator of a sector times what it lost to added sheets is bounded by the slopes of the
indicator across these sheets alone.

## Main results

* `FloerLinks.Lattice.four_mul_step_le_deriv_step`: the step rises fast.
* `FloerLinks.Lattice.sectorFun_mul_sub_le`: the loss is bounded by the flux of added sheets.
-/

open Grid.Cubical Finset
open scoped ContDiff

noncomputable section

namespace FloerLinks.Lattice

/-- The step rises at least four times as fast as the product of itself and its complement. -/
theorem four_mul_step_le_deriv_step (t : ℝ) : 4 * (step t * (1 - step t)) ≤ deriv step t := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 * t + 1 / 2 := ⟨_, rfl⟩
  by_cases h₀ : x ≤ 0
  · rw [step_of_le (by linarith), zero_mul, mul_zero]
    exact monotone_step.deriv_nonneg
  by_cases h₁ : 1 ≤ x
  · rw [step_of_ge (by linarith), sub_self, mul_zero, mul_zero]
    exact monotone_step.deriv_nonneg
  push Not at h₀ h₁
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y => by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h3 : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hd : HasDerivAt Real.smoothTransition _ x :=
    (hg x).div ((hg x).add h3) (Real.smoothTransition.pos_denom x).ne'
  have hs : HasDerivAt step _ t :=
    (hx ▸ hd).comp t (((hasDerivAt_id t).const_mul 2).add_const (1 / 2))
  rw [hs.deriv, step, ← hx]
  rw [mul_one]
  have hA := expNegInvGlue.pos_of_pos h₀
  have hB := expNegInvGlue.pos_of_pos (show 0 < 1 - x by linarith)
  set A := expNegInvGlue x with hAdef
  set B := expNegInvGlue (1 - x) with hBdef
  have e : Real.smoothTransition x = A / (A + B) := rfl
  have h4 : 1 ≤ x⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ h₀).2 h₁.le)
  have h5 : 1 ≤ (1 - x)⁻¹ ^ 2 := one_le_pow₀ ((one_le_inv₀ (by linarith)).2 (by linarith))
  rw [e]
  rw [show A / (A + B) * (1 - A / (A + B)) = A * B / (A + B) ^ 2 by field_simp; ring,
    div_mul_eq_mul_div, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h4 h5) (mul_pos hA hB).le]

variable (sheets sheets' : Set Square) (v : Vertex) (o : Octant)

/-- The weight of the added faces of a sector on one axis. -/
def addedWeight (q : Plane) (p : ℝ × ℝ × ℝ) : ℝ :=
  open Classical in
  ∑ a ∈ (sector sheets' v o).filter
    (fun a => IsExposed sheets' v a q ∧ ¬IsExposed sheets v a q), crossWeight v q a p

variable {sheets sheets' v o} {a b : Octant} {q : Plane} {p : ℝ × ℝ × ℝ}

/-- Added weights are not negative. -/
theorem addedWeight_nonneg : 0 ≤ addedWeight sheets sheets' v o q p :=
  sum_nonneg fun _ _ => crossWeight_nonneg _ _ _

/-- The added faces are among the exposed ones. -/
theorem addedWeight_le_exposedWeight :
    addedWeight sheets sheets' v o q p ≤ exposedWeight sheets' v o q p :=
  sum_le_sum_of_subset_of_nonneg (fun c hc => by
    simp only [mem_filter] at hc ⊢
    exact ⟨hc.1, hc.2.1⟩) fun _ _ _ => crossWeight_nonneg _ _ _

/-- A side weight is at most one. -/
theorem sideWeight_le_one (up : Bool) (t : ℝ) : sideWeight up t ≤ 1 := by
  linarith [sideWeight_add up t, sideWeight_nonneg (!up) t]

/-- The weights of two octants meet in the slope across a face that separates them. -/
theorem octantWeight_mul_le {c : Octant} {r : Plane} (hr : a.side r ≠ b.side r)
    (hc : ∀ s, c.side s = a.side s ∨ c.side s = b.side s) :
    4 * (octantWeight v a p * octantWeight v b p) ≤
      deriv step (pointCoord r p - normalCoord r v) * crossWeight v r c p := by
  rw [octantWeight, octantWeight, ← prod_mul_distrib, ← mul_prod_erase _ _ (mem_planes r),
    ← mul_assoc]
  have h1 : sideWeight (a.side r) (pointCoord r p - normalCoord r v) *
      sideWeight (b.side r) (pointCoord r p - normalCoord r v) =
      step (pointCoord r p - normalCoord r v) *
        (1 - step (pointCoord r p - normalCoord r v)) := by
    cases ha : a.side r <;> cases hb : b.side r <;> simp [ha, hb] at hr ⊢ <;>
      simp [sideWeight, mul_comm]
  rw [h1]
  refine mul_le_mul (four_mul_step_le_deriv_step _) (prod_le_prod
    (fun s _ => mul_nonneg (sideWeight_nonneg _ _) (sideWeight_nonneg _ _)) fun s _ => ?_)
    (prod_nonneg fun s _ => mul_nonneg (sideWeight_nonneg _ _) (sideWeight_nonneg _ _))
    monotone_step.deriv_nonneg
  rcases hc s with e | e <;> rw [e]
  · exact mul_le_of_le_one_right (sideWeight_nonneg _ _) (sideWeight_le_one _ _)
  · exact mul_le_of_le_one_left (sideWeight_nonneg _ _) (sideWeight_le_one _ _)

/-- Between a new sector and the rest of its old one lies an added face. -/
theorem exists_added_face_between (hac : IsAcuteAt sheets v) (hsub : sheets ⊆ sheets')
    (ha : SameSector sheets' v o a) (hb : SameSector sheets v o b)
    (hb' : ¬SameSector sheets' v o b) :
    ∃ c r, SameSector sheets' v o c ∧ IsExposed sheets' v c r ∧ ¬IsExposed sheets v c r ∧
      a.side r ≠ b.side r ∧ ∀ s, c.side s = a.side s ∨ c.side s = b.side s := by
  refine (hac.induction_toward ((ha.of_subset hsub).symm.trans hb)
    (P := fun x y => SameSector sheets' v o x → SameSector sheets' v o y ∨
      ∃ c r, SameSector sheets' v o c ∧ IsExposed sheets' v c r ∧ ¬IsExposed sheets v c r ∧
        x.side r ≠ y.side r ∧ ∀ s, c.side s = x.side s ∨ c.side s = y.side s)
    (fun x hx => Or.inl hx) ?_ ?_ ha).resolve_left hb'
  · intro x y r hr hne ih hx
    by_cases he : IsExposed sheets' v x r
    · exact .inr ⟨x, r, hx, he, hr, hne, fun s => .inl rfl⟩
    rcases ih (hx.trans (SameSector.flip he)) with h | ⟨c, s, h₁, h₂, h₃, h₄, h₅⟩
    · exact .inl h
    refine .inr ⟨c, s, h₁, h₂, h₃, ?_, fun u => ?_⟩
    · rcases eq_or_ne s r with rfl | hs
      · exact hne
      · rwa [Octant.side_flip_of_ne _ hs] at h₄
    · have h := h₅ u
      rcases eq_or_ne u r with rfl | hu
      · rw [Octant.side_flip_self] at h
        revert h hne
        cases c.side u <;> cases x.side u <;> cases y.side u <;> simp
      · rwa [Octant.side_flip_of_ne _ hu] at h
  · intro x y r hr hne ih hx
    rcases ih hx with h | ⟨c, s, h₁, h₂, h₃, h₄, h₅⟩
    · by_cases he : IsExposed sheets' v (y.flip r) r
      · refine .inr ⟨y.flip r, r, h, he, fun e => hr (isExposed_flip_iff.1 e), hne, fun u => ?_⟩
        rcases eq_or_ne u r with rfl | hu
        · rw [Octant.side_flip_self]
          revert hne
          cases x.side u <;> cases y.side u <;> simp
        · exact .inr (Octant.side_flip_of_ne _ hu)
      · have h' := h.trans (SameSector.flip he)
        rw [Octant.flip_flip] at h'
        exact .inl h'
    · refine .inr ⟨c, s, h₁, h₂, h₃, ?_, fun u => ?_⟩
      · rcases eq_or_ne s r with rfl | hs
        · exact hne
        · rwa [Octant.side_flip_of_ne _ hs] at h₄
      · have h := h₅ u
        rcases eq_or_ne u r with rfl | hu
        · rw [Octant.side_flip_self] at h
          revert h hne
          cases c.side u <;> cases x.side u <;> cases y.side u <;> simp
        · rwa [Octant.side_flip_of_ne _ hu] at h

/-- **The loss to added sheets is bounded by their flux.** -/
theorem sectorFun_mul_sub_le (hac : IsAcuteAt sheets v) (hsub : sheets ⊆ sheets') :
    sectorFun sheets' v o p * (sectorFun sheets v o p - sectorFun sheets' v o p) ≤
      16 * ∑ r ∈ planes,
        deriv step (pointCoord r p - normalCoord r v) * addedWeight sheets sheets' v o r p := by
  classical
  set T := ∑ r ∈ planes,
    deriv step (pointCoord r p - normalCoord r v) * addedWeight sheets sheets' v o r p
  have hS : sector sheets' v o ⊆ sector sheets v o :=
    fun _ hc => mem_sector.2 ((mem_sector.1 hc).of_subset hsub)
  have hdiff : sectorFun sheets v o p - sectorFun sheets' v o p =
      ∑ b ∈ sector sheets v o \ sector sheets' v o, octantWeight v b p := by
    rw [sectorFun, sectorFun, ← sum_sdiff hS, add_sub_cancel_right]
  rw [hdiff, sectorFun, sum_mul_sum]
  have hle : ∀ a ∈ sector sheets' v o, ∀ b ∈ sector sheets v o \ sector sheets' v o,
      octantWeight v a p * octantWeight v b p ≤ T / 4 := by
    intro a ha b hb
    rw [mem_sdiff, mem_sector, mem_sector] at hb
    obtain ⟨c, r, h₁, h₂, h₃, h₄, h₅⟩ :=
      exists_added_face_between hac hsub (mem_sector.1 ha) hb.1 hb.2
    have h6 : deriv step (pointCoord r p - normalCoord r v) * crossWeight v r c p ≤ T :=
      le_trans (mul_le_mul_of_nonneg_left (single_le_sum (f := fun d => crossWeight v r d p)
          (fun d _ => crossWeight_nonneg _ _ _) (mem_filter.2 ⟨mem_sector.2 h₁, h₂, h₃⟩))
          monotone_step.deriv_nonneg)
        (single_le_sum (f := fun r => deriv step (pointCoord r p - normalCoord r v) *
          addedWeight sheets sheets' v o r p)
          (fun _ _ => mul_nonneg monotone_step.deriv_nonneg addedWeight_nonneg) (mem_planes r))
    linarith [octantWeight_mul_le (v := v) (p := p) h₄ h₅]
  have hT : 0 ≤ T :=
    sum_nonneg fun _ _ => mul_nonneg monotone_step.deriv_nonneg addedWeight_nonneg
  have hcard : ∀ S : Finset Octant, (S.card : ℝ) ≤ 8 := fun S => by
    exact_mod_cast (card_le_univ S).trans_eq (by simp [Fintype.card_prod])
  refine (sum_le_card_nsmul _ _ (8 * (T / 4)) fun a ha =>
    (sum_le_card_nsmul _ _ (T / 4) (hle a ha)).trans ?_).trans ?_ <;> rw [nsmul_eq_mul]
  · exact mul_le_mul_of_nonneg_right (hcard _) (by linarith)
  · exact (mul_le_mul_of_nonneg_right (hcard _) (by linarith)).trans_eq (by ring)

end FloerLinks.Lattice
