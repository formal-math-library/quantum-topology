/-
Lemmas only: the movement along the field between two overlaps.
-/
import Canon.Lemmas.FloerLinks.Detection.Collar.Weighted

/-!
# Lines of the field between two overlaps

Let a curve follow the field, let an exposed face be weighted on both sides at its beginning at
the overlap `κ'`, and let the value at its end at an overlap `κ ≥ κ'` be at most the value at its
beginning at the overlap `κ'`.  Then no coordinate moves more than `(κ - κ') / 4`: otherwise each
coordinate that counts would gain in magnified terms, that of the face strictly.  So each side
keeps the margin that it has at the beginning, scaled by `κ' / κ`.

## Main results

* `FloerLinks.Lattice.sectorFun_sub_of_eq`: the change of a sector along one axis.
* `FloerLinks.Lattice.abs_sub_le_of_fieldLine`: the movement from a weighted face.
* `FloerLinks.Lattice.sideMargin_of_fieldLine`: the margin that is kept.
-/

open Grid.Cubical Finset Set
open scoped Topology

noncomputable section

namespace FloerLinks.Lattice

variable {sheets : Set Square} {R : Set Vertex} {κ κ' : ℝ} {v : Vertex} {o o₀ : Octant}
  {p q : Plane} {γ : ℝ → ℝ × ℝ × ℝ} {τ : ℝ}

/-- **A sector along one axis.**  Between points that differ on one axis only it changes by the
weight of the exposed faces there times the change of the step. -/
theorem sectorFun_sub_of_eq {d : Plane → ℤ} (hd : IsDirection sheets v o d) {x y : ℝ × ℝ × ℝ}
    (h : ∀ r, r ≠ q → pointCoord r y = pointCoord r x) :
    sectorFun sheets v o y - sectorFun sheets v o x = -(d q : ℝ) *
      (step (pointCoord q y - normalCoord q v) - step (pointCoord q x - normalCoord q v)) *
      exposedWeight sheets v o q x := by
  have hcross : ∀ a, crossWeight v q a y = crossWeight v q a x := fun a =>
    prod_congr rfl fun r hr => by rw [h r (ne_of_mem_erase hr)]
  have hw : ∀ a z, octantWeight v a z =
      sideWeight (a.side q) (pointCoord q z - normalCoord q v) * crossWeight v q a z := fun a z =>
    (mul_prod_erase planes
      (fun r => sideWeight (a.side r) (pointCoord r z - normalCoord r v)) (mem_planes q)).symm
  rw [show -(d q : ℝ) *
      (step (pointCoord q y - normalCoord q v) - step (pointCoord q x - normalCoord q v)) *
      exposedWeight sheets v o q x =
    (step (pointCoord q y - normalCoord q v) - step (pointCoord q x - normalCoord q v)) *
      (-(d q : ℝ) * exposedWeight sheets v o q x) by ring, ← sum_sideSgn_crossWeight hd q x,
    sectorFun, sectorFun, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [hw, hw, hcross]
  cases a.side q <;> simp [sideWeight, sideSgn] <;> ring

/-- A continuous function that stays below a bound as long as it stays below a larger one does
so throughout. -/
theorem le_of_bootstrap {M : ℝ → ℝ} {c C : ℝ} (hM : ContinuousOn M (Icc 0 τ)) (h₀ : M 0 ≤ C)
    (hc : c < C) (h : ∀ t ∈ Icc (0 : ℝ) τ, (∀ s ∈ Icc (0 : ℝ) t, M s ≤ C) → M t ≤ c)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) : M t ≤ c := by
  suffices hC : ∀ s ∈ Icc (0 : ℝ) τ, M s ≤ C from
    h t ht fun s hs => hC s ⟨hs.1, hs.2.trans ht.2⟩
  by_contra! hne
  obtain ⟨s₁, hs₁, hs₁'⟩ := hne
  have hcl : IsClosed (Icc 0 τ ∩ M ⁻¹' Ici C) :=
    hM.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hb : BddBelow (Icc 0 τ ∩ M ⁻¹' Ici C) := ⟨0, fun s hs => hs.1.1⟩
  obtain ⟨hs₀, hC₀⟩ := hcl.csInf_mem ⟨s₁, hs₁, hs₁'.le⟩ hb
  set s₀ := sInf (Icc 0 τ ∩ M ⁻¹' Ici C)
  have hlt : ∀ s ∈ Ico (0 : ℝ) s₀, M s ≤ C := fun s hs => le_of_not_gt fun hgt =>
    hs.2.not_ge (csInf_le hb ⟨⟨hs.1, hs.2.le.trans hs₀.2⟩, hgt.le⟩)
  refine ((h s₀ hs₀ fun s hs => ?_).trans_lt hc).not_ge hC₀
  rcases hs.2.lt_or_eq with h' | h'
  · exact hlt s ⟨hs.1, h'⟩
  rw [h']
  rcases hs₀.1.lt_or_eq with h0 | h0
  · have hcl' : s₀ ∈ closure (Ico 0 s₀) := by
      rw [closure_Ico h0.ne]
      exact Set.right_mem_Icc.2 hs₀.1
    exact ContinuousWithinAt.closure_le hcl'
      ((hM s₀ hs₀).mono fun u hu => ⟨hu.1, hu.2.le.trans hs₀.2⟩) continuousWithinAt_const hlt
  · rwa [← h0]

/-- Along a curve between the sheets near a vertex the cubes lie in one sector there. -/
theorem sameSector_of_curve (hac : ∀ u, IsAcuteAt sheets u) (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hnear : ∀ t ∈ Icc (0 : ℝ) τ, IsNear v (γ t)) (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0))
    (ho : octantCube v o ∈ cubesAt (γ τ)) : SameSector sheets v o₀ o := by
  have hγc : ContinuousOn γ (Icc 0 τ) := fun t ht => by
    obtain ⟨-, k, -, hd⟩ := hγ t ht
    exact hd.continuousAt.continuousWithinAt
  exact sameSector_of_isPreconnected (R := R) hac (isPreconnected_Icc.image γ hγc)
    (image_subset_iff.2 fun t ht => (hγ t ht).1) (fun y ⟨t, ht, e⟩ => e ▸ hnear t ht)
    (mem_image_of_mem γ (Set.left_mem_Icc.2 hτ)) ho₀ (mem_image_of_mem γ (Set.right_mem_Icc.2 hτ))
    ho

/-- Along a curve near a vertex the value is that of the sector of its beginning there. -/
theorem cellValue_curve_eq (hac : ∀ u, IsAcuteAt sheets u) (hκ : 0 < κ) (hκ₁ : κ ≤ 1 / 16)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hnear : ∀ t ∈ Icc (0 : ℝ) τ, IsNear v (γ t)) (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) τ) :
    cellValue sheets κ (γ t) = sectorFun sheets v o₀ (magnify κ v (γ t)) := by
  obtain ⟨a, ha⟩ := exists_octantCube_mem (hnear t ht)
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 τ := Icc_subset_Icc_right ht.2
  have hsec := sameSector_of_curve hac ht.1 (fun u hu => hγ u (hsub hu))
    (fun u hu => hnear u (hsub hu)) ho₀ ha
  rw [cellValue_eq hac hκ (hκ₁.trans (by norm_num)) (hγ t ht).1 (hnear t ht) ha, sectorFun,
    sectorFun, sector_eq_of_sameSector hsec]

/-- While no coordinate moves more than `1 / 32`, the face moves at most a quarter of the
difference of the overlaps of the two ends, if it is weighted on both sides at one of them and the
value at the second end is at most that at the first. -/
theorem sub_le_of_sectorFun_le (hac : ∀ u, IsAcuteAt sheets u) {μ μ' : ℝ} (hμ : 0 < μ)
    (hμ₁ : μ ≤ 1 / 16) (hμ' : 0 < μ') (hμ'₁ : μ' ≤ 1 / 16)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0))
    (hsmall : ∀ t ∈ Icc (0 : ℝ) τ, ∀ r, |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ 1 / 32)
    (ho : SameSector sheets v o₀ o) (he : IsExposed sheets v o p)
    (hw : 0 < octantWeight v o (magnify μ v (γ 0)) ∧
        0 < octantWeight v (o.flip p) (magnify μ v (γ 0)) ∨
      0 < octantWeight v o (magnify μ' v (γ τ)) ∧
        0 < octantWeight v (o.flip p) (magnify μ' v (γ τ)))
    (hτ : 0 ≤ τ)
    (hend : sectorFun sheets v o₀ (magnify μ' v (γ τ)) ≤
      sectorFun sheets v o₀ (magnify μ v (γ 0))) (r : Plane) :
    |pointCoord r (γ τ) - pointCoord r (γ 0)| ≤ |μ' - μ| / 4 := by
  classical
  set ξ : Plane → ℝ → ℝ := fun r t => sideSgn (o.side r) * (pointCoord r (γ t) - normalCoord r v)
    with hξ
  have hτmem : τ ∈ Icc (0 : ℝ) τ := right_mem_Icc.2 hτ
  have hξmove : ∀ r, |ξ r τ - ξ r 0| ≤ 1 / 32 := fun r => by
    rw [show ξ r τ - ξ r 0 =
      sideSgn (o.side r) * (pointCoord r (γ τ) - pointCoord r (γ 0)) by simp only [hξ]; ring,
      abs_mul, show |sideSgn (o.side r)| = 1 by cases o.side r <;> simp [sideSgn], one_mul]
    exact hsmall τ hτmem r
  -- bounds of the signed coordinates at an end where the face is weighted
  have hends : ∀ (ν t : ℝ), 0 < ν → 0 < octantWeight v o (magnify ν v (γ t)) →
      0 < octantWeight v (o.flip p) (magnify ν v (γ t)) →
      (∀ r, -(ν / 4) < ξ r t) ∧ ξ p t < ν / 4 := by
    intro ν t hν hw hw'
    refine ⟨fun r => ?_, ?_⟩
    · have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw) r)
      rw [pointCoord_magnify, mul_div, lt_div_iff₀ hν] at h
      simp only [hξ]
      linarith
    · have h := sideWeight_pos_iff.1 ((octantWeight_pos_iff.1 hw') p)
      rw [Octant.side_flip_self, pointCoord_magnify, mul_div, lt_div_iff₀ hν] at h
      simp only [hξ]
      cases hs : o.side p <;> simp [hs, sideSgn] at h ⊢ <;> linarith
  obtain ⟨hlow, hhigh⟩ : (∀ r, -(1 / 16) < ξ r 0) ∧ ξ p 0 < 1 / 16 := by
    rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain ⟨hl, hh⟩ := hends μ 0 hμ h₁ h₂
      exact ⟨fun r => by linarith [hl r], by linarith⟩
    · obtain ⟨hl, hh⟩ := hends μ' τ hμ' h₁ h₂
      exact ⟨fun r => by linarith [hl r, (abs_le.1 (hξmove r)).2],
        by linarith [(abs_le.1 (hξmove p)).1]⟩
  have habs : ∀ r t, |pointCoord r (γ t) - normalCoord r v| = |ξ r t| := fun r t => by
    simp only [hξ, abs_mul]
    cases o.side r <;> simp [sideSgn]
  have hsides : ∀ r, 1 / 8 ≤ |pointCoord r (γ 0) - normalCoord r v| →
      1 / 8 ≤ ξ r 0 ∧ (o.side r = true ↔ (normalCoord r v : ℝ) ≤ pointCoord r (γ 0)) :=
    fun r hr => by
      rw [habs] at hr
      have h := hlow r
      have h8 : 1 / 8 ≤ ξ r 0 := (le_abs.1 hr).resolve_right fun h' => by linarith
      refine ⟨h8, ?_⟩
      simp only [hξ] at h8
      cases hs : o.side r <;> simp [hs, sideSgn] at h8 ⊢ <;> linarith
  have hp8 : |pointCoord p (γ 0) - normalCoord p v| < 1 / 8 := by
    rw [habs, abs_lt]
    constructor <;> linarith [hlow p]
  have hexact := abs_sub_le_sub_of_fieldLine hac hγ hv ho₀ hsmall ho he hp8 fun r hr =>
    (hsides r hr).2
  set T := sideSgn (o.side p) * (pointCoord p (γ τ) - pointCoord p (γ 0)) with hT
  refine (hexact τ hτmem r).trans (le_of_not_gt fun hgt => ?_)
  replace hgt : |μ' - μ| / 4 < T := hgt
  have hgt₁ := le_abs_self (μ' - μ)
  have hgt₂ := neg_le_abs (μ' - μ)
  obtain ⟨d, hd⟩ := (hac v).exists_direction o₀
  -- the magnified ends
  set x := magnify μ v (γ 0) with hx
  set y := magnify μ' v (γ τ) with hy
  have hsat : ∀ {r : Plane}, 1 / 8 ≤ |pointCoord r (γ 0) - normalCoord r v| →
      1 / 4 ≤ sideSgn (o.side r) * (pointCoord r x - normalCoord r v) ∧
      1 / 4 ≤ sideSgn (o.side r) * (pointCoord r y - normalCoord r v) := by
    intro r hr
    obtain ⟨h₁, h₂⟩ := abs_le.1 (hsmall τ hτmem r)
    have h8 := (hsides r hr).1
    simp only [hξ] at h8
    rw [hx, hy, pointCoord_magnify, pointCoord_magnify, mul_div, mul_div, le_div_iff₀ hμ,
      le_div_iff₀ hμ']
    cases hs : o.side r <;> simp only [hs, sideSgn, Bool.false_eq_true, if_false, if_true,
      one_mul, neg_one_mul] at h8 ⊢ <;> constructor <;> linarith
  have hfull : ∀ (b : Bool) (u : ℝ), 1 / 4 ≤ sideSgn b * u →
      ∀ c, sideWeight c u = if c = b then 1 else 0 := fun b u h c => by
    cases b <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true, one_mul,
      neg_one_mul] at h
    · cases c <;> simp [sideWeight, step_of_le (show u ≤ -1 / 4 by linarith)]
    · cases c <;> simp [sideWeight, step_of_ge h]
  -- a signed coordinate that moves far enough gains in magnified terms
  have hgain' : ∀ {a Δ : ℝ}, T ≤ Δ → (1 / 4 ≤ (a + Δ) / μ' ∨ a / μ ≤ -1 / 4 ∨
      a / μ < (a + Δ) / μ') := by
    intro a Δ hΔ
    rcases le_or_gt (1 / 4) ((a + Δ) / μ') with h₁ | h₁
    · exact .inl h₁
    rcases le_or_gt (a / μ) (-1 / 4) with h₂ | h₂
    · exact .inr (.inl h₂)
    refine .inr (.inr ?_)
    set A := a / μ with hA
    set B := (a + Δ) / μ' with hB
    have ea : a = A * μ := (div_mul_cancel₀ a hμ.ne').symm
    have eb : a + Δ = B * μ' := (div_mul_cancel₀ (a + Δ) hμ'.ne').symm
    by_contra hle
    rw [not_lt] at hle
    rcases le_total μ' μ with hc | hc
    · nlinarith [mul_le_mul_of_nonneg_right hle hμ'.le,
        mul_le_mul_of_nonneg_right h₂.le (sub_nonneg.2 hc)]
    · nlinarith [mul_le_mul_of_nonneg_right hle hμ.le,
        mul_le_mul_of_nonneg_right h₁.le (sub_nonneg.2 hc)]
  -- on each axis the weights grow, or no exposed face has weight there
  have haxis : ∀ r (z : ℝ × ℝ × ℝ), (∀ u, pointCoord u z = pointCoord u x ∨
      pointCoord u z = pointCoord u y) →
      0 ≤ -(d r : ℝ) *
        (step (pointCoord r y - normalCoord r v) - step (pointCoord r x - normalCoord r v)) *
        exposedWeight sheets v o₀ r z := by
    intro r z hz
    by_cases hr : 1 / 8 ≤ |pointCoord r (γ 0) - normalCoord r v|
    · obtain ⟨h₁, h₂⟩ := hsat hr
      have e₁ := hfull _ _ h₁ true
      have e₂ := hfull _ _ h₂ true
      simp only [sideWeight, if_true] at e₁ e₂
      simp [e₁, e₂]
    rw [not_le] at hr
    by_cases hA : ∃ c, SameSector sheets v o₀ c ∧ IsExposed sheets v c r ∧
        ∀ u, 1 / 8 ≤ |pointCoord u (γ 0) - normalCoord u v| → c.side u = o.side u
    · obtain ⟨c, hc, hce, hcu⟩ := hA
      have h := abs_sub_le_sub_of_fieldLine hac hγ hv ho₀ hsmall hc hce hr
        (fun u hu => by rw [hcu u hu]; exact (hsides u hu).2) τ hτmem p
      have hΔ : T ≤ sideSgn (c.side r) * (pointCoord r (γ τ) - pointCoord r (γ 0)) := by
        refine le_trans ((le_abs_self T).trans_eq ?_) h
        rw [hT, abs_mul, show |sideSgn (o.side p)| = 1 by cases o.side p <;> simp [sideSgn],
          one_mul]
      refine mul_nonneg ?_ (exposedWeight_nonneg _ _)
      rw [hd.2 c r hc hce]
      have hs : step (sideSgn (c.side r) * (pointCoord r x - normalCoord r v)) ≤
          step (sideSgn (c.side r) * (pointCoord r y - normalCoord r v)) := by
        rw [hx, hy, pointCoord_magnify, pointCoord_magnify, mul_div, mul_div,
          show sideSgn (c.side r) * (pointCoord r (γ τ) - normalCoord r v) =
            sideSgn (c.side r) * (pointCoord r (γ 0) - normalCoord r v) +
              sideSgn (c.side r) * (pointCoord r (γ τ) - pointCoord r (γ 0)) by ring]
        rcases hgain' (a := sideSgn (c.side r) * (pointCoord r (γ 0) - normalCoord r v)) hΔ with
          h | h | h
        · rw [step_of_ge h]; exact step_le_one _
        · rw [step_of_le h]; exact step_nonneg _
        · exact monotone_step h.le
      cases hcs : c.side r <;> simp only [hcs, sideSgn, Bool.false_eq_true, if_false, if_true,
        one_mul, neg_one_mul] at hs ⊢
      · rw [step_neg, step_neg] at hs
        push_cast
        linarith
      · push_cast
        linarith
    · refine le_of_eq (Eq.symm (mul_eq_zero_of_right _ (sum_eq_zero fun c hc => ?_)))
      simp only [Finset.mem_filter, mem_sector] at hc
      push Not at hA
      obtain ⟨u, hu, hcu⟩ := hA c hc.1 hc.2
      refine prod_eq_zero (mem_erase.2 ⟨fun e => hr.not_ge (e ▸ hu), mem_planes u⟩) ?_
      rcases hz u with e | e <;> rw [e]
      · rw [hfull _ _ (hsat hu).1, if_neg hcu]
      · rw [hfull _ _ (hsat hu).2, if_neg hcu]
  -- the axis of the face gains strictly
  have hgain : 0 < -(d p : ℝ) *
      (step (pointCoord p y - normalCoord p v) - step (pointCoord p x - normalCoord p v)) := by
    rw [hd.2 o p ho he]
    have hmono : StrictMonoOn step (Icc (-1 / 4) (1 / 4)) := strictMonoOn_of_deriv_pos
      (convex_Icc _ _) contDiff_step.continuous.continuousOn fun u hu => by
        rw [interior_Icc] at hu; exact deriv_step_pos hu.1 hu.2
    have hs : ∀ {a b : ℝ}, a < b → (-1 / 4 < a ∧ a < 1 / 4 ∨ -1 / 4 < b ∧ b < 1 / 4) →
        step a < step b := fun {a b} hab h => by
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact (hmono ⟨h₁.le, h₂.le⟩ ⟨(h₁.trans (lt_min hab h₂)).le, min_le_right _ _⟩
          (lt_min hab h₂)).trans_le (monotone_step (min_le_left _ _))
      · exact (monotone_step (le_max_left a (-1 / 4))).trans_lt (hmono
          ⟨le_max_right _ _, (max_lt (hab.trans h₂) (by norm_num)).le⟩ ⟨h₁.le, h₂.le⟩
          (max_lt hab h₁))
    have hmem : -1 / 4 < ξ p 0 / μ ∧ ξ p 0 / μ < 1 / 4 ∨
        -1 / 4 < ξ p τ / μ' ∧ ξ p τ / μ' < 1 / 4 := by
      rcases hw with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨hl, hh⟩ := hends μ 0 hμ h₁ h₂
        rw [lt_div_iff₀ hμ, div_lt_iff₀ hμ]
        exact .inl ⟨by linarith [hl p], by linarith⟩
      · obtain ⟨hl, hh⟩ := hends μ' τ hμ' h₁ h₂
        rw [lt_div_iff₀ hμ', div_lt_iff₀ hμ']
        exact .inr ⟨by linarith [hl p], by linarith⟩
    have hlt : ξ p 0 / μ < ξ p τ / μ' := by
      have e : ξ p τ = ξ p 0 + T := by simp only [hξ, hT]; ring
      rw [e] at hmem ⊢
      rcases hgain' (a := ξ p 0) le_rfl with h | h | h
      · rcases hmem with hm | hm <;> linarith
      · rcases hmem with hm | hm <;> linarith
      · exact h
    have := hs hlt hmem
    simp only [hξ, hx, hy, pointCoord_magnify] at this ⊢
    rw [← mul_div, ← mul_div] at this
    cases hos : o.side p <;> simp only [hos, sideSgn, Bool.false_eq_true, if_false, if_true,
      one_mul, neg_one_mul] at this ⊢
    · rw [step_neg, step_neg] at this
      push_cast
      linarith
    · push_cast
      linarith
  -- from one end to the other, the axis of the face at the weighted end
  obtain ⟨r₁, r₂, h₁p, h₂p, h₁₂, hall⟩ : ∃ r₁ r₂ : Plane, r₁ ≠ p ∧ r₂ ≠ p ∧ r₁ ≠ r₂ ∧
      ∀ r, r = p ∨ r = r₁ ∨ r = r₂ := by
    cases p
    · exact ⟨.xz, .yz, by decide, by decide, by decide, fun r => by cases r <;> simp⟩
    · exact ⟨.xy, .yz, by decide, by decide, by decide, fun r => by cases r <;> simp⟩
    · exact ⟨.xy, .xz, by decide, by decide, by decide, fun r => by cases r <;> simp⟩
  have hmk : ∀ f : Plane → ℝ, ∃ z : ℝ × ℝ × ℝ, ∀ r, pointCoord r z = f r := fun f =>
    ⟨(f .yz, f .xz, f .xy), fun r => by cases r <;> rfl⟩
  -- a walk through two corners, axis by axis
  have walk : ∀ q₁ q₂ q₃ : Plane, q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      (∀ u, u = q₁ ∨ u = q₂ ∨ u = q₃) → ∃ z₁ z₂ : ℝ × ℝ × ℝ,
        (∀ u, u ≠ q₃ → pointCoord u z₂ = pointCoord u y) ∧
        (∀ u, pointCoord u z₁ = pointCoord u x ∨ pointCoord u z₁ = pointCoord u y) ∧
        (∀ u, pointCoord u z₂ = pointCoord u x ∨ pointCoord u z₂ = pointCoord u y) ∧
        sectorFun sheets v o₀ y - sectorFun sheets v o₀ x =
          -(d q₁ : ℝ) * (step (pointCoord q₁ y - normalCoord q₁ v) -
              step (pointCoord q₁ x - normalCoord q₁ v)) * exposedWeight sheets v o₀ q₁ x +
            -(d q₂ : ℝ) * (step (pointCoord q₂ y - normalCoord q₂ v) -
              step (pointCoord q₂ x - normalCoord q₂ v)) * exposedWeight sheets v o₀ q₂ z₁ +
            -(d q₃ : ℝ) * (step (pointCoord q₃ y - normalCoord q₃ v) -
              step (pointCoord q₃ x - normalCoord q₃ v)) * exposedWeight sheets v o₀ q₃ z₂ := by
    intro q₁ q₂ q₃ n₁₂ n₁₃ n₂₃ hq
    obtain ⟨z₁, hz₁⟩ := hmk fun u => if u = q₁ then pointCoord u y else pointCoord u x
    obtain ⟨z₂, hz₂⟩ := hmk fun u => if u = q₃ then pointCoord u x else pointCoord u y
    refine ⟨z₁, z₂, fun u hu => by rw [hz₂, if_neg hu],
      fun u => by rw [hz₁]; split_ifs <;> simp, fun u => by rw [hz₂]; split_ifs <;> simp, ?_⟩
    have e₁ := sectorFun_sub_of_eq (x := x) (y := z₁) (q := q₁) hd fun u hu => by
      rw [hz₁, if_neg hu]
    have e₂ := sectorFun_sub_of_eq (x := z₁) (y := z₂) (q := q₂) hd fun u hu => by
      rcases hq u with rfl | rfl | rfl
      · rw [hz₁, hz₂, if_pos rfl, if_neg n₁₃]
      · exact absurd rfl hu
      · rw [hz₁, hz₂, if_pos rfl, if_neg n₁₃.symm]
    have e₃ := sectorFun_sub_of_eq (x := z₂) (y := y) (q := q₃) hd fun u hu => by
      rw [hz₂, if_neg hu]
    rw [hz₁, if_pos rfl] at e₁
    rw [hz₁, hz₂, if_neg n₂₃, if_neg n₁₂.symm] at e₂
    rw [hz₂, if_pos rfl] at e₃
    linarith
  rcases hw with ⟨hwo, -⟩ | ⟨hwo, -⟩
  · obtain ⟨z₁, z₂, -, hz₁, hz₂, e⟩ := walk p r₁ r₂ h₁p.symm h₂p.symm h₁₂ hall
    linarith [mul_pos hgain (exposedWeight_pos ho he hwo), haxis r₁ z₁ hz₁, haxis r₂ z₂ hz₂]
  · obtain ⟨z₁, z₂, hz, hz₁, -, e⟩ := walk r₁ r₂ p h₁₂ h₁p h₂p fun u => by
      rcases hall u with h | h | h <;> simp [h]
    have hE : exposedWeight sheets v o₀ p z₂ = exposedWeight sheets v o₀ p y :=
      sum_congr rfl fun a _ => prod_congr rfl fun u hu => by rw [hz u (ne_of_mem_erase hu)]
    rw [hE] at e
    linarith [mul_pos hgain (exposedWeight_pos ho he hwo), haxis r₁ x fun u => .inl rfl,
      haxis r₂ z₁ hz₁]

/-- **The movement between two overlaps.** -/
theorem abs_sub_le_of_fieldLine (hac : ∀ u, IsAcuteAt sheets u) (hκ₁ : κ ≤ 1 / 16)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hend : cellValue sheets κ (γ τ) ≤ sectorFun sheets v o₀ (magnify κ' v (γ 0)))
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0)) (ho : SameSector sheets v o₀ o)
    (he : IsExposed sheets v o p) (hw : 0 < octantWeight v o (magnify κ' v (γ 0)))
    (hw' : 0 < octantWeight v (o.flip p) (magnify κ' v (γ 0))) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) τ) (r : Plane) :
    |pointCoord r (γ t) - pointCoord r (γ 0)| ≤ (κ - κ') / 4 := by
  have hγc : ContinuousOn γ (Icc 0 τ) := fun t ht => by
    obtain ⟨-, k, -, hd⟩ := hγ t ht
    exact hd.continuousAt.continuousWithinAt
  have hc : ∀ r, ContinuousOn (fun s => |pointCoord r (γ s) - pointCoord r (γ 0)|) (Icc 0 τ) :=
    fun r => (((contDiff_pointCoord r).continuous.comp_continuousOn hγc).sub
      continuousOn_const).abs
  have hκ : 0 < κ := hκ'.trans_le hle
  have hmono := monotoneOn_cellValue_curve hac hκ (hκ₁.trans (by norm_num)) hγ
  set M : ℝ → ℝ := fun s => max |pointCoord Plane.xy (γ s) - pointCoord Plane.xy (γ 0)|
    (max |pointCoord Plane.xz (γ s) - pointCoord Plane.xz (γ 0)|
      |pointCoord Plane.yz (γ s) - pointCoord Plane.yz (γ 0)|) with hM
  have hle' : ∀ r s, |pointCoord r (γ s) - pointCoord r (γ 0)| ≤ M s := fun r s => by
    cases r <;> simp [hM]
  have hMc : ContinuousOn M (Icc 0 τ) :=
    ContinuousOn.sup (hc Plane.xy) (ContinuousOn.sup (hc Plane.xz) (hc Plane.yz))
  refine (hle' r t).trans (le_of_bootstrap (C := 1 / 32) hMc
    (by simp [hM]) (by linarith) (fun s hs hsmall => ?_) ht)
  have hsub : Icc (0 : ℝ) s ⊆ Icc 0 τ := Icc_subset_Icc_right hs.2
  have hnear : ∀ u ∈ Icc (0 : ℝ) s, IsNear v (γ u) := fun u hu r => by
    have := abs_sub_le (pointCoord r (γ u)) (pointCoord r (γ 0)) (normalCoord r v : ℝ)
    linarith [(hle' r u).trans (hsmall u hu), hv r]
  have hend' : sectorFun sheets v o₀ (magnify κ v (γ s)) ≤
      sectorFun sheets v o₀ (magnify κ' v (γ 0)) := by
    rw [← cellValue_curve_eq hac hκ hκ₁ (fun u hu => hγ u (hsub hu)) hnear ho₀
      (Set.right_mem_Icc.2 hs.1)]
    exact (hmono (hsub (Set.right_mem_Icc.2 hs.1)) (Set.right_mem_Icc.2 hτ) hs.2).trans hend
  have h := sub_le_of_sectorFun_le hac hκ' (hle.trans hκ₁) hκ hκ₁ (fun u hu => hγ u (hsub hu)) hv
    ho₀ (fun u hu r => (hle' r u).trans (hsmall u hu)) ho he (.inl ⟨hw, hw'⟩) hs.1 hend'
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at h
  exact max_le (h _) (max_le (h _) (h _))

/-- **The margin that is kept.**  A magnified signed coordinate at least `θ - 1 / 4` at the
beginning is at least `κ' / κ * θ - 1 / 4` at the end. -/
theorem sideMargin_of_fieldLine (hac : ∀ u, IsAcuteAt sheets u) (hκ₁ : κ ≤ 1 / 16)
    (hκ' : 0 < κ') (hle : κ' ≤ κ) (hτ : 0 ≤ τ)
    (hγ : ∀ t ∈ Icc (0 : ℝ) τ, γ t ∈ openCells sheets R ∧
      ∃ k : ℝ, 0 ≤ k ∧ HasDerivAt γ (k • collarField sheets (γ t)) t)
    (hend : cellValue sheets κ (γ τ) ≤ sectorFun sheets v o₀ (magnify κ' v (γ 0)))
    (hv : ∀ r, |pointCoord r (γ 0) - normalCoord r v| ≤ 5 / 8)
    (ho₀ : octantCube v o₀ ∈ cubesAt (γ 0)) (ho : SameSector sheets v o₀ o)
    (he : IsExposed sheets v o p) (hw : 0 < octantWeight v o (magnify κ' v (γ 0)))
    (hw' : 0 < octantWeight v (o.flip p) (magnify κ' v (γ 0))) {θ : ℝ} {up : Bool} {r : Plane}
    (hθ : θ - 1 / 4 ≤ sideSgn up * (pointCoord r (magnify κ' v (γ 0)) - normalCoord r v)) :
    κ' / κ * θ - 1 / 4 ≤ sideSgn up * (pointCoord r (magnify κ v (γ τ)) - normalCoord r v) := by
  have hκ : 0 < κ := hκ'.trans_le hle
  obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_sub_le_of_fieldLine hac hκ₁ hκ' hle hτ hγ hend hv ho₀ ho he hw
    hw' (Set.right_mem_Icc.2 hτ) r)
  rw [pointCoord_magnify, mul_div, le_div_iff₀ hκ'] at hθ
  rw [pointCoord_magnify, mul_div, le_div_iff₀ hκ, sub_mul,
    show κ' / κ * θ * κ = κ' * θ by field_simp]
  cases up <;> simp only [sideSgn, Bool.false_eq_true, if_false, if_true, one_mul,
    neg_one_mul] at hθ ⊢ <;> linarith

end FloerLinks.Lattice
