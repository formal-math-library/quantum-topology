/-
The handlebody with the tube is a handlebody with the discs of the β-circles.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBoundary

/-!
# The handlebody with the tube

In the column over the crossing the handlebody with the tube is a box below the surface with a
finger up to the boundary.  A radial rescaling of the column about a point under the crossing
pulls the finger down into the box and fixes the outer sides of the box, so the piece is the
handlebody, the surface of the splitting with the marked disc going to the surface of the diagram.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.exists_homeomorph_upperPiece`: the push.
* `FloerTheory.BorderedUniqueness.SplittingSetup.exists_upperHandlebody`,
  `FloerTheory.BorderedUniqueness.SplittingSetup.exists_upperDisc`: **the handlebody and its
  discs**.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The gauge of the box with the finger, about the point under the crossing. -/
private def fingerGauge (q : ℂ × ℝ) : ℝ :=
  min (max ‖q.1‖ (|q.2| / 2)) (max (2 * ‖q.1‖ / 3) |q.2|)

/-- The gauge of the box. -/
private def boxGauge (q : ℂ × ℝ) : ℝ := max (2 * ‖q.1‖ / 3) |q.2|

private theorem pos_of_ne {q : ℂ × ℝ} (hq : q ≠ 0) : 0 < ‖q.1‖ ∨ 0 < |q.2| := by
  by_contra h
  simp only [not_or, not_lt, norm_le_zero_iff, abs_nonpos_iff] at h
  exact hq (Prod.ext h.1 h.2)

private theorem isGauge_boxGauge : IsGauge boxGauge where
  continuous := by unfold boxGauge; fun_prop
  map_smul r hr q := by
    simp only [boxGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hr, abs_mul, abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr,
      show 2 * (r * ‖q.1‖) / 3 = r * (2 * ‖q.1‖ / 3) by ring]
  pos q hq := by
    rcases pos_of_ne hq with h | h
    · exact lt_max_of_lt_left (by positivity)
    · exact lt_max_of_lt_right h

private theorem isGauge_fingerGauge : IsGauge fingerGauge where
  continuous := by unfold fingerGauge; fun_prop
  map_smul r hr q := by
    simp only [fingerGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul,
      Real.norm_of_nonneg hr, abs_mul, abs_of_nonneg hr, ← mul_max_of_nonneg _ _ hr,
      show 2 * (r * ‖q.1‖) / 3 = r * (2 * ‖q.1‖ / 3) by ring,
      show r * |q.2| / 2 = r * (|q.2| / 2) by ring, ← mul_min_of_nonneg _ _ hr]
  pos q hq := by
    rcases pos_of_ne hq with h | h
    · exact lt_min (lt_max_of_lt_left h) (lt_max_of_lt_left (by positivity))
    · exact lt_min (lt_max_of_lt_right (by positivity)) (lt_max_of_lt_right h)

/-- The parameters of the box with the finger in the column. -/
def fingerBox : Set (ℂ × ℝ) :=
  (closedBall 0 (3 / 2) ×ˢ Icc (-1 : ℝ) 1) ∩ {q | q.2 ≤ 0 ∨ ‖q.1‖ ≤ 1}

/-- The parameters of the box. -/
def columnBox : Set (ℂ × ℝ) := closedBall 0 (3 / 2) ×ˢ Icc (-1 : ℝ) 0

private theorem mem_fingerBox_iff {q : ℂ × ℝ} :
    q ∈ fingerBox ↔ fingerGauge (q.1, q.2 + 1) ≤ 1 ∧ 0 ≤ q.2 + 1 := by
  simp only [fingerBox, fingerGauge, mem_inter_iff, mem_prod, mem_closedBall_zero_iff, mem_Icc,
    mem_ofPred_eq, min_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    have ha : |q.2 + 1| = q.2 + 1 := abs_of_nonneg (by linarith)
    refine ⟨?_, by linarith⟩
    rw [ha]
    rcases h with h | h
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨h, by linarith⟩
  · rintro ⟨h, h0⟩
    rw [abs_of_nonneg h0] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, .inr h1⟩
    · exact ⟨⟨by linarith, by linarith, by linarith⟩, .inl (by linarith)⟩

private theorem mem_columnBox_iff {q : ℂ × ℝ} :
    q ∈ columnBox ↔ boxGauge (q.1, q.2 + 1) ≤ 1 ∧ 0 ≤ q.2 + 1 := by
  simp only [columnBox, boxGauge, mem_prod, mem_closedBall_zero_iff, mem_Icc, max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ q.2 + 1)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2⟩, h0⟩
    rw [abs_of_nonneg h0] at h2
    exact ⟨by linarith, by linarith, by linarith⟩

/-- Pulling the finger into the box. -/
theorem exists_fingerPush :
    ∃ Q : ℂ × ℝ ≃ₜ ℂ × ℝ, Q '' fingerBox = columnBox ∧
      (∀ q ∈ fingerBox, q.2 ≤ 0 → q.2 = -1 ∨ ‖q.1‖ = 3 / 2 → Q q = q) ∧
      ∀ q ∈ fingerBox, (Q q).2 = 0 ↔ (0 ≤ q.2 ∧ 1 ≤ ‖q.1‖) ∨ q.2 = 1 := by
  obtain ⟨G, hG⟩ := isGauge_fingerGauge.exists_homeomorph isGauge_boxGauge
  let S : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight (1 : ℝ))
  set Q := (S.trans G).trans S.symm
  have hS : ∀ q, S q = (q.1, q.2 + 1) := fun q => rfl
  have hQ : ∀ q, S (Q q) = (fingerGauge (S q) / boxGauge (S q)) • S q := fun q => by
    simp only [Q, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hG]
  have hk : ∀ x, 0 ≤ fingerGauge x / boxGauge x := fun x =>
    div_nonneg (isGauge_fingerGauge.nonneg x) (isGauge_boxGauge.nonneg x)
  have hN : ∀ q, boxGauge (S (Q q)) = fingerGauge (S q) := fun q => by
    rw [hQ]; exact isGauge_fingerGauge.apply_rescale isGauge_boxGauge _
  have hsign : ∀ q, 0 ≤ (S (Q q)).2 ↔ 0 ≤ (S q).2 := fun q => by
    rcases eq_or_ne (S q) 0 with h | h
    · rw [hQ, h, smul_zero]
    rw [hQ, Prod.smul_snd, smul_eq_mul]
    exact mul_nonneg_iff_of_pos_left
      (div_pos (isGauge_fingerGauge.pos _ h) (isGauge_boxGauge.pos _ h))
  have himg : Q '' fingerBox = columnBox := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨h1, h2⟩ := mem_fingerBox_iff.1 hq
      refine mem_columnBox_iff.2 ⟨?_, ?_⟩
      · rw [← hS, hN, hS]; exact h1
      · have := (hsign q).2 h2
        rwa [hS] at this
    · intro hp
      obtain ⟨h1, h2⟩ := mem_columnBox_iff.1 hp
      refine ⟨Q.symm p, mem_fingerBox_iff.2 ⟨?_, ?_⟩, Q.apply_symm_apply p⟩
      · rw [← hS, ← hN, Q.apply_symm_apply, hS]; exact h1
      · have := (hsign (Q.symm p)).1 (by rw [Q.apply_symm_apply, hS]; exact h2)
        rwa [hS] at this
  refine ⟨Q, himg, fun q hq hle h => ?_, fun q hq => ?_⟩
  · have hb : fingerGauge (S q) = boxGauge (S q) := by
      obtain ⟨⟨h1, h2, -⟩, -⟩ := hq
      rw [mem_closedBall_zero_iff] at h1
      rw [hS, fingerGauge, boxGauge]
      simp only [abs_of_nonneg (show 0 ≤ q.2 + 1 by linarith)]
      refine min_eq_right ?_
      rcases h with h | h
      · rw [h]; exact max_le (le_max_of_le_left (by linarith [norm_nonneg q.1]))
          (le_max_of_le_left (by linarith [norm_nonneg q.1]))
      · rw [h]; exact max_le (le_max_of_le_left (by norm_num)) (le_max_of_le_left (by linarith))
    refine S.injective ?_
    rw [hQ, hb]
    rcases eq_or_ne (S q) 0 with h0 | h0
    · rw [h0, smul_zero]
    · rw [div_self (isGauge_boxGauge.pos _ h0).ne', one_smul]
  · obtain ⟨hg, h0⟩ := mem_fingerBox_iff.1 hq
    obtain ⟨⟨hs, -, hτ⟩, hor⟩ := hq
    rw [mem_closedBall_zero_iff] at hs
    replace hor : q.2 ≤ 0 ∨ ‖q.1‖ ≤ 1 := hor
    have hτ' : (Q q).2 = 0 ↔ (S (Q q)).2 = 1 := by
      simp only [hS]; constructor <;> intro h <;> linarith
    rw [hτ', hQ, Prod.smul_snd, smul_eq_mul, hS]
    simp only [fingerGauge, boxGauge, abs_of_nonneg h0] at hg ⊢
    have hB : 0 ≤ max (2 * ‖q.1‖ / 3) (q.2 + 1) := le_max_of_le_right h0
    constructor
    · intro h
      have hB0 : 0 < max (2 * ‖q.1‖ / 3) (q.2 + 1) := hB.lt_of_ne fun e => by
        rw [← e, div_zero, zero_mul] at h; exact zero_ne_one h
      rw [div_mul_eq_mul_div, div_eq_one_iff_eq hB0.ne'] at h
      have e1 : max (2 * ‖q.1‖ / 3) (q.2 + 1) ≤ q.2 + 1 :=
        h.symm.le.trans (mul_le_of_le_one_left h0 hg)
      have e3 : max (2 * ‖q.1‖ / 3) (q.2 + 1) = q.2 + 1 := le_antisymm e1 (le_max_right _ _)
      rw [e3] at h hB0 hg
      have e4 := mul_right_cancel₀ hB0.ne' (h.trans (one_mul _).symm)
      have e5 : 1 ≤ q.2 + 1 := e4.ge.trans (min_le_right _ _)
      have e6 : (1 : ℝ) ≤ max ‖q.1‖ ((q.2 + 1) / 2) := e4.ge.trans (min_le_left _ _)
      rcases le_max_iff.1 e6 with e6 | e6
      · exact .inl ⟨by linarith, e6⟩
      · exact .inr (by linarith)
    · intro h
      obtain ⟨hτ0, hmax⟩ : 0 ≤ q.2 ∧ 1 ≤ max ‖q.1‖ ((q.2 + 1) / 2) := by
        rcases h with ⟨ha, hb⟩ | h
        · exact ⟨ha, le_max_of_le_left hb⟩
        · exact ⟨by linarith, le_max_of_le_right (by linarith)⟩
      have h23 : 2 * ‖q.1‖ / 3 ≤ q.2 + 1 := by
        rcases hor with ho | ho <;> linarith
      rw [max_eq_right h23] at hg ⊢
      rw [le_antisymm hg (le_min hmax (by linarith)), one_div_mul_cancel]
      linarith

namespace SplittingSetup

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

private theorem fingerBox_subset : fingerBox ⊆ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
  inter_subset_left.trans (prod_mono (closedBall_subset_ball (by norm_num)) Subset.rfl)

private theorem columnBox_subset : columnBox ⊆ fingerBox := fun _ hq =>
  ⟨⟨hq.1, hq.2.1, hq.2.2.trans zero_le_one⟩, .inl hq.2.2⟩

private theorem isCompact_fingerBox : IsCompact fingerBox := by
  refine ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right ?_
  exact (isClosed_le continuous_snd continuous_const).union
    (isClosed_le continuous_fst.norm continuous_const)

omit [T2Space M] in
/-- The points of the column on the marked disc. -/
theorem column_mem_markedDisc_iff {q : ℂ × ℝ} (hq : q ∈ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1) :
    d.column q ∈ torusParametrisation φ '' Surface.markedDisc torusCircle ↔
      q.2 = 1 ∧ ‖q.1‖ ≤ 1 := by
  rw [← d.upperPiece_inter_boundary, mem_inter_iff, d.column_mem_upperPiece_iff hq,
    d.column_mem_boundary_iff hq]
  constructor
  · rintro ⟨h | h, h'⟩
    · linarith
    · exact ⟨h', h⟩
  · exact fun h => ⟨.inr h.2, h.1⟩

/-- **The push of the handlebody with the tube onto the handlebody.** -/
theorem exists_homeomorph_upperPiece :
    ∃ Φ : d.upperPiece ≃ₜ U,
      (∀ x : d.upperPiece, (x : M) ∈ d.lowerPiece ∪
        torusParametrisation φ '' Surface.markedDisc torusCircle ↔ (Φ x : M) ∈ C) ∧
      ∀ x : d.upperPiece, (x : M) ∉ d.column '' fingerBox → (Φ x : M) = x := by
  classical
  have := d.compactSpace
  obtain ⟨Q, hQimg, hQfix, hQzero⟩ := exists_fingerPush
  set D := ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1
  have hV := fingerBox_subset
  have hB : columnBox ⊆ D := columnBox_subset.trans fingerBox_subset
  have hQV : MapsTo Q fingerBox columnBox := fun q hq => hQimg ▸ mem_image_of_mem Q hq
  set O := d.column '' (ball 0 (3 / 2) ×ˢ Ioo (-1 : ℝ) 1)
  have hOsub : ball (0 : ℂ) (3 / 2) ×ˢ Ioo (-1 : ℝ) 1 ⊆ D :=
    prod_mono (ball_subset_ball (by norm_num)) Ioo_subset_Icc_self
  have hO : IsOpen O := d.isOpen_image_column (isOpen_ball.prod isOpen_Ioo) hOsub
  set K := U \ O
  have hKc : IsClosed K := d.isTameDiagram.isClosed.2.sdiff hO
  have hVc : IsCompact (d.column '' fingerBox) :=
    isCompact_fingerBox.image_of_continuousOn (d.continuousOn_column.mono hV)
  let inv : M → ℂ × ℝ := invFunOn d.column D
  have hinv : ∀ q ∈ D, inv (d.column q) = q := fun q hq => d.injOn_column.leftInvOn_invFunOn hq
  let f : M → M := fun x =>
    if x ∈ d.column '' fingerBox then d.column (Q (inv x)) else x
  have hfV : ∀ q ∈ fingerBox, f (d.column q) = d.column (Q q) := fun q hq => by
    simp only [f, if_pos (mem_image_of_mem d.column hq), hinv q (hV hq)]
  -- the overlap is fixed
  have hedge : ∀ q ∈ fingerBox, d.column q ∈ K → Q q = q := fun q hq hk => by
    have hle : q.2 ≤ 0 := ((d.column_mem_iff (hV hq)).2).1 hk.1
    obtain ⟨⟨hs, hτ1, hτ2⟩, -⟩ := hq
    rw [mem_closedBall_zero_iff] at hs
    refine hQfix q ⟨⟨mem_closedBall_zero_iff.2 hs, hτ1, hτ2⟩, .inl hle⟩ hle ?_
    by_contra h
    rw [not_or] at h
    exact hk.2 (mem_image_of_mem _ ⟨mem_ball_zero_iff.2 (hs.lt_of_ne h.2),
      hτ1.lt_of_ne' h.1, by linarith⟩)
  have hfK : ∀ x ∈ K, f x = x := fun x hx => by
    by_cases h : x ∈ d.column '' fingerBox
    · obtain ⟨q, hq, rfl⟩ := h
      rw [hfV q hq, hedge q hq hx]
    · exact if_neg h
  have hcov : d.upperPiece = K ∪ d.column '' fingerBox := by
    refine Subset.antisymm ?_ ?_
    · rintro x (hx | ⟨⟨z, r⟩, ⟨hr, hz⟩, rfl⟩)
      · by_cases h : x ∈ O
        · obtain ⟨q, hq, rfl⟩ := h
          exact .inr (mem_image_of_mem _ ⟨⟨ball_subset_closedBall hq.1, Ioo_subset_Icc_self hq.2⟩,
            .inl (((d.column_mem_iff (hOsub hq)).2).1 hx)⟩)
        · exact .inl ⟨hx, h⟩
      · have hk := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr).1
        refine .inr ⟨((tubeRadius d.σ r)⁻¹ • z, 1 - r), ?_, ?_⟩
        · have h1 : ‖(tubeRadius d.σ r)⁻¹ • z‖ ≤ 1 := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hk.le, inv_mul_le_one₀ hk]
            exact hz
          exact ⟨⟨mem_closedBall_zero_iff.2 (h1.trans (by norm_num)), by linarith [hr.2],
            by linarith [hr.1]⟩, .inr h1⟩
        · rw [d.column_of_nonneg (show 0 ≤ 1 - r by linarith [hr.2])]
          simp only [sub_sub_cancel, smul_inv_smul₀ hk.ne']
    · rintro x (hx | ⟨q, hq, rfl⟩)
      · exact .inl hx.1
      · exact (d.column_mem_upperPiece_iff (hV hq)).2 hq.2
  have hfc : ContinuousOn f d.upperPiece := by
    rw [hcov]
    refine (continuousOn_id.congr hfK).union_of_isClosed ?_ hKc hVc.isClosed
    refine ContinuousOn.congr ?_ fun x hx => if_pos hx
    have hcl : ContinuousOn inv (d.column '' fingerBox) := by
      have hD : closedBall (0 : ℂ) (3 / 2) ×ˢ Icc (-1 : ℝ) 1 ⊆ D :=
        prod_mono (closedBall_subset_ball (by norm_num)) Subset.rfl
      refine ((Jordan.continuousOn_invFunOn ((isCompact_closedBall _ _).prod isCompact_Icc)
        (d.continuousOn_column.mono hD) (d.injOn_column.mono hD)).mono
          (image_mono inter_subset_left)).congr ?_
      rintro _ ⟨q, hq, rfl⟩
      rw [hinv q (hV hq), (d.injOn_column.mono hD).leftInvOn_invFunOn hq.1]
    refine d.continuousOn_column.comp (Q.continuous.comp_continuousOn hcl) ?_
    rintro _ ⟨q, hq, rfl⟩
    show Q (inv (d.column q)) ∈ D
    rw [hinv q (hV hq)]
    exact hB (hQV hq)
  have hmaps : MapsTo f d.upperPiece U := fun x hx => by
    rw [hcov] at hx
    rcases hx with hx | ⟨q, hq, rfl⟩
    · rw [hfK x hx]; exact hx.1
    · rw [hfV q hq, (d.column_mem_iff (hB (hQV hq))).2]
      exact (hQV hq).2.2
  have hsurj : SurjOn f d.upperPiece U := fun y hy => by
    by_cases h : y ∈ O
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨q, hq, rfl⟩ := hQimg.ge (show p ∈ columnBox from
        ⟨ball_subset_closedBall hp.1, hp.2.1.le, ((d.column_mem_iff (hOsub hp)).2).1 hy⟩)
      exact ⟨d.column q, hcov ▸ Or.inr (mem_image_of_mem _ hq), hfV q hq⟩
    · exact ⟨y, .inl hy, hfK y ⟨hy, h⟩⟩
  have hinj : InjOn f d.upperPiece := by
    have key : ∀ x ∈ K, ∀ q ∈ fingerBox, f x = f (d.column q) → x = d.column q := by
      intro x hx q hq e
      rw [hfK x hx, hfV q hq] at e
      have hfix := hedge (Q q) (columnBox_subset (hQV hq)) (e ▸ hx)
      rw [e, Q.injective hfix]
    intro x hx y hy e
    rw [hcov] at hx hy
    rcases hx with hx | ⟨q, hq, rfl⟩ <;> rcases hy with hy | ⟨p, hp, rfl⟩
    · rwa [hfK x hx, hfK y hy] at e
    · exact key x hx p hp e
    · exact (key y hy q hq e.symm).symm
    · rw [hfV q hq, hfV p hp] at e
      rw [Q.injective (d.injOn_column (hB (hQV hq)) (hB (hQV hp)) e)]
  have : CompactSpace d.upperPiece := isCompact_iff_compactSpace.1 d.isClosed_upperPiece.isCompact
  let E : d.upperPiece ≃ U := BijOn.equiv f ⟨hmaps, hinj, hsurj⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := E)
    ((hfc.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _), fun x => ?_,
    fun x hx => if_neg hx⟩
  show _ ↔ f x ∈ C
  obtain ⟨x, hx⟩ := x
  simp only
  by_cases hm : x ∈ d.column '' fingerBox
  · obtain ⟨q, hq, rfl⟩ := hm
    rw [hfV q hq, (d.column_mem_iff (hB (hQV hq))).1, mem_union,
      d.column_mem_lowerPiece_iff (hV hq), d.column_mem_markedDisc_iff (hV hq)]
    have h0 := (hQV hq).2.2
    rw [show 0 ≤ (Q q).2 ↔ (Q q).2 = 0 from ⟨fun h => le_antisymm h0 h, fun h => h.ge⟩, hQzero q hq]
    refine or_congr Iff.rfl ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rcases hq.2 with h' | h'
    · exact absurd (show q.2 ≤ 0 from h') (by linarith)
    · exact h'
  · have hK : x ∈ K := (hcov ▸ hx : x ∈ K ∪ _).resolve_right hm
    rw [hfK x hK]
    constructor
    · rintro (h | h)
      · exact h.1
      · rw [← d.upperPiece_inter_boundary] at h
        exact absurd h.2 (disjoint_left.1 d.disjoint_range hK.1)
    · refine fun hC => .inl ⟨hC, ?_⟩
      rintro ⟨⟨z, r⟩, ⟨hr, hz⟩, rfl⟩
      simp only at hz hK
      have hk := (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr).1
      obtain rfl : r = 1 := hr.2.antisymm (not_lt.1 fun h => d.prod_notMem ⟨hr.1, h⟩ hK.1)
      rw [tubeRadius_one] at hz
      refine hm ⟨(d.σ⁻¹ • z, 0), ⟨⟨mem_closedBall_zero_iff.2 ?_, by norm_num⟩, .inl le_rfl⟩, ?_⟩
      · rw [norm_smul, norm_inv, Real.norm_of_nonneg d.σ_pos.le]
        rw [inv_mul_le_iff₀ d.σ_pos]
        nlinarith [d.σ_pos]
      · rw [d.column_of_nonneg le_rfl]
        simp only [sub_zero, tubeRadius_one, smul_inv_smul₀ d.σ_pos.ne']

/-- **The piece with the tube is a handlebody.** -/
theorem exists_upperHandlebody :
    ∃ f : d.upperPiece ≃ₜ Manifold3.handlebody (g + 1), ∀ y : d.upperPiece,
      (y : M) ∈ d.lowerPiece ∪ torusParametrisation φ '' Surface.markedDisc torusCircle ↔
        (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody (g + 1)) := by
  obtain ⟨Φ, hΦ, -⟩ := d.exists_homeomorph_upperPiece
  obtain ⟨e, he⟩ := d.isTameDiagram.exists_homeomorph
  exact ⟨Φ.trans e, fun y => (hΦ y).trans (he (Φ y))⟩

/-- **The β-circles bound discs in it.** -/
theorem exists_upperDisc (j : Fin (g + 1)) :
    ∃ F : closedBall (0 : ℂ) 1 → M, IsEmbedding F ∧ range F ⊆ d.upperPiece ∧
      (∀ z, F z ∈ d.lowerPiece ∪ torusParametrisation φ '' Surface.markedDisc torusCircle ↔
        ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = range (b j) := by
  obtain ⟨Φ, hΦ, hfix⟩ := d.exists_homeomorph_upperPiece
  obtain ⟨F, hF, hFU, hFC, hFb⟩ := d.isTameDiagram.upper_bounds j
  let F' : closedBall (0 : ℂ) 1 → d.upperPiece := fun z => Φ.symm ⟨F z, hFU (mem_range_self z)⟩
  have hval : ∀ z, (Φ (F' z) : M) = F z := fun z => by simp [F']
  have hrim : ∀ (z : closedBall (0 : ℂ) 1) (hz : ‖(z : ℂ)‖ = 1),
      F z = b j ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ ∧ (F' z : M) = F z := fun z hz => by
    refine ⟨hFb z _ rfl, ?_⟩
    have hbz : F z ∈ range (b j) := ⟨_, (hFb z ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ rfl).symm⟩
    have hnot : F z ∉ d.column '' fingerBox := by
      rintro ⟨q, hq, he⟩
      have hm := d.column_mem_iff (fingerBox_subset hq)
      have h1 := hm.1.1 (he ▸ (hFC z).2 hz)
      have h2 := hm.2.1 (he ▸ hFU (mem_range_self z))
      have hσ : ‖d.σ • q.1‖ < 4 * d.σ := d.norm_smul_lt (fingerBox_subset hq)
      refine d.beta_off j _ (mem_ball_zero_iff.2 hσ) ?_
      rw [d.column_of_nonneg h1, le_antisymm h2 h1, sub_zero, tubeRadius_one] at he
      exact show d.point (d.σ • q.1) 1 ∈ range (b j) from he.symm ▸ hbz
    let x : d.upperPiece := ⟨F z, .inl (hFU (mem_range_self z))⟩
    have hx : Φ x = ⟨F z, hFU (mem_range_self z)⟩ := Subtype.ext (hfix x hnot)
    show (Φ.symm _ : M) = F z
    rw [← hx, Φ.symm_apply_apply]
  refine ⟨fun z => F' z, ?_, range_subset_iff.2 fun z => (F' z).2, fun z => ?_, ?_⟩
  · exact IsEmbedding.subtypeVal.comp (Φ.symm.isEmbedding.comp (hF.codRestrict _ _))
  · rw [hΦ, hval, hFC]
  · ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      show (F' z : M) ∈ range (b j)
      rw [(hrim z hz).2, (hrim z hz).1]
      exact mem_range_self _
    · rintro ⟨u, rfl⟩
      have hu : ‖(u : ℂ)‖ = 1 := Circle.norm_coe u
      refine ⟨⟨u, mem_closedBall_zero_iff.2 hu.le⟩, hu, ?_⟩
      show (F' _ : M) = b j u
      rw [(hrim _ hu).2]
      exact hFb _ u rfl

end SplittingSetup

end FloerTheory.BorderedUniqueness

end
