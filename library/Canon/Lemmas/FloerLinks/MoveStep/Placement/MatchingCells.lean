/-
Cells cut out of the disc by crossing arcs, and maps prescribed on the arcs.
-/
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.CrosscutSchoenflies
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Cells cut out by crossing arcs

A map given on finitely many crossing arcs and on the circle, which respects their coincidences,
extends to the closed disc once corresponding pieces lie in corresponding cells.  The cells are
told apart by the ends of pieces on the circle and, at a straight crossing, by the fact that the
two halves of one arc lie on different sides of the other.

## Main results

* `FloerLinks.MovePlacement.isCut_leftRim`: the two rim arcs of a crosscut as sides of its
  chord.
* `FloerLinks.MovePlacement.exists_map_of_coincidence`: the map on the arcs.
* `FloerLinks.MovePlacement.sides_differ`: the two halves at a crossing.
* `FloerLinks.MovePlacement.IsPieceFamily.exists_homeomorph_cell`: the map on one cell.
* `FloerLinks.MovePlacement.exists_homeomorph_of_cell`: the map of the plane.
-/

open Set Metric Filter Topology Jordan ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {J J₁ J₂ L J' J₁' J₂' L' W S S' : Set ℂ} {p q z v w : ℂ} {F : ℂ → ℂ}

/-! ### The two rim arcs of a crosscut of the disc -/

/-- The points of the unit circle to the left of the chord from `p` to `q`, with its ends. -/
def leftRim (p q : ℂ) : Set ℂ := sphere 0 1 ∩ {z | 0 ≤ chordSide p q z}

/-- A chord has a point of the circle strictly to its left. -/
theorem exists_rim_left (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q) :
    ∃ z ∈ sphere (0 : ℂ) 1, 0 < chordSide p q z := by
  have hd : (0 : ℝ) < ‖q - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have hp2 : p.re * p.re + p.im * p.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hp, one_pow]
  have hq2 : q.re * q.re + q.im * q.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hq, one_pow]
  have hd2 : ‖q - p‖ * ‖q - p‖ =
      (q.re - p.re) * (q.re - p.re) + (q.im - p.im) * (q.im - p.im) := by
    rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  refine ⟨((‖q - p‖⁻¹ : ℝ) : ℂ) * (Complex.I * (q - p)), ?_, ?_⟩
  · rw [mem_sphere_zero_iff_norm, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hd.le), inv_mul_cancel₀ hd.ne']
  · -- it is above the line, as the line passes at a distance less than one
    have key : chordSide p q (((‖q - p‖⁻¹ : ℝ) : ℂ) * (Complex.I * (q - p))) =
        ‖q - p‖ - (p * conj (q - p)).im := by
      have h1 : ‖q - p‖ = ‖q - p‖⁻¹ * (‖q - p‖ * ‖q - p‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hd.ne', one_mul]
      conv_rhs => rw [h1, hd2]
      simp only [chordSide, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [key, sub_pos]
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im]
    nlinarith [mul_pos hd hd, sq_nonneg (p.re * (q.re - p.re) + p.im * (q.im - p.im))]

/-- On the circle only the ends of a chord are on its line. -/
theorem mem_pair_of_chordSide (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hne : p ≠ q)
    (hz : z ∈ sphere (0 : ℂ) 1) (h0 : chordSide p q z = 0) : z ∈ ({p, q} : Set ℂ) := by
  have hint : interior (closedBall (0 : ℂ) 1) = ball 0 1 := interior_closedBall _ one_ne_zero
  have hseg : openSegment ℝ p q ⊆ ball 0 1 := openSegment_subset_ball_of_ne
    (mem_closedBall_zero_iff.2 hp.le) (mem_closedBall_zero_iff.2 hq.le) hne
  refine (mem_pair_of_chordSide_eq_zero (convex_closedBall (0 : ℂ) 1) hne (by simp [hint, hp])
    (by simp [hint, hq]) (hint.symm ▸ hseg) (sphere_subset_closedBall hz) h0).resolve_left ?_
  exact fun h => disjoint_left.1 sphere_disjoint_ball hz (hseg h)

/-- The two arcs of the circle between the ends of a crosscut are the sides of its chord. -/
theorem isCut_leftRim (hL : IsArc L p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hLB : L ⊆ ball 0 1 ∪ {p, q}) : IsCut (sphere 0 1) (leftRim p q) (leftRim q p) L p q := by
  obtain ⟨K, K', h⟩ : ∃ K K', IsCut (sphere 0 1) K K' L p q := by
    obtain ⟨K, K', h₁, h₂, hun, hint⟩ := (isJordanCurve_sphere one_pos).exists_arcs
      (mem_sphere_zero_iff_norm.2 hp) (mem_sphere_zero_iff_norm.2 hq) hL.ne
    exact ⟨K, K', isJordanCurve_sphere one_pos, h₁, h₂, hun, hint, hL,
      (inside_sphere one_pos).symm ▸ hLB⟩
  have hne := hL.ne
  -- each of the two arcs is on one side
  have one : ∀ K, IsArc K p q → K ⊆ sphere 0 1 → K ⊆ leftRim p q ∨ K ⊆ leftRim q p := by
    intro K hK hKs
    have hsplit : K \ {p, q} ⊆ {z | 0 < chordSide p q z} ∪ {z | chordSide p q z < 0} :=
      fun z hz => (lt_or_gt_of_ne fun h0 =>
        hz.2 (mem_pair_of_chordSide hp hq hne (hKs hz.1) h0)).symm
    have hends : ∀ z ∈ ({p, q} : Set ℂ), chordSide p q z = 0 := by
      rintro z (rfl | rfl)
      exacts [chordSide_left _ _, chordSide_right _ _]
    rcases hK.isPreconnected_diff.subset_or_subset
      (isOpen_lt continuous_const (continuous_chordSide p q))
      (isOpen_lt (continuous_chordSide p q) continuous_const)
      (disjoint_left.2 fun z (h1 : 0 < chordSide p q z) (h2 : chordSide p q z < 0) => h1.not_gt h2)
      hsplit with h' | h'
    · refine Or.inl fun z hz => ⟨hKs hz, ?_⟩
      by_cases hz' : z ∈ ({p, q} : Set ℂ)
      exacts [(hends z hz').ge, le_of_lt (show 0 < chordSide p q z from h' ⟨hz, hz'⟩)]
    · refine Or.inr fun z hz => ⟨hKs hz, ?_⟩
      show 0 ≤ chordSide q p z
      rw [chordSide_swap p q, neg_nonneg]
      by_cases hz' : z ∈ ({p, q} : Set ℂ)
      exacts [(hends z hz').le, le_of_lt (show chordSide p q z < 0 from h' ⟨hz, hz'⟩)]
  have hnot : ∀ {a b : ℂ}, ‖a‖ = 1 → ‖b‖ = 1 → a ≠ b →
      ¬ sphere (0 : ℂ) 1 ⊆ leftRim b a := fun {a b} ha hb hab hall => by
    obtain ⟨z, hz, hpos⟩ := exists_rim_left ha hb hab
    have h0 : 0 ≤ chordSide b a z := (hall hz).2
    rw [chordSide_swap a b] at h0
    exact h0.not_gt (neg_lt_zero.2 hpos)
  have hfix : ∀ {K K' : Set ℂ}, IsCut (sphere 0 1) K K' L p q → K ⊆ leftRim p q →
      IsCut (sphere 0 1) (leftRim p q) (leftRim q p) L p q := by
    intro K K' hc hK
    rcases one K' hc.right hc.right_subset with hK' | hK'
    · exact absurd (hc.union_eq ▸ union_subset hK hK') (hnot hq hp hne.symm)
    · have hboth : ∀ z ∈ leftRim p q, z ∈ leftRim q p → z ∈ ({p, q} : Set ℂ) := fun z hz hz' => by
        have h2 : 0 ≤ chordSide q p z := hz'.2
        rw [chordSide_swap p q] at h2
        exact mem_pair_of_chordSide hp hq hne hz.1 (le_antisymm
            (sub_nonneg.1 (sub_nonneg.1 (h2.trans (le_sub_iff_add_le'.2 le_rfl)))) hz.2)
      have e₁ : leftRim p q = K := subset_antisymm (fun z hz => by
        rcases (hc.union_eq.symm ▸ hz.1 : z ∈ K ∪ K') with h | h
        exacts [h, (hc.inter_eq.symm ▸ hboth z hz (hK' h) : z ∈ K ∩ K').1]) hK
      have e₂ : leftRim q p = K' := subset_antisymm (fun z hz => by
        rcases (hc.union_eq.symm ▸ hz.1 : z ∈ K ∪ K') with h | h
        exacts [(hc.inter_eq.symm ▸ hboth z (hK h) hz : z ∈ K ∩ K').2, h]) hK'
      rwa [e₁, e₂]
  rcases one K h.left h.left_subset with h₁ | h₁
  · exact hfix h h₁
  rcases one K' h.right h.right_subset with h₂ | h₂
  · exact hfix h.symm h₂
  · exact absurd (h.union_eq ▸ union_subset h₁ h₂) (hnot hp hq hne)

/-! ### A map of arcs that respects their coincidences -/

/-- Two families of paths with the same coincidences, which agree where they touch a closed set,
differ by a continuous injection on the paths and the set that does not move the set. -/
theorem exists_map_of_coincidence {ι : Type*} [Finite ι] {α β : ι → ℝ → ℂ}
    (hα : ∀ i, ContinuousOn (α i) (Icc 0 1)) (hβ : ∀ i, ContinuousOn (β i) (Icc 0 1))
    (hS : IsClosed S)
    (heq : ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, α i s = α j t ↔ β i s = β j t)
    (hfix : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, α i s ∈ S ∨ β i s ∈ S → α i s = β i s) :
    ∃ F : ℂ → ℂ, ContinuousOn F (S ∪ ⋃ i, α i '' Icc 0 1) ∧
      InjOn F (S ∪ ⋃ i, α i '' Icc 0 1) ∧ EqOn F id S ∧
      ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F (α i s) = β i s := by
  classical
  let F : ℂ → ℂ := fun z =>
    if h : ∃ x : ι × Icc (0 : ℝ) 1, α x.1 x.2 = z then β h.choose.1 h.choose.2 else z
  have hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F (α i s) = β i s := fun i s hs => by
    have h : ∃ x : ι × Icc (0 : ℝ) 1, α x.1 x.2 = α i s := ⟨(i, ⟨s, hs⟩), rfl⟩
    simp only [F, dif_pos h]
    exact (heq _ i _ h.choose.2.2 s hs).1 h.choose_spec
  have hid : EqOn F id S := fun z hz => by
    by_cases h : ∃ x : ι × Icc (0 : ℝ) 1, α x.1 x.2 = z
    · obtain ⟨⟨i, s⟩, rfl⟩ := h
      exact (hF i s s.2).trans (hfix i s s.2 (Or.inl hz)).symm
    · simp only [F, dif_neg h, id]
  refine ⟨F, ?_, ?_, hid, hF⟩
  · refine (continuousOn_id.congr hid).union_of_isClosed ?_ hS
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_Icc.image_of_continuousOn (hα i)).isClosed)
    refine (locallyFinite_of_finite _).continuousOn_iUnion
      (fun i => (isCompact_Icc.image_of_continuousOn (hα i)).isClosed) fun i => ?_
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨α i '' (Icc 0 1 ∩ β i ⁻¹' C), ((isCompact_Icc.of_isClosed_subset
      ((hβ i).preimage_isClosed_of_isClosed isClosed_Icc hC)
      inter_subset_left).image_of_continuousOn
      ((hα i).mono inter_subset_left)).isClosed, ?_⟩
    ext z
    constructor
    · rintro ⟨hz, s, hs, rfl⟩
      exact ⟨⟨s, ⟨hs, by rwa [mem_preimage, ← hF i s hs]⟩, rfl⟩, ⟨s, hs, rfl⟩⟩
    · rintro ⟨⟨s, ⟨hs, hsC⟩, rfl⟩, hz⟩
      exact ⟨show F (α i s) ∈ C by rw [hF i s hs]; exact hsC, hz⟩
  · have key : ∀ x ∈ S, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, F x = F (α i s) → x = α i s := by
      intro x hx i s hs h
      rw [hid hx, hF i s hs] at h
      exact h.trans (hfix i s hs (Or.inr (h ▸ hx))).symm
    intro x hx y hy h
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rwa [hid hx, hid hy] at h
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hy
      exact key x hx i s hs h
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      exact (key y hy i s hs h.symm).symm
    · obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hy
      rw [hF i s hs, hF j t ht] at h
      exact (heq i j s hs t ht).2 h

/-! ### Pieces and cells -/

/-- A connected part of the inside off a crosscut lies in one of the two cells. -/
theorem subset_inside_or (h : IsCut J J₁ J₂ L p q) (hS : IsPreconnected S) (hSJ : S ⊆ inside J)
    (hSL : Disjoint S L) : S ⊆ inside (J₁ ∪ L) ∨ S ⊆ inside (J₂ ∪ L) := by
  refine hS.subset_or_subset h.isJordanCurve_left.isOpen_inside
    h.isJordanCurve_right.isOpen_inside h.disjoint_inside fun x hx => ?_
  have hxJ := hSJ hx
  rw [h.inside_eq] at hxJ
  exact hxJ.resolve_right fun h' => disjoint_left.1 hSL hx h'.1

/-- **The halves at a straight crossing.**  If a crosscut is on a line near an inner point `z`,
then parts leaving `z` in opposite directions across that line lie in different cells. -/
theorem sides_differ (h : IsCut J J₁ J₂ L p q) (hzJ : z ∈ inside J) (hzL : z ∈ L)
    (hline : ∀ᶠ y in 𝓝 z, y ∈ L → chordSide z (z + v) y = 0) (hvw : (w * conj v).im ≠ 0)
    (hS : ∀ᶠ u in 𝓝[>] (0 : ℝ), z + u • w ∈ S)
    (hS' : ∀ᶠ u in 𝓝[>] (0 : ℝ), z - u • w ∈ S') (h₁ : S ⊆ inside (J₁ ∪ L)) :
    ¬ S' ⊆ inside (J₁ ∪ L) := fun h₁' => by
  have hv : v ≠ 0 := fun h0 => hvw (by simp [h0])
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hline.and (h.isJordanCurve.isOpen_inside.mem_nhds hzJ))
  -- each half of the small disc lies in one cell
  have half : ∀ v' : ℂ, (v' = v ∨ v' = -v) →
      ball z ε ∩ {y | 0 < chordSide z (z + v') y} ⊆ inside (J₁ ∪ L) ∨
      ball z ε ∩ {y | 0 < chordSide z (z + v') y} ⊆ inside (J₂ ∪ L) := by
    intro v' hv'
    refine subset_inside_or h (Convex.isPreconnected ((convex_ball z ε).inter ?_))
      (fun y hy => (hball y hy.1).2) (disjoint_left.2 fun y hy hyL => ?_)
    · intro x hx y hy a b ha hb hab
      simp only [mem_ofPred_eq] at hx hy ⊢
      rw [chordSide_combination _ _ x y hab]
      rcases ha.lt_or_eq with ha | rfl
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
      · simpa [show b = 1 by linarith] using hy
    · have h0 := (hball y hy.1).1 hyL
      have hy' : 0 < chordSide z (z + v') y := hy.2
      rcases hv' with rfl | rfl
      · exact hy'.ne' h0
      · refine hy'.ne' ?_
        simp only [chordSide, add_sub_cancel_left, map_neg, mul_neg, Complex.neg_im, neg_eq_zero]
          at h0 ⊢
        exact h0
  -- each of them meets one of the two parts
  have side : ∀ (u : ℝ) (c : ℂ), chordSide z (z + c) (z + u • w) = u * (w * conj c).im := by
    intro u c
    simp only [chordSide, add_sub_cancel_left, Complex.real_smul, mul_assoc, Complex.im_ofReal_mul]
  have hsmall : ∀ s : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), z + (s * u) • w ∈ ball z ε := fun s => by
    have ht : Tendsto (fun u : ℝ => z + (s * u) • w) (𝓝[>] 0) (𝓝 z) := by
      have := ((by fun_prop : Continuous fun u : ℝ => z + (s * u) • w).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    exact ht.eventually (ball_mem_nhds z hε)
  have both : ∀ v' : ℂ, (v' = v ∨ v' = -v) →
      ball z ε ∩ {y | 0 < chordSide z (z + v') y} ⊆ inside (J₁ ∪ L) := by
    intro v' hv'
    refine (half v' hv').resolve_right fun h2 => ?_
    have hne : (w * conj v').im ≠ 0 := by
      rcases hv' with rfl | rfl
      · exact hvw
      · rw [map_neg, mul_neg, Complex.neg_im, neg_ne_zero]
        exact hvw
    rcases hne.lt_or_gt with hneg | hpos
    · obtain ⟨u, hu, hu', hu0⟩ := (hS'.and ((hsmall (-1)).and self_mem_nhdsWithin)).exists
      have he : z + (-1 * u) • w = z - u • w := by simp [sub_eq_add_neg]
      refine h.disjoint_inside.le_bot ⟨h₁' hu, h2 ⟨he ▸ hu', ?_⟩⟩
      show 0 < chordSide z (z + v') (z - u • w)
      rw [← he, side]
      exact mul_pos_of_neg_of_neg (by simpa using hu0) hneg
    · obtain ⟨u, hu, hu', hu0⟩ := (hS.and ((hsmall 1).and self_mem_nhdsWithin)).exists
      rw [one_mul] at hu'
      refine h.disjoint_inside.le_bot ⟨h₁ hu, h2 ⟨hu', ?_⟩⟩
      show 0 < chordSide z (z + v') (z + u • w)
      rw [side]
      exact mul_pos hu0 hpos
  -- but the second cell comes as near to `z` as wished
  have hz2 : z ∈ closure (inside (J₂ ∪ L)) :=
    h.isJordanCurve_right.cell_eq_closure ▸ Or.inr (Or.inr hzL)
  obtain ⟨y, hy, hy2⟩ := mem_closure_iff.1 hz2 _ isOpen_ball (mem_ball_self hε)
  have key : ∀ y ∈ ball z ε, y ∈ inside (J₂ ∪ L) → chordSide z (z + v) y = 0 := fun y hy hy2 => by
    rcases lt_trichotomy (chordSide z (z + v) y) 0 with h' | h' | h'
    · refine absurd (both (-v) (Or.inr rfl) ⟨hy, ?_⟩) (disjoint_right.1 h.disjoint_inside hy2)
      show 0 < chordSide z (z + -v) y
      simp only [chordSide, add_sub_cancel_left, map_neg, mul_neg, Complex.neg_im] at h' ⊢
      exact neg_pos.2 h'
    · exact h'
    · exact absurd (both v (Or.inl rfl) ⟨hy, h'⟩) (disjoint_right.1 h.disjoint_inside hy2)
  -- an open set on a line is empty
  have hopen := (isOpen_ball.inter h.isJordanCurve_right.isOpen_inside).mem_nhds
    (show y ∈ ball z ε ∩ inside (J₂ ∪ L) from ⟨hy, hy2⟩)
  have ht : Tendsto (fun u : ℝ => y + u • (Complex.I * v)) (𝓝[>] 0) (𝓝 y) := by
    have := ((by fun_prop : Continuous fun u : ℝ => y + u • (Complex.I * v)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  obtain ⟨u, hu, hu0⟩ := ((ht.eventually hopen).and self_mem_nhdsWithin).exists
  have h1 := key _ hu.1 hu.2
  have h2 := key y hy hy2
  have he : chordSide z (z + v) (y + u • (Complex.I * v)) =
      chordSide z (z + v) y + u * Complex.normSq v := by
    simp only [chordSide, add_sub_cancel_left, Complex.normSq_apply, Complex.real_smul,
      Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [he, h2, zero_add] at h1
  exact (mul_pos hu0 (Complex.normSq_pos.2 hv)).ne' h1

/-- An arc whose inner part lies in one cell of a crosscut and which ends on the curve ends on
the boundary of that cell. -/
theorem mem_of_subset_inside (h : IsCut J J₁ J₂ L p q) {A : Set ℂ} {x y : ℂ} (hA : IsArc A x y)
    (hsub : A \ {x, y} ⊆ inside (J₁ ∪ L)) (hy : y ∈ J ∪ L) : y ∈ J₁ ∪ L := by
  have hcl : y ∈ cell (J₁ ∪ L) :=
    h.isJordanCurve_left.cell_eq_closure ▸ closure_mono hsub hA.right_mem_closure_diff
  refine hcl.resolve_left fun hi => ?_
  rcases hy with hy | hy
  · exact disjoint_left.1 (Jordan.disjoint_inside J) (h.inside_left_subset hi) hy
  · exact hi.1 (Or.inr hy)

/-- A crosscut with its image under a map of the curve and of the crosscut. -/
theorem isCut_image (h : IsCut J J₁ J₂ L p q) (hJ' : IsJordanCurve J')
    (hc : ContinuousOn F W) (hinj : InjOn F W) (hW : J ∪ L ⊆ W) (himg : F '' J = J')
    (hsub : F '' L ⊆ inside J' ∪ {F p, F q}) :
    IsCut J' (F '' J₁) (F '' J₂) (F '' L) (F p) (F q) := by
  have hW₁ : J₁ ⊆ W := (h.left_subset.trans subset_union_left).trans hW
  have hW₂ : J₂ ⊆ W := (h.right_subset.trans subset_union_left).trans hW
  have hWL : L ⊆ W := subset_union_right.trans hW
  exact ⟨hJ', h.left.image (hc.mono hW₁) (hinj.mono hW₁),
    h.right.image (hc.mono hW₂) (hinj.mono hW₂), by rw [← image_union, h.union_eq, himg],
    by rw [← hinj.image_inter hW₁ hW₂, h.inter_eq, image_pair],
    h.arc.image (hc.mono hWL) (hinj.mono hWL), hsub⟩

/-- Pieces of arcs that are disjoint crosscuts of the curve `J`, in the domain `W` of `F`, and
go to crosscuts of `J'`. -/
structure IsPieceFamily {ι : Type*} (F : ℂ → ℂ) (W J J' : Set ℂ) (s : Finset ι) (K : ι → Set ℂ)
    (a b : ι → ℂ) : Prop where
  /-- The pieces are arcs. -/
  arc : ∀ i ∈ s, IsArc (K i) (a i) (b i)
  /-- They lie in the domain of the map. -/
  subset_domain : ∀ i ∈ s, K i ⊆ W
  /-- They end on the curve. -/
  ends : ∀ i ∈ s, a i ∈ J ∧ b i ∈ J
  /-- They run inside. -/
  inner : ∀ i ∈ s, K i \ {a i, b i} ⊆ inside J
  /-- Their images run inside. -/
  inner_image : ∀ i ∈ s, F '' (K i \ {a i, b i}) ⊆ inside J'
  /-- They are disjoint. -/
  disjoint : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)

/-- **The map on one cell.**  A map of a curve and of disjoint pieces across its cell extends to
the cell. -/
theorem IsPieceFamily.exists_homeomorph_cell {ι : Type*} {s : Finset ι} {K : ι → Set ℂ}
    {a b : ι → ℂ} (h : IsPieceFamily F W J J' s K a b) (hJ : IsJordanCurve J)
    (hJ' : IsJordanCurve J') (hc : ContinuousOn F W) (hinj : InjOn F W) (hJW : J ⊆ W)
    (himg : F '' J = J') :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H F J ∧ ∀ i ∈ s, EqOn H F (K i) := by
  refine exists_homeomorph_cell_extending_crosscuts s hJ hJ' (hc.mono hJW) (hinj.mono hJW) himg
    K (fun i => F '' K i) a b h.arc (fun i hi z hz => ?_) (fun i hi => (h.ends i hi).1)
    (fun i hi => (h.ends i hi).2) h.disjoint
    (fun i hi => (h.arc i hi).image (hc.mono (h.subset_domain i hi))
      (hinj.mono (h.subset_domain i hi))) ?_
    (fun i hi j hj hij => disjoint_left.2 ?_) (fun _ => F)
    fun i hi => ⟨hc.mono (h.subset_domain i hi), hinj.mono (h.subset_domain i hi), rfl, rfl, rfl⟩
  · by_cases hz' : z ∈ ({a i, b i} : Set ℂ)
    exacts [Or.inr hz', Or.inl (h.inner i hi ⟨hz, hz'⟩)]
  · rintro i hi _ ⟨z, hz, rfl⟩
    by_cases hz' : z ∈ ({a i, b i} : Set ℂ)
    · rcases hz' with rfl | rfl
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    · exact Or.inl (h.inner_image i hi (mem_image_of_mem F ⟨hz, hz'⟩))
  · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.1 (h.disjoint i hi j hj hij) hx
      ((hinj (h.subset_domain j hj hy) (h.subset_domain i hi hx) he) ▸ hy)

/-- Maps of the two cells that continue one map of the crosscut glue to a map of the cell. -/
theorem exists_glue_cells (h : IsCut J J₁ J₂ L p q) {p' q' : ℂ}
    (h' : IsCut J' J₁' J₂' L' p' q') (himg : F '' L = L') {H₁ H₂ : ℂ → ℂ}
    (hc₁ : ContinuousOn H₁ (cell (J₁ ∪ L))) (hi₁ : InjOn H₁ (cell (J₁ ∪ L)))
    (him₁ : H₁ '' cell (J₁ ∪ L) = cell (J₁' ∪ L')) (he₁ : EqOn H₁ F L)
    (hc₂ : ContinuousOn H₂ (cell (J₂ ∪ L))) (hi₂ : InjOn H₂ (cell (J₂ ∪ L)))
    (him₂ : H₂ '' cell (J₂ ∪ L) = cell (J₂' ∪ L')) (he₂ : EqOn H₂ F L) :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H H₁ (cell (J₁ ∪ L)) ∧ EqOn H H₂ (cell (J₂ ∪ L)) :=
  h.exists_glue h' hc₁ hi₁ him₁ hc₂ hi₂ him₂ (he₁.trans he₂.symm) (by rw [he₁.image_eq, himg])

/-- A map of the closed unit disc onto itself that fixes the circle is part of a homeomorphism
of the plane that fixes the outside. -/
theorem exists_homeomorph_of_cell {H : ℂ → ℂ} (hc : ContinuousOn H (cell (sphere (0 : ℂ) 1)))
    (hinj : InjOn H (cell (sphere (0 : ℂ) 1)))
    (himg : H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1))
    (hid : EqOn H id (sphere 0 1)) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ z, z ∉ ball (0 : ℂ) 1 → G z = z) ∧
      EqOn G H (cell (sphere (0 : ℂ) 1)) := by
  have hcell : cell (sphere (0 : ℂ) 1) = closedBall 0 1 := by
    rw [cell, inside_sphere one_pos, ball_union_sphere]
  rw [hcell] at hc hinj himg ⊢
  have hinter : closedBall (0 : ℂ) 1 ∩ (ball 0 1)ᶜ = sphere 0 1 := by
    rw [← sdiff_eq, closedBall_sdiff_ball]
  obtain ⟨k, hkc, hkinj, hk₁, hk₂⟩ := exists_glue_of_isClosed isClosed_closedBall
    isOpen_ball.isClosed_compl hc (continuousOn_id (s := (ball (0 : ℂ) 1)ᶜ)) hinj (injOn_id _)
    (by rw [hinter]; exact hid) (by
      rw [himg, image_id, hinter, hid.image_eq, image_id])
  have huniv : closedBall (0 : ℂ) 1 ∪ (ball 0 1)ᶜ = univ := by
    ext x
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hx : x ∈ ball (0 : ℂ) 1
    exacts [Or.inl (ball_subset_closedBall hx), Or.inr hx]
  rw [huniv] at hkc hkinj
  have hsurj : Function.Surjective k := fun y => by
    by_cases hy : y ∈ closedBall (0 : ℂ) 1
    · obtain ⟨x, hx, rfl⟩ := (himg.symm ▸ hy : y ∈ H '' closedBall (0 : ℂ) 1)
      exact ⟨x, hk₁ hx⟩
    · exact ⟨y, hk₂ fun hy' => hy (ball_subset_closedBall hy')⟩
  obtain ⟨G, hG⟩ := exists_homeomorph_of_bijective (continuousOn_univ.1 hkc)
    ⟨injOn_univ.1 hkinj, hsurj⟩
  exact ⟨G, fun x hx => by rw [hG]; exact hk₂ hx, fun x hx => by rw [hG]; exact hk₁ hx⟩

end FloerLinks.MovePlacement

end
