/-
Page cuts from open discs.
-/
import Canon.Lemmas.Brouwer.ChartedDomain
import Canon.Lemmas.Manifold.StripCoordinates
import Canon.Lemmas.FurtherProofs.ContactClass.Diagram.Proofs.BookDiagramExists
import Canon.Lemmas.FurtherProofs.ContactClass.Straight.Proofs.StripCut

/-!
# A page that strips cut into an open disc has a page cut

The middle lines of a system of strips cut a page of an open book into an open disc.  The strips are
open in the closed page, and next to the binding the tubes show a half plane, so there is a page cut
along the middle lines.

## Main results

* `FurtherProofs.ContactClass.exists_isPageCut_of_disc`: the page cut.
-/

open Set Function Metric Topology FarFloer.Contact HeegaardFloer
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- The open strips are open in the closed page. -/
theorem exists_isOpen_strip_of_isStripSystem (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {κ : Type*}
    {F : κ → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F) (i : κ) :
    ∃ O, IsOpen O ∧ O ∩ ((⋃ i, range (L i)) ∪ {q | π q = -1}) =
      F i '' (Icc 0 1 ×ˢ Ioo (-1) 1) := by
  obtain ⟨H, -, -, hH, hT⟩ := exists_pageTurn hsm hπ
  have hK : IsHalfTurn π T (H Real.pi) := isHalfTurn_of_isPageTurn hH hT (by simp [Circle.coe_exp])
  obtain ⟨X, _, _, _, _, _, ι, C, -, hι, -, -, hr, -⟩ := exists_doubleSurface o hsm hπ
  have hm : ∀ p, turnBand (F i) (H Real.pi) p ∈ range ι := fun p => by
    rw [hr]
    rcases turnBand_mem hF hK i p with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩
    exacts [Or.inl h, Or.inr (Or.inr h), Or.inr (Or.inl h)]
  choose G hG using hm
  have hGc : Continuous G := hι.continuous_iff.2 (continuous_iff_continuousAt.2 fun p => by
    rw [show ι ∘ G = turnBand (F i) (H Real.pi) from funext hG]
    exact (isImmersedAt_turnBand hF hK i p).1.continuousAt)
  refine exists_isOpen_strip_of_isOpen hF hK hι hr (isOpen_iff_mem_nhds.2 ?_) hG
  rintro _ ⟨p, rfl⟩
  refine Filter.mem_of_superset ((Brouwer.isOpen_image_of_charted (E := ℝ × ℝ)
    (F := EuclideanSpace ℝ (Fin 2)) (by simp) (isOpen_ball (x := p) (ε := 1)) hGc.continuousOn
    fun x hx y hy hxy => ?_).mem_nhds ⟨p, mem_ball_self one_pos, rfl⟩) (image_subset_range _ _)
  obtain ⟨-, h2, k, hk⟩ := turnBand_injective hF hK (i := i) (j := i) (p := x) (q := y)
    (by rw [← hG, ← hG, hxy])
  refine Prod.ext (Manifold.eq_of_sub_eq_int_mul_two_pi hk ?_) h2
  have h3 := (dist_triangle_right x y p).trans_lt (add_lt_add hx hy)
  exact (le_max_left _ _).trans_lt (h3.trans_eq one_add_one_eq_two)

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- In a tube the closed page of angle `π` is over the negative radius. -/
theorem tube_mem_page_iff (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) (i : Fin n)
    (t : ℝ) (w : ℂ) :
    T i (t, w) ∈ (⋃ i, range (L i)) ∪ {q | π q = -1} ↔ w = ((-‖w‖ : ℝ) : ℂ) := by
  rcases eq_or_ne w 0 with rfl | hw
  · exact iff_of_true (Or.inl (mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩)) (by simp)
  · rw [mem_union, or_iff_right (notMem_iUnion_range_of_ne_zero T i t hw), mem_ofPred_eq,
      hπ i t w hw, div_eq_iff (by simpa using hw)]
    simp

/-- **A page that the middles of strips cut into a disc has a page cut.** -/
theorem exists_isPageCut_of_disc (o : Manifold.Orientation (𝓡 3) M)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) {d : ℕ}
    {F : Fin d → ℝ × ℝ → M} {δ : ℝ} (hF : IsStripSystem π T δ F)
    (hdisc : Nonempty (↥(({q | π q = -1} \ ⋃ i, range (L i)) \
      ⋃ i, IsContactDiagram.arc (F i)) ≃ₜ Metric.ball (0 : ℂ) 1)) :
    ∃ (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ),
      IsPageCut (⋃ i, range (L i)) π Q a fun i s => F i ((s + 1) / 2, 0) := by
  have hP : IsClosed ((⋃ i, range (L i)) ∪ {q | π q = -1}) := by
    have hO := ContinuousOn.isOpen_inter_preimage (f := π)
      (fun x hx => (hsm x hx).1.continuousAt.continuousWithinAt) L.isClosed_carrier.isOpen_compl
      (isClosed_singleton (x := (-1 : ℂ))).isOpen_compl
    rw [← isOpen_compl_iff, compl_union]
    exact hO
  refine exists_isPageCut_of_squares hF hP.isCompact
    (exists_isOpen_strip_of_isStripSystem o hsm hπ hF) hdisc fun q hq hqA => ?_
  obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
  rw [← T.core] at hqA ⊢
  have hT : Continuous (T j) := (T.contMDiff j).continuous
  obtain ⟨ε, hε, hεA⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hT.continuousAt.preimage_mem_nhds ((isClosed_iUnion_arc hF).isOpen_compl.mem_nhds hqA))
  obtain ⟨r, hr, hrε, hr1⟩ : ∃ r > 0, r ≤ ε ∧ r ≤ 1 / 2 :=
    ⟨min ε (1 / 2), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hI : ∀ s : I, |r * (2 * (s : ℝ) - 1)| ≤ r := fun s => by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  refine ⟨fun p => T j (t + r * (2 * p.1 - 1), ((-(r * p.2) : ℝ) : ℂ)), by fun_prop,
    fun p q hpq => ?_, ?_, ?_, ⟨1 / 2, by norm_num⟩, by norm_num⟩
  · obtain ⟨-, h1, k, hk⟩ := T.injective hpq
    have h2 := Manifold.eq_of_sub_eq_int_mul_two_pi hk (by
      rw [add_sub_add_left_eq_sub]
      linarith [abs_sub (r * (2 * (p.1 : ℝ) - 1)) (r * (2 * (q.1 : ℝ) - 1)), hI p.1, hI q.1])
    have h3 := Complex.ofReal_injective h1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (mul_left_cancel₀ hr.ne' (neg_injective h3)))
    have := mul_left_cancel₀ hr.ne' (add_left_cancel h2)
    linarith
  · rintro _ ⟨p, rfl⟩
    have h0 : 0 ≤ r * (p.2 : ℝ) := mul_nonneg hr.le p.2.2.1
    refine ⟨(tube_mem_page_iff hπ _ _ _).2 ?_, hεA (mem_closedBall.2 ?_)⟩
    · rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg h0]
    · rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, dist_zero_right, Complex.norm_real,
        norm_neg, Real.norm_of_nonneg h0]
      exact (max_le (hI p.1) (mul_le_of_le_one_right hr.le p.2.2.2)).trans hrε
  · have hopen : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (T j) :=
      isLocalDiffeomorphAt_tube T j
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2
      ⟨_, hopen.isOpenMap.image_mem_nhds (ball_mem_nhds (t, (0 : ℂ)) hr), ?_⟩
    rintro _ ⟨⟨⟨s, w⟩, hsw, rfl⟩, hP'⟩
    rw [tube_mem_page_iff hπ] at hP'
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right, abs_lt] at hsw
    obtain ⟨⟨h1, h2⟩, h3⟩ := hsw
    refine ⟨(⟨((s - t) / r + 1) / 2, ?_, ?_⟩,
      ⟨‖w‖ / r, by positivity, (div_le_one hr).2 h3.le⟩), ?_⟩
    · have := (le_div_iff₀ hr).2 (show -1 * r ≤ s - t by linarith)
      linarith
    · have := (div_le_one hr).2 h2.le
      linarith
    · simp only
      rw [mul_div_cancel₀ _ hr.ne', ← hP']
      congr 2
      field_simp
      ring

end FurtherProofs.ContactClass
