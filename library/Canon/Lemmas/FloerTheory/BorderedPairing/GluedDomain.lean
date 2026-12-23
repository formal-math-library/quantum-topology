/-
Functions on the regions of a glued diagram and of its two pieces.
-/
import Canon.Lemmas.BorderedFloer.Gluing.Admissible
import Canon.Lemmas.BorderedFloer.Gluing.NiceBordered
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.FloerTheory.BorderedPairing.PieceDomain
import Canon.Lemmas.FloerTheory.BorderedPairing.Sectors

/-!
# Domains of a glued diagram

A function on the regions of a glued diagram is a pair of functions on the regions of the two
diagrams with equal values in corresponding sectors at the punctures, the sectors of the second
diagram read backwards.

## Main results

* `FloerTheory.BorderedPairing.apply_neck`: the values in the neck.
* `FloerTheory.BorderedPairing.pieceDomain_sectorPoint_rev`: the matching of the two pieces.
* `FloerTheory.BorderedPairing.eqOn_of_pieces`: the pieces determine the function.
* `FloerTheory.BorderedPairing.exists_glued_domain`: two matching functions glue.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer Manifold3 FloerAnalysis BorderedFloer BorderedFloer.Gluing
  BoundaryCoordinates

noncomputable section

namespace FloerTheory.BorderedPairing

variable {k : ℕ} {W : PointedMatchedCircle k} (H₁ : AnalyticBorderedDiagram W.reverse)
  (H₂ : AnalyticBorderedDiagram W)

/-- The first diagram is a piece of the glued surface. -/
theorem isPieceOf_left : IsPieceOf H₁ (left H₁ H₂) (circleSet (lowerCircle H₁ H₂))
    (circleSet (upperCircle H₁ H₂)) where
  mem_source _ hx := mem_piece H₁ H₂ hx
  mem_lower _ hx := left_mem_lower_iff H₁ H₂ hx
  mem_upper _ hx := left_mem_upper_iff H₁ H₂ (mem_piece H₁ H₂ hx)
  holomorphic := ConformalSewing.contMDiffOn_toLeft_symm.mdifferentiableOn (by simp)
  holomorphic_symm := ConformalSewing.contMDiffOn_toLeft.mdifferentiableOn (by simp)

/-- So is the second. -/
theorem isPieceOf_right : IsPieceOf H₂ (right H₁ H₂) (circleSet (lowerCircle H₁ H₂))
    (circleSet (upperCircle H₁ H₂)) where
  mem_source _ hx := mem_piece' H₁ H₂ hx
  mem_lower _ hx := right_mem_lower_iff H₁ H₂ hx
  mem_upper _ hx := right_mem_upper_iff H₁ H₂ (mem_piece' H₁ H₂ hx)
  holomorphic := ConformalSewing.contMDiffOn_toRight_symm.mdifferentiableOn (by simp)
  holomorphic_symm := ConformalSewing.contMDiffOn_toRight.mdifferentiableOn (by simp)

/-- The neck in the coordinate of the second diagram. -/
theorem neckAt_eq_right_polar {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) (θ : ℝ) :
    neckAt H₁ H₂ r θ = right H₁ H₂ (chartPolar H₂ (1 / (16 * r)) (-θ - 2 * π)) := by
  have hn := norm_neckAt (θ := θ) (show 0 ≤ r by linarith [hr.1])
  rw [neckAt, left_symm_eq_right H₁ H₂ (hn.symm ▸ hr.1) (hn.symm ▸ hr.2), chartPolar]
  congr 2
  push_cast
  rw [sub_mul, neg_mul, Complex.exp_sub, Complex.exp_two_pi_mul_I, Complex.exp_neg]
  field_simp

/-- The radius in the other coordinate. -/
theorem inv_radius_mem {r : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    1 / (16 * r) ∈ Ioo (1 / 16 : ℝ) 1 := by
  have : 0 < r := by linarith [hr.1]
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]; linarith [hr.2]
  · rw [div_lt_one (by positivity)]; linarith [hr.1]

/-- Near the first diagram the sectors of the neck are those of that diagram. -/
theorem inSector_neck_left {r θ : ℝ} (hr : 3 / 8 ≤ r) {j : Fin (4 * k + 1)} :
    InSector (neckAngle H₁ H₂ · r) j θ ↔ InSector H₁.angle j θ := by
  rw [show (neckAngle H₁ H₂ · r) = H₁.angle from funext fun q => by
    simp [neckAngle, bend_of_ge hr]]

/-- Near the second diagram they are those of that diagram, read backwards. -/
theorem inSector_neck_right {r θ : ℝ} (hr : r ≤ 3 / 16) {j : Fin (4 * k + 1)} :
    InSector (neckAngle H₁ H₂ · r) j θ ↔ InSector H₂.angle j.rev (-θ - 2 * π) := by
  rw [← inSector_rev_iff, show (neckAngle H₁ H₂ · r) = fun q => -(H₂.angle q.rev) - 2 * π from
    funext fun q => by simp [neckAngle, bend_of_le hr]]

/-- A path in a sector of the neck through a given point of it. -/
theorem exists_sector_path {r θ : ℝ} {j : Fin (4 * k + 1)}
    (hθ : InSector (neckAngle H₁ H₂ · r) j θ) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ φ r = θ ∧ ∀ s, InSector (neckAngle H₁ H₂ · s) j (φ s) := by
  suffices ∃ φ : ℝ → ℝ, Continuous φ ∧ φ r = θ ∧
      ∀ s, φ s ∈ Icc (-(2 * π)) 0 ∧ ∀ q, φ s ≠ neckAngle H₁ H₂ q s by
    obtain ⟨φ, hc, hr, hφ⟩ := this
    refine ⟨φ, hc, hr, fun s => ⟨(hφ s).1, fun q => ?_⟩⟩
    have hsgn : ∀ s, (φ s < neckAngle H₁ H₂ q s ↔ θ < neckAngle H₁ H₂ q r) := by
      have hd : Continuous fun s => φ s - neckAngle H₁ H₂ q s :=
        hc.sub (contDiff_neckAngle H₁ H₂ q).continuous
      have key : ∀ a b, φ a - neckAngle H₁ H₂ q a < 0 → φ b - neckAngle H₁ H₂ q b < 0 :=
        fun a b ha => by
        by_contra hb
        obtain ⟨c, hc0⟩ := mem_range_of_exists_le_of_exists_ge hd ⟨a, ha.le⟩ ⟨b, not_lt.1 hb⟩
        exact (hφ c).2 q (sub_eq_zero.1 hc0)
      intro s
      exact ⟨fun h => by linarith [key s r (by linarith)],
        fun h => by linarith [key r s (by linarith)]⟩
    refine ⟨fun h => (hsgn s).2 ((hθ.2 q).1 h), fun h => lt_of_le_of_ne ?_ ((hφ s).2 q).symm⟩
    exact not_lt.1 fun h' => lt_asymm ((hsgn s).1 h') ((hθ.2 q).2 h)
  rcases hθ.1.1.eq_or_lt with h | h
  · exact ⟨fun _ => θ, continuous_const, rfl,
      fun s => ⟨hθ.1, fun q => h ▸ (neckAngle_mem H₁ H₂ q s).1.ne⟩⟩
  · obtain ⟨φ, hc, hr, hφ⟩ := exists_between
      (fun q => (contDiff_neckAngle H₁ H₂ q).continuous) (neckAngle_mem H₁ H₂)
      (neckAngle_strictAnti H₁ H₂) (r := r) ⟨h, hθ.1.2⟩ fun q => by
        rcases lt_or_ge (q : ℕ) j with h' | h'
        exacts [((hθ.2 q).1 h').ne, ((hθ.2 q).2 h').ne']
    exact ⟨φ, hc, hr, fun s => ⟨Ioc_subset_Icc_self (hφ s).1, (hφ s).2⟩⟩

/-- The polar coordinates of the neck, with the logarithm of the radius, are open at its
points. -/
theorem nhds_neckAt_le {r θ : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) :
    𝓝 (neckAt H₁ H₂ r θ) ≤
      map (fun w : ℂ => neckAt H₁ H₂ (Real.exp w.re) w.im) (𝓝 ⟨Real.log r, θ⟩) := by
  set w₀ : ℂ := ⟨Real.log r, θ⟩
  have hr0 : 0 < r := by linarith [hr.1]
  have hg : (fun w : ℂ => neckAt H₁ H₂ (Real.exp w.re) w.im) =
      (left H₁ H₂ ∘ H₁.endChart.symm) ∘ Complex.exp := funext fun w => by
    simp only [Function.comp_apply, neckAt, Complex.ofReal_exp, ← Complex.exp_add,
      Complex.re_add_im]
  have hexp : Complex.exp w₀ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    conv_rhs => rw [← Real.exp_log hr0, Complex.ofReal_exp, ← Complex.exp_add]
    exact congrArg _ (Complex.re_add_im w₀).symm
  have hz : Complex.exp w₀ ∈ H₁.endChart.target := mem_endChart_target H₁ (by
    rw [hexp, norm_polar hr0.le]; exact hr.2)
  have hsrc : H₁.endChart.symm (Complex.exp w₀) ∈ (left H₁ H₂).source :=
    hexp ▸ neckAt_mem H₁ H₂ hr
  rw [neckAt, ← hexp, ← (left H₁ H₂).map_nhds_eq hsrc, ← H₁.endChart.symm.map_nhds_eq hz,
    Filter.map_map, hg, ← Filter.map_map]
  exact Filter.map_mono (Complex.isOpenMap_exp.nhds_le w₀)

/-- Outside the discs of radius `1/2` the two pieces are disjoint. -/
theorem left_ne_right_of_notMem {x : H₁.Surface} (hx : x ∉ H₁.endChart.symm '' ball 0 (1 / 2))
    {y : H₂.Surface} (hy : y ∉ H₂.endChart.symm '' ball 0 (1 / 2)) :
    left H₁ H₂ x ≠ right H₁ H₂ y := fun he => by
  obtain ⟨z, h1, h2, rfl, rfl⟩ :=
    (left_eq_right_iff H₁ H₂ (mem_piece H₁ H₂ hx) (mem_piece' H₁ H₂ hy)).1 he
  rcases lt_or_ge ‖z‖ (1 / 2) with hz | hz
  · exact hx ⟨z, mem_ball_zero_iff.2 hz, rfl⟩
  · refine hy ⟨_, mem_ball_zero_iff.2 ?_, rfl⟩
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, div_lt_iff₀ (by positivity)]
    linarith

variable {f : GluedSurface H₁ H₂ → ℤ}
  (hf : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
    ∀ p' ∈ connectedComponentIn
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p)

/-- The sectors of the neck are off the curves. -/
theorem neckAt_notMem {r θ : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) {j : Fin (4 * k + 1)}
    (hθ : InSector (neckAngle H₁ H₂ · r) j θ) :
    neckAt H₁ H₂ r θ ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂) := by
  have hn : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z) (s φ : ℝ)
      (i : Fin (4 * m + 1)), s ∈ Ico (1 / 2 : ℝ) 1 → InSector H.angle i φ →
      chartPolar H s φ ∉ H.endChart.symm '' ball 0 (1 / 2) ∧
        chartPolar H s φ ∉ H.alphaSet ∪ H.betaSet := fun H s φ i hs hφ =>
    ⟨fun h => ((chartPolar_mem_ball_iff H ⟨by linarith [hs.1], hs.2⟩ (by norm_num)).1 h).not_ge hs.1,
      (apply_inSector H (n := fun _ => 0) (fun _ _ _ _ => rfl) ⟨by linarith [hs.1], hs.2⟩ hφ).1⟩
  rcases le_or_gt (1 / 2) r with h | h
  · obtain ⟨h1, h2⟩ := hn H₁ r θ j ⟨h, hr.2⟩ ((inSector_neck_left H₁ H₂ (by linarith)).1 hθ)
    exact fun h' => h2 (h'.imp ((isPieceOf_left H₁ H₂).mem_lower _ h1).1
      ((isPieceOf_left H₁ H₂).mem_upper _ h1).1)
  rcases le_or_gt r (1 / 8) with h' | h'
  · obtain ⟨h1, h2⟩ := hn H₂ (1 / (16 * r)) (-θ - 2 * π) j.rev
      ⟨by rw [le_div_iff₀ (by linarith [hr.1])]; linarith, (inv_radius_mem hr).2⟩
      ((inSector_neck_right H₁ H₂ (by linarith)).1 hθ)
    rw [neckAt_eq_right_polar H₁ H₂ hr θ]
    exact fun h' => h2 (h'.imp ((isPieceOf_right H₁ H₂).mem_lower _ h1).1
      ((isPieceOf_right H₁ H₂).mem_upper _ h1).1)
  rcases hθ.1.1.eq_or_lt with h0 | h0
  · have : neckAt H₁ H₂ r θ = neckAt H₁ H₂ r 0 := by
      simp [neckAt, ← h0, Complex.exp_neg]
    exact this ▸ neckAt_zero_notMem H₁ H₂ hr
  rintro (hL | hU)
  · exact neckAt_notMem_lower H₁ H₂ ⟨h', h.le⟩ ⟨h0, hθ.1.2⟩ (fun q => by
      rcases lt_or_ge (q : ℕ) j with h'' | h''
      exacts [((hθ.2 q).1 h'').ne, ((hθ.2 q).2 h'').ne']) hL
  · obtain ⟨i, hi⟩ := mem_iUnion.1 ((left_mem_upper_iff H₁ H₂ (neckAt_mem H₁ H₂ hr)).1 hU)
    exact disjoint_left.1 (H₁.circle_spec.1 i).2 hi (H₁.endChart.map_target
      (mem_endChart_target H₁ ((norm_neckAt (by linarith [hr.1])).trans_lt hr.2)))

include hf

/-- **The value in a sector of the neck** is that of the first piece in that sector. -/
theorem apply_neck {r θ : ℝ} (hr : r ∈ Ioo (1 / 16 : ℝ) 1) {j : Fin (4 * k + 1)}
    (hθ : InSector (neckAngle H₁ H₂ · r) j θ) :
    f (neckAt H₁ H₂ r θ) = pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) := by
  obtain ⟨φ, hc, rfl, hφ⟩ := exists_sector_path H₁ H₂ hθ
  have hsub : ∀ s ∈ uIcc r (1 / 2), s ∈ Ioo (1 / 16 : ℝ) 1 := fun s hs =>
    ⟨(lt_min hr.1 (by norm_num)).trans_le hs.1, hs.2.trans_lt (max_lt hr.2 (by norm_num))⟩
  have hoff : (fun s => neckAt H₁ H₂ s (φ s)) '' uIcc r (1 / 2) ⊆
      (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ := by
    rintro _ ⟨s, hs, rfl⟩
    exact neckAt_notMem H₁ H₂ (hsub s hs) (hφ s)
  rw [hf _ (hoff ⟨1 / 2, right_mem_uIcc, rfl⟩) _
    ((isPreconnected_uIcc.image _ ((continuousOn_neckAt H₁ H₂ hc).mono hsub)).subset_connectedComponentIn
      ⟨1 / 2, right_mem_uIcc, rfl⟩ hoff ⟨r, left_mem_uIcc, rfl⟩)]
  have h1 := apply_inSector H₁ ((isPieceOf_left H₁ H₂).pieceDomain_eq_on_regions hf)
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
    ((inSector_neck_left H₁ H₂ (by norm_num)).1 (hφ (1 / 2)))
  rw [← h1.2, pieceDomain_of_notMem h1.1 (halfPoint_notMem H₁ _)]
  rfl

/-- **The pieces match** in the sectors at the punctures. -/
theorem pieceDomain_sectorPoint_rev (j : Fin (4 * k + 1)) :
    pieceDomain H₂ (right H₁ H₂) f (H₂.sectorPoint j.rev) =
      pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint j) := by
  obtain ⟨θ, -, hθ, -⟩ := exists_inSector_sectorPoint H₁ j
  obtain ⟨φ, -, -, hφ⟩ := exists_sector_path H₁ H₂ (r := 1 / 2)
    ((inSector_neck_left H₁ H₂ (by norm_num)).2 hθ)
  have h8 : (1 / 8 : ℝ) ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 := apply_inSector H₂ ((isPieceOf_right H₁ H₂).pieceDomain_eq_on_regions hf)
    (r := 1 / 2) ⟨by norm_num, by norm_num⟩
    ((inSector_neck_right H₁ H₂ (by norm_num)).1 (hφ (1 / 8)))
  rw [← h2.2, pieceDomain_of_notMem h2.1 (halfPoint_notMem H₂ _),
    ← apply_neck H₁ H₂ hf h8 (hφ (1 / 8)), neckAt_eq_right_polar H₁ H₂ h8]
  norm_num [chartPolar]

/-- With the value zero at the basepoint the pieces vanish in the directions of the basepoints. -/
theorem pieceDomain_baseRay (hw : f (gluedBasepoint H₁ H₂) = 0) :
    (∀ a ∈ H₁.baseRay, pieceDomain H₁ (left H₁ H₂) f a = 0) ∧
      ∀ a ∈ H₂.baseRay, pieceDomain H₂ (right H₁ H₂) f a = 0 := by
  have h0 : pieceDomain H₁ (left H₁ H₂) f (H₁.sectorPoint 0) = 0 := by
    rw [← hw]
    exact (apply_neck H₁ H₂ hf (r := 1 / 4) ⟨by norm_num, by norm_num⟩ (θ := 0)
      ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, fun q =>
        ⟨fun h => absurd h (by simp), fun _ => (neckAngle_mem H₁ H₂ q _).2⟩⟩).symm
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · rw [apply_baseRay H₁ ((isPieceOf_left H₁ H₂).pieceDomain_eq_on_regions hf) ha, h0]
  · rw [apply_baseRay H₂ ((isPieceOf_right H₁ H₂).pieceDomain_eq_on_regions hf) ha,
      ← apply_sectorPoint_last H₂ ((isPieceOf_right H₁ H₂).pieceDomain_eq_on_regions hf),
      show Fin.last (4 * k) = (0 : Fin (4 * k + 1)).rev from Fin.rev_zero _ |>.symm,
      pieceDomain_sectorPoint_rev H₁ H₂ hf, h0]

omit hf in
/-- A point off the curves is in a piece or in a sector of the neck. -/
theorem exists_piece_or_neck {p : GluedSurface H₁ H₂}
    (hp : p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂)) :
    (∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 2),
        x ∉ H₁.alphaSet ∪ H₁.betaSet ∧ left H₁ H₂ x = p) ∨
      (∃ y ∉ H₂.endChart.symm '' ball 0 (1 / 2),
        y ∉ H₂.alphaSet ∪ H₂.betaSet ∧ right H₁ H₂ y = p) ∨
      ∃ r ∈ Ioo (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0, ∃ j,
        InSector (neckAngle H₁ H₂ · r) j θ ∧ neckAt H₁ H₂ r θ = p := by
  rcases exists_outer_or_neck H₁ H₂ p with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
  · exact .inl ⟨x, hx, fun h => hp (h.imp ((isPieceOf_left H₁ H₂).mem_lower x hx).2
      ((isPieceOf_left H₁ H₂).mem_upper x hx).2), rfl⟩
  · exact .inr (.inl ⟨y, hy, fun h => hp (h.imp ((isPieceOf_right H₁ H₂).mem_lower y hy).2
      ((isPieceOf_right H₁ H₂).mem_upper y hy).2), rfl⟩)
  · obtain ⟨j, hj⟩ := exists_inSector (neckAngle_strictAnti H₁ H₂ r) (Ioc_subset_Icc_self hθ)
      fun q hq => hp (.inl (mem_iUnion.2 ⟨.inr (W.reverse.matching q),
        (range_gluedArcCircle H₁ H₂ _).symm ▸ (Or.inr ⟨q, rfl, r, Ioo_subset_Icc_self hr, hq ▸ rfl⟩ :
          neckAt H₁ H₂ r θ ∈ gluedArc H₁ H₂ _)⟩))
    exact .inr (.inr ⟨r, hr, θ, hθ, j, hj, rfl⟩)

/-- **The pieces determine the function** off the curves. -/
theorem eqOn_of_pieces {g : GluedSurface H₁ H₂ → ℤ}
    (hg : ∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
      ∀ p' ∈ connectedComponentIn
        (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, g p' = g p)
    (h₁ : pieceDomain H₁ (left H₁ H₂) f = pieceDomain H₁ (left H₁ H₂) g)
    (h₂ : pieceDomain H₂ (right H₁ H₂) f = pieceDomain H₂ (right H₁ H₂) g) :
    EqOn f g (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ := by
  intro p hp
  rcases exists_piece_or_neck H₁ H₂ hp with
    ⟨x, hx, hx', rfl⟩ | ⟨y, hy, hy', rfl⟩ | ⟨r, hr, θ, -, j, hj, rfl⟩
  · rw [← pieceDomain_of_notMem (f := f) hx' hx, h₁, pieceDomain_of_notMem hx' hx]
  · rw [← pieceDomain_of_notMem (f := f) hy' hy, h₂, pieceDomain_of_notMem hy' hy]
  · have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [apply_neck H₁ H₂ hf hr' hj, h₁, apply_neck H₁ H₂ hg hr' hj]

/-- A relation between the points and the values of two matching functions: a point of a piece
has the value there, a point of a sector of the neck that of the sector. -/
def IsGluedValue (n₁ : H₁.Surface → ℤ) (n₂ : H₂.Surface → ℤ) (p : GluedSurface H₁ H₂) (v : ℤ) :
    Prop :=
  (∃ x ∉ H₁.endChart.symm '' ball 0 (1 / 2),
      x ∉ H₁.alphaSet ∪ H₁.betaSet ∧ left H₁ H₂ x = p ∧ v = n₁ x) ∨
    (∃ y ∉ H₂.endChart.symm '' ball 0 (1 / 2),
      y ∉ H₂.alphaSet ∪ H₂.betaSet ∧ right H₁ H₂ y = p ∧ v = n₂ y) ∨
    ∃ r ∈ Ioo (1 / 16 : ℝ) 1, ∃ θ j, InSector (neckAngle H₁ H₂ · r) j θ ∧
      neckAt H₁ H₂ r θ = p ∧ v = n₁ (H₁.sectorPoint j)

section

variable {n₁ : H₁.Surface → ℤ} {n₂ : H₂.Surface → ℤ}
  (hn₁ : ∀ a ∉ H₁.alphaSet ∪ H₁.betaSet,
    ∀ b ∈ connectedComponentIn (H₁.alphaSet ∪ H₁.betaSet)ᶜ a, n₁ b = n₁ a)
  (hn₂ : ∀ a ∉ H₂.alphaSet ∪ H₂.betaSet,
    ∀ b ∈ connectedComponentIn (H₂.alphaSet ∪ H₂.betaSet)ᶜ a, n₂ b = n₂ a)
  (hm : ∀ j, n₁ (H₁.sectorPoint j) = n₂ (H₂.sectorPoint j.rev))

omit hf
include hn₁ hn₂ hm

/-- The value at a point is unique. -/
theorem IsGluedValue.eq {p : GluedSurface H₁ H₂} {v v' : ℤ}
    (h : IsGluedValue H₁ H₂ n₁ n₂ p v) (h' : IsGluedValue H₁ H₂ n₁ n₂ p v') : v = v' := by
  -- a point of a piece against a point of the neck
  have hL : ∀ x ∉ H₁.endChart.symm '' ball 0 (1 / 2), ∀ r ∈ Ioo (1 / 16 : ℝ) 1, ∀ θ j,
      InSector (neckAngle H₁ H₂ · r) j θ → left H₁ H₂ x = neckAt H₁ H₂ r θ →
      n₁ x = n₁ (H₁.sectorPoint j) := fun x hx r hr θ j hj he => by
    obtain rfl : x = chartPolar H₁ r θ :=
      (left H₁ H₂).injOn (mem_piece H₁ H₂ hx) (neckAt_mem H₁ H₂ hr) he
    have h2 : 1 / 2 ≤ r := not_lt.1 fun h => hx
      ((chartPolar_mem_ball_iff H₁ ⟨by linarith [hr.1], hr.2⟩ (by norm_num)).2 h)
    exact (apply_inSector H₁ hn₁ ⟨by linarith, hr.2⟩
      ((inSector_neck_left H₁ H₂ (by linarith)).1 hj)).2
  have hR : ∀ y ∉ H₂.endChart.symm '' ball 0 (1 / 2), ∀ r ∈ Ioo (1 / 16 : ℝ) 1, ∀ θ j,
      InSector (neckAngle H₁ H₂ · r) j θ → right H₁ H₂ y = neckAt H₁ H₂ r θ →
      n₂ y = n₁ (H₁.sectorPoint j) := fun y hy r hr θ j hj he => by
    have hs : chartPolar H₂ (1 / (16 * r)) (-θ - 2 * π) ∈ (right H₁ H₂).source := by
      have hn := norm_polar (θ := -θ - 2 * π) (show 0 ≤ 1 / (16 * r) by
        linarith [(inv_radius_mem hr).1])
      rw [right_source, chartPolar, symm_notMem_disc_iff H₂
        (mem_ball_zero_iff.2 (hn.trans_lt (inv_radius_mem hr).2)), hn]
      exact (inv_radius_mem hr).1
    rw [neckAt_eq_right_polar H₁ H₂ hr θ] at he
    obtain rfl := (right H₁ H₂).injOn (mem_piece' H₁ H₂ hy) hs he
    have h2 : 1 / 2 ≤ 1 / (16 * r) := not_lt.1 fun h => hy
      ((chartPolar_mem_ball_iff H₂ ⟨by linarith [(inv_radius_mem hr).1], (inv_radius_mem hr).2⟩
        (by norm_num)).2 h)
    have h8 : r ≤ 1 / 8 := by
      rw [le_div_iff₀ (by linarith [hr.1])] at h2
      linarith
    rw [hm]
    exact (apply_inSector H₂ hn₂ ⟨by linarith [(inv_radius_mem hr).1], (inv_radius_mem hr).2⟩
      ((inSector_neck_right H₁ H₂ (by linarith)).1 hj)).2
  rcases h with ⟨x, hx, -, he, rfl⟩ | ⟨y, hy, -, he, rfl⟩ | ⟨r, hr, θ, j, hj, he, rfl⟩ <;>
    rcases h' with ⟨x', hx', -, he', rfl⟩ | ⟨y', hy', -, he', rfl⟩ |
      ⟨r', hr', θ', j', hj', he', rfl⟩
  · rw [(left H₁ H₂).injOn (mem_piece H₁ H₂ hx) (mem_piece H₁ H₂ hx') (he.trans he'.symm)]
  · exact absurd (he.trans he'.symm) (left_ne_right_of_notMem H₁ H₂ hx hy')
  · exact hL x hx r' hr' θ' j' hj' (he.trans he'.symm)
  · exact absurd (he'.trans he.symm) (left_ne_right_of_notMem H₁ H₂ hx' hy)
  · rw [(right H₁ H₂).injOn (mem_piece' H₁ H₂ hy) (mem_piece' H₁ H₂ hy') (he.trans he'.symm)]
  · exact hR y hy r' hr' θ' j' hj' (he.trans he'.symm)
  · exact (hL x' hx' r hr θ j hj (he'.trans he.symm)).symm
  · exact (hR y' hy' r hr θ j hj (he'.trans he.symm)).symm
  · have heq := (left H₁ H₂).injOn (neckAt_mem H₁ H₂ hr) (neckAt_mem H₁ H₂ hr')
      (he.trans he'.symm)
    obtain ⟨rfl, hexp⟩ := (chartPolar_eq_iff H₁ ⟨by linarith [hr.1], hr.2⟩
      ⟨by linarith [hr'.1], hr'.2⟩).1 heq
    have hπ : 0 < 2 * π := by positivity
    -- an angle at an end of the interval is in the first or the last sector
    have hend : ∀ φ i, InSector (neckAngle H₁ H₂ · r) i φ → (φ = 0 ∨ φ = -(2 * π)) →
        n₁ (H₁.sectorPoint i) = n₁ (H₁.sectorPoint 0) := by
      rintro φ i hi (rfl | rfl)
      · rw [hi.eq (j := 0) ⟨⟨by linarith, le_rfl⟩, fun q =>
          ⟨fun h => absurd h (by simp), fun _ => (neckAngle_mem H₁ H₂ q r).2⟩⟩]
      · rw [hi.eq (j := Fin.last _) ⟨⟨le_rfl, by linarith⟩, fun q =>
          ⟨fun _ => (neckAngle_mem H₁ H₂ q r).1, fun h => absurd h (by simp)⟩⟩,
          apply_sectorPoint_last H₁ hn₁]
    by_cases hθ : (θ = 0 ∨ θ = -(2 * π)) ∧ (θ' = 0 ∨ θ' = -(2 * π))
    · rw [hend θ j hj hθ.1, hend θ' j' hj' hθ.2]
    · obtain rfl : θ = θ' := by
        obtain ⟨m, hm'⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp
        have hm2 : θ = θ' + m * (2 * π) := by
          have := congrArg Complex.im hm'
          simpa using this
        rcases lt_trichotomy m 0 with hneg | rfl | hpos
        · have : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
          exact absurd ⟨Or.inr (by nlinarith [hj.1.1, hj'.1.2]),
            Or.inl (by nlinarith [hj.1.1, hj'.1.2])⟩ hθ
        · simpa using hm2
        · have : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
          exact absurd ⟨Or.inl (by nlinarith [hj.1.2, hj'.1.1]),
            Or.inr (by nlinarith [hj.1.2, hj'.1.1])⟩ hθ
      rw [hj.eq hj']

/-- Near a point off the curves the value is one. -/
theorem IsGluedValue.eventually {p : GluedSurface H₁ H₂} {v : ℤ}
    (hp : p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))
    (h : IsGluedValue H₁ H₂ n₁ n₂ p v) :
    ∀ᶠ q in 𝓝 p, IsGluedValue H₁ H₂ n₁ n₂ q v := by
  -- every point is of one of three open kinds
  suffices ∃ w, IsGluedValue H₁ H₂ n₁ n₂ p w ∧ ∀ᶠ q in 𝓝 p, IsGluedValue H₁ H₂ n₁ n₂ q w by
    obtain ⟨w, hw, hev⟩ := this
    rwa [IsGluedValue.eq H₁ H₂ hn₁ hn₂ hm h hw]
  have hneck : ∀ r ∈ Ioo (1 / 16 : ℝ) 1, ∀ θ ∈ Ioc (-(2 * π)) 0, ∀ j,
      InSector (neckAngle H₁ H₂ · r) j θ → ∀ᶠ q in 𝓝 (neckAt H₁ H₂ r θ),
        IsGluedValue H₁ H₂ n₁ n₂ q (n₁ (H₁.sectorPoint j)) := by
    intro r hr θ hθ j hj
    set g : ℂ → GluedSurface H₁ H₂ := fun w => neckAt H₁ H₂ (Real.exp w.re) w.im
    set w₀ : ℂ := ⟨Real.log r, θ⟩
    have hw₀ : Real.exp w₀.re = r := Real.exp_log (by linarith [hr.1])
    refine nhds_neckAt_le H₁ H₂ hr ?_
    rw [Filter.mem_map]
    have hr' : ∀ᶠ w : ℂ in 𝓝 w₀, Real.exp w.re ∈ Ioo (1 / 16 : ℝ) 1 :=
      (Real.continuous_exp.comp Complex.continuous_re).continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (by simpa [hw₀] using hr))
    have hN : ∀ q, Continuous fun w : ℂ => neckAngle H₁ H₂ q (Real.exp w.re) := fun q =>
      (contDiff_neckAngle H₁ H₂ q).continuous.comp (Real.continuous_exp.comp Complex.continuous_re)
    have hq : ∀ᶠ w : ℂ in 𝓝 w₀, ∀ q : Fin (4 * k),
        ((q : ℕ) < j → w.im < neckAngle H₁ H₂ q (Real.exp w.re)) ∧
          ((j : ℕ) ≤ q → neckAngle H₁ H₂ q (Real.exp w.re) < w.im) := by
      refine eventually_all.2 fun q => ?_
      rcases lt_or_ge (q : ℕ) j with h' | h'
      · filter_upwards [ContinuousAt.eventually_lt Complex.continuous_im.continuousAt
          (hN q).continuousAt (by rw [hw₀]; exact (hj.2 q).1 h')] with w hw
        exact ⟨fun _ => hw, fun h => absurd h h'.not_ge⟩
      · filter_upwards [ContinuousAt.eventually_lt (hN q).continuousAt
          Complex.continuous_im.continuousAt (by rw [hw₀]; exact (hj.2 q).2 h')] with w hw
        exact ⟨fun h => absurd h h'.not_gt, fun _ => hw⟩
    have hlow : ∀ᶠ w : ℂ in 𝓝 w₀, w.im ∈ Ioo (-(2 * π)) (2 * π + θ) :=
      Complex.continuous_im.continuousAt.preimage_mem_nhds
        (isOpen_Ioo.mem_nhds (show θ ∈ Ioo (-(2 * π)) (2 * π + θ) from
          ⟨hθ.1, by linarith [Real.pi_pos]⟩))
    rcases hθ.2.eq_or_lt with hz | hneg
    · have hN' : ∀ᶠ w : ℂ in 𝓝 w₀, ∀ q : Fin (4 * k),
          w.im - 2 * π < neckAngle H₁ H₂ q (Real.exp w.re) :=
        eventually_all.2 fun q => ContinuousAt.eventually_lt
          (Complex.continuous_im.continuousAt.sub continuousAt_const) (hN q).continuousAt
          (by rw [hw₀]; show θ - 2 * π < _; linarith [(neckAngle_mem H₁ H₂ q r).1])
      filter_upwards [hr', hq, hlow, hN'] with w h1 h2 h3 h4
      rcases le_or_gt w.im 0 with h | h
      · exact .inr (.inr ⟨_, h1, _, j, ⟨⟨h3.1.le, h⟩, h2⟩, rfl, rfl⟩)
      · refine .inr (.inr ⟨_, h1, w.im - 2 * π, Fin.last _,
          ⟨⟨by linarith, by linarith [h3.2]⟩,
            fun q => ⟨fun _ => h4 q, fun h' => absurd h' (by simp)⟩⟩, ?_, ?_⟩)
        · simp [neckAt, sub_mul, Complex.exp_sub]
        · rw [hj.eq (j := 0) ⟨hj.1, fun q => ⟨fun h => absurd h (by simp), fun _ =>
            hz ▸ (neckAngle_mem H₁ H₂ q r).2⟩⟩, apply_sectorPoint_last H₁ hn₁]
    · have hneg' : ∀ᶠ w : ℂ in 𝓝 w₀, w.im < 0 :=
        Complex.continuous_im.continuousAt.preimage_mem_nhds
          (isOpen_Iio.mem_nhds (show θ ∈ Iio 0 from hneg))
      filter_upwards [hr', hq, hlow, hneg'] with w h1 h2 h3 h4
      exact .inr (.inr ⟨_, h1, _, j, ⟨⟨h3.1.le, h4.le⟩, h2⟩, rfl, rfl⟩)
  have hpiece : ∀ {m : ℕ} {Z : PointedMatchedCircle m} (H : AnalyticBorderedDiagram Z)
      (e : OpenPartialHomeomorph H.Surface (GluedSurface H₁ H₂)) (n : H.Surface → ℤ),
      (∀ a ∉ H.alphaSet ∪ H.betaSet, ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a,
        n b = n a) → ∀ x ∉ H.endChart.symm '' closedBall 0 (1 / 2), x ∈ e.source →
      x ∉ H.alphaSet ∪ H.betaSet → ∀ᶠ q in 𝓝 (e x), ∃ z ∉ H.endChart.symm '' ball 0 (1 / 2),
        z ∉ H.alphaSet ∪ H.betaSet ∧ e z = q ∧ n x = n z := by
    intro m Z H e n hn x hx hxe hxc
    rw [← e.map_nhds_eq hxe, eventually_map]
    filter_upwards [(isClosed_disc H).isOpen_compl.mem_nhds hx,
      (isOpen_region H x).mem_nhds (mem_connectedComponentIn hxc)] with z hz hz'
    exact ⟨z, fun h => hz (image_mono ball_subset_closedBall h),
      connectedComponentIn_subset _ _ hz', rfl, (hn x hxc z hz').symm⟩
  -- a point on the circle of radius `1/2` of a piece is in the neck
  have hcase : (∃ x ∉ H₁.endChart.symm '' closedBall 0 (1 / 2),
        x ∉ H₁.alphaSet ∪ H₁.betaSet ∧ left H₁ H₂ x = p) ∨
      (∃ y ∉ H₂.endChart.symm '' closedBall 0 (1 / 2),
        y ∉ H₂.alphaSet ∪ H₂.betaSet ∧ right H₁ H₂ y = p) ∨
      ∃ r ∈ Icc (1 / 8 : ℝ) (1 / 2), ∃ θ ∈ Ioc (-(2 * π)) 0, neckAt H₁ H₂ r θ = p := by
    rcases exists_piece_or_neck H₁ H₂ hp with
      ⟨x, hx, hx', he⟩ | ⟨y, hy, hy', he⟩ | ⟨r, hr, θ, hθ, -, -, he⟩
    · by_cases hK : x ∈ H₁.endChart.symm '' closedBall 0 (1 / 2)
      · obtain ⟨z, hz, rfl⟩ := hK
        have hn : ‖z‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hz)
          (not_lt.1 fun h => hx ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
        obtain ⟨θ, hθ, hθe⟩ := exists_neck_angle H₁ H₂ ‖z‖ (Complex.arg z)
        exact .inr (.inr ⟨‖z‖, by rw [hn]; norm_num, θ, hθ, by
          rw [hθe, neckAt, Complex.norm_mul_exp_arg_mul_I, he]⟩)
      · exact .inl ⟨x, hK, hx', he⟩
    · by_cases hK : y ∈ H₂.endChart.symm '' closedBall 0 (1 / 2)
      · obtain ⟨z, hz, rfl⟩ := hK
        have hn : ‖z‖ = 1 / 2 := le_antisymm (mem_closedBall_zero_iff.1 hz)
          (not_lt.1 fun h => hy ⟨z, mem_ball_zero_iff.2 h, rfl⟩)
        obtain ⟨θ, hθ, hθe⟩ := exists_neck_angle H₁ H₂ (1 / 8) (-Complex.arg z - 2 * π)
        refine .inr (.inr ⟨1 / 8, by norm_num, θ, hθ, ?_⟩)
        rw [hθe, neckAt_eq_right_polar H₁ H₂ ⟨by norm_num, by norm_num⟩, chartPolar,
          show (1 / (16 * (1 / 8)) : ℝ) = ‖z‖ by rw [hn]; norm_num, neg_sub, sub_neg_eq_add,
          show 2 * π + Complex.arg z - 2 * π = Complex.arg z by ring,
          Complex.norm_mul_exp_arg_mul_I, he]
      · exact .inr (.inl ⟨y, hK, hy', he⟩)
    · exact .inr (.inr ⟨r, Ioo_subset_Icc_self hr, θ, hθ, he⟩)
  rcases hcase with ⟨x, hx, hx', rfl⟩ | ⟨y, hy, hy', rfl⟩ | ⟨r, hr, θ, hθ, rfl⟩
  · have hd : x ∉ H₁.endChart.symm '' ball 0 (1 / 2) := fun h =>
      hx (image_mono ball_subset_closedBall h)
    exact ⟨n₁ x, .inl ⟨x, hd, hx', rfl, rfl⟩,
      (hpiece H₁ _ n₁ hn₁ x hx (mem_piece H₁ H₂ hd) hx').mono fun q hq => .inl hq⟩
  · have hd : y ∉ H₂.endChart.symm '' ball 0 (1 / 2) := fun h =>
      hy (image_mono ball_subset_closedBall h)
    exact ⟨n₂ y, .inr (.inl ⟨y, hd, hy', rfl, rfl⟩),
      (hpiece H₂ _ n₂ hn₂ y hy (mem_piece' H₁ H₂ hd) hy').mono fun q hq => .inr (.inl hq)⟩
  · have hr' : r ∈ Ioo (1 / 16 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨j, hj⟩ := exists_inSector (neckAngle_strictAnti H₁ H₂ r) (Ioc_subset_Icc_self hθ)
      fun q hq => hp (.inl (mem_iUnion.2 ⟨.inr (W.reverse.matching q),
        (range_gluedArcCircle H₁ H₂ _).symm ▸ (Or.inr ⟨q, rfl, r, hr, hq ▸ rfl⟩ :
          neckAt H₁ H₂ r θ ∈ gluedArc H₁ H₂ _)⟩))
    exact ⟨_, .inr (.inr ⟨r, hr', θ, j, hj, rfl, rfl⟩), hneck r hr' θ hθ j hj⟩

/-- **Two matching functions glue** to one on the regions of the glued diagram. -/
theorem exists_glued_domain (hc₁ : ∀ a ∈ H₁.alphaSet ∪ H₁.betaSet, n₁ a = 0)
    (hc₂ : ∀ a ∈ H₂.alphaSet ∪ H₂.betaSet, n₂ a = 0) :
    ∃ f : GluedSurface H₁ H₂ → ℤ,
      (∀ p ∈ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂), f p = 0) ∧
      (∀ p ∉ circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂),
        ∀ p' ∈ connectedComponentIn
          (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ p, f p' = f p) ∧
      pieceDomain H₁ (left H₁ H₂) f = n₁ ∧ pieceDomain H₂ (right H₁ H₂) f = n₂ := by
  classical
  set O := (circleSet (lowerCircle H₁ H₂) ∪ circleSet (upperCircle H₁ H₂))ᶜ with hO
  have hex : ∀ p ∈ O, ∃ v, IsGluedValue H₁ H₂ n₁ n₂ p v := fun p hp => by
    rcases exists_piece_or_neck H₁ H₂ hp with
      ⟨x, hx, hx', he⟩ | ⟨y, hy, hy', he⟩ | ⟨r, hr, θ, -, j, hj, he⟩
    exacts [⟨_, .inl ⟨x, hx, hx', he, rfl⟩⟩, ⟨_, .inr (.inl ⟨y, hy, hy', he, rfl⟩)⟩,
      ⟨_, .inr (.inr ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, θ, j, hj, he, rfl⟩)⟩]
  choose V hV using hex
  set f : GluedSurface H₁ H₂ → ℤ := fun p => if h : p ∈ O then V p h else 0 with hf
  have hfv : ∀ p (h : p ∈ O) v, IsGluedValue H₁ H₂ n₁ n₂ p v → f p = v := fun p h v hv => by
    rw [hf]
    simp only [dif_pos h]
    exact IsGluedValue.eq H₁ H₂ hn₁ hn₂ hm (hV p h) hv
  have hcont : ContinuousOn f O := fun p hp => by
    have hev := IsGluedValue.eventually H₁ H₂ hn₁ hn₂ hm hp (hV p hp)
    refine (continuousWithinAt_const (b := f p)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with q hq hqO
    rw [hfv q hqO _ hq, hfv p hp _ (hV p hp)]
  refine ⟨f, fun p hp => dif_neg fun h => h hp, fun p hp p' hp' =>
    isPreconnected_connectedComponentIn.constant (hcont.mono (connectedComponentIn_subset _ _))
      hp' (mem_connectedComponentIn hp), ?_, ?_⟩
  · funext a
    by_cases ha : a ∈ H₁.alphaSet ∪ H₁.betaSet
    · rw [pieceDomain_eq_zero ha, hc₁ a ha]
    have hne : a ≠ H₁.puncture := fun h => ha (h ▸ .inl (.inl (.inl rfl)))
    have hd := radialPush_notMem H₁ a hne
    have hoff := restrict_notMem H₁ (left H₁ H₂) (isPieceOf_left H₁ H₂).mem_lower
      (isPieceOf_left H₁ H₂).mem_upper ha
    have ha' : radialPush H₁ a ∉ H₁.alphaSet ∪ H₁.betaSet := fun h => hoff
      (h.imp ((isPieceOf_left H₁ H₂).mem_lower _ hd).2 ((isPieceOf_left H₁ H₂).mem_upper _ hd).2)
    rw [pieceDomain_apply ha, hfv _ hoff _ (.inl ⟨_, hd, ha', rfl, rfl⟩),
      radialPush_value H₁ hn₁ ha]
  · funext a
    by_cases ha : a ∈ H₂.alphaSet ∪ H₂.betaSet
    · rw [pieceDomain_eq_zero ha, hc₂ a ha]
    have hne : a ≠ H₂.puncture := fun h => ha (h ▸ .inl (.inl (.inl rfl)))
    have hd := radialPush_notMem H₂ a hne
    have hoff := restrict_notMem H₂ (right H₁ H₂) (isPieceOf_right H₁ H₂).mem_lower
      (isPieceOf_right H₁ H₂).mem_upper ha
    have ha' : radialPush H₂ a ∉ H₂.alphaSet ∪ H₂.betaSet := fun h => hoff
      (h.imp ((isPieceOf_right H₁ H₂).mem_lower _ hd).2 ((isPieceOf_right H₁ H₂).mem_upper _ hd).2)
    rw [pieceDomain_apply ha, hfv _ hoff _ (.inr (.inl ⟨_, hd, ha', rfl, rfl⟩)),
      radialPush_value H₂ hn₂ ha]

end

end FloerTheory.BorderedPairing
