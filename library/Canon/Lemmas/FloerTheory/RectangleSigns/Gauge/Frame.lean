/-
A frame of a chart family along a rectangle that is given on the edges and in the ends.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Fill
import Canon.Lemmas.FloerTheory.RectangleSigns.Gauge.Weights
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeNear
import Canon.Lemmas.FloerAnalysis.TRI.RectangleChartFrame

/-!
# Exact frames of chart families along rectangles

A frame of a chart family along a rectangle that is constant in the ends is corrected to one that,
read through the fibre derivative, is on each edge the frame of the framed quadruple at every real
point, and at the zero section of each end the frame of the vertex rotated.  At the zero section
this is the filling of the rectangle; away from it one correction for each edge, cut off by
weights that see only the abscissa in the ends, gives the frames on the edges.

## Main results

* `FloerTheory.RectangleSigns.exists_rectangle_exact_frame`: the frame.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FloerAnalysis.IndexBridge FloerAnalysis.GLUB
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {Ta Tb Tc Td : Set X} {h : ℝ} {x y z v : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X}
  {Ψ : (ℝ × ℝ) × X → Fin d → ℂ} {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)}
  {ρ R r : ℝ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The field of an edge at a real point: the fibre derivative carries it to the frame, it is
invertible, carries `i` to the multiplication read in the family and preserves the real vectors. -/
theorem edgeField_of_isRectangleEdge {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) {i : Fin 4} {p : ℝ × ℝ}
    (hi : IsRectangleEdge h i p) {w : Fin d → ℂ} (hw : w ∈ ball (0 : Fin d → ℂ) ρ)
    (hwr : ∀ j, (w j).im = 0) :
    fibreDeriv Φ (p, w) * edgeField Φ (F.edgeFrame i) (p, w) =
        (F.edgeFrame i (Φ (p, w))).restrictScalars ℝ ∧
      IsUnit (edgeField Φ (F.edgeFrame i) (p, w)) ∧
      edgeField Φ (F.edgeFrame i) (p, w) * Gauge.mulI d =
        chartI Φ (p, w) * edgeField Φ (F.edgeFrame i) (p, w) ∧
      ∀ u, (∀ j, (edgeField Φ (F.edgeFrame i) (p, w) u j).im = 0) ↔ ∀ j, (u j).im = 0 := by
  have hp := (hi.mem H.height_pos).1
  have hinv := H.isInvertible _ (H.subset_source (mk_mem_prod hp hw))
  obtain ⟨hb, himg⟩ := (F.edgeFrame_spec i).1 _ (mem_of_isRectangleEdge H hi hw hwr)
  obtain ⟨e1, e2, e3⟩ := edgeField_spec hinv hb
  exact ⟨e1, e2, e3, fun u => edgeField_real_iff H.isOpen_source H.contMDiffOn
    (fun u hu => H.subset_source (mk_mem_prod hp hu)) hinv (mem_ball_zero_iff.1 hw) hwr
    (fun u hu hur => mem_of_isRectangleEdge H hi hu hur) hb himg u⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The vertices lie on their two subsets. -/
theorem vertices_mem (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) :
    x ∈ Ta ∩ Tb ∧ y ∈ Tb ∩ Tc ∧ z ∈ Tc ∩ Td ∧ v ∈ Ta ∩ Td := by
  have hh := H.height_pos
  have hR := H.time_nonneg
  obtain ⟨δ, hδ, hdeep⟩ := exists_deep_at (h := h) (R + 1)
  set ε := min (δ / 2) (h / 4) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : ε < δ := (min_le_left _ _).trans_lt (by linarith)
  have hεh : ε ≤ h / 4 := min_le_right _ _
  have key : ∀ j i p, IsRectangleEdge h i p → (rectangleEndCoord h j p).2 < -R →
      ![x, y, z, v] j ∈ ![Ta, Tb, Tc, Td] i := fun j i p hi hj =>
    H.zero_end (hi.mem hh).1 j hj ▸
      mem_of_isRectangleEdge H hi (mem_ball_self H.radius_pos) fun k => by simp
  have near : ∀ i t, IsRectangleEdge h i (0, t) →
      (|t| = ε → (rectangleEndCoord h 1 (0, t)).2 < -R) ∧
      (|t - h| = ε → (rectangleEndCoord h 2 (0, t)).2 < -R) := fun i t hi => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have := (hdeep _ (hi.mem hh).1).1 (by simp [Prod.norm_def]; linarith)
      simp [rectangleEndCoord]
      linarith
    · have := (hdeep _ (hi.mem hh).1).2 (by simp [Prod.norm_def, ← sub_eq_add_neg]; linarith)
      simp [rectangleEndCoord]
      linarith
  have hb : IsRectangleEdge h 1 ((0, -ε) : ℝ × ℝ) := ⟨rfl, by linarith⟩
  have hc : IsRectangleEdge h 2 ((0, ε) : ℝ × ℝ) := ⟨rfl, hε, by linarith⟩
  have hc' : IsRectangleEdge h 2 ((0, h - ε) : ℝ × ℝ) := ⟨rfl, by linarith, by linarith⟩
  have he : IsRectangleEdge h 3 ((0, h + ε) : ℝ × ℝ) := ⟨rfl, by linarith⟩
  exact ⟨⟨key 0 0 (1, -(R + 1)) rfl (by simp [rectangleEndCoord]),
      key 0 1 (0, -(R + 1)) ⟨rfl, by linarith⟩ (by simp [rectangleEndCoord])⟩,
    ⟨key 1 1 _ hb ((near 1 _ hb).1 (by rw [abs_neg, abs_of_pos hε])),
      key 1 2 _ hc ((near 2 _ hc).1 (abs_of_pos hε))⟩,
    ⟨key 2 2 _ hc' ((near 2 _ hc').2 (by rw [abs_of_neg (by linarith)]; ring)),
      key 2 3 _ he ((near 3 _ he).2 (by rw [abs_of_pos (by linarith)]; ring))⟩,
    ⟨key 3 0 (1, R + 1) rfl (by simp [rectangleEndCoord]),
      key 3 3 (0, R + 1 + h) ⟨rfl, by linarith⟩ (by simp [rectangleEndCoord]; linarith)⟩⟩

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The frames of the vertices are invertible and complex linear. -/
theorem endFrames_spec {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R) (j : Fin 4) :
    IsUnit (F.endFrames x y z v j) ∧ Commute (F.endFrames x y z v j) (Gauge.mulI d) := by
  obtain ⟨hx, hy, hz, hv⟩ := vertices_mem H
  have hc : ∀ (A : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)), Function.Bijective A →
      IsUnit (A.restrictScalars ℝ) ∧ Commute (A.restrictScalars ℝ) (Gauge.mulI d) := fun A hA =>
    ⟨ContinuousLinearMap.isUnit_iff_bijective.2 hA,
      ContinuousLinearMap.ext fun w => map_smul A Complex.I w⟩
  fin_cases j
  exacts [hc _ (F.abc.ab.bijective_β x hx.2), hc _ (F.abc.bc.bijective_β y hy.2),
    hc _ (F.acd.bc.bijective_β z hz.2), hc _ (F.acd.ac.bijective_β v hv.2)]

/-- The frame with the given values on the edges and in the ends at the zero section. -/
theorem exists_rectangle_zero_frame {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (hF : F.ExtendsLocally) (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (k : ℤ),
      R < T ∧ h + 1 ≤ T ∧ ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q q) ∧ Q q * Gauge.mulI d = chartI Φ q * Q q) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ w, Q (p, w) = Q (p', w)) ∧
      (∀ i p, IsRectangleEdge h i p → Q (p, 0) = edgeField Φ (F.edgeFrame i) (p, 0)) ∧
      ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T →
        fibreDeriv Φ (p, 0) * Q (p, 0) =
          F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j)
            (rectangleEndCoord h j p).1 := by
  have hh := H.height_pos
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr0
  have hz0 : ∀ j, ((0 : Fin d → ℂ) j).im = 0 := fun j => by simp
  have hV : ∀ {p w}, p ∈ rectangleStrip h → w ∈ closedBall (0 : Fin d → ℂ) r → (p, w) ∈ V :=
    fun hp hw => H.subset_source (mk_mem_prod hp (hball _ hw))
  have hspec := fun i p (hp : IsRectangleEdge h i p) =>
    edgeField_of_isRectangleEdge (F := F) H hp (hball 0 h0) hz0
  obtain ⟨Θ, T₀, K, hT₀, hT₀h, hΘs, hΘ, hΘT, -, -, hK, hFrK⟩ :=
    exists_rectangle_chart_frame H hr0 hr fun p hp he w hw hwr => by
      obtain ⟨i, hi⟩ := exists_isRectangleEdge hp he
      obtain ⟨-, hEu, hEi, hre⟩ := edgeField_of_isRectangleEdge (F := F) H hi (hball w hw) hwr
      exact isUnit_edgeMap_of_real hEu hEi hre
  -- deep points on the edges
  obtain ⟨δ₀, hδ₀, hdeep⟩ := exists_deep_at (h := h) T₀
  set ε := min δ₀ (min (h / 8) (1 / 8)) with hεdef
  have hε : 0 < ε := lt_min hδ₀ (lt_min (by linarith) (by norm_num))
  have hεh : ε ≤ h / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε0 : ε ≤ δ₀ := min_le_left _ _
  have hdeep0 : ∀ i t, IsRectangleEdge h i (0, t) → |t| < ε →
      (rectangleEndCoord h 1 (0, t)).2 ≤ -T₀ := fun i t hi ht => by
    have := (hdeep _ (hi.mem hh).1).1 (by simpa [Prod.norm_def, hδ₀] using ht.trans_le hε0)
    simpa [rectangleEndCoord] using this.le
  have hdeep1 : ∀ i t, IsRectangleEdge h i (0, t) → |t - h| < ε →
      (rectangleEndCoord h 2 (0, t)).2 ≤ -T₀ := fun i t hi ht => by
    have := (hdeep _ (hi.mem hh).1).2
      (by simpa [Prod.norm_def, hδ₀, ← sub_eq_add_neg] using ht.trans_le hε0)
    simpa [rectangleEndCoord] using this.le
  have hv0 : ∀ j, ∀ {i p}, IsRectangleEdge h i p → (rectangleEndCoord h j p).2 ≤ -T₀ →
      ![x, y, z, v] j ∈ ![Ta, Tb, Tc, Td] i ∧
        Φ (p, 0) = ![x, y, z, v] j := fun j i p hi hj => by
    have e := H.zero_end (hi.mem hh).1 j (by linarith)
    exact ⟨e ▸ mem_of_isRectangleEdge H hi (hball 0 h0) hz0, e⟩
  obtain ⟨hxm, hym, hzm, hvm⟩ := vertices_mem H
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, ⟨hz0', hz1⟩, hv1, hv2⟩ := F.vertex_frames hxm hym hzm hvm
  -- the paths at the zero section
  set pt : Fin 4 → ℝ → ℝ × ℝ := ![fun t => (1, t), fun t => (0, t), fun t => (0, t),
    fun t => (0, t)] with hpt
  set path : Fin 4 → ℝ → RealLinearMaps d := fun i t =>
    Ring.inverse (Θ (pt i t, 0)) * edgeField Φ (F.edgeFrame i) (pt i t, 0) with hpath
  have hpts : ∀ i, ContDiff ℝ ∞ (pt i) := fun i => by
    fin_cases i <;> exact contDiff_const.prodMk contDiff_id
  have key : ∀ i (U : Set ℝ), (∀ t ∈ U, IsRectangleEdge h i (pt i t)) →
      ContDiffOn ℝ ∞ (path i) U ∧
        ∀ t ∈ U, IsUnit (path i t) ∧ Commute (path i t) (Gauge.mulI d) := fun i U hm => by
    refine ⟨?_, fun t ht => ?_⟩
    · have hγ : ContDiffOn ℝ ∞ (fun t => (pt i t, (0 : Fin d → ℂ))) U :=
        ((hpts i).prodMk contDiff_const).contDiffOn
      have hmem : ∀ t ∈ U, (pt i t, (0 : Fin d → ℂ)) ∈ rectangleStrip h ×ˢ closedBall 0 r :=
        fun t ht => mk_mem_prod ((hm t ht).mem hh).1 h0
      have h1 : ContDiffOn ℝ ∞ (fun t => Ring.inverse (Θ (pt i t, 0))) U :=
        contDiffOn_ringInverse (hΘs.comp hγ hmem) fun t ht => (hΘ _ (hmem t ht)).1
      have h2 : ContDiffOn ℝ ∞ (fun t => edgeField Φ (F.edgeFrame i) (pt i t, 0)) U :=
        contDiffOn_edgeField H.isOpen_source H.contMDiffOn H.isInvertible
          ((F.edgeFrame_spec i).2 hF) hγ (fun t ht => hV ((hm t ht).mem hh).1 h0)
          fun t ht => mem_of_isRectangleEdge H (hm t ht) (hball 0 h0) hz0
      exact h1.mul h2
    · obtain ⟨-, hEu, hEi, -⟩ := hspec i _ (hm t ht)
      obtain ⟨hu, hi⟩ := hΘ (pt i t, 0) (mk_mem_prod ((hm t ht).mem hh).1 h0)
      exact ⟨hu.ringInverse.mul hEu, commute_inverse_mul hu hi.symm hEi.symm⟩
  have hconst : ∀ j i t, IsRectangleEdge h i (pt i t) →
      (rectangleEndCoord h j (pt i t)).2 ≤ -T₀ → path i t =
        Ring.inverse (K j) * (F.edgeFrame i (![x, y, z, v] j)).restrictScalars ℝ :=
    fun j i t hi hj => by
    obtain ⟨hE, -⟩ := hspec i _ hi
    obtain ⟨-, hΦ⟩ := hv0 j hi hj
    obtain ⟨u, hu⟩ := (hΘ (pt i t, 0) (mk_mem_prod (hi.mem hh).1 h0)).1
    have hD := isUnit_of_isInvertible (H.isInvertible _ (H.zero_mem (hi.mem hh).1))
    obtain ⟨D, hD'⟩ := hD
    simp only [hpath]
    rw [← hFrK j _ (hi.mem hh).1 hj, ← hu, ← hD', ← Units.val_mul, Ring.inverse_unit,
      Ring.inverse_unit, mul_inv_rev, Units.val_mul, mul_assoc, ← hΦ, ← hE, ← hD',
      ← mul_assoc (↑D⁻¹ : RealLinearMaps d), Units.inv_mul, one_mul]
  have hva := fun j => endFrames_spec (F := F) H j
  set α : Fin 4 → RealLinearMaps d := fun j => Ring.inverse (K j) * F.endFrames x y z v j with hα
  obtain ⟨has, hau⟩ := key 1 (Iio 0) fun t ht => ⟨rfl, ht⟩
  obtain ⟨hbs, hbu⟩ := key 2 (Ioo 0 h) fun t ht => ⟨rfl, ht⟩
  obtain ⟨hes, heu⟩ := key 3 (Ioi h) fun t ht => ⟨rfl, ht⟩
  obtain ⟨hcs, hcu⟩ := key 0 univ fun t _ => rfl
  obtain ⟨k, W₀, T₁, hWs, hW, hWe, hWend⟩ := exists_rectangle_fill (R := T₀) (ε := ε) (α := α)
    (θ := ![F.abc.ab.angle x, F.abc.bc.angle y, F.acd.bc.angle z, F.acd.ac.angle v]) hh hε
    has hbs hes (contDiffOn_univ.1 hcs) hau hbu heu (fun t => hcu t trivial)
    (fun j => ⟨(hK j).1.ringInverse.mul (hva j).1,
      (commute_inverse (hK j).2 (hK j).1).mul_left (hva j).2⟩)
    (fun t ht => ⟨by
        have hi : IsRectangleEdge h 1 (pt 1 t) := ⟨rfl, show t < 0 by linarith⟩
        rw [hconst 0 1 t hi ht, hα]
        exact congrArg _ hx0,
      by rw [hconst 0 0 t rfl ht, hα, mul_assoc]; exact congrArg _ hx1⟩)
    (fun t ht => by
      have hi : IsRectangleEdge h 2 (pt 2 t) := ⟨rfl, ht.1, show t < h by linarith [ht.2]⟩
      rw [hconst 1 2 t hi (hdeep0 2 t hi (by rw [abs_of_pos ht.1]; exact ht.2)), hα]
      exact congrArg _ hy0)
    (fun t ht => by
      have hi : IsRectangleEdge h 1 (pt 1 t) := ⟨rfl, ht.2⟩
      rw [hconst 1 1 t hi (hdeep0 1 t hi (by rw [abs_of_neg ht.2]; linarith [ht.1])), hα,
        mul_assoc]
      exact congrArg _ hy1)
    (fun t ht => by
      have hi : IsRectangleEdge h 3 (pt 3 t) := ⟨rfl, ht.1⟩
      rw [hconst 2 3 t hi (hdeep1 3 t hi (by
        rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.2])), hα]
      exact congrArg _ hz0')
    (fun t ht => by
      have hi : IsRectangleEdge h 2 (pt 2 t) := ⟨rfl, show 0 < t by linarith [ht.1], ht.2⟩
      rw [hconst 2 2 t hi (hdeep1 2 t hi (by
        rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.1])), hα, mul_assoc]
      exact congrArg _ hz1)
    (fun t ht => ⟨by
        have hi : IsRectangleEdge h 3 (pt 3 t) := ⟨rfl, show h < t by linarith⟩
        rw [hconst 3 3 t hi (neg_le_neg ht), hα]
        exact congrArg _ hv1,
      by rw [hconst 3 0 t rfl (neg_le_neg ht), hα, mul_assoc]; exact congrArg _ hv2⟩)
  -- the frame at the zero section
  set T := max (max T₀ T₁) (h + 1) with hTdef
  have hTT₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTh : h + 1 ≤ T := le_max_right _ _
  have hRT : R < T₀ := by linarith
  obtain ⟨Q₀, hQ₀⟩ : ∃ Q₀ : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d,
      ∀ q, Q₀ q = Θ q * W₀ q.1 := ⟨_, fun _ => rfl⟩
  have hQ₀u : ∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
      IsUnit (Q₀ q) ∧ Q₀ q * Gauge.mulI d = chartI Φ q * Q₀ q := fun q hq => by
    obtain ⟨hu, hi⟩ := hΘ q hq
    obtain ⟨hwu, hwi⟩ := hW q.1 hq.1
    rw [hQ₀]
    exact ⟨hu.mul hwu, by rw [mul_assoc, hwi.eq, ← mul_assoc, hi, mul_assoc]⟩
  have hQ₀s : ContDiffOn ℝ ∞ Q₀ (rectangleStrip h ×ˢ closedBall 0 r) :=
    (hΘs.mul (hWs.comp contDiffOn_fst fun q hq => hq.1)).congr fun q _ => hQ₀ q
  have hQ₀T : ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
      ∀ w, Q₀ (p, w) = Q₀ (p', w) := fun p hp p' hp' he w => by
    obtain ⟨j, h1, h2, h3⟩ := rectangleEndEquiv_iff.1 he
    simp only [hQ₀, hΘT p hp p' hp' (he.mono hTT₀) w]
    rw [hWend j p hp (by linarith), hWend j p' hp' (by linarith), h3]
  have hQ₀e : ∀ i p, IsRectangleEdge h i p →
      Q₀ (p, 0) = edgeField Φ (F.edgeFrame i) (p, 0) := fun i p hi => by
    have hm := (hi.mem hh).1
    have hW' : W₀ p = path i p.2 ∧ pt i p.2 = p := by
      obtain ⟨s, t⟩ := p
      fin_cases i <;> simp [IsRectangleEdge] at hi
      · subst hi; exact ⟨(hWe t).1, rfl⟩
      all_goals obtain ⟨rfl, ht⟩ := hi
      exacts [⟨(hWe t).2.1 ht, rfl⟩, ⟨(hWe t).2.2.1 ht, rfl⟩, ⟨(hWe t).2.2.2 ht, rfl⟩]
    rw [hQ₀, hW'.1, hpath]
    simp only [hW'.2]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hΘ (p, 0) (mk_mem_prod hm h0)).1, one_mul]
  refine ⟨Q₀, T, k, by linarith, hTh, hQ₀s, hQ₀u, hQ₀T, hQ₀e, fun j p hp hj => ?_⟩
  rw [hQ₀, ← mul_assoc, hFrK j p hp (by linarith), hWend j p hp (by linarith), hα, ← mul_assoc,
    ← mul_assoc, Ring.mul_inverse_cancel _ (hK j).1, one_mul]
  fin_cases j <;> rfl

/-- **The exact frame.** On every closed ball inside the radius there is a smooth frame of the
multiplication by `i` read in the family that depends only on the abscissa far out in each end,
is on each edge the frame of `F` at the real points and at the zero section of each end the frame
of the vertex rotated. -/
theorem exists_rectangle_exact_frame {F : FramedQuadruple (d := d) Ta Tb Tc Td}
    (hF : F.ExtendsLocally) (H : IsRectangleChart Ta Tb Tc Td h x y z v Φ Ψ V W ρ R)
    (hr0 : 0 ≤ r) (hr : r < ρ) :
    ∃ (Q : (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d) (T : ℝ) (k : ℤ),
      R < T ∧ h + 1 ≤ T ∧ ContDiffOn ℝ ∞ Q (rectangleStrip h ×ˢ closedBall 0 r) ∧
      (∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        IsUnit (Q q) ∧ Q q * Gauge.mulI d = chartI Φ q * Q q) ∧
      (∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T p p' →
        ∀ w ∈ closedBall (0 : Fin d → ℂ) r, Q (p, w) = Q (p', w)) ∧
      (∀ i p, IsRectangleEdge h i p → ∀ w ∈ closedBall (0 : Fin d → ℂ) r, (∀ j, (w j).im = 0) →
        fibreDeriv Φ (p, w) * Q (p, w) = (F.edgeFrame i (Φ (p, w))).restrictScalars ℝ) ∧
      ∀ j, ∀ p ∈ rectangleStrip h, (rectangleEndCoord h j p).2 ≤ -T →
        fibreDeriv Φ (p, 0) * Q (p, 0) =
          F.endFrames x y z v j * TR.endRotation (F.angles x y z v k j)
            (rectangleEndCoord h j p).1 := by
  have hh := H.height_pos
  have hball : ∀ w ∈ closedBall (0 : Fin d → ℂ) r, w ∈ ball (0 : Fin d → ℂ) ρ := fun w hw =>
    closedBall_subset_ball hr hw
  have h0 : (0 : Fin d → ℂ) ∈ closedBall (0 : Fin d → ℂ) r := mem_closedBall_self hr0
  have hz0 : ∀ j, ((0 : Fin d → ℂ) j).im = 0 := fun j => by simp
  obtain ⟨Q₀, T, k, hRT, hTh, hQ₀s, hQ₀u, hQ₀T, hQ₀e, hQ₀end⟩ :=
    exists_rectangle_zero_frame hF H hr0 hr
  obtain ⟨T', χ, P, hTT', hT'h, hsm, hI, hedge, hstat⟩ := exists_edge_weights hh T
  have hPm : ∀ i p, IsRectangleEdge h i (P i p) := fun i p => (hI i p).2
  set C : Fin 4 → (ℝ × ℝ) × (Fin d → ℂ) → RealLinearMaps d := fun i q =>
    Ring.inverse (Q₀ (P i q.1, χ i q.1 • Gauge.realPart d q.2)) *
      edgeField Φ (F.edgeFrame i) (P i q.1, χ i q.1 • Gauge.realPart d q.2) with hC
  have hwm : ∀ i p, ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      χ i p • Gauge.realPart d w ∈ closedBall (0 : Fin d → ℂ) r ∧
        ∀ j, ((χ i p • Gauge.realPart d w) j).im = 0 := fun i p w hw => by
    refine ⟨mem_closedBall_zero_iff.2 ((norm_smul_le _ _).trans ?_), fun j => by simp⟩
    have h1 : ‖Gauge.realPart d w‖ ≤ ‖w‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg w)).2 fun j => by
        rw [Gauge.realPart_apply, Complex.norm_real, Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm w j)
    calc ‖χ i p‖ * ‖Gauge.realPart d w‖ ≤ 1 * ‖w‖ := mul_le_mul (by
            rw [Real.norm_eq_abs, abs_of_nonneg (hI i p).1.1]; exact (hI i p).1.2) h1
          (norm_nonneg _) zero_le_one
      _ ≤ r := by rw [one_mul]; exact mem_closedBall_zero_iff.1 hw
  have hCu : ∀ i, ∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
      IsUnit (C i q) ∧ Commute (C i q) (Gauge.mulI d) := fun i q hq => by
    obtain ⟨hm, hwr⟩ := hwm i q.1 q.2 hq.2
    obtain ⟨-, hEu, hEi, -⟩ :=
      edgeField_of_isRectangleEdge (F := F) H (hPm i q.1) (hball _ hm) hwr
    obtain ⟨hu, hi⟩ := hQ₀u (P i q.1, χ i q.1 • Gauge.realPart d q.2)
      (mk_mem_prod ((hPm i q.1).mem hh).1 hm)
    exact ⟨hu.ringInverse.mul hEu, commute_inverse_mul hu hi.symm hEi.symm⟩
  have hCs : ∀ i, ContDiffOn ℝ ∞ (C i) (rectangleStrip h ×ˢ closedBall 0 r) := fun i => by
    have hγ : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
        (P i q.1, χ i q.1 • Gauge.realPart d q.2)) (rectangleStrip h ×ˢ closedBall 0 r) :=
      ((hsm i).2.comp contDiff_fst).contDiffOn.prodMk
        (((hsm i).1.comp contDiffOn_fst fun q hq => hq.1).smul
          ((Gauge.realPart d).contDiff.comp contDiff_snd).contDiffOn)
    have hmem : ∀ q ∈ rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r,
        (P i q.1, χ i q.1 • Gauge.realPart d q.2) ∈
          rectangleStrip h ×ˢ closedBall (0 : Fin d → ℂ) r := fun q hq =>
      mk_mem_prod ((hPm i q.1).mem hh).1 (hwm i q.1 q.2 hq.2).1
    have h1 : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin d → ℂ) =>
        Ring.inverse (Q₀ (P i q.1, χ i q.1 • Gauge.realPart d q.2)))
        (rectangleStrip h ×ˢ closedBall 0 r) :=
      contDiffOn_ringInverse (hQ₀s.comp hγ hmem) fun q hq => (hQ₀u _ (hmem q hq)).1
    exact h1.mul (contDiffOn_edgeField H.isOpen_source H.contMDiffOn H.isInvertible
      ((F.edgeFrame_spec i).2 hF) hγ
      (fun q hq => H.subset_source
        (mk_mem_prod (hmem q hq).1 (hball _ (hmem q hq).2)))
      fun q hq => mem_of_isRectangleEdge H (hPm i q.1) (hball _ (hmem q hq).2)
        (hwm i q.1 q.2 hq.2).2)
  have hC0 : ∀ i p w, χ i p • Gauge.realPart d w = 0 → C i (p, w) = 1 := fun i p w hw => by
    simp only [hC, hw, hQ₀e i _ (hPm i p)]
    exact Ring.inverse_mul_cancel _
      (edgeField_of_isRectangleEdge (F := F) H (hPm i p) (hball 0 h0) hz0).2.1
  have hclass : ∀ i p p', p ∈ rectangleStrip h → p' ∈ rectangleStrip h →
      RectangleEndEquiv h T p p' → ∀ w ∈ closedBall (0 : Fin d → ℂ) r,
      edgeField Φ (F.edgeFrame i) (p, w) = edgeField Φ (F.edgeFrame i) (p', w) :=
    fun i p p' hp hp' he w hw => by
      obtain ⟨e1, e2, -⟩ := H.endEquiv_static hRT hp hp' he (hball w hw)
      simp only [edgeField, e1, e2]
  -- in the ends the corrections depend only on the abscissa
  have hCT : ∀ i, ∀ p ∈ rectangleStrip h, ∀ p' ∈ rectangleStrip h, RectangleEndEquiv h T' p p' →
      ∀ w ∈ closedBall (0 : Fin d → ℂ) r, C i (p, w) = C i (p', w) := by
    intro i p hp p' hp' he w hw
    obtain ⟨hχe, hcase⟩ := hstat p hp p' hp' he i
    rcases hcase with hz | hcl
    · rw [hC0 i p w (by rw [hz, zero_smul]), hC0 i p' w (by rw [← hχe, hz, zero_smul])]
    obtain ⟨hm, -⟩ := hwm i p w hw
    simp only [hC, ← hχe]
    rw [hQ₀T _ ((hPm i _).mem hh).1 _ ((hPm i _).mem hh).1 hcl,
      hclass i _ _ ((hPm i _).mem hh).1 ((hPm i _).mem hh).1 hcl _ hm]
  refine ⟨fun q => Q₀ q * (C 0 q * C 1 q * C 2 q * C 3 q), T', k, by linarith, hT'h,
    hQ₀s.mul ((((hCs 0).mul (hCs 1)).mul (hCs 2)).mul (hCs 3)), fun q hq => ?_,
    fun p hp p' hp' he w hw => ?_, fun i p hi w hw hwr => ?_, fun j p hp hj => ?_⟩
  · obtain ⟨hu, hii⟩ := hQ₀u q hq
    have hci := (((hCu 0 q hq).2.mul_left (hCu 1 q hq).2).mul_left (hCu 2 q hq).2).mul_left
      (hCu 3 q hq).2
    exact ⟨hu.mul ((((hCu 0 q hq).1.mul (hCu 1 q hq).1).mul (hCu 2 q hq).1).mul (hCu 3 q hq).1),
      by rw [mul_assoc, hci.eq, ← mul_assoc, hii, mul_assoc]⟩
  · have e := fun i => hCT i p hp p' hp' he w hw
    simp only [hQ₀T p hp p' hp' (he.mono hTT') w, e]
  · have hre : Gauge.realPart d w = w :=
      funext fun j => Complex.ext (by simp) (by simp [hwr j])
    obtain ⟨h1, hsame, hoth⟩ := hedge i p hi
    have hm := (hi.mem hh).1
    have e : ∀ i', i' ≠ i → C i' (p, w) = 1 := fun i' hne =>
      hC0 i' p w (by rw [hoth i' hne, zero_smul])
    have hCi : C i (p, w) = Ring.inverse (Q₀ (p, w)) * edgeField Φ (F.edgeFrame i) (p, w) := by
      simp only [hC, h1, one_smul, hre]
      rcases hsame with e' | e'
      · rw [e']
      · rw [hQ₀T _ ((hPm i p).mem hh).1 _ hm e', hclass i _ _ ((hPm i p).mem hh).1 hm e' w hw]
    have hprod : C 0 (p, w) * C 1 (p, w) * C 2 (p, w) * C 3 (p, w) = C i (p, w) := by
      fin_cases i <;> simp [e 0, e 1, e 2, e 3]
    show fibreDeriv Φ (p, w) *
      (Q₀ (p, w) * (C 0 (p, w) * C 1 (p, w) * C 2 (p, w) * C 3 (p, w))) = _
    rw [hprod, hCi, ← mul_assoc (Q₀ (p, w)),
      Ring.mul_inverse_cancel _ (hQ₀u (p, w) (mk_mem_prod hm hw)).1, one_mul]
    exact (edgeField_of_isRectangleEdge (F := F) H hi (hball w hw) hwr).1
  · have e : ∀ i, C i (p, (0 : Fin d → ℂ)) = 1 := fun i => hC0 i p 0 (by simp)
    simp only [e, mul_one]
    exact hQ₀end j p hp (by linarith)

end FloerTheory.RectangleSigns

end
