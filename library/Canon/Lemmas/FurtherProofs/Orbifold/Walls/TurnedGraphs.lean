/-
Graphs in a turned metric.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Mirror
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Blended
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Restretch
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Graph

/-!
# Graphs in a turned metric

Two families of hypersurfaces cross.  Between them the metric makes a quarter turn.  For another
metric, which is near enough to the turned one, they are the levels of a product.

## Main results

* `FurtherProofs.Orbifold.exists_stretch_graph`: graphs over the slice of a cylinder.
* `FurtherProofs.Orbifold.exists_stretch_level`: levels of a cylinder, from the other side.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot.Join (graphLine)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [T2Space M] [OrbifoldSpace I M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace J X] {S : MetricFrame J X 3}
  {P : QuaternionBundle S} {j : OpenPartialHomeomorph (ℝ × X) M}

/-- The metric of a graph with respect to a metric which is turned, or in which the time has another
speed. -/
private theorem isStraight_graph {v w : Fin 3 → ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ}
    (h : (∃ κ > (0 : ℝ), G = 1 + (κ - 1) • Matrix.single 0 0 1) ∨ ∃ s ∈ Icc (0 : ℝ) 1, ∃ b : ℝ,
      0 ≤ b ∧ w ≠ 0 ∧ v = b • w ∧ G = planeMatrix w (turnMatrix s)) {k : ℝ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : IsStraight ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 +
      t • ((1 + Matrix.vecMulVec (Fin.cons (1 - 1) v) (Pi.single 0 1)) * G⁻¹))) := by
  obtain ⟨κ, hκ, rfl⟩ | ⟨s, hs, b, hb, hw, rfl, rfl⟩ := h
  · obtain ⟨u, hu, b, rfl⟩ : ∃ u ≠ 0, ∃ b : ℝ, v = b • u := by
      rcases eq_or_ne v 0 with rfl | hv
      · exact ⟨Pi.single 0 1, by simp, 0, (zero_smul ..).symm⟩
      · exact ⟨v, hv, 1, (one_smul ..).symm⟩
    have h1 : (1 + (κ - 1) • Matrix.single 0 0 1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ =
        planeMatrix u !![κ⁻¹, 0; 0, 1] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← planeMatrix_speed (w := u), ← planeMatrix_mul _ _ hu, Matrix.mul_fin_two,
        ← planeMatrix_one (w := u), Matrix.one_fin_two]
      simp [hκ.ne']
    rw [h1, ← planeMatrix_lower, ← planeMatrix_mul _ _ hu, Matrix.mul_fin_two]
    refine isStraight_single_mul hu ?_ ?_ ?_ hk ht
    · simpa [Matrix.det_fin_two_of] using hκ
    · simpa using hκ.le
    · simp
  · have h1 : (planeMatrix w (turnMatrix s))⁻¹ =
        planeMatrix w !![1 - s ^ 2, s * (2 - s ^ 2); -s, 1 - s ^ 2] := by
      refine Matrix.inv_eq_right_inv ?_
      rw [← planeMatrix_mul _ _ hw, turnMatrix, Matrix.mul_fin_two, ← planeMatrix_one (w := w),
        Matrix.one_fin_two]
      ring_nf
    have h2 : 0 ≤ 1 - s ^ 2 := sub_nonneg.2 (pow_le_one₀ hs.1 hs.2)
    have h3 : 0 ≤ 2 - s ^ 2 := by linarith
    have := hs.1
    rw [← planeMatrix_lower, h1, ← planeMatrix_mul _ _ hw, Matrix.mul_fin_two]
    refine isStraight_single_mul hw ?_ ?_ ?_ hk ht
    · rw [Matrix.det_fin_two_of]
      ring_nf
      exact one_pos
    · simpa using h2
    · show 0 ≤ b * (s * (2 - s ^ 2)) + 1 * (1 - s ^ 2)
      positivity

variable (hj : P.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j) {τ : M → ℝ}
  {δ δ' : ℝ} (hδ : 0 < δ) (hδ' : δ < δ')
include hj hδ hδ'

/-- **Graphs in a turned metric.**  Near the graph of `h` the metric is turned only where `h` grows
in the direction of `g`. -/
theorem exists_stretch_graph (hτ : Continuous τ) {h g : X → ℝ} (hh : IsSmoothFunction J h)
    (hτj : ∀ p ∈ j.source, τ (j p) = p.1 - h p.2) (hjs : ∀ p, |p.1 - h p.2| < δ' → p ∈ j.source)
    (hjt : ∀ x, |τ x| < δ' → x ∈ j.target) {G : T.Stretch}
    (hG : ∀ p, |p.1 - h p.2| < δ' →
      (∃ κ > (0 : ℝ), G.toFun (j p) = 1 + (κ - 1) • Matrix.single 0 0 1) ∨
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ b : ℝ, 0 ≤ b ∧ (∃ i, S.frameDeriv i g p.2 ≠ 0) ∧
          (∀ i, S.frameDeriv i h p.2 = b * S.frameDeriv i g p.2) ∧
            G.toFun (j p) = planeMatrix (fun i => S.frameDeriv i g p.2) (turnMatrix s)) :
    ∃ (A : (T.stretch G).Stretch) (c : OpenPartialHomeomorph (ℝ × X) M),
      c.source = Ioo (-δ) δ ×ˢ univ ∧ (∀ p, c p = j (h p.2 + p.1, p.2)) ∧
      P.cylinder.toMetricBundle.IsIdentification ((F.stretch G).stretch A).toMetricBundle c ∧
      (∀ x, δ' ≤ |τ x| → A.toFun x = 1) ∧
      ∀ p ∈ c.source, ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
        ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))) := by
  have hτa : Continuous fun x => |τ x| := hτ.abs
  set a := (δ + δ') / 2 with ha
  -- the metric of the graph
  let χ : ContDiffBump (0 : ℝ) := ⟨a, (a + δ') / 2, by linarith, by linarith⟩
  have hχ : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun p : ℝ × X => χ (p.1 - h p.2) :=
    χ.contDiff.contMDiff.comp (contMDiff_fst.sub (hh.comp contMDiff_snd))
  obtain ⟨B, hB⟩ := S.exists_stretch_graph (φ := fun _ => 1) contMDiff_const
    (fun _ => zero_le_one) (fun _ => le_rfl) hh one_pos
  obtain ⟨B', hB'⟩ := S.exists_stretch_graph hχ (fun _ => χ.nonneg) (fun _ => χ.le_one) hh one_pos
  obtain ⟨K, hK, -⟩ := hj.toIsIdentification.exists_stretch B'
    (isClosed_le hτa continuous_const : IsClosed {x | |τ x| ≤ (a + δ') / 2})
      (fun x hx => hjt x (lt_of_le_of_lt hx (by linarith))) fun p hp hp' => by
        have h1 : ¬|τ (j p)| ≤ (a + δ') / 2 := hp'
        rw [hτj p hp, not_le] at h1
        rw [hB', χ.zero_of_le_dist (by rw [dist_zero_right]; exact h1.le), zero_smul, add_zero]
  have hKB {p : ℝ × X} (hp : |p.1 - h p.2| ≤ a) : K.toFun (j p) = B.toFun p := by
    rw [hK p (hjs p (by linarith)), hB, hB', χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hp)]
  have hs {p : ℝ × X} (hp : |p.1 - h p.2| ≤ a) {k : ℝ} (hk : 0 < k) {t : ℝ}
      (ht : t ∈ Icc (0 : ℝ) 1) : IsStraight ((1 + (k - 1) • Matrix.single 0 0 1) *
        ((1 - t) • 1 + t • (G.relative K).toFun (j p))) := by
    show IsStraight (_ * ((1 - t) • 1 + t • (K.toFun (j p) * (G.toFun (j p))⁻¹)))
    rw [hKB hp, hB, one_smul]
    refine isStraight_graph ((hG p (by linarith)).imp_right
      fun ⟨s, hs, b, hb, ⟨i, hi⟩, h1, h2⟩ => ⟨s, hs, b, hb, fun h => hi (congrFun h i),
        funext h1, h2⟩) hk ht
  -- the metric changes between the graph and the rest
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    (isClosed_le continuous_const hτa : IsClosed {x | a ≤ |τ x|})
    (isClosed_le hτa continuous_const : IsClosed {x | |τ x| ≤ δ})
    (disjoint_left.2 fun x hx hx' => by
      have h1 : a ≤ |τ x| := hx
      have h2 : |τ x| ≤ δ := hx'
      linarith)
  have h0' {x : M} (hx : a ≤ |τ x|) : φ x = 0 := h0.self_of_nhdsSet x hx
  obtain ⟨A, hA⟩ := MetricFrame.Stretch.exists_blended (G := G.relative K) hφ fun x => by
    by_cases hx : |τ x| ≤ a
    · have h2 := hjt x (by linarith)
      have h3 : |(j.symm x).1 - h (j.symm x).2| ≤ a := by
        rwa [← hτj _ (j.map_target h2), j.right_inv h2]
      have h4 := (hs h3 one_pos (h01 x)).det_pos
      rwa [sub_self, zero_smul, add_zero, one_mul, j.right_inv h2] at h4
    · rw [h0' (not_le.1 hx).le]
      simp
  have hA1 {p : ℝ × X} (hp : |p.1 - h p.2| < δ) : A.toFun (j p) = (G.relative K).toFun (j p) := by
    have h2 : |τ (j p)| ≤ δ := by
      rw [hτj p (hjs p (by linarith))]
      exact hp.le
    rw [hA, h1.self_of_nhdsSet _ h2, sub_self, zero_smul, one_smul, zero_add]
  have hU : IsOpen {p : ℝ × X | |p.1 - h p.2| < δ} :=
    isOpen_lt (continuous_fst.sub (hh.continuous.comp continuous_snd)).abs continuous_const
  have h2 := P.toMetricBundle.isIdentification_graphLine (h := ⟨h, hh.continuous⟩)
    hh one_pos (G := B) fun p => (hB p).trans (congrArg (1 + ·) (one_smul ℝ _))
  have h3 : (P.cylinder.stretch B).toMetricBundle.IsIdentification
      ((F.stretch G).stretch A).toMetricBundle ((OpenPartialHomeomorph.ofSet _ hU).trans j) := by
    have h4 := (((P.cylinder.toMetricBundle.isIdentification_ofSet hU).trans hj).stretch (G := K)
      (G' := B) fun p hp => hKB (le_of_lt (lt_trans hp.1 (by linarith)))).trans
        (F.toMetricBundle.isIdentification_relative G K).symm
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h4
    exact h4.restretch_of_eq fun p hp => hA1 hp.1
  have h5 (p : ℝ × X) : graphLine ⟨h, hh.continuous⟩ one_pos p = (h p.2 + p.1, p.2) :=
    Prod.ext (congrArg (h p.2 + ·) (one_mul p.1)) rfl
  have h6 (p : ℝ × X) : |(graphLine ⟨h, hh.continuous⟩ one_pos p).1 - h p.2| = |p.1| := by
    rw [h5, add_sub_cancel_left]
  refine ⟨A, (graphLine ⟨h, hh.continuous⟩ one_pos).toOpenPartialHomeomorph.trans
    ((OpenPartialHomeomorph.ofSet _ hU).trans j), ext fun p => ⟨fun hp => ?_, fun hp => ?_⟩,
    fun p => congrArg j (h5 p), h2.trans h3, fun x hx => ?_, fun p hp k hk t ht => ?_⟩
  · exact ⟨abs_lt.1 (lt_of_eq_of_lt (h6 p).symm hp.2.1), mem_univ _⟩
  · have h7 := lt_of_eq_of_lt (h6 p) (abs_lt.2 hp.1)
    exact ⟨mem_univ _, h7, hjs _ (h7.trans hδ')⟩
  · rw [hA, h0' (by linarith)]
    simp
  · refine (congrArg (fun B => IsStraight (_ * ((1 - t) • 1 + t • B))) (hA1 hp.2.1)).mpr ?_
    exact hs (le_of_lt (lt_trans hp.2.1 (by linarith))) hk ht

omit [J.Boundaryless] in
/-- **Levels in a turned metric**, in the other direction of the time.  Over `W` the metric has made
a quarter turn. -/
theorem exists_stretch_level [CompactSpace X] {a : ℝ} {g : X → ℝ} (hg : IsSmoothFunction J g)
    (hτj : ∀ p ∈ j.source, τ (j p) = p.1 - a) (hjs : ∀ p : ℝ × X, |p.1 - a| < δ' → p ∈ j.source)
    {G : T.Stretch} {C W : Set X} (hC : IsClosed C) (hW : IsOpen W) (hCW : C ⊆ W)
    (hG : ∀ p : ℝ × X, |p.1 - a| < δ' → p.2 ∈ W → (∃ i, S.frameDeriv i g p.2 ≠ 0) ∧
      G.toFun (j p) = planeMatrix (fun i => S.frameDeriv i g p.2) (turnMatrix 1)) :
    ∃ (A : (T.stretch G).Stretch) (S' : MetricFrame J X 3) (P' : QuaternionBundle S') (O : Set X)
      (c : OpenPartialHomeomorph (ℝ × X) M), IsOpen O ∧ C ⊆ O ∧ O ⊆ W ∧
      c.source = Ioo (-δ) δ ×ˢ O ∧ (∀ p, c p = j (a - p.1, p.2)) ∧
      P'.cylinder.toMetricBundle.IsIdentification ((F.stretch G).stretch A).toMetricBundle c ∧
      (∀ x, δ' ≤ |τ x| → A.toFun x = 1) ∧
      ∀ p ∈ c.source, ∀ k > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, IsStraight
        ((1 + (k - 1) • Matrix.single 0 0 1) * ((1 - t) • 1 + t • A.toFun (c p))) := by
  have hw {p : ℝ × X} (hp : |p.1 - a| < δ') (hp' : p.2 ∈ W) :
      (fun i => S.frameDeriv i g p.2) ≠ 0 := fun h =>
    (hG p hp hp').1.elim fun i hi => hi (congrFun h i)
  have hO : IsOpen ({p : ℝ × X | |p.1 - a| < δ'} ∩ Prod.snd ⁻¹' W) :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (hW.preimage continuous_snd)
  set j₀ := j.restrOpen _ hO
  have hI : Icc (a - δ) (a + δ) ×ˢ C ⊆ j₀.source := fun p hp => by
    have h1 : |p.1 - a| < δ' :=
      lt_of_le_of_lt (abs_le.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) hδ'
    exact ⟨hjs p h1, h1, hCW hp.2⟩
  have hZ : IsCompact (j '' Icc (a - δ) (a + δ) ×ˢ C) :=
    (isCompact_Icc.prod hC.isCompact).image_of_continuousOn (j.continuousOn.mono fun p hp =>
      (hI hp).1)
  obtain ⟨φ, hφ, h0, h1, h01⟩ := exists_isSmoothFunction_zero_one_nhds I
    j₀.open_target.isClosed_compl hZ.isClosed (disjoint_compl_left_iff_subset.2 <| by
      rintro _ ⟨p, hp, rfl⟩
      exact j₀.map_source (hI hp))
  obtain ⟨D, hD, hZD, hD1⟩ := eventually_nhdsSet_iff_exists.1 h1
  have hφ0 {x : M} (hx : x ∉ j₀.target) : φ x = 0 := h0.self_of_nhdsSet x hx
  -- the metric
  obtain ⟨B, hB⟩ := MetricFrame.Stretch.exists_blended (G := G) hφ fun x => by
    by_cases hx : x ∈ j₀.target
    · obtain ⟨-, h2, h3⟩ := j₀.map_target hx
      have h4 := (hG _ h2 h3).2
      rw [show j (j₀.symm x) = x from j.right_inv hx.1] at h4
      rw [h4]
      exact isStraight_planeMatrix (hw h2 h3) (by rw [det_turnMatrix]; exact one_pos)
        (by simp [turnMatrix, Matrix.trace_fin_two]) _ (h01 x)
    · rw [hφ0 hx]
      simp
  -- the part where it makes a half turn
  have hV := j.isOpen_inter_preimage hD
  have hOX : IsOpen {y : X | ∀ t ∈ Icc (a - δ) (a + δ), (t, y) ∈ j.source ∩ j ⁻¹' D} :=
    isOpen_iff_mem_nhds.2 fun y hy => isCompact_Icc.eventually_forall_of_forall_eventually
      fun t ht => continuous_swap.continuousAt.eventually (hV.mem_nhds (hy t ht))
  set O := {y : X | ∀ t ∈ Icc (a - δ) (a + δ), (t, y) ∈ j.source ∩ j ⁻¹' D}
  have hOW : O ⊆ W := fun y hy => by
    have h2 := hy a ⟨by linarith, by linarith⟩
    have h3 : j (a, y) ∈ j₀.target :=
      not_not.1 fun h => zero_ne_one ((hφ0 h).symm.trans (hD1 _ h2.2))
    have h4 := (j₀.map_target h3).2.2
    rwa [show j₀.symm (j (a, y)) = (a, y) from j.left_inv h2.1] at h4
  have hI' {p : ℝ × X} (hp : |p.1 - a| < δ) : p.1 ∈ Icc (a - δ) (a + δ) :=
    ⟨by linarith [(abs_lt.1 hp).1], by linarith [(abs_lt.1 hp).2]⟩
  have hO' : IsOpen ({p : ℝ × X | |p.1 - a| < δ} ∩ Prod.snd ⁻¹' O) :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (hOX.preimage continuous_snd)
  have hBG {p : ℝ × X} (hp : |p.1 - a| < δ) (hp' : p.2 ∈ O) : B.toFun (j p) = G.toFun (j p) := by
    rw [hB, hD1 _ (hp' _ (hI' hp)).2, sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨S', P', hP'⟩ := QuaternionBundle.exists_mirror hj hg (G := B * G) hO'
    (fun p hp => (hG p (lt_trans hp.1 hδ') (hOW hp.2)).1) (fun p hp hp' => by
      rw [MetricFrame.Stretch.mul_toFun, hBG hp.1 hp.2, (hG p (lt_trans hp.1 hδ') (hOW hp.2)).2,
        ← planeMatrix_mul _ _ (hw (lt_trans hp.1 hδ') (hOW hp.2))]
      congr 1
      ext i k
      fin_cases i <;> fin_cases k <;> norm_num [turnMatrix]) a
  have h2 : G.relative (B * G) = ⟨B.toFun, B.det_pos, B.contMDiffOn⟩ :=
    MetricFrame.Stretch.ext (funext fun x => Matrix.mul_nonsing_inv_cancel_right _ _
      (G.det_pos x).ne'.isUnit)
  have h3 := F.toMetricBundle.isIdentification_relative G (B * G)
  rw [h2] at h3
  have h4 := hP'.trans h3.symm
  rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.trans_refl] at h4
  refine ⟨_, S', P', O, _, hOX, fun y hy t ht => ?_, hOW, ?_, fun p => rfl, h4, fun x hx => ?_,
    fun p hp k hk t ht => ?_⟩
  · exact ⟨(hI ⟨ht, hy⟩).1, hZD ⟨_, ⟨ht, hy⟩, rfl⟩⟩
  · have h5 (p : ℝ × X) : |(timeMirror X a p).1 - a| = |p.1| := by
      show |a - p.1 - a| = |p.1|
      rw [sub_sub_cancel_left, abs_neg]
    refine ext fun p => ⟨fun hp => ⟨abs_lt.1 (lt_of_eq_of_lt (h5 p).symm hp.2.2.1), hp.2.2.2⟩,
      fun hp => ?_⟩
    have h6 := lt_of_eq_of_lt (h5 p) (abs_lt.2 hp.1)
    exact ⟨mem_univ _, hjs _ (h6.trans hδ'), h6, hp.2⟩
  · have h5 : x ∉ j₀.target := fun h => by
      have h6 := hτj _ (j₀.map_target h).1
      rw [show j (j₀.symm x) = x from j.right_inv h.1] at h6
      exact hx.not_gt (h6 ▸ (j₀.map_target h).2.1)
    show B.toFun x = 1
    rw [hB, hφ0 h5]
    simp
  · have h5 : timeMirror X a p ∈ {p : ℝ × X | |p.1 - a| < δ} ∩ Prod.snd ⁻¹' O := hp.2.2
    show IsStraight (_ * ((1 - t) • 1 + t • B.toFun (j (timeMirror X a p))))
    rw [hBG h5.1 h5.2, (hG _ (lt_trans h5.1 hδ') (hOW h5.2)).2]
    exact isStraight_single_mul (hw (lt_trans h5.1 hδ') (hOW h5.2))
      (by rw [det_turnMatrix]; exact one_pos) (by simp [turnMatrix]) (by simp [turnMatrix]) hk ht

end FurtherProofs.Orbifold
