/-
The metrics of pairs of vertices and the metric of all changes of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Translated
import Canon.Lemmas.FurtherProofs.SingularCube.DataMetric
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyBetween

/-!
# The metrics of pairs of vertices

The orbifold of a pair of vertices of a cube of resolutions has a piece for each crossing at which
both differ, at a time which may be chosen.  These pieces are those of the orbifold of all changes,
and between them both are cylinders over the links of the vertices.  So near each point both have
the same metric, after a translation of the time.

## Main results

* `FurtherProofs.SingularCube.mem_pairSurface_congr`,
  `FurtherProofs.SingularCube.pairMetric_congr`: the pieces of all pairs are the same.
* `FurtherProofs.SingularCube.exists_isMovedOn_pair`: **the metric of a pair of vertices** and
  that of all changes.
-/

open Set Metric Manifold SingularInstanton Topology
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  {v u v' u' w : Fin P.numCrossings → Fin 2} {i : Fin P.numCrossings} {x : ℍ[ℝ]}

/-- In the ball of a crossing at which two vertices differ, the surfaces of all such pairs are the
same. -/
theorem mem_pairSurface_congr (h : u ≤ v) (h' : u' ≤ v') (hi : v i ≠ u i) (hi' : v' i ≠ u' i)
    (hx : x ∈ pieceBall X i) (t : ℝ) :
    (t, x) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      (t, x) ∈ hopfSurface (X.surface v' u' h').carrier (X.ball u') := by
  simp only [hopfSurface, mem_ofPred_eq, X.ball_eq u u']
  refine or_congr_left (exists_congr fun y => and_congr_left ?_)
  rintro rfl
  obtain ⟨k, rfl, hk⟩ := stereo_mem_crossingBalls.1 hx
  have h1 := Set.ext_iff.1 (X.surface_standard v u h k hi) (y, t)
  have h2 := Set.ext_iff.1 (X.surface_standard v' u' h' k hi') (y, t)
  have h3 : (y, t) ∈ (X.chart k '' closedBall 0 1) ×ˢ (univ : Set ℝ) := ⟨hk, trivial⟩
  rw [mem_inter_iff, and_iff_left h3] at h1 h2
  exact h1.trans h2.symm

/-- In the ball of a crossing at which two vertices differ, the metrics of all such pairs are the
same. -/
theorem pairMetric_congr (h : u ≤ v) (h' : u' ≤ v') (hi : v i ≠ u i) (hi' : v' i ≠ u' i)
    (hx : x ∈ pieceBall X i) {t : ℝ} (hx1 : ‖x‖ = 1)
    (hxS : (t, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :
    (X.cobordism v u h).metric t x = (X.cobordism v' u' h').metric t x := by
  have h1 {v u : Fin P.numCrossings → Fin 2} (h : u ≤ v) (hi : v i ≠ u i) : v i = 1 ∧ u i = 0 := by
    have := Fin.le_def.1 (h i)
    omega
  have h2 {v u : Fin P.numCrossings → Fin 2} (h : u ≤ v)
      (hxS : (t, x) ∉ hopfSurface (X.surface v u h).carrier (X.ball u)) :
      x ∈ (X.cobordism v u h).complement t := by
    refine ⟨hx1, hxS, ?_⟩
    rw [X.sheet_eq]
    rintro ⟨s, hs, rfl : x = _⟩
    obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx
    exact arcCoe_notMem_crossingBalls X hs (mem_iUnion₂.2 ⟨j, trivial, hj⟩)
  exact X.metric_local v u h v' u' h' i ((h1 h hi).1.trans (h1 h' hi').1.symm)
    ((h1 h hi).2.trans (h1 h' hi').2.symm) t x hx (h2 h hxS)
      (h2 h' (mt (mem_pairSurface_congr X h h' hi hi' hx t).2 hxS))

/-- In the ball of a crossing at which two vertices differ, the surface and the metric of the pair
are those of all changes. -/
private theorem pair_eq_of_mem (h : u < v) (hi : v i ≠ u i) (hx : x ∈ pieceBall X i) {s t : ℝ}
    {τ τ₀ : Fin P.numCrossings → ℝ} (hs : s - τ i = t - τ₀ i) :
    ((s, x) ∈ movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ ↔
      (t, x) ∈ dataSurface X τ₀) ∧
    (‖x‖ = 1 → (t, x) ∉ dataSurface X τ₀ → pairMetrics X h τ s x = dataMetric X τ₀ t x) := by
  have h01 : (0 : Fin P.numCrossings → Fin 2) ≤ 1 := fun _ => Fin.zero_le _
  have h1 : movedTime (pieceBall X) (differing v u) τ s x = s - τ i :=
    movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (by simpa [differing] using hi) hx τ s
  have h2 : movedTime (pieceBall X) Finset.univ τ₀ t x = s - τ i :=
    (movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (Finset.mem_univ i) hx τ₀ t).trans hs.symm
  have h3 := mem_pairSurface_congr X h.le h01 hi one_ne_zero hx (s - τ i)
  have h4 : (t, x) ∈ dataSurface X τ₀ ↔
      (s - τ i, x) ∈ hopfSurface (X.surface 1 0 h01).carrier (X.ball 0) := by
    rw [← h2]
    rfl
  refine ⟨?_, fun hx1 hxS => ?_⟩
  · rw [h4, ← h3, ← h1]
    rfl
  · have h5 := pairMetric_congr X h.le h01 hi one_ne_zero hx hx1 (mt (h4.trans h3.symm).2 hxS)
    rw [pairMetrics, movedGram, h1, h5, dataMetric, movedGram, h2]

/-- Where and when the balls show the pictures of the vertex `w`, and for a short time before and
after, the surface and the metric of a pair of vertices are the cylinders over its link and its
metric. -/
theorem exists_isProduct_pair : ∃ ε > 0, ∀ {v u : Fin P.numCrossings → Fin 2} (h : u < v)
    (τ : Fin P.numCrossings → ℝ) (w : Fin P.numCrossings → Fin 2) (t : ℝ) (x : ℍ[ℝ]),
    (∀ i, x ∈ pieceBall X i → (v i = u i → w i = v i) ∧
      (v i ≠ u i → (w i = 1 → t < τ i + ε) ∧ (w i = 0 → τ i + 1 - ε < t))) →
      ((t, x) ∈ movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ ↔
        ∃ i θ, x = toQuaternion ((X.ball w).arcLink.link i θ)) ∧
      (‖x‖ = 1 → (¬ ∃ i θ, x = toQuaternion ((X.ball w).arcLink.link i θ)) →
        pairMetrics X h τ t x = productGram ((X.aux w).metric x)) := by
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_data X
  refine ⟨ε, hε, fun {v u} h τ w t x hx => ?_⟩
  by_cases hb : ∃ i, x ∈ pieceBall X i ∧ v i ≠ u i
  · obtain ⟨i, hi, hvu⟩ := hb
    obtain ⟨h1, h2⟩ := hX τ w t x fun k hk => by
      obtain rfl : k = i := by
        by_contra hne
        exact disjoint_left.1 (disjoint_crossingBall X hne) hk hi
      exact (hx k hk).2 hvu
    obtain ⟨h3, h4⟩ := pair_eq_of_mem X h hvu hi (rfl : t - τ i = t - τ i)
    exact ⟨h3.trans h1, fun hx1 hxl => (h4 hx1 (mt h1.1 hxl)).trans (h2 hx1 hxl)⟩
  · have hb : x ∉ crossingBalls X.chart {i | v i ≠ u i} := fun hb' => by
      obtain ⟨i, hvu, hi⟩ := mem_iUnion₂.1 hb'
      exact hb ⟨i, mem_iUnion₂.2 ⟨i, rfl, hi⟩, hvu⟩
    have hw (i) (hi : x ∈ pieceBall X i) : w i = v i := (hx i hi).1 (by_contra fun h' =>
      hb (mem_iUnion₂.2 ⟨i, h', by simpa [crossingBalls] using hi⟩))
    have h1 := mem_hopfSurface_iff X h.le hb (movedTime (pieceBall X) (differing v u) τ t x)
    -- all changes, at times at which the balls show these pictures
    let τ' (i : Fin P.numCrossings) : ℝ := if v i = 1 then t + 1 else t - 2
    have h2 (z : Fin P.numCrossings → Fin 2) (hz : ∀ i, x ∈ pieceBall X i → z i = v i) :=
      hX τ' z t x fun i hi => by
        rw [hz i hi]
        refine ⟨fun h' => ?_, fun h' => ?_⟩
        · simp only [τ', if_pos h']
          linarith
        · simp only [τ', h', zero_ne_one, if_false]
          linarith
    obtain ⟨h3, h4⟩ := h2 v fun _ _ => rfl
    obtain ⟨h5, h6⟩ := h2 w hw
    have h7 := h3.symm.trans h5
    refine ⟨h1.trans h7, fun hx1 hxl => ?_⟩
    have hxv := mt h7.1 hxl
    rw [← h6 hx1 hxl, h4 hx1 hxv, pairMetrics, movedGram,
      metric_static X h.le hx1 hb (mt h1.1 hxv) (t' := 0),
      (X.cobordism v u h.le).metric_ends.1 0 le_rfl x hx1 fun i θ e => hxv ⟨i, θ, e⟩]

/-- Near a point only the balls matter which contain it. -/
private theorem isOpen_setOf_mem_pieceBall (x₀ : ℍ[ℝ]) :
    IsOpen {x : ℍ[ℝ] | ∀ i, x ∈ pieceBall X i → x₀ ∈ pieceBall X i} := by
  simp only [imp_iff_not_or]
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isClosed_crossingBall X i).isOpen_compl.union isOpen_const

/-- **The metric of a pair of vertices is that of all changes** near a point, after a translation of
the time: in a ball both are at the same time of a change, or both show the picture of `w`. -/
theorem exists_isMovedOn_pair (h : u < v) {τ τ₀ : Fin P.numCrossings → ℝ} {s t : ℝ} {x₀ : ℍ[ℝ]}
    (H : ∀ i, x₀ ∈ pieceBall X i → v i ≠ u i ∧ s - τ i = t - τ₀ i ∨
      ((w i = 1 → t ≤ τ₀ i) ∧ (w i = 0 → τ₀ i + 1 ≤ t)) ∧ (v i = u i → w i = v i) ∧
        (v i ≠ u i → (w i = 1 → s ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ s))) :
    ∃ O, (t, x₀) ∈ O ∧ IsMovedOn (s - t) O (dataSurface X τ₀) (dataMetric X τ₀)
      (movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ) (pairMetrics X h τ) := by
  obtain ⟨ε, hε, h1⟩ := exists_isProduct_data X
  obtain ⟨δ, hδ, h2⟩ := exists_isProduct_pair X
  have hε' := min_le_left ε δ
  have hδ' := min_le_right ε δ
  have hm := lt_min hε hδ
  have key {t' : ℝ} {x : ℍ[ℝ]} (ht : t' ∈ Ioo (t - min ε δ) (t + min ε δ))
      (hx : ∀ i, x ∈ pieceBall X i → x₀ ∈ pieceBall X i) :
      ((s - t + t', x) ∈ movedSurface (pieceBall X) (differing v u) (pairSurface X h) τ ↔
        (t', x) ∈ dataSurface X τ₀) ∧ (‖x‖ = 1 → (t', x) ∉ dataSurface X τ₀ →
          pairMetrics X h τ (s - t + t') x = dataMetric X τ₀ t' x) := by
    by_cases hb : ∃ i, x ∈ pieceBall X i ∧ v i ≠ u i ∧ s - τ i = t - τ₀ i
    · obtain ⟨i, hi, hvu, h3⟩ := hb
      exact pair_eq_of_mem X h hvu hi (by linarith)
    · have H' (i) (hi : x ∈ pieceBall X i) := (H i (hx i hi)).resolve_left fun h' => hb ⟨i, hi, h'⟩
      obtain ⟨h3, h4⟩ := h1 τ₀ w t' x fun i hi => ⟨fun hw => by linarith [(H' i hi).1.1 hw, ht.2],
        fun hw => by linarith [(H' i hi).1.2 hw, ht.1]⟩
      obtain ⟨h5, h6⟩ := h2 h τ w (s - t + t') x fun i hi => ⟨(H' i hi).2.1, fun hvu =>
        ⟨fun hw => by linarith [((H' i hi).2.2 hvu).1 hw, ht.2],
          fun hw => by linarith [((H' i hi).2.2 hvu).2 hw, ht.1]⟩⟩
      exact ⟨h5.trans h3.symm, fun hx1 hxS =>
        (h6 hx1 (mt h3.2 hxS)).trans (h4 hx1 (mt h3.2 hxS)).symm⟩
  exact ⟨Ioo (t - min ε δ) (t + min ε δ) ×ˢ {x | ∀ i, x ∈ pieceBall X i → x₀ ∈ pieceBall X i},
    ⟨⟨by linarith, by linarith⟩, fun _ hi => hi⟩,
    isOpen_Ioo.prod (isOpen_setOf_mem_pieceBall X x₀), fun hx _ => (key hx.1 hx.2).1,
    fun hx hx1 hxS => (key hx.1 hx.2).2 hx1 hxS⟩

end FurtherProofs.SingularCube
