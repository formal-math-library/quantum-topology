/-
The metric of all changes of a cube of resolutions.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.Collars
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyStructure

/-!
# The metric of all changes of a cube of resolutions

The cobordism from the last to the first vertex of a cube of resolutions changes all crossings.  Its
surface and its metric are those of the changes at given times.  Where and when the balls show the
pictures of a vertex they do not depend on the time.

## Main definitions

* `FurtherProofs.SingularCube.dataSurface X τ`, `FurtherProofs.SingularCube.dataMetric X τ`

## Main results

* `FurtherProofs.SingularCube.isOrbifoldMetricAlong_dataMetric`
* `FurtherProofs.SingularCube.dataMetric_eq`
* `FurtherProofs.SingularCube.isConformalAt_of_isStructureOf`: the equations of the links.
-/

open Set Metric Manifold SingularInstanton
open scoped Quaternion Manifold ContDiff

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : Diagram.PD} {o : P.Orientation} (X : ResolutionCubeData P o)
  (τ : Fin P.numCrossings → ℝ)

/-- The surface of all changes of a cube of resolutions, at the times `τ`. -/
def dataSurface : Set (ℝ × ℍ[ℝ]) :=
  movedSurface (pieceBall X) Finset.univ
    (hopfSurface (X.surface 1 0 fun _ => Fin.zero_le _).carrier (X.ball 0)) τ

/-- The metric of all changes of a cube of resolutions, at the times `τ`. -/
def dataMetric : Gram4 :=
  movedGram (pieceBall X) Finset.univ (X.cobordism 1 0 fun _ => Fin.zero_le _).metric τ

variable {x : ℍ[ℝ]} {u v : Fin P.numCrossings → Fin 2} {t : ℝ}

/-- A point in no ball of a crossing lies in none of the balls where two vertices differ. -/
private theorem notMem_crossingBalls {s : Set (Fin P.numCrossings)}
    (h : ∀ i ∈ s, x ∉ pieceBall X i) : x ∉ crossingBalls X.chart s := fun hx => by
  obtain ⟨i, his, hi⟩ := mem_iUnion₂.1 hx
  exact h i his (mem_iUnion₂.2 ⟨i, rfl, hi⟩)

/-- The metric of all changes has cone angle `π` along the surface. -/
theorem isOrbifoldMetricAlong_dataMetric :
    IsOrbifoldMetricAlong (dataSurface X τ) (dataMetric X τ) := by
  have h : (0 : Fin P.numCrossings → Fin 2) ≤ 1 := fun _ => Fin.zero_le _
  have hb {x : ℍ[ℝ]} (hx : ∀ i ∈ Finset.univ, x ∉ pieceBall X i) (s : Set (Fin P.numCrossings)) :
      x ∉ crossingBalls X.chart s :=
    notMem_crossingBalls X fun i _ => hx i (Finset.mem_univ i)
  have hS {x : ℍ[ℝ]} (hx : ∀ i ∈ Finset.univ, x ∉ pieceBall X i) :=
    mem_hopfSurface_iff X h (hb hx _)
  exact isOrbifoldMetricAlong_movedGram (X.cobordism 1 0 h).isOrbifoldMetricAlong
    (X.cobordism 1 0 h).isSurface.1 (fun t t' x _ hx => propext ((hS hx t).trans (hS hx t').symm))
    (fun t t' x hx hx' => metric_static X h hx (hb hx' _)) (fun i _ => isClosed_crossingBall X i)
    (pairwiseDisjoint_pieceBall X _)

/-- The metrics of two vertices are the same off the balls where the vertices differ, at the points
of the arcs as well. -/
private theorem metric_eq_of_le (h : u ≤ v) (hx : ‖x‖ = 1)
    (hb : x ∉ crossingBalls X.chart {i | v i ≠ u i})
    (hv : ¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) :
    (X.aux v).metric x = (X.aux u).metric x := by
  have hu := mt (exists_link_iff X hb).2 hv
  have e := metric_static X h hx hb (t := 0) (t' := 1)
    (mt ((X.cobordism v u h).mem_iff_of_nonpos 0 le_rfl x).1 hv)
  rw [(X.cobordism v u h).metric_ends.1 0 le_rfl x hx fun i θ e => hv ⟨i, θ, e⟩,
    (X.cobordism v u h).metric_ends.2 1 le_rfl x hx fun i θ e => hu ⟨i, θ, e⟩] at e
  ext a b
  exact congrFun (congrFun e a.succ) b.succ

/-- For a short time after the start and before the end the surface of a pair of vertices is the
product of the line and the link of a vertex. -/
private theorem exists_hopfSurface_iff (h : u ≤ v) : ∃ ε > 0, ∀ t x,
    (t < ε → ((t, x) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ))) ∧
    (1 - ε < t → ((t, x) ∈ hopfSurface (X.surface v u h).carrier (X.ball u) ↔
      ∃ i θ, x = toQuaternion ((X.ball u).arcLink.link i θ))) := by
  obtain ⟨ε, hε, hb⟩ := (X.surface v u h).bottom'
  obtain ⟨δ, hδ, ht⟩ := (X.surface v u h).top'
  refine ⟨min ε δ, lt_min hε hδ, fun t x => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · rw [← (X.cobordism v u h).mem_iff_of_nonpos 0 le_rfl x]
    exact or_congr_left (exists_congr fun y => and_congr_left fun _ =>
      ((hb t (h1.trans_le (min_le_left _ _))).1 y).trans ((hb 0 hε).1 y).symm)
  · rw [← (X.cobordism v u h).mem_iff_of_one_le 1 le_rfl x]
    exact or_congr_left (exists_congr fun y => and_congr_left fun _ =>
      ((ht t (by linarith [min_le_right ε δ])).1 y).trans ((ht 1 (by linarith)).1 y).symm)

/-- Where and when the balls show the pictures of the vertex `v`, and for a short time before and
after, the surface and the metric are the cylinders over its link and its metric. -/
theorem exists_isProduct_data : ∃ ε > 0, ∀ (τ : Fin P.numCrossings → ℝ)
    (v : Fin P.numCrossings → Fin 2) (t : ℝ) (x : ℍ[ℝ]),
    (∀ i, x ∈ pieceBall X i → (v i = 1 → t < τ i + ε) ∧ (v i = 0 → τ i + 1 - ε < t)) →
      ((t, x) ∈ dataSurface X τ ↔ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) ∧
      (‖x‖ = 1 → (¬ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ)) →
        dataMetric X τ t x = productGram ((X.aux v).metric x)) := by
  have h : (0 : Fin P.numCrossings → Fin 2) ≤ 1 := fun _ => Fin.zero_le _
  obtain ⟨ε, hε, hS⟩ := exists_hopfSurface_iff X h
  obtain ⟨δ, hδ, hG⟩ := X.metric_near_ends 1 0 h
  refine ⟨min ε δ, lt_min hε hδ, fun τ v t x hx => ?_⟩
  -- the cobordism shows the picture of a vertex `w`, which is that of `v` near `x`
  suffices key : ∃ w : Fin P.numCrossings → Fin 2, x ∉ crossingBalls X.chart {i | w i ≠ v i} ∧
      ((movedTime (pieceBall X) Finset.univ τ t x, x) ∈
        hopfSurface (X.surface 1 0 h).carrier (X.ball 0) ↔
          ∃ i θ, x = toQuaternion ((X.ball w).arcLink.link i θ)) ∧
      (‖x‖ = 1 → (¬ ∃ i θ, x = toQuaternion ((X.ball w).arcLink.link i θ)) →
        (X.cobordism 1 0 h).metric (movedTime (pieceBall X) Finset.univ τ t x) x =
          productGram ((X.aux v).metric x)) by
    obtain ⟨w, hw, h1, h2⟩ := key
    exact ⟨h1.trans (exists_link_iff X hw), fun h3 h4 => h2 h3 (mt (exists_link_iff X hw).1 h4)⟩
  have h1v : v ≤ 1 := fun i => Fin.le_last _
  have h0v : 0 ≤ v := fun i => Fin.zero_le _
  by_cases hb : ∃ i, x ∈ pieceBall X i
  · obtain ⟨i, hi⟩ := hb
    have hd {s : Set (Fin P.numCrossings)} (hs : i ∉ s) : x ∉ crossingBalls X.chart s :=
      notMem_crossingBalls X fun j hj hxj =>
        disjoint_left.1 (disjoint_crossingBall X (ne_of_mem_of_not_mem hj hs)) hxj hi
    have hc {s : ℝ} (h1 : ‖x‖ = 1)
        (h0 : (s, x) ∉ hopfSurface (X.surface 1 0 h).carrier (X.ball 0)) :
        x ∈ (X.cobordism 1 0 h).complement s := by
      refine ⟨h1, h0, ?_⟩
      rw [X.sheet_eq]
      rintro ⟨s, hs, rfl : x = _⟩
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hi
      exact arcCoe_notMem_crossingBalls X hs (mem_iUnion₂.2 ⟨j, trivial, hj⟩)
    rw [movedTime_of_mem (pairwiseDisjoint_pieceBall X _) (Finset.mem_univ i) hi τ t]
    rcases (by omega : v i = 1 ∨ v i = 0) with hv | hv
    · have h3 := (hx i hi).1 hv
      have h4 := (hS (t - τ i) x).1 (by linarith [min_le_left ε δ])
      have hw : x ∉ crossingBalls X.chart {i | (1 : Fin P.numCrossings → Fin 2) i ≠ v i} :=
        hd fun h => h hv.symm
      refine ⟨1, hw, h4, fun h1 h2 => ?_⟩
      rw [(hG _ x (hc h1 (mt h4.1 h2))).1 (by linarith [min_le_right ε δ]),
        metric_eq_of_le X h1v h1 hw h2]
    · have h3 := (hx i hi).2 hv
      have h4 := (hS (t - τ i) x).2 (by linarith [min_le_left ε δ])
      have hw : x ∉ crossingBalls X.chart {i | v i ≠ (0 : Fin P.numCrossings → Fin 2) i} :=
        hd fun h => h hv
      refine ⟨0, hd fun h => h hv.symm, h4, fun h1 h2 => ?_⟩
      rw [(hG _ x (hc h1 (mt h4.1 h2))).2 (by linarith [min_le_right ε δ]),
        metric_eq_of_le X h0v h1 hw (mt (exists_link_iff X hw).1 h2)]
  · push Not at hb
    have hd (s : Set (Fin P.numCrossings)) : x ∉ crossingBalls X.chart s :=
      notMem_crossingBalls X fun i _ => hb i
    have h4 := mem_hopfSurface_iff X h (hd _)
    refine ⟨1, hd _, h4 _, fun h1 h2 => ?_⟩
    rw [metric_static X h h1 (hd _) (mt (h4 _).1 h2) (t' := 0),
      (X.cobordism 1 0 h).metric_ends.1 0 le_rfl x h1 fun i θ e => h2 ⟨i, θ, e⟩,
      metric_eq_of_le X h1v h1 (hd _) h2]

variable {X τ} (h : ∀ i, x ∈ pieceBall X i → (v i = 1 → t ≤ τ i) ∧ (v i = 0 → τ i + 1 ≤ t))
include h

/-- Where and when the balls show the pictures of the vertex `v`, the surface is the cylinder over
its link. -/
theorem mem_dataSurface_iff :
    (t, x) ∈ dataSurface X τ ↔ ∃ i θ, x = toQuaternion ((X.ball v).arcLink.link i θ) := by
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_data X
  exact (hX τ v t x fun i hi => ⟨fun hv => by linarith [(h i hi).1 hv],
    fun hv => by linarith [(h i hi).2 hv]⟩).1

/-- Where and when the balls show the pictures of the vertex `v`, the metric is the cylinder over
its metric. -/
theorem dataMetric_eq (hx : x ∈ (X.ball v).arcLink.complement) :
    dataMetric X τ t x = productGram ((X.aux v).metric x) := by
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_data X
  exact (hX τ v t x fun i hi => ⟨fun hv => by linarith [(h i hi).1 hv],
    fun hv => by linarith [(h i hi).2 hv]⟩).2 hx.1 fun hl => hx.2 (.inl hl)

omit h

/-- **The equations of the links.**  Where and when the balls show the pictures of the vertex `v`,
the orbifold of all changes has the equation of its link. -/
theorem isConformalAt_of_isStructureOf
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D (dataSurface X τ) (dataMetric X τ)) {ζ : SimpleFunction}
    (hζ : IsDefiningFunction (X.ball v).arcLink ζ.toFun) {g : ConeMetric ζ}
    (hg : g.gram = (X.aux v).metric) {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : ∀ i, toQuaternion p.2 ∈ pieceBall X i →
      (v i = 1 → p.1 ≤ τ i) ∧ (v i = 0 → τ i + 1 ≤ p.1)) {k : D.Index} (hk : p ∈ D.source k) :
    IsConformalAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (D.equation k) (fun q => ζ.toFun (toQuaternion q.2)) p := by
  obtain ⟨ε, hε, hX⟩ := exists_isProduct_data X
  have hO : IsOpen {q : ℝ × ℍ[ℝ] | ∀ i, q.2 ∈ pieceBall X i →
      (v i = 1 → q.1 < τ i + ε) ∧ (v i = 0 → τ i + 1 - ε < q.1)} := by
    simp only [imp_iff_not_or]
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      ((isClosed_crossingBall X i).preimage continuous_snd).isOpen_compl.union
        ((isOpen_const.union (isOpen_lt continuous_fst continuous_const)).inter
          (isOpen_const.union (isOpen_lt continuous_const continuous_fst)))
  refine hD.isConformalAt (g := g) hO (fun ht hx => (hX τ v _ _ ht).1.trans (hζ.2.1 _ hx).symm)
    (fun ht hx h0 => ?_) (fun i hi => ⟨fun hv => ?_, fun hv => ?_⟩) hk
  · rw [hg]
    exact (hX τ v _ _ ht).2 hx (mt (hζ.2.1 _ hx).2 h0)
  · linarith [(hp i hi).1 hv]
  · linarith [(hp i hi).2 hv]

end FurtherProofs.SingularCube
