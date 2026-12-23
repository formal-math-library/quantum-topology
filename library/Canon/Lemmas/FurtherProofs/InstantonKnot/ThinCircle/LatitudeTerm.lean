/-
What the terms of the equation on sums along the circles of latitude depend on.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CirclePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.InnerCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.OuterTerm

/-!
# The terms on sums along the circles of latitude

A cylinder is joined to the projective plane along a circle of latitude.  On the side of the
cylinder the term of the equation depends on the connection on the slices off the tube, on the side
of the plane it depends on the connection on the parallel circles of the tube, and elsewhere there
is no term.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.term_outer_congr`: the slices.
* `FurtherProofs.InstantonKnot.LatitudeSum.term_inner_congr`: the parallel circles.
* `FurtherProofs.InstantonKnot.LatitudeSum.term_eq_zero`: the other points.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The term of the parallel circles at a point depends on the connection on the circle. -/
private theorem FlatTube.circleTerm_map_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {ℓ c σ ρ R r : ℝ} (U : FlatTube T ℓ c σ ρ) {A A' : M → FormSpace}
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain σ ρ)
    (h : ∀ t, A (U.map (t, v.2)) = A' (U.map (t, v.2))) :
    U.circleTerm F R r A (U.map v) = U.circleTerm F R r A' (U.map v) := by
  have h1 : U.holonomy F A (U.map v) = U.holonomy F A' (U.map v) := by
    rw [U.holonomy_map hv, U.holonomy_map hv]
    refine congrArg (PropertyP.transport · ℓ) (funext fun t => ?_)
    rw [QuaternionBundle.alongCurve, QuaternionBundle.alongCurve, h]
  rw [circleTerm, circleTerm, MetricBundle.ofGauge, MetricBundle.ofGauge]
  exact indicator_eq_indicator Iff.rfl (by simp only [h1])

section Outer

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L]
  [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {u : ℝ × EuclideanSpace ℝ (Fin 3) → L} {ℓ : ℝ} {S : CircleSum N.Slice L M u ℓ}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {G : T.Stretch}
  {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace} {A A' : M → FormSpace}

/-- **On the side of the cylinder** the term depends on the connection on the slice, off the
tube. -/
theorem CircleSum.IsSplit.term_outer_congr (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    (hA' : F.IsConnection A') {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 2))
    (hAA' : ∀ y, (∀ p, ‖p.2‖ ≤ S.size 2 → S.tube p ≠ y) →
      A (S.outer (q.1, y)) = A' (S.outer (q.1, y))) : Q A (S.outer q) = Q A' (S.outer q) := by
  have h02 : S.size 0 < S.size 2 := S.strictMono_size (by decide)
  obtain ⟨B, hB, hAB⟩ := S.exists_isConnection_outer h.isIdentification_outer h02 hA
  obtain ⟨B', hB', hAB'⟩ := S.exists_isConnection_outer h.isIdentification_outer h02 hA'
  rw [h.term_outer hA hB hAB hq, h.term_outer hA' hB' hAB' hq]
  refine congrArg liftForm (congrFun (N.term.toFun_congr_of_dependsOn
    (V := {y | ∀ p : Circle × ℂ, ‖p.2‖ ≤ S.size 2 → S.tube p ≠ y})
    (fun f g hfg => h.majorant_congr hfg) (hB.isConnectionPath_timeSlice.isConnection q.1)
      (hB'.isConnectionPath_timeSlice.isConnection q.1) fun y hy => ?_) q.2)
  have h1 : (q.1, y) ∉ tubeBox S.tube (S.size 2) := fun h1 => by
    obtain ⟨p, hp, h2⟩ := h1.2
    exact hy p hp h2
  rw [timeSlice, timeSlice, ← hAB _ h1, ← hAB' _ h1, hAA' y hy]

/-- In the tube there is no term. -/
theorem CircleSum.IsSplit.term_outer_eq_zero (h : S.IsSplit W G Q F' Q') (hA : F.IsConnection A)
    {q : ℝ × N.Slice} (hq : q ∉ tubeBox S.tube (S.size 2))
    (hq' : q.2 ∈ S.tube '' {p | ‖p.2‖ ≤ S.size 2}) : Q A (S.outer q) = 0 := by
  obtain ⟨B, hB, hAB⟩ := S.exists_isConnection_outer h.isIdentification_outer
    (S.strictMono_size (by decide : (0 : Fin 3) < 2)) hA
  obtain ⟨p, hp, hpq⟩ := hq'
  rw [h.term_outer hA hB hAB hq, ← hpq,
    h.sliceTerm_eq_zero (hB.isConnectionPath_timeSlice.isConnection q.1) hp]
  exact PiLp.ext fun i => Fin.cases rfl (fun _ => rfl) i

end Outer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {A A' : M → FormSpace} {r : ℝ}

namespace LatitudeSum

variable (D : LatitudeSum W)

/-- On the side of the plane the term is that of the parallel circles. -/
theorem exists_term_inner_eq (hr : 0 < r) (s : ℝ) (hA : F.IsConnection A) :
    ∃ B, (D.side s).IsConnection B ∧ (∀ p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 2},
      B p = (D.metric s).components A (D.sum.inner p)) ∧
      ∀ p ∈ D.sum.inner.source, (D.family r).term s A (D.sum.inner p) = D.sideTerm r s B p := by
  have h1 := D.isSplit hr s
  have h2 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have h3 := D.radius_lt
  have h4 := D.sum.radius_pos
  obtain ⟨B, hB, hBA⟩ := h1.exists_inner (D.map_tube s) one_ne_zero h2 (by linarith) hA
  have h5 (p) (hp : p ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ D.sum.radius 2}) :
      B p = (D.metric s).components A (D.sum.inner p) := by
    refine (hBA p ?_).eq_of_nhds
    rwa [FlatTube.core, D.map_tube]
  exact ⟨B, hB, h5, fun p hp => h1.term_inner hA hB (fun p hp => (h5 p hp).symm) hp⟩

/-- **On the side of the plane** the term depends on the connection on the parallel circles. -/
theorem term_inner_congr (hr : 0 < r) (s : ℝ) (hA : F.IsConnection A) (hA' : F.IsConnection A')
    {v : ℝ × EuclideanSpace ℝ (Fin 3)} (hv : v ∈ tubeDomain (D.sum.radius 2) (2 * D.width))
    (h : ∀ t, A (D.sum.inner (latitudeMap (1 / 2) (t, v.2))) =
      A' (D.sum.inner (latitudeMap (1 / 2) (t, v.2)))) :
    (D.family r).term s A (D.sum.inner (latitudeMap (1 / 2) v)) =
      (D.family r).term s A' (D.sum.inner (latitudeMap (1 / 2) v)) := by
  obtain ⟨B, -, hB, hAB⟩ := D.exists_term_inner_eq hr s hA
  obtain ⟨B', -, hB', hAB'⟩ := D.exists_term_inner_eq hr s hA'
  have h0 := D.sum.radius_pos
  have h2 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have hv' (t : ℝ) : (t, v.2) ∈ tubeDomain (-1) (2 * D.width) :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), hv.2⟩
  have h1 (t : ℝ) {σ : ℝ} (hσ : σ ≤ D.sum.radius 2) :
      latitudeMap (1 / 2) (t, v.2) ∉ latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ σ} := by
    have h3 := (D.tube 0).map_mem_core_iff neg_one_lt_zero ((hσ.trans_lt hv.1).trans hv.2) (hv' t)
    rw [FlatTube.core, D.map_tube] at h3
    exact fun h => (h3.1 h).not_gt (hσ.trans_lt hv.1)
  have h4 : latitudeMap (1 / 2) v ∈ D.sum.inner.source := by
    rw [D.sum.source_inner]
    exact h1 v.1 h2.le
  rw [hAB _ h4, hAB' _ h4, sideTerm, sideTerm, ← D.map_tube s,
    (D.tube s).circleTerm_map_congr (hv' v.1) fun t => ?_]
  rw [D.map_tube, hB _ (h1 t le_rfl), hB' _ (h1 t le_rfl)]
  simp only [MetricFrame.Stretch.components, h]

/-- **Elsewhere** there is no term. -/
theorem term_eq_zero (hr : 0 < r) (s : ℝ) (hA : F.IsConnection A) {x : M}
    (hx : x ∉ D.sum.cylinderPart) (hx' : x ∉ D.sum.inner '' (latitudeMap (1 / 2) ''
      {v | D.width / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ D.width})) : (D.family r).term s A x = 0 := by
  by_cases h : x ∈ D.sum.inner.target
  · obtain ⟨B, -, -, hAB⟩ := D.exists_term_inner_eq hr s hA
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ D.sum.inner.source, D.sum.inner p = x :=
      ⟨_, D.sum.inner.map_target h, D.sum.inner.right_inv h⟩
    rw [hAB p hp, sideTerm, FlatTube.circleTerm_of_notMem, smul_zero]
    rw [FlatTube.shell, D.map_tube]
    exact fun h => hx' (mem_image_of_mem _ h)
  · exact (D.isSplit hr s).term_eq_zero hA (fun q hq hqx => hx ⟨q, hq, hqx⟩) h

end LatitudeSum

end FurtherProofs.InstantonKnot
