/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FillBottom
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkFace
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkLevel
import Canon.Lemmas.FurtherTheorems.SLnInjective.ForkRemoval
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallArcBox
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallCap
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallFunnel
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallVertex

/-!
# A fork at a boundary edge in coordinates

The half-disc which widens from a strip of two strands at a boundary edge to a vertex beside the
port, with suitable heights, gives coordinates of the thickened half-plane in those of the face.  In
these coordinates the vertex and the strands of a fork at a wall are those over the face.

## Main definitions

* `FurtherTheorems.SLnInjective.Strip.forkHeight`: the heights.
* `FurtherTheorems.SLnInjective.Strip.forkCoords`: the coordinates.

## Main results

* `FurtherTheorems.SLnInjective.Strip.mem_vertexNearWall_iff`: the vertex.
* `FurtherTheorems.SLnInjective.Strip.mem_forkStrands_iff_of_notMem`: the strands.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Skein Skein.WebPicture Skein.FramedWeb TangleB.Curve

noncomputable section

namespace FurtherTheorems.SLnInjective

section Curves

variable {X Y Z X' Y' Z' : ℝ → ℝ} {b : Bool}
  {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}

/-- The framed points of a curve in front of a wall. -/
theorem mem_oriented_framedPoints_iff (hX : ∀ t, HasDerivAt X (X' t) t)
    (hY : ∀ t, HasDerivAt Y (Y' t) t) (hZ : ∀ t, HasDerivAt Z (Z' t) t) {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) (h0 : ∀ t ∈ s, 0 ≤ X t) :
    z ∈ oriented b (framedPoints (halfCurve X Y Z) s) ↔ ∃ t ∈ s, z ∈ upPairs (!₂[X t, Y t], Z t)
      (dirSign b • (!₂[X' t, Y' t], Z' t)) := by
  have h1 : framedPoints (halfCurve X Y Z) s = ⋃ t ∈ s, upPairs (!₂[X t, Y t], Z t)
      (!₂[X' t, Y' t], Z' t) := framedPoints_modelCurve_up
    (fun t _ => (hasDerivAt_modelVec (hX t) (hY t) (hZ t)).hasDerivWithinAt) h0 hs
  rw [h1, mem_oriented_iff]
  simp only [mem_iUnion, exists_prop, ← mem_oriented_iff, oriented_upPairs]
  rfl

/-- A framed point of a curve in front of a wall, in coordinates that keep the upward direction. -/
theorem IsUpCoords.mem_upPairs_iff {G : ModelVec → Space} (hG : IsUpCoords G) {c : ℝ → Space}
    {t x y h : ℝ} (hX : HasDerivAt X x t) (hY : HasDerivAt Y y t) (hZ : HasDerivAt Z h t)
    (h0 : 0 ≤ X t) (hc : (fun u => G (!₂[X u, Y u], Z u)) =ᶠ[𝓝 t] c) :
    z ∈ upPairs (!₂[X t, Y t], Z t) (dirSign b • (!₂[x, y], h)) ↔
      tangentPairMap (J' := 𝓡 3) (fun p : EuclideanHalfSpace 2 × ℝ => G (p.1.1, p.2)) z ∈
        upRay (c t) (dirSign b • deriv c t) := by
  have h1 := hasDerivAt_modelVec hX hY hZ
  have h2 := (hG.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
  rw [← hc.eq_of_nhds, ← hc.deriv_eq]
  exact (hG.mem_upRay_iff h1 h0 h2.differentiableAt.hasDerivAt (dirSign b)).symm

end Curves

namespace Strip

variable {N j n : ℕ} (T : Strip N j 2) {k : Fin 3} {ε : Fin 3 → ℝ} {e : ℝ} {a : Fin 2 → ℝ}
  {g : ℝ → ℝ → ℝ}

/-- The heights at a fork. -/
def forkHeight (e h : ℝ) : ℝ :=
  T.height e (h / 12 - 3 / 4)

/-- The coordinates at a fork in those of the thickened face. -/
def forkCoords (k : Fin 3) (ε : Fin 3 → ℝ) (g : ℝ → ℝ → ℝ) : ModelVec → Space :=
  portCoords (1 / 16) g (T.forkHeight (ε k)) (T.forkLevel k ε)

variable {T}

/-- The heights are affine. -/
theorem forkHeight_eq (e : ℝ) {h : ℝ} (hh : h ∈ Icc (-3 : ℝ) 21) :
    T.forkHeight e h = T.scale / 12 * h + (e * T.mid - 3 / 4 * T.scale) := by
  rw [forkHeight, height, T.squeeze_eq _ ⟨by linarith [hh.1], by linarith [hh.2]⟩]
  ring

/-- The heights change smoothly. -/
theorem isHeightChange_forkHeight (e : ℝ) : IsHeightChange (T.forkHeight e) := by
  obtain ⟨h1, h2⟩ := T.isHeightChange_height e
  refine ⟨h1.comp ((contDiff_id.div_const _).sub contDiff_const), fun h => ?_⟩
  have h3 : HasDerivAt (fun h : ℝ => h / 12 - 3 / 4) (1 / 12) h :=
    ((hasDerivAt_id h).div_const 12).sub_const _
  rw [show T.forkHeight e = T.height e ∘ fun h : ℝ => h / 12 - 3 / 4 from rfl,
    ((h1.differentiable (by simp) _).hasDerivAt.comp h h3).deriv]
  exact mul_pos (h2 _) (by norm_num)

/-- The places and heights at a fork are coordinates. -/
theorem isUpCoords_forkCoords (hg : T.IsFunnel k n a g) : IsUpCoords (T.forkCoords k ε g) :=
  isUpCoords_portCoords (by norm_num) hg.contDiff hg.deriv_pos (isHeightChange_forkHeight _)
    (T.contDiff_forkLevel k ε)

/-- The places of the strands of the strip. -/
theorem IsFunnel.strand_eq (hg : T.IsFunnel k n a g) (hj : j + 2 ≤ N) (i : Fin 2) :
    portPlace k - 1 + a i / 4 = portPlace k + (T.mid + T.scale * strandPos 2 i) := by
  have hl : j + i < N := by omega
  rw [← hg.place i ⟨j + i, hl⟩ rfl, strandPlace, T.strand i ⟨j + i, hl⟩ rfl]

/-- **The heights of the strands of the strip.** -/
theorem forkLevel_strand (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) (i : Fin 2) (s : ℝ) :
    T.forkLevel k ε s (portPlace k - 1 + a i / 4) = T.forkHeight (ε k) (endHeight i (16 * s)) := by
  have hl : j + i < N := by omega
  have h1 := hg.strand_eq hj i
  have h2 : |T.mid + T.scale * strandPos 2 i| ≤ 1 / 4 := by
    rw [← T.strand i ⟨j + i, hl⟩ rfl]
    exact abs_strandPos_div_le _
  have h3 : strandPos 2 i ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    fin_cases i <;> norm_num [strandPos]
  have h4 : T.place k (-1 / 2) ≤ portPlace k + (T.mid + T.scale * strandPos 2 i) := by
    rw [place, T.squeeze_eq _ ⟨by norm_num, by norm_num⟩]
    gcongr
    exacts [T.scale_pos.le, h3.1]
  have h5 := endHeight_mem_Icc i (16 * s)
  have h6 : ((i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ i.2
  have h7 : smoothTransition (64 * s - 2) * smoothTransition (5 / 2 - 160 * s) = 0 := by
    rcases le_total (64 * s) 2 with h | h
    · rw [smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · rw [smoothTransition.zero_of_nonpos (x := 5 / 2 - 160 * s) (by linarith), mul_zero]
  have e1 : 4 * (16 * s) - 2 = 64 * s - 2 := by ring
  have e2 : 5 / 2 - 10 * (16 * s) = 5 / 2 - 160 * s := by ring
  rw [forkHeight_eq _ ⟨by linarith [h5.1], by linarith [h5.2]⟩, h1, forkLevel, endHeight,
    heightTilt_port_of_le ε k h2, smoothTransition.zero_of_nonpos (x := 2 * N * _)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)), height,
    T.squeeze_eq _ ⟨by norm_num, by norm_num⟩, e1, e2]
  linear_combination T.scale * strandPos 2 i * h7

/-- The heights away from the edge. -/
theorem forkLevel_of_le {s : ℝ} (hs : 3 / 64 ≤ s) (y : ℝ) : T.forkLevel k ε s y =
    T.forkHeight (ε k) 0 - smoothTransition (2 * N * (T.place k (-1 / 2) - y)) *
      smoothTransition (2 * (y - portPlace k) + 3 / 2) * smoothTransition (35 / 8 - 3 * s) / 4 := by
  rw [forkLevel, smoothTransition.one_of_one_le (x := 64 * s - 2) (by linarith),
    smoothTransition.zero_of_nonpos (x := 5 / 2 - 160 * s) (by linarith), forkHeight, zero_div,
    zero_sub, neg_div]
  ring

/-- Away from the edge the other strands are below. -/
theorem forkCoords_apply_two (p : ModelVec) : T.forkCoords k ε g p 2 =
    T.forkHeight (ε k) p.2 - T.forkLevel k ε (1 / 16 * p.1 0) (g (p.1 0) (p.1 1)) :=
  rfl

/-- The width of a strip of two strands. -/
theorem scale_le (hj : j + 2 ≤ N) : T.scale ≤ 1 / 4 := by
  have hN : (2 : ℝ) ≤ N := by exact_mod_cast le_of_add_le_right hj
  rw [T.scale_eq hj]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- The heights of points that are not far below the strands. -/
theorem sub_le_forkHeight {h : ℝ} (hh : -3 ≤ h) :
    T.forkHeight e 0 - T.scale / 4 ≤ T.forkHeight e h := by
  refine le_trans (le_of_eq ?_)
    ((strictMono_of_deriv_pos (isHeightChange_forkHeight _).2).monotone hh)
  rw [forkHeight_eq _ ⟨by norm_num, by norm_num⟩, forkHeight_eq _ ⟨le_rfl, by norm_num⟩]
  ring

/-- Points that are not far below the strands. -/
theorem lt_forkCoords (hj : j + 2 ≤ N) {p : ModelVec} (hp : -3 ≤ p.2) (hs : 3 / 4 ≤ p.1 0) :
    -1 / 2 < T.forkCoords k ε g p 2 := by
  have h1 := T.sub_le_forkHeight (e := ε k) hp
  have h2 := scale_le (T := T) hj
  rw [forkCoords_apply_two, forkLevel_of_le (by linarith)]
  have h3 := mul_nonneg (mul_nonneg
    (smoothTransition.nonneg (2 * N * (T.place k (-1 / 2) - g (p.1 0) (p.1 1))))
    (smoothTransition.nonneg (2 * (g (p.1 0) (p.1 1) - portPlace k) + 3 / 2)))
    (smoothTransition.nonneg (35 / 8 - 3 * (1 / 16 * p.1 0)))
  linarith

/-- Points that are not far below the strands are above the other strands on the left, where they
pass behind the legs. -/
theorem forkCoords_pos (hj : j + 2 ≤ N) {p : ModelVec} (hp : -3 ≤ p.2)
    (hs : 3 / 4 ≤ p.1 0) (hs' : p.1 0 ≤ 18) {l : Fin N} (hl : (l : ℕ) < j)
    (hy : g (p.1 0) (p.1 1) = strandPlace k N l) : 0 < T.forkCoords k ε g p 2 := by
  have h1 := T.sub_le_forkHeight (e := ε k) hp
  have h2 := scale_le (T := T) hj
  have h4 : 1 ≤ 2 * N * (T.place k (-1 / 2) - strandPlace k N l) := by
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 l.pos
    have h3 : (l : ℝ) + 1 ≤ j := by exact_mod_cast hl
    rw [(T.place_eq k hj (y := -1 / 2) (by norm_num [abs_le])).1, strandPlace, strandPlace,
      strandPos, strandPos]
    push_cast
    field_simp
    linarith
  have h5 : 1 ≤ 2 * (strandPlace k N l - portPlace k) + 3 / 2 := by
    rw [strandPlace]
    linarith [abs_le.1 (abs_strandPos_div_le l)]
  rw [forkCoords_apply_two, forkLevel_of_le (by linarith), hy, smoothTransition.one_of_one_le h4,
    smoothTransition.one_of_one_le h5, smoothTransition.one_of_one_le (by linarith)]
  linarith

/-- The two strands are beside the vertex. -/
theorem IsFunnel.lt_place (hg : T.IsFunnel k n a g) (hj : j + 2 ≤ N) :
    (∀ i, 3 < a i) ∧ a 0 < a 1 := by
  refine ⟨fun i => ?_, ?_⟩
  · have h := hg.place i ⟨j + i, by omega⟩ rfl
    rw [strandPlace] at h
    linarith [_root_.abs_lt.1 (abs_strandPos_lt (⟨j + i, by omega⟩ : Fin N))]
  · have h0 := hg.strand_eq hj 0
    have h1 := hg.strand_eq hj 1
    have e0 : strandPos 2 0 = -1 / 2 := by norm_num [strandPos]
    have e1 : strandPos 2 1 = 1 / 2 := by norm_num [strandPos]
    rw [e0] at h0
    rw [e1] at h1
    linarith [T.scale_pos]

/-- **The arcs of a fork** in the coordinates of the face. -/
theorem forkCoords_arc (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) {i : Fin 2} {b t : ℝ}
    (hb : -(1 - 1 / (2 * (n : ℝ))) ≤ b) (hb' : b ≤ 1) (ht : 5 / 2 ≤ t) :
    T.forkCoords k ε g (!₂[forkDist i t, forkPlace (a i) b i t],
      b * smoothTransition (5 / 2 - t) + endHeight i (forkEnd i - t)) =
      faceArc (portPlace k - 1) (a i) b i t := by
  obtain ⟨hg0, hg1⟩ := hg.lt_place hj
  have h1 : g (forkDist i t) (forkPlace (a i) b i t) =
      portPlace k - 1 + forkPlace (a i) b i t / 4 := by
    rcases le_total (forkEnd i - 3) t with h | h
    · rw [(forkDist_forkPlace_of_ge i (a i) b h).2, hg.strand]
    · obtain ⟨h2, h3⟩ := forkPlace_mem i (hb'.trans (by linarith [hg0 i] : 1 ≤ a i)) t
      refine hg.far _ (lt_forkDist (by linarith) (by linarith)).le _ (hb.trans h2) (h3.trans ?_)
      fin_cases i
      exacts [hg1.le, le_rfl]
  rw [smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_add]
  ext l
  fin_cases l
  · exact one_div_mul_eq_div _ _
  · exact h1
  · refine (forkCoords_apply_two _).trans (sub_eq_zero.2 ?_)
    show T.forkHeight (ε k) (endHeight i (forkEnd i - t)) = T.forkLevel k ε (1 / 16 * forkDist i t)
      (g (forkDist i t) (forkPlace (a i) b i t))
    rw [h1]
    rcases le_total (forkEnd i - 3) t with h | h
    · obtain ⟨h2, h3⟩ := forkDist_forkPlace_of_ge i (a i) b h
      rw [h3, forkLevel_strand hj hg, h2]
      congr 2
      ring
    · have h2 := lt_forkDist (i := i) (m := 3 / 4) (t := t) (by linarith) (by linarith)
      rw [endHeight_of_le i (by linarith), forkLevel_of_le (by linarith), eq_comm, sub_eq_self]
      rcases le_or_gt (forkTime i t) (1 / 3) with h3 | h3
      · have h4 : T.place k (-1 / 2) ≤ portPlace k - 1 + a i / 4 := by
          rw [hg.strand_eq hj, place, T.squeeze_eq _ ⟨by norm_num, by norm_num⟩]
          gcongr
          · exact T.scale_pos.le
          · fin_cases i <;> norm_num [strandPos]
        rw [forkPlace, smoothStep_of_le h3, mul_zero, sub_zero, smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 h4))]
        ring
      rcases le_or_gt (2 / 3) (forkTime i t) with h4 | h4
      · rw [forkPlace, smoothStep_of_ge h4, mul_one, sub_sub_cancel,
          smoothTransition.zero_of_nonpos (x := 2 * _ + _) (by linarith)]
        ring
      · have h5 := lt_smoothHump (m := 1 / 3) h3 (by linarith)
        have h6 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        rw [forkDist, smoothTransition.zero_of_nonpos (x := 35 / 8 - _) (by linarith)]
        ring

/-- Points at the height of the legs of the vertex, in the coordinates of the face. -/
theorem forkCoords_leg (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) {t y : ℝ} (ht : 7 / 8 ≤ t)
    (hy : -(1 - 1 / (2 * (n : ℝ))) ≤ y) (hy' : y ≤ 1) :
    T.forkCoords k ε g (!₂[t, y], 0) = !₂[t / 16, portPlace k - 1 + y / 4, 0] := by
  obtain ⟨hg0, -⟩ := hg.lt_place hj
  have h1 : g t y = portPlace k - 1 + y / 4 := hg.far t ht y hy (by linarith [hg0 1])
  ext l
  fin_cases l
  · exact one_div_mul_eq_div _ _
  · exact h1
  · refine (forkCoords_apply_two _).trans (sub_eq_zero.2 ?_)
    show T.forkHeight (ε k) 0 = T.forkLevel k ε (1 / 16 * t) (g t y)
    rw [h1, forkLevel_of_le (by linarith), smoothTransition.zero_of_nonpos (x := 2 * _ + _)
      (by linarith)]
    ring

/-- The places of strands are not close to `1` and `-1`. -/
theorem abs_strandPos_lt_sub (l : Fin n) : |strandPos n l| < 1 - 1 / (2 * n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 l.pos
  have h0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  have h1 : ((l : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast l.2
  have h2 : (1 - 1 / (2 * n)) * n = (n : ℝ) - 1 / 2 := by
    field_simp
  rw [strandPos, abs_div, abs_of_pos hn, div_lt_iff₀ hn, h2, _root_.abs_lt]
  constructor <;> linarith

/-- **The vertex beside the port** is a vertex near the wall. -/
theorem mem_vertexNearWall_iff (hj : j + 2 ≤ N) (hg : T.IsFunnel k n a g) {b : Bool}
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    z ∈ vertexNearWall n b ↔ tangentPairMap (J' := 𝓡 3)
      (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
        oriented b (upFan n (portPlace k - 1)) := by
  have hfan : ∀ (l : Fin n) (t : ℝ), HasDerivAt (fun t => strandPos n l * fan (t - 1))
      (strandPos n l * deriv fan (t - 1)) t := fun l t =>
    (((contDiff_fan.differentiable (by simp) _).hasDerivAt.comp_sub_const t 1).const_mul _)
  have hc : ∀ (l : Fin n) (t : ℝ), HasDerivAt
      (fun t => (!₂[t / 16, fanGraph n (portPlace k - 1) l (t / 16), 0] : Space))
      ((1 / 16 : ℝ) • !₂[1, deriv (fanGraph n (portPlace k - 1) l) (t / 16), 0]) t := fun l t => by
    have h := (hasDerivAt_id t).div_const 16
    refine (EuclideanSurface.hasDerivAt_vec3 h (((contDiff_fanGraph n _ l).differentiable
      (by simp) _).hasDerivAt.comp t h) (hasDerivAt_const t 0)).congr_deriv ?_
    ext i
    fin_cases i <;> simp [mul_comm]
  have hn : ∀ l : Fin n, ∀ t ∈ Ici (1 : ℝ), ∀ᶠ u in 𝓝 t,
      T.forkCoords k ε g (!₂[u, strandPos n l * fan (u - 1)], 0) =
        !₂[u / 16, fanGraph n (portPlace k - 1) l (u / 16), 0] := fun l t ht => by
    have h1 : |strandPos n l * fan (t - 1)| < 1 - 1 / (2 * n) := by
      have h2 := fan_mem (sub_nonneg.2 (mem_Ici.1 ht))
      rw [abs_mul, abs_of_nonneg h2.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) h2.2).trans_lt (abs_strandPos_lt_sub l)
    have h2 := _root_.abs_lt.1 h1
    filter_upwards [Ioi_mem_nhds ((by norm_num : (7 / 8 : ℝ) < 1).trans_le ht),
      (hfan l t).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds h2)] with u hu hu'
    have h3 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    rw [forkCoords_leg hj hg (le_of_lt hu) hu'.1.le (by linarith [hu'.2]), fanGraph,
      mul_div_cancel₀ _ (by norm_num), mul_div_right_comm]
  rw [oriented_upFan, vertexNearWall, mem_oriented_iff]
  simp only [mem_iUnion, ← mem_oriented_iff]
  refine exists_congr fun l => ?_
  rw [mem_oriented_framedPoints_iff (fun t => hasDerivAt_id' t) (hfan l)
    (fun t => hasDerivAt_const t 0) (uniqueDiffOn_Ici 1) fun t ht => zero_le_one.trans ht]
  have h2 : ∀ t ∈ Ici (1 : ℝ), z ∈ upPairs (!₂[t, strandPos n l * fan (t - 1)], 0)
      (dirSign b • (!₂[1, strandPos n l * deriv fan (t - 1)], 0)) ↔ tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
      upRay !₂[t / 16, fanGraph n (portPlace k - 1) l (t / 16), 0]
        (dirSign b • !₂[1, deriv (fanGraph n (portPlace k - 1) l) (t / 16), 0]) := fun t ht => by
    rw [(isUpCoords_forkCoords hg).mem_upPairs_iff (hasDerivAt_id' t) (hfan l t)
      (hasDerivAt_const t 0) (zero_le_one.trans ht) (hn l t ht), (hc l t).deriv,
      smul_comm, upRay_smul _ _ (by norm_num)]
  constructor
  · rintro ⟨t, ht, h⟩
    exact ⟨⟨t / 16, by have := mem_Ici.1 ht; rw [mem_Ici]; linarith⟩, (h2 t ht).1 h⟩
  · rintro ⟨⟨t, ht⟩, h⟩
    have ht' : (1 : ℝ) ≤ 16 * t := by linarith [mem_Ici.1 ht]
    refine ⟨16 * t, ht', (h2 _ ht').2 ?_⟩
    rwa [mul_div_cancel_left₀ _ (by norm_num)]

/-- **The strands of a fork outside the half-ball**, in the coordinates of the face. -/
theorem mem_forkStrands_iff_of_notMem (hn : n = 2 ∨ n = 3) (hj : j + 2 ≤ N)
    (hg : T.IsFunnel k n a g) {b : Bool}
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hz : z.1 ∉ standardHalfBall) : z ∈ forkStrands n b a ↔
      (∃ i : Fin 2, ∃ t ∈ Ioc 3 (forkEnd i), tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
          upRay (faceArc (portPlace k - 1) (a i) (legPlace n i) i t)
            (dirSign b • deriv (faceArc (portPlace k - 1) (a i) (legPlace n i) i) t)) ∨
      3 < z.1.1.1 0 ∧ ∃ l : Fin n, (l : ℕ) + 2 < n ∧ tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
          upRay !₂[z.1.1.1 0 / 16, portPlace k - 1 + strandPos n l / 4, 0]
            (dirSign b • !₂[1, 0, 0]) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun h t =>
    (h.differentiable (by simp) t).hasDerivAt
  -- a point of a curve that is near the wall at first
  have hout : ∀ {p v : ModelVec}, 0 ≤ p.1 0 → |p.1 1| ≤ 1 → |p.2| ≤ 1 → z ∈ upPairs p v →
      z.1.1.1 0 = p.1 0 ∧ 3 < p.1 0 := fun {p v} hx hy hh h => by
    have he := fst_of_mem_upPairs h
    have e : (modelPoint p).1.1 = p.1 := congrArg Prod.fst (coe_modelPoint hx)
    refine ⟨by rw [he, e], ?_⟩
    by_contra! hx'
    refine hz (he ▸ ⟨fun l => ?_, abs_le.1 (hh.trans (by norm_num))⟩)
    rw [e]
    fin_cases l
    exacts [(abs_of_nonneg hx).trans_le hx', hy.trans (by norm_num)]
  rw [mem_forkStrands_iff]
  refine or_congr (exists_congr fun i => ?_) ?_
  · have h0 := _root_.abs_lt.1 (abs_strandPos_lt_sub (⟨n - 1 - i, by omega⟩ : Fin n))
    rw [strandPos_eq_legPlace (i := i) (by simp only; omega)] at h0
    have h1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    rw [mem_oriented_framedPoints_iff (hd (contDiff_forkDist i)) (hd (contDiff_forkPlace _ _ i))
      (hd (contDiff_forkHeight n i)) (uniqueDiffOn_Icc (by rw [forkEnd]; positivity))
      fun t => forkDist_nonneg]
    have h2 := fun t (ht : t ∈ Icc 0 (forkEnd i)) (h3 : 5 / 2 < t) =>
      (isUpCoords_forkCoords (ε := ε) hg).mem_upPairs_iff (b := b) (z := z)
        (hd (contDiff_forkDist i) t) (hd (contDiff_forkPlace (a i) (legPlace n i) i) t)
        (hd (contDiff_forkHeight n i) t) (forkDist_nonneg ht)
        (Filter.eventually_of_mem (Ioi_mem_nhds h3) fun u (hu : 5 / 2 < u) =>
          forkCoords_arc hj hg h0.1.le (by linarith [h0.2]) hu.le)
    refine exists_congr fun t => ⟨fun ⟨ht, h⟩ => ?_, fun ⟨ht, h⟩ => ?_⟩
    · have h3 : 3 < t := by
        by_contra! h3
        obtain ⟨h4, h5⟩ := forkDist_forkPlace_of_le i (a i) (legPlace n i) (t := t) (by linarith)
        have h6 : forkEnd i = 52 + 32 * ((i : ℕ) : ℝ) := rfl
        have h7 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
        refine (hout (forkDist_nonneg ht) ?_ ?_ h).2.not_ge (h4.trans_le h3)
        · exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
        · have h8 := smoothTransition.nonneg (5 / 2 - t)
          have h9 := smoothTransition.le_one (5 / 2 - t)
          dsimp only
          rw [endHeight_of_le i (by linarith), add_zero, abs_mul, abs_of_nonneg h8]
          exact mul_le_one₀ (abs_le.2 ⟨by linarith, by linarith⟩) h8 h9
      exact ⟨⟨h3, ht.2⟩, (h2 t ht (by linarith)).1 h⟩
    · have h3 : t ∈ Icc 0 (forkEnd i) := ⟨by linarith [ht.1], ht.2⟩
      exact ⟨h3, (h2 t h3 (by linarith [ht.1])).2 h⟩
  · rw [← exists_and_left]
    refine exists_congr fun l => ?_
    rw [and_left_comm]
    refine and_congr_right fun _ => ?_
    have h0 := _root_.abs_lt.1 (abs_strandPos_lt_sub l)
    have h1 : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    rw [oriented_wallStrand]
    set c := wallStrandPoint (strandPos n l) (strandPos n l) (strandPos n l) with hc
    have hc' : ∀ t, HasDerivAt c (deriv c t) t := fun t =>
      ((contDiff_wallStrandPoint _ _ _).differentiable (by simp) t).hasDerivAt
    have h2 : ∀ t : ℝ, 5 / 2 < t → T.forkCoords k ε g (c t) =
        !₂[t / 16, portPlace k - 1 + strandPos n l / 4, 0] := fun t ht => by
      rw [← forkCoords_leg (ε := ε) hj hg (by linarith) h0.1.le (by linarith), hc, wallStrandPoint,
        smoothTransition.zero_of_nonpos (x := 5 / 2 - t) (by linarith), sub_self, zero_mul,
        add_zero, mul_zero]
    have h3 : ∀ t : ℝ, 5 / 2 < t → HasDerivAt (T.forkCoords k ε g ∘ c)
        ((1 / 16 : ℝ) • !₂[1, 0, 0]) t := fun t ht => by
      refine ((EuclideanSurface.hasDerivAt_vec3 ((hasDerivAt_id' t).div_const 16)
        (hasDerivAt_const t (portPlace k - 1 + strandPos n l / 4))
          (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds ht) h2)
      ext l
      fin_cases l <;> simp
    have h4 : ∀ t : ℝ, 5 / 2 < t → (tangentPairMap (J' := 𝓡 3)
        (fun p : EuclideanHalfSpace 2 × ℝ => T.forkCoords k ε g (p.1.1, p.2)) z ∈
          upRay !₂[t / 16, portPlace k - 1 + strandPos n l / 4, 0] (dirSign b • !₂[1, 0, 0]) ↔
        z ∈ upPairs (c t) (dirSign b • deriv c t)) := fun t ht => by
      have h5 := (isUpCoords_forkCoords (ε := ε) hg).mem_upRay_iff (z := z) (hc' t)
        (by show 0 ≤ t; linarith) (h3 t ht) (dirSign b)
      rwa [smul_comm, upRay_smul _ _ (by norm_num), h2 t ht] at h5
    constructor
    · intro h
      obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 h
      have h7 := (abs_strandPos_lt_one l).le
      have h8 := smoothTransition.nonneg (5 / 2 - t)
      obtain ⟨h5, h6⟩ := hout (p := c t) ht (by simpa [hc, wallStrandPoint] using h7) (by
        show |strandPos n l * smoothTransition (5 / 2 - t)| ≤ 1
        rw [abs_mul, abs_of_nonneg h8]
        exact mul_le_one₀ h7 h8 (smoothTransition.le_one _)) h
      rw [show z.1.1.1 0 = t from h5]
      exact ⟨h6, (h4 t (by linarith [show 3 < t from h6])).2 h⟩
    · rintro ⟨h5, h⟩
      exact mem_iUnion₂.2 ⟨z.1.1.1 0, z.1.1.2, (h4 _ (by linarith)).1 h⟩

end Strip

section Face

variable {n : ℕ} {p : ℝ} {a b : Fin 2 → ℝ} {x : Bool} {y : TangentPair (𝓡 3) Space}

/-- Near the edge the arcs are the strands through the port. -/
theorem exists_mem_upRay_iff_faceArc (hy₀ : 0 ≤ y.1 0) (hy : y.1 0 < 1 / 8) :
    (∃ i : Fin 2, y ∈ upRay !₂[y.1 0, p + a i / 4, 0] (dirSign (!x) • !₂[1, 0, 0])) ↔
      ∃ i : Fin 2, ∃ t ∈ Ioc 3 (forkEnd i), y ∈ upRay (faceArc p (a i) (b i) i t)
        (dirSign x • deriv (faceArc p (a i) (b i) i) t) := by
  have h0 : dirSign (!x) = -dirSign x := by cases x <;> simp [dirSign]
  refine exists_congr fun i => ?_
  have h1 : ∀ t, forkEnd i - 3 ≤ t → upRay (faceArc p (a i) (b i) i t)
      (dirSign x • deriv (faceArc p (a i) (b i) i) t) =
        upRay !₂[(forkEnd i - t) / 16, p + a i / 4, 0] (dirSign (!x) • !₂[1, 0, 0]) :=
    fun t ht => by
      obtain ⟨h1, h2⟩ := faceArc_of_ge p (a i) (b i) i ht
      rw [h1, h2, smul_comm, ← upRay_smul _ (dirSign (!x) • _) (show (0 : ℝ) < 1 / 16 by norm_num),
        h0, neg_smul, neg_div, neg_smul, smul_neg]
  have h2 : 52 ≤ forkEnd i := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    rw [forkEnd]
    linarith
  constructor
  · intro h
    refine ⟨forkEnd i - 16 * y.1 0, ⟨by linarith, by linarith⟩, ?_⟩
    rwa [h1 _ (by linarith), sub_sub_cancel, mul_div_cancel_left₀ _ (by norm_num)]
  · rintro ⟨t, ht, h⟩
    have h3 : y.1 0 = forkDist i t / 16 := congrArg (fun p : Space => p 0) (fst_of_mem_upRay h)
    have h4 : forkEnd i - 3 ≤ t := by
      by_contra! h4
      linarith [lt_forkDist (i := i) (m := 2) (t := t) (by linarith [ht.1]) (by linarith)]
    rw [h1 t h4] at h
    have h5 : y.1 0 = (forkEnd i - t) / 16 :=
      congrArg (fun p : Space => p 0) (fst_of_mem_upRay h)
    rwa [h5]

/-- **A fork away from the edge** begins with the legs of the vertex. -/
theorem exists_faceArc_iff (hn : n = 2 ∨ n = 3) (hy : 1 / 8 ≤ y.1 0) :
    ((∃ i : Fin 2, ∃ t ∈ Icc 0 (forkEnd i), y ∈ upRay (faceArc p (a i) (legPlace n i) i t)
        (dirSign x • deriv (faceArc p (a i) (legPlace n i) i) t)) ∨
      ∃ l : Fin n, (l : ℕ) + 2 < n ∧
        y ∈ upRay !₂[y.1 0, p + strandPos n l / 4, 0] (dirSign x • !₂[1, 0, 0])) ↔
    y.1 0 ≤ 3 / 16 ∧ y ∈ oriented x (upFan n p) ∨
      (∃ i : Fin 2, ∃ t ∈ Ioc 3 (forkEnd i), y ∈ upRay (faceArc p (a i) (legPlace n i) i t)
        (dirSign x • deriv (faceArc p (a i) (legPlace n i) i) t)) ∨
      3 / 16 < y.1 0 ∧ ∃ l : Fin n, (l : ℕ) + 2 < n ∧
        y ∈ upRay !₂[y.1 0, p + strandPos n l / 4, 0] (dirSign x • !₂[1, 0, 0]) := by
  have hfan : y ∈ oriented x (upFan n p) ↔ ∃ l : Fin n,
      y ∈ upRay !₂[y.1 0, p + strandPos n l / 4, 0] (dirSign x • !₂[1, 0, 0]) := by
    rw [mem_oriented_upFan_iff, and_iff_right (by linarith)]
    simp only [graphRay, fanGraph_of_le hy, deriv_fanGraph_of_le hy]
  -- an arc near the vertex
  have harc : ∀ i : Fin 2, (∃ t ∈ Icc 0 3, y ∈ upRay (faceArc p (a i) (legPlace n i) i t)
      (dirSign x • deriv (faceArc p (a i) (legPlace n i) i) t)) ↔ y.1 0 ≤ 3 / 16 ∧
        y ∈ upRay !₂[y.1 0, p + legPlace n i / 4, 0] (dirSign x • !₂[1, 0, 0]) := fun i => by
    have h1 : ∀ t ≤ 3, upRay (faceArc p (a i) (legPlace n i) i t)
        (dirSign x • deriv (faceArc p (a i) (legPlace n i) i) t) =
          upRay !₂[t / 16, p + legPlace n i / 4, 0] (dirSign x • !₂[1, 0, 0]) := fun t ht => by
      obtain ⟨h1, h2⟩ := faceArc_of_le p (a i) (legPlace n i) i ht
      rw [h1, h2, smul_comm, upRay_smul _ _ (by norm_num)]
    constructor
    · rintro ⟨t, ht, h⟩
      rw [h1 t ht.2] at h
      have h2 : y.1 0 = t / 16 := congrArg (fun p : Space => p 0) (fst_of_mem_upRay h)
      exact ⟨by linarith [ht.2], by rwa [h2]⟩
    · rintro ⟨h2, h⟩
      refine ⟨16 * y.1 0, ⟨by linarith, by linarith⟩, ?_⟩
      rwa [h1 _ (by linarith), mul_div_cancel_left₀ _ (by norm_num)]
  have hIcc : ∀ i : Fin 2, Icc 0 (forkEnd i) = Icc 0 3 ∪ Ioc 3 (forkEnd i) := fun i => by
    have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    exact (Icc_union_Ioc_eq_Icc (by norm_num) (by rw [forkEnd]; linarith)).symm
  -- the legs
  have hlegs : (∃ l : Fin n, y ∈ upRay !₂[y.1 0, p + strandPos n l / 4, 0]
      (dirSign x • !₂[1, 0, 0])) ↔ (∃ i : Fin 2, y ∈ upRay !₂[y.1 0, p + legPlace n i / 4, 0]
        (dirSign x • !₂[1, 0, 0])) ∨ ∃ l : Fin n, (l : ℕ) + 2 < n ∧
          y ∈ upRay !₂[y.1 0, p + strandPos n l / 4, 0] (dirSign x • !₂[1, 0, 0]) := by
    constructor
    · rintro ⟨l, h⟩
      by_cases hl : (l : ℕ) + 2 < n
      · exact .inr ⟨l, hl, h⟩
      · refine .inl ⟨⟨n - 1 - l, by omega⟩, ?_⟩
        rwa [← strandPos_eq_legPlace (l := l) (by simp only; omega)]
    · rintro (⟨i, h⟩ | ⟨l, -, h⟩)
      · refine ⟨⟨n - 1 - i, by omega⟩, ?_⟩
        rwa [strandPos_eq_legPlace (i := i) (by simp only; omega)]
      · exact ⟨l, h⟩
  simp only [hIcc, mem_union, or_and_right, exists_or, harc, hfan, hlegs, exists_and_left]
  rcases le_or_gt (y.1 0) (3 / 16) with h | h
  · simp only [h, h.not_gt, true_and, false_and, or_false]
    exact or_right_comm
  · simp only [h, h.not_ge, true_and, false_and, false_or]

end Face

end FurtherTheorems.SLnInjective
