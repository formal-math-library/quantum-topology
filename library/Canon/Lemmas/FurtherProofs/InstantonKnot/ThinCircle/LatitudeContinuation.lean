/-
Unique continuation on sums along the circles of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.Continuation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.PlaneFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.LatitudeTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.SumContinuation

/-!
# Unique continuation on sums along the circles of latitude

A cylinder is joined to the projective plane along a circle of latitude.  The terms of the equation
see the slices of the cylinder off a tube, and circles in the plane.  So a form orthogonal to the
range of the linearised equation is zero if it vanishes far out on the ends, for all metrics.

## Main results

* `FurtherProofs.InstantonKnot.CircleSum.IsSplit.exists_hasContinuation`: unique continuation.
* `FurtherProofs.InstantonKnot.LatitudeSum.mem_continuationData`: the equations for the circles of
  latitude, also after a change of the metric off the tube.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Kirby
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Split

variable {N : SliceDatum (𝓡 3)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L] [IsManifold (𝓡 4) ∞ L] {T' : MetricFrame (𝓡 4) L 4}
  {ℓ c ρ R : ℝ} {U : FlatTube T' ℓ c (-1) ρ} {u : ℝ × EuclideanSpace ℝ (Fin 3) → L}
  {S : CircleSum N.Slice L M u ℓ} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N}
  {G : T.Stretch} {Q : (M → FormSpace) → M → FormSpace} {F' : QuaternionBundle T'}
  {Q' : (L → FormSpace) → L → FormSpace}

namespace CircleSum

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The ends are the late parts of the side of the cylinder. -/
private theorem IsSplit.exists_outer_eq (h : S.IsSplit W G Q F' Q') : ∃ a > S.size 2,
    (∀ k, ∀ x ∈ (W.endAt k).map.target, ∃ t b, a < |t| ∧ S.outer (t, b) = x ∧
      ((W.endAt k).map.symm x).1 + Sum.elim (fun _ => -1) (fun _ => 1) k * a = t) ∧
    ∀ t, a < |t| → ∃ k, ∃ t', Sum.elim (fun _ => -1) (fun _ => 1) k * t' = |t| - a ∧
      ∀ b, S.outer (t, b) ∈ (W.endAt k).map.target ∧
        ((W.endAt k).map.symm (S.outer (t, b))).1 = t' := by
  obtain ⟨a, ha, h1, h2⟩ := h.exists_endAt_eq
  have ha0 : 0 < a := (S.size_pos.trans (S.strictMono_size (by decide))).trans ha
  refine ⟨a, ha, ?_, fun t ht => ?_⟩
  · intro k x hx
    obtain ⟨p, hp, rfl⟩ := (W.endAt k).map.image_source_eq_target.superset hx
    rw [(W.endAt k).map.left_inv hp]
    have hp := ((W.endAt k).mem_source_map p).1 hp
    rcases k with k | k <;> obtain rfl : k = 0 := Subsingleton.elim _ _
    · have hp : 0 < -1 * p.1 := hp
      refine ⟨p.1 - a, p.2, lt_abs.2 (.inr (by linarith)), (h1 p.1 (by linarith) p.2).symm, ?_⟩
      show p.1 + -1 * a = p.1 - a
      ring
    · have hp : 0 < 1 * p.1 := hp
      refine ⟨p.1 + a, p.2, lt_abs.2 (.inl (by linarith)), (h2 p.1 (by linarith) p.2).symm, ?_⟩
      show p.1 + 1 * a = p.1 + a
      ring
  · obtain ht' | ht' := lt_abs.1 ht
    · refine ⟨.inr 0, t - a, ?_, fun b => ?_⟩
      · rw [abs_of_pos (by linarith), Sum.elim_inr, one_mul]
      · have hp : ((t - a, b) : ℝ × N.Slice) ∈ (W.endAt (.inr 0)).map.source :=
          ((W.endAt (.inr 0)).mem_source_map _).2 (show 0 < 1 * (t - a) by linarith)
        have h3 := h2 (t - a) (by linarith) b
        rw [sub_add_cancel] at h3
        rw [← h3]
        exact ⟨(W.endAt (.inr 0)).map.map_source hp,
          congrArg Prod.fst ((W.endAt (.inr 0)).map.left_inv hp)⟩
    · refine ⟨.inl 0, t + a, ?_, fun b => ?_⟩
      · rw [abs_of_neg (by linarith), Sum.elim_inl]
        ring
      · have hp : ((t + a, b) : ℝ × N.Slice) ∈ (W.endAt (.inl 0)).map.source :=
          ((W.endAt (.inl 0)).mem_source_map _).2 (show 0 < -1 * (t + a) by linarith)
        have h3 := h1 (t + a) (by linarith) b
        rw [add_sub_cancel_right] at h3
        rw [← h3]
        exact ⟨(W.endAt (.inl 0)).map.map_source hp,
          congrArg Prod.fst ((W.endAt (.inl 0)).map.left_inv hp)⟩

/-- **Unique continuation** for equations whose terms see the slices and the circles. -/
theorem IsSplit.exists_hasContinuation [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
    [CompactSpace L] [T2Space L] [PreconnectedSpace L] (h : S.IsSplit W G Q F' Q') (hu : U.map = u)
    (hℓ : 0 < ℓ) (hc : c ≠ 0) (hR : S.radius 2 < R / 2) (hρ : R < ρ) : ∃ a > S.size 2,
      (∀ r > 0, W.SeesSlices (S.leaf a R) r) ∧
        ∀ (G' : T.Stretch) r, (F.stretch G').HasContinuation (S.leaf a R) {x | r < W.time x} := by
  subst hu
  obtain ⟨a, ha, h1, h2⟩ := h.exists_outer_eq
  refine ⟨a, ha, fun r hr x y hxy => ⟨fun hy => ?_, ?_⟩, fun G' r f g hfg h0 => ?_⟩
  · have key {x : M} (hx : r ≤ W.time x) : ∃ q : ℝ × N.Slice, a < |q.1| ∧ q ∈ S.outer.source ∧
        S.outer q = x := by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (hr.trans_le hx)
      obtain ⟨t, b, ht, h3, -⟩ := h1 k _ ((W.endAt k).map.map_source hp)
      exact ⟨(t, b), ht, mem_source_outer_of_notMem fun h => (h.1.trans_lt ha).not_gt ht, h3⟩
    have hxy' : x ∈ S.outer.target ∨ y ∈ S.outer.target := by
      refine hxy.imp (fun h => ?_) fun h => ?_ <;>
      · obtain ⟨q, -, hq, rfl⟩ := key h
        exact S.outer.map_source hq
    obtain ⟨t, b, c, h3, h4, rfl, rfl, -⟩ := exists_outer_of_mem_leaf ha hR hρ hy hxy'
    have ht : a < |t| := by
      obtain h5 | h5 := hxy <;> obtain ⟨q, hq, hq', e⟩ := key h5
      · rwa [S.outer.injOn hq' (mem_source_outer_of_notMem h3) e] at hq
      · rwa [S.outer.injOn hq' (mem_source_outer_of_notMem h4) e] at hq
    obtain ⟨k, t', -, h5⟩ := h2 t ht
    exact ⟨k, (h5 b).1, (h5 c).1, (h5 c).2.trans (h5 b).2.symm⟩
  · rintro ⟨k, hx, hy, e⟩
    obtain ⟨t, b, ht, hb, rfl⟩ := h1 k x hx
    obtain ⟨t', c, -, hc, rfl⟩ := h1 k y hy
    rw [e] at hc
    exact .inl ⟨_, b, c, hb, hc, fun h => absurd h ht.not_ge⟩
  · refine CircleSum.ae_eq_zero_of_leaves rfl hfg
      QuaternionBundle.isParallelSymbol_imaginarySymbol.adjoint
      isDiracSymbol_imaginarySymbol.adjoint h.isIdentification_outer.toIsIdentification
      h.isIdentification_inner.toIsIdentification hℓ hc ha hR hρ (b := max a (a + r)) ?_
    filter_upwards [h0] with x hx
    rintro ⟨q, hq, rfl⟩
    have hq : max a (a + r) < |q.1| := hq
    obtain ⟨hq, hq'⟩ := max_lt_iff.1 hq
    obtain ⟨k, t, h3, h4⟩ := h2 q.1 hq
    have h5 := W.time_eq (h4 q.2).1
    rw [(h4 q.2).2] at h5
    exact hx (show r < W.time (S.outer q) by linarith)

end CircleSum

end Split

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {N : SliceDatum (𝓡 3)} {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} {r : ℝ}

namespace LatitudeSum

variable (D : LatitudeSum W)

/-- The terms see the slices and the circles. -/
theorem dependsOn_leaf (hr : 0 < r) (s a : ℝ) :
    F.DependsOn (D.sum.leaf a D.width) ((D.family r).term s) := by
  intro A B x hA hB hAB
  have h := D.isSplit hr s
  by_cases hx : x ∈ D.sum.cylinderPart
  · obtain ⟨q, hq, rfl⟩ := hx
    by_cases hq' : q.2 ∈ D.sum.closedTube
    · rw [h.term_outer_eq_zero hA hq hq', h.term_outer_eq_zero hB hq hq']
    · exact h.term_outer_congr hA hB hq fun y hy => hAB _
        (.inl ⟨q.1, q.2, y, rfl, rfl, fun _ => ⟨hq', fun ⟨p, hp, h⟩ => hy p hp h⟩⟩)
  by_cases hx' : x ∈ D.sum.inner '' (latitudeMap (1 / 2) ''
      {v | D.width / 2 ≤ ‖v.2‖ ∧ ‖v.2‖ ≤ D.width})
  · obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx'
    have h1 := D.radius_lt
    have h2 := D.sum.radius_pos
    have h3 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
    exact D.term_inner_congr hr s hA hB ⟨by linarith [hv.1], by linarith [hv.2]⟩ fun t => hAB _
      (.inr ⟨v, (t, v.2), rfl, rfl, rfl, hv⟩)
  · rw [D.term_eq_zero hr s hA hx hx', D.term_eq_zero hr s hB hx hx']

/-- **The equations for the circles of latitude** have unique continuation from the ends, also after
a change of the metric off the tube. -/
theorem mem_continuationData [BoundarylessManifold I M] [SigmaCompactSpace M] (hr : 0 < r) (s : ℝ)
    {G : T.Stretch} {τ : (M → FormSpace) → M → FormSpace} {C : Set ProjectivePlane}
    (hC : Disjoint C (latitudeMap (1 / 2) '' {v | ‖v.2‖ ≤ 4 * D.width}))
    (hG : ∀ x ∉ D.sum.inner '' C, G.toFun x = (D.metric s).toFun x)
    (hτ : ∀ A, F.IsConnection A → τ A = (D.family r).term s A) {R : ℝ} (hR : 0 < R) :
    (G, τ) ∈ W.continuationData R := by
  have h1 := D.radius_lt
  have h2 := D.sum.radius_pos
  have h3 : D.sum.radius 0 < D.sum.radius 2 := D.sum.strictMono_radius (by decide)
  have := Circuit.preconnectedSpace_projectivePlane
  obtain ⟨a, -, h4, h5⟩ := (D.isSplit hr s).exists_hasContinuation (D.map_tube s) Real.pi_pos
    one_ne_zero (R := D.width) (by linarith) (by linarith)
  refine ⟨⟨0, le_rfl, hR, fun x hx => ?_⟩, _, h4 R hR, h5, fun A B x hA hB hAB => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := (D.isSplit hr s).mem_cylinderPart hx
    have h6 : C ⊆ D.sum.inner.source := fun p hp => by
      rw [D.sum.source_inner]
      refine fun h => disjoint_left.1 hC hp (image_mono (fun v hv => ?_) h)
      exact (show ‖v.2‖ ≤ D.sum.radius 0 from hv).trans (by linarith)
    rw [hG _ fun ⟨p, hp, h⟩ => D.sum.outer_notMem hq (h ▸ D.sum.inner.map_source (h6 hp)),
      (D.isSplit hr s).metric_eq_one hq]
  · show τ A x = τ B x
    rw [hτ A hA, hτ B hB]
    exact D.dependsOn_leaf hr s a hA hB hAB

end LatitudeSum

end FurtherProofs.InstantonKnot
