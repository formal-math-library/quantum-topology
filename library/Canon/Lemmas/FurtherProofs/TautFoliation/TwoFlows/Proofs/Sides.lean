/-
The sides of the circles at the short crossings.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ShortCrossing
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.RimOrbits
import Canon.Lemmas.FurtherProofs.TautFoliation.TwoFlows.Proofs.Lines

/-!
# The sides of the circles at the short crossings

At the foot of an orbit along a rim two circles cross.  On one side of the upper circle the orbits
go to the sink in the box, on the other one to the sink at the other end of a line.  On the two
sides of the lower circle they come from the source in the box and from that of such a line.

## Main results

* `RimField.FlowBoxes.exists_upper_sides`, `RimField.FlowBoxes.exists_lower_sides`
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- What holds for points near a point of the collar holds for points on lines near its line. -/
theorem IsFlowCollar.frequently_exists {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M}
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    {C : X × ℝ → M.carrier} (hC : IsFlowCollar E H C) {z : X} {t : ℝ} {P : M.carrier → Prop}
    (h : ∃ᶠ x in 𝓝 (C (z, t)), P x) : ∃ᶠ y in 𝓝 z, ∃ s, P (C (y, s)) := by
  have : Nonempty X := ⟨z⟩
  have h1 := (continuous_fst.tendsto _).comp
    (hC.contMDiffAt_coords (mem_range_self (z, t))).continuousAt.tendsto
  rw [hC.coords_collar] at h1
  refine h1.frequently ((h.and_eventually (hC.isLocalDiffeomorph.isOpen_range.mem_nhds
    (mem_range_self (z, t)))).mono fun x ⟨hx, hxr⟩ => ?_)
  exact ⟨(coords C x).2, by rwa [Function.comp_apply, Prod.mk.eta, IsFlowCollar.collar_coords hxr]⟩

namespace RimField.FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N} {U : Set M.carrier}
  {i : Fin N} {u : ℝ → ℂ} {w w' : ℂ}

/-- The points near an arc of a rim have linear coordinates. -/
theorem exists_arcCoordinates {o : Manifold.Orientation (𝓡 3) M.carrier}
    (ho : ∀ x ∈ (B.chart i).source,
      o.PreservesAt (Manifold.Orientation.euclidean 3) (B.chart i) x)
    (hu : IsRimOrbit (B.turning i) u w w') : ∃ g : M.carrier → ℝ × ℝ × ℝ,
      Tendsto g (𝓝 (B.point i (u 0, 0))) (𝓝 0) ∧ ∀ᶠ x in 𝓝 (B.point i (u 0, 0)),
        B.point i (arcPoint u (g x).1 (g x).2.1 (g x).2.2) = x := by
  set σ := B.turning i (u 0)
  obtain ⟨e, -, he, he0, -, hes, -⟩ := B.exists_rimChart ho hu.contDiff (hu.norm_eq 0)
    (hu.hasDerivAt 0) (mul_self_pos.2 (hu.turning_ne_zero (B.isTurning i) 0)) univ_mem
  refine ⟨fun x => (σ * e x 0, e x 1, e x 2), ?_, ?_⟩
  · have h1 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => (σ * y 0, y 1, y 2) := by fun_prop
    exact (h1.tendsto' 0 0 (by simp)).comp (he0 ▸ (e.continuousAt he).tendsto)
  · filter_upwards [e.open_source.mem_nhds he] with x hx
    exact (hes _ (e.map_source hx)).symm.trans (e.left_inv hx)

/-- **The orbits near an arc of a rim** go to the saddle at its end, to the sink in the box, or to
the sink at the other end of a line. -/
theorem exists_fate {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) (hU : IsOpen U)
    (hl : B.HasLinesIn U) (hu : IsRimOrbit (B.turning i) u w w') {g : M.carrier → ℝ × ℝ × ℝ}
    (hg : Tendsto g (𝓝 (B.point i (u 0, 0))) (𝓝 0)) (hgx : ∀ᶠ x in 𝓝 (B.point i (u 0, 0)),
      B.point i (arcPoint u (g x).1 (g x).2.1 (g x).2.2) = x) :
    ∃ j, B.HasLineIn U i j ∧ (∀ᶠ x in 𝓝 (B.point i (u 0, 0)),
      Tendsto (fun t => ψ t x) atTop (𝓝 (B.point i (w', 0))) ∨
      Tendsto (fun t => ψ t x) atTop (𝓝 (B.point i (0, -1))) ∨
      Tendsto (fun t => ψ t x) atTop (𝓝 (B.point j (0, -1)))) ∧
      ∃ᶠ x in 𝓝 (B.point i (u 0, 0)), Tendsto (fun t => ψ t x) atTop (𝓝 (B.point j (0, -1))) := by
  obtain ⟨j, hj, hout⟩ := hl.exists_hasLineIn hU hu.target_mem hψ
  have h1 := eventually_fate hψ hu (B.isLinearZero (k := 3) ⟨j, rfl⟩) hout
  refine ⟨j, hj, ?_, ?_⟩
  · filter_upwards [hg.eventually h1, hgx] with x ⟨h2, h3, h4⟩ hx
    rw [hx] at h2 h3 h4
    rcases lt_trichotomy (g x).1 0 with h | h | h
    exacts [.inr (.inl (h3 h)), .inl (h2 h), .inr (.inr (h4 h))]
  · have h2 : Tendsto (fun r : ℝ => (r, (0 : ℝ), (0 : ℝ))) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_id.prodMk continuous_const).tendsto' (0 : ℝ) 0 rfl).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (fun r => B.point i (arcPoint u r 0 0)) (𝓝[>] 0)
        (𝓝 (B.point i (u 0, 0))) := by
      have h4 : Tendsto (fun r => arcPoint u r 0 0) (𝓝 0) (𝓝 (u 0, 0)) := by
        have h5 : ContinuousAt (fun r : ℝ => sheetPoint (u 0) (cayley r) 1) 0 := by
          have h6 := (contDiffAt_cayley (a := 0) (by norm_num)).continuousAt
          exact ((Complex.continuous_ofReal.continuousAt.comp
            ((h6.add continuousAt_const).div_const 2)).mul continuousAt_const).prodMk
              ((h6.sub continuousAt_const).div_const 2)
        simpa [ContinuousAt, arcPoint, sheetPoint, cayley_zero] using h5
      exact ((B.continuousAt_point i (B.mem_box_rim (hu.norm_eq 0))).tendsto.comp h4).mono_left
        nhdsWithin_le_nhds
    refine h3.frequently (Eventually.frequently ?_)
    filter_upwards [h2.eventually h1, self_mem_nhdsWithin] with r hr hr0
    exact hr.2.2 hr0

/-- **The orbits near an arc of a rim** come from the saddle at its beginning, from the source in
the box, or from the source at the other end of a line. -/
theorem exists_fate' {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) (hU : IsOpen U)
    (hl : B.reverse.HasLinesIn U) (hu : IsRimOrbit (B.turning i) u w w')
    {g : M.carrier → ℝ × ℝ × ℝ} (hg : Tendsto g (𝓝 (B.point i (u 0, 0))) (𝓝 0))
    (hgx : ∀ᶠ x in 𝓝 (B.point i (u 0, 0)),
      B.point i (arcPoint u (g x).1 (g x).2.1 (g x).2.2) = x) :
    ∃ j, B.HasLineIn U j i ∧ (∀ᶠ x in 𝓝 (B.point i (u 0, 0)),
      Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0))) ∨
      Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (0, 1))) ∨
      Tendsto (fun t => ψ t x) atBot (𝓝 (B.point j (0, 1)))) ∧
      ∃ᶠ x in 𝓝 (B.point i (u 0, 0)), Tendsto (fun t => ψ t x) atBot (𝓝 (B.point j (0, 1))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  have hx : B.reverse.point i ((fun τ => u (-τ)) 0, 0) = B.point i (u 0, 0) := by
    simp [B.point_reverse]
  have hc : Tendsto (fun p : ℝ × ℝ × ℝ => (p.2.1, p.1, -p.2.2)) (𝓝 0) (𝓝 0) :=
    (show Continuous _ by fun_prop).tendsto' _ _ (by simp)
  obtain ⟨j, hj, h1, h2⟩ := exists_fate (B := B.reverse) (hn ▸ hψ.reverse) hU hl hu.reverse
    (g := fun x => ((g x).2.1, (g x).1, -(g x).2.2)) (by rw [hx]; exact hc.comp hg) (by
      rw [hx]
      filter_upwards [hgx] with x hx
      rwa [B.point_reverse, arcPoint_neg, neg_neg])
  rw [hx] at h1 h2
  simp only [B.point_reverse, neg_zero, neg_neg] at h1 h2
  have hlim : ∀ {x p : M.carrier}, Tendsto (fun t => ψ (-t) x) atTop (𝓝 p) →
      Tendsto (fun t => ψ t x) atBot (𝓝 p) := fun h =>
    (h.comp tendsto_neg_atBot_atTop).congr fun t => by simp
  exact ⟨j, hj.of_reverse, h1.mono fun x h => h.imp hlim (.imp hlim hlim), h2.mono fun x => hlim⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {C : X × ℝ → M.carrier}

variable {h : B.Settles} {h' : B.reverse.Settles} {o : Manifold.Orientation (𝓡 3) M.carrier}
  (ho : ∀ x ∈ (B.chart i).source, o.PreservesAt (Manifold.Orientation.euclidean 3) (B.chart i) x)
  (hC : IsFlowCollar E (toLinearZeroFlow h h') C) (hU : IsOpen U)
  (hu : IsRimOrbit (B.turning i) u w w') {z : X} {t : ℝ} (hz : C (z, t) = B.point i (u 0, 0))
include ho hC hU hu hz

/-- **The two sides of an upper circle** at a short crossing: the sink in the box, and the sink at
the other end of a line. -/
theorem exists_upper_sides (hl : B.HasLinesIn U) : ∃ j, B.HasLineIn U i j ∧
    (∀ᶠ y in 𝓝 z, y ∈ upperFeet (toLinearZeroFlow h h') C ∨ y ∈ goingTo C (B.point i (0, -1)) ∨
      y ∈ goingTo C (B.point j (0, -1))) ∧ ∃ᶠ y in 𝓝 z, y ∈ goingTo C (B.point j (0, -1)) := by
  obtain ⟨g, hg, hgx⟩ := exists_arcCoordinates ho hu
  obtain ⟨j, hj, h1, h2⟩ := exists_fate (toLinearZeroFlow h h').isFlow hU hl hu hg hgx
  rw [← hz] at h1 h2
  refine ⟨j, hj, ?_, (hC.frequently_exists h2).mono fun y ⟨s, hs⟩ => hC.tendsto_atTop_iff.1 hs⟩
  have h3 : Continuous fun y => C (y, t) := hC.continuous.comp (by fun_prop)
  filter_upwards [h3.continuousAt.eventually h1] with y hy
  exact hy.imp (fun h => ⟨_, (B.finite_zerosOf 2).mem_toFinset.2 (mem_iUnion.2
    ⟨i, w', hu.target_mem, rfl⟩), hC.tendsto_atTop_iff.1 h⟩)
      (.imp hC.tendsto_atTop_iff.1 hC.tendsto_atTop_iff.1)

/-- **The two sides of a lower circle** at a short crossing: the source in the box, and the source
at the other end of a line. -/
theorem exists_lower_sides (hl : B.reverse.HasLinesIn U) : ∃ j, B.HasLineIn U j i ∧
    (∀ᶠ y in 𝓝 z, y ∈ lowerFeet (toLinearZeroFlow h h') C ∨ y ∈ comingFrom C (B.point i (0, 1)) ∨
      y ∈ comingFrom C (B.point j (0, 1))) ∧ ∃ᶠ y in 𝓝 z, y ∈ comingFrom C (B.point j (0, 1)) := by
  obtain ⟨g, hg, hgx⟩ := exists_arcCoordinates ho hu
  obtain ⟨j, hj, h1, h2⟩ := exists_fate' (toLinearZeroFlow h h').isFlow hU hl hu hg hgx
  rw [← hz] at h1 h2
  refine ⟨j, hj, ?_, (hC.frequently_exists h2).mono fun y ⟨s, hs⟩ => hC.tendsto_atBot_iff.1 hs⟩
  have h3 : Continuous fun y => C (y, t) := hC.continuous.comp (by fun_prop)
  filter_upwards [h3.continuousAt.eventually h1] with y hy
  exact hy.imp (fun h => ⟨_, (B.finite_zerosOf 1).mem_toFinset.2 (mem_iUnion.2
    ⟨i, w, hu.source_mem, rfl⟩), hC.tendsto_atBot_iff.1 h⟩)
      (.imp hC.tendsto_atBot_iff.1 hC.tendsto_atBot_iff.1)

end RimField.FlowBoxes

end FurtherProofs.TautFoliation

end
