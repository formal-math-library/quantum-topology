/-
Bundles on the product pieces of a bifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.CylinderMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Paste
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Extend
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Forms
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceMap

/-!
# Bundles on product pieces

Let a bundle on a bifold of dimension four be a pull-back on a product piece.  Then the fibres of
the bundle of quaternion algebras are turned into those of the cylinder over the slice.

## Main definitions

* `FurtherProofs.Orbifold.Official.pieceTurn P k`: the isomorphisms of the fibres.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.toSection_eq`: sections.
* `FurtherProofs.Orbifold.Official.IsPiece.isCovered`: the isomorphism of the bundles.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb
open FurtherProofs.InstantonKnot.Official (exists_contDiff_quaternionTurn quaternionTurn
  quaternionTurn_mul quaternionTurn_mul_apply quaternionTurn_spinValue_of_mul)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}
  (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A}
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- Over the manifold over a bifold the fibres of the bundle are turned into those in the charts. -/
theorem isCovered_cover : (quaternionBundle g ho hA hB).cover.IsCovered
    (overQuaternions g hA hB).toMetricBundle (.refl _)
      fun y => quaternionTurn (rotation P (base y) (lift (proj y))) :=
  InstantonKnot.MetricBundle.isCovered_of_forall fun _ _ _ hφ =>
    (isInvariant_overQuaternions g ho hA hB).isSmoothAt_cover.2 hφ

/-- At a regular point a change of frames is the one to the chosen point and then that of the
chosen move. -/
theorem transition_eq {i : A.Index} {x : Coord n} {y : Over A} (hx : A.IsRegularPoint i x)
    (hy : proj y = A.chart i x) : P.transition i y.index x y.coord =
      rotation P (base y) (lift (proj y)) * turnChosen P i x := by
  obtain ⟨U, ψ, hU, hxU, hUd, hψx, hm, hψ, hc⟩ := A.exists_lift i y.index x hx.1 y.coord y.coord_mem
    (hy.symm.trans (chart_coord y).symm)
  obtain ⟨w, hw⟩ := exists_isFrameChange P (i := i) (j := y.index) ⟨hU, hUd, hm, hψ, hc⟩
  obtain ⟨-, -, r, -, -, hr, -, h1, -⟩ := exists_factor hw hxU hx.2
  rw [← hψx, ← hw.apply_eq hxU hx.2, h1, hr, hψx, Over.mk_coord, chosen, ← hy]

/-- The changes of frames of the chosen moves are rotations. -/
theorem isRotation_rotation_base (P : BifoldBundle A) (y : Over A) :
    IsRotation (rotation P (base y) (lift (proj y))) := by
  obtain ⟨U, ψ, h, hh, hU, -, hr, -⟩ :=
    exists_isFrameChange_move P (lift_mem_source y) (move_base y)
  exact hr ▸ hh.isRotation hU

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  [LindelofSpace W] [T2Space W] {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H' M] {S : Set M} [LindelofSpace M] [T2Space M]
  {A' : BifoldAtlas 3 J M S}

/-- The isomorphisms of the fibres of the cylinder over the slice and those of the bundle `P`. -/
def pieceTurn (P : BifoldBundle A) (k : A'.Index → A.Index) (q : ℝ × Bifold A') :
    ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] :=
  quaternionTurn (turnChosen P (k (Over.index (lift q.2 : Over A')))
    (timeCons q.1 (Over.coord (lift q.2 : Over A'))))

variable [Nonempty M] {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'} {q : ℝ × Bifold A'}
  (h : IsPiece g g' T c k)
include h

omit [LindelofSpace W] [T2Space W] in
private theorem IsPiece.chart_timeCons_coord {t : ℝ} (ht : t ∈ T) (y : Over A') :
    A.chart (k y.index) (timeCons t y.coord) = h.map (t, proj y) :=
  (h.chart_timeCons _ ht y.coord_mem).trans (congrArg (fun m => c (t, m)) (chart_coord y))

/-- **Sections** on a piece. -/
theorem IsPiece.toSection_eq {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) (hq : q.1 ∈ T) :
    toSection γ (h.map q) =
      pieceTurn P k q (toSection (fun i x => γ (k i) (timeCons q.1 x)) q.2) := by
  obtain ⟨U, t, ht, hU, hx, hr⟩ := exists_isFrameChange_toChosen P
    (h.timeCons_mem hq (Over.coord_mem (lift q.2 : Over A')))
  have h1 := ht.mul_zeroForm hγ hU
  have h2 := h.chart_timeCons_coord hq (lift q.2)
  rw [proj_lift] at h2
  rw [hx, hr, chosen, h2] at h1
  exact (quaternionTurn_spinValue_of_mul (hr ▸ ht.isRotation hU) (hγ.2.2.1 _ _) h1).symm

omit [LindelofSpace W] [T2Space W] [Nonempty M] in
private theorem IsPiece.isRegularPoint {t : ℝ} (ht : t ∈ T) {y : Over A'} (hy : y ∈ regular) :
    A.IsRegularPoint (k y.index) (timeCons t y.coord) := ⟨h.timeCons_mem ht y.coord_mem, by
  rw [h.axes_eq, GaugeAnalysis.WebProductCylinder.isFree_map]
  exact mem_regular_iff.1 hy⟩

/-- At regular points the changes of frames of the two bundles fit together. -/
private theorem IsPiece.transition_mul (hPQ : IsPullBack P Q T k) {t : ℝ} (ht : t ∈ T) {y : Over A'}
    (hy : y ∈ regular) {u : Over A} (hu : proj u = h.map (t, proj y)) :
    P.transition (k y.index) u.index (timeCons t y.coord) u.coord *
      rotation Q (base y) (lift (proj y)) = rotation P (base u) (lift (proj u)) *
        turnChosen P (k (Over.index (lift (proj y) : Over A')))
          (timeCons t (Over.coord (lift (proj y) : Over A'))) := by
  obtain ⟨z, hz⟩ : ∃ z : Over A', lift (proj y) = z := ⟨_, rfl⟩
  have h1 : proj z = proj y := hz ▸ proj_lift _
  have h2 : z ∈ regular := hz ▸ lift_mem_regular_iff.2 hy
  have h3 := h.isRegularPoint ht h2
  have h4 := h.isRegularPoint ht hy
  have h5 : A.chart (k z.index) (timeCons t z.coord) = h.map (t, proj y) :=
    h1 ▸ h.chart_timeCons_coord ht z
  have h6 := h.chart_timeCons_coord ht y
  have h7 : A.chart (k y.index) (timeCons t y.coord) = A.chart u.index u.coord :=
    h6.trans (hu.symm.trans (chart_coord u).symm)
  have h8 : A.IsRegularPoint u.index u.coord := ⟨u.coord_mem, not_not.1 fun h8 => by
    rw [← A.chart_mem_iff _ _ u.coord_mem, ← h7, A.chart_mem_iff _ _ h4.1] at h8
    exact h8 h4.2⟩
  -- the bundle over the slice
  have h9 : A'.IsRegularPoint z.index z.coord := ⟨z.coord_mem, mem_regular_iff.1 h2⟩
  have h10 := transition_eq (P := Q) (y := y) h9 ((chart_coord z).trans h1).symm
  have h11 : turnChosen Q z.index z.coord = 1 := hz ▸ turnChosen_index_coord Q (proj y)
  rw [h11, mul_one, ← hPQ _ _ _ _ h9 ⟨y.coord_mem, mem_regular_iff.1 hy⟩
    ((chart_coord z).trans (h1.trans (chart_coord y).symm)) _ ht] at h10
  rw [← h10, hz, ← transition_eq h3 (hu.trans h5.symm)]
  exact P.transition_comp _ _ _ _ _ _ h3 h4 h8 (h5.trans h6.symm) h7

/-- **The isomorphism of the bundles** on a piece. -/
theorem IsPiece.isCovered (hPQ : IsPullBack P Q T k) (ho : A.IsOriented)
    (hA : ∀ i, Convex ℝ (A.domain i)) (ho' : A'.IsOriented) (hA' : ∀ i, Convex ℝ (A'.domain i))
    {B : FrameOneForm A} (hB : P.IsConnection B) {B' : FrameOneForm A'} (hB' : Q.IsConnection B') :
    (quaternionBundle g' ho' hA' hB').toMetricBundle.cylinder.IsCovered
      (quaternionBundle g ho hA hB).toMetricBundle h.map (pieceTurn P k) := by
  rintro ⟨t, m⟩ hm
  obtain ⟨i, p, e, hi, hp, he, U, hU, hq⟩ := h.exists_isLift hm.1 m
  obtain ⟨r, hr⟩ := exists_isFrameChange P hU
  have h1 : (overQuaternions g' hA' hB').cylinder.IsCovered (overQuaternions g hA hB).toMetricBundle
      e fun q => quaternionTurn (r (timeCons q.1 (Over.coord q.2))) := by
    intro a b q hqe _ _
    obtain ⟨Λ, hΛ, hΛ'⟩ := exists_contDiff_quaternionTurn
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Coord 3)) 𝓘(ℝ, Coord 4) ∞
        fun q : ℝ × Over A' => timeCons q.1 (Over.coord q.2) :=
      timeEquiv.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space
        (Over.contMDiff_coord.comp contMDiff_snd))
    refine ((hΛ.contDiffAt.comp _ (hr.contDiffOn.contDiffAt
      (hU.1.mem_nhds (hq q hqe).2.1))).contMDiffAt.comp q h2.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hqe] with z hz
    refine ContinuousLinearMap.ext fun v => ?_
    have h3 (b : (overFrame g' hA').Index) (y : Over A') :
        ((overQuaternions g' hA' hB').turn b y).symm v = v := by
      rw [turn_overQuaternions]
      rfl
    refine (congrArg (fun d : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] => d _) (turn_overQuaternions g hA hB a (e z))).trans
      ((congrArg (quaternionTurn (r (timeCons z.1 (Over.coord z.2)))) (h3 b z.2)).trans
        (hΛ' _ (hr.isRotation (hq z hz).2.1) v).symm)
  have h2 := ((isCovered_cover g' ho' hA' hB').prod (.refl ℝ)).trans
    (h1.trans ((isCovered_cover g ho hA hB).symm contMDiffOn_id) he.contMDiffOn) contMDiffOn_id
  have h3 (q : ℝ × Over A') (hqe : q ∈ e.source) (hq' : q = (t, lift m) ∨ q.2 ∈ regular)
      (v : ℍ[ℝ]) : quaternionTurn (r (timeCons q.1 (Over.coord q.2)))
        (quaternionTurn (rotation Q (base q.2) (lift (proj q.2))) v) =
          quaternionTurn (rotation P (base (e q)) (lift (proj (e q))))
            (pieceTurn P k (q.1, proj q.2) v) := by
    obtain ⟨hqi, hqU, hqe'⟩ := hq q hqe
    have hs : q.1 ∈ T := (he.proj_mem_source hqe).1
    rcases hq' with rfl | hq'
    · have h3 : e (t, lift m) = lift (h.map (t, m)) := he.apply_lift
      have := neBot_isFree (A.axes (k i)) p
      have h4 := (hr.tendsto (hp ▸ hqU)).limUnder_eq
      rw [h3, proj_lift, proj_lift, (isInvariant_overQuaternions g ho hA hB).apply_lift,
        (isInvariant_overQuaternions g' ho' hA' hB').apply_lift, pieceTurn, ← hi, ← hp, ← h4]
      rfl
    · have h3 : r (timeCons q.1 (Over.coord q.2)) = P.transition (k (Over.index q.2))
          (Over.index (e q)) (timeCons q.1 (Over.coord q.2)) (Over.coord (e q)) := by
        rw [hqe', Over.index_mk, Over.coord_mk (hU.2.2.1 hqU), hqi]
        exact hr.apply_eq hqU (hqi ▸ (h.isRegularPoint hs hq').2)
      obtain ⟨V, w, hw, hV, -, hwz⟩ := exists_isFrameChange_toChosen P
        (h.timeCons_mem hs (Over.coord_mem (lift (proj q.2) : Over A')))
      rw [pieceTurn,
        ← quaternionTurn_mul_apply (hr.isRotation hqU) (isRotation_rotation_base Q q.2),
        ← quaternionTurn_mul_apply (isRotation_rotation_base P (e q)) (hwz ▸ hw.isRotation hV), h3,
        h.transition_mul hPQ hs hq' (he.proj_apply hqe)]
  exact ⟨e, _, he, fun a b q hqe => h2 a b q ⟨⟨mem_univ _, mem_univ _⟩, hqe, mem_univ _⟩,
    fun hqe hq' => LinearIsometryEquiv.ext fun v => (LinearIsometryEquiv.symm_apply_eq _).2
      (h3 _ hqe (hq'.imp id And.right) v)⟩

end FurtherProofs.Orbifold.Official
