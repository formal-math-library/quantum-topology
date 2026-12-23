/-
The chosen points over a bifold in the charts, with the changes of charts and frames to them.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.MoveFrames

/-!
# Changes of charts to the chosen points

Functions on a bifold are known at the chosen points of the manifold over it.  To read them in a
chart, we choose at each point a change of charts to the chosen point, and we take the change of
frames along it, also at singular points.

## Main definitions

* `FurtherProofs.Orbifold.Official.chosen`: the chosen point over a point of a chart.
* `FurtherProofs.Orbifold.Official.toChosen`: a change of charts to the chosen point.
* `FurtherProofs.Orbifold.Official.turnChosen`: the change of frames to the chosen point.

## Main result

* `FurtherProofs.Orbifold.Official.exists_factor`: at a free point each change of charts is the
  one to the chosen point and then a move.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} [LindelofSpace M] [T2Space M] {A : BifoldAtlas n I M S}

/-- The chosen point of the manifold over the bifold at a point of a chart. -/
def chosen (i : A.Index) (x : Coord n) : Over A := lift (A.chart i x : Bifold A)

theorem chart_chosen (i : A.Index) (x : Coord n) :
    A.chart (chosen i x).index (chosen i x).coord = A.chart i x :=
  (chart_coord _).trans (proj_lift (X := Bifold A) (A.chart i x))

/-- A change of charts to the chosen point; there it is the identity. -/
theorem exists_toChosen {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    ∃ U ψ, A.IsLift i (chosen i x).index.1 U ψ ∧ x ∈ U ∧ ψ x = (chosen i x).coord ∧
      (i = (chosen i x).index → x = (chosen i x).coord → ψ = id) := by
  by_cases h : i = (chosen i x).index ∧ x = (chosen i x).coord
  · have h1 : ∀ j, i = j → A.IsLift i j (A.domain i) id := by
      rintro _ rfl
      exact ⟨A.isOpen_domain i, Subset.rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩
    exact ⟨_, id, h1 _ h.1, hx, h.2, fun _ _ => rfl⟩
  · obtain ⟨U, ψ, hU, hxU, hUd, hψ, hm, hs, hp⟩ := A.exists_lift i _ x hx _
      (chosen i x).coord_mem (chart_chosen i x).symm
    exact ⟨U, ψ, ⟨hU, hUd, hm, hs, hp⟩, hxU, hψ, fun h2 h3 => (h ⟨h2, h3⟩).elim⟩

open scoped Classical in
/-- A change of charts to the chosen point. -/
def toChosen (i : A.Index) (x : Coord n) : Coord n → Coord n :=
  if hx : x ∈ A.domain i then (exists_toChosen hx).choose_spec.choose else id

/-- The change of frames to the chosen point, also at a singular point. -/
def turnChosen (P : BifoldBundle A) (i : A.Index) (x : Coord n) : End3 :=
  limUnder (𝓝[{y | IsFree (A.axes i) y}] x) fun y =>
    P.transition i (chosen i x).index y (toChosen i x y)

theorem exists_isFrameChange_toChosen (P : BifoldBundle A) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : ∃ U h, IsFrameChange P i (chosen i x).index U (toChosen i x) h ∧
      x ∈ U ∧ toChosen i x x = (chosen i x).coord ∧ h x = turnChosen P i x := by
  obtain ⟨h1, h2, h3, -⟩ := (exists_toChosen hx).choose_spec.choose_spec
  rw [← show toChosen i x = _ from dif_pos hx] at h1 h3
  obtain ⟨h, hh⟩ := exists_isFrameChange P h1
  have := neBot_isFree (A.axes i) x
  exact ⟨_, h, hh, h2, h3, ((hh.tendsto h2).limUnder_eq).symm⟩

theorem chosen_index_coord (p : Bifold A) :
    chosen (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = lift p := by
  rw [chosen, chart_coord, proj_lift]

theorem toChosen_index_coord (p : Bifold A) :
    toChosen (Over.index (lift p : Over A)).1 (Over.coord (lift p : Over A)) = id := by
  rw [toChosen, dif_pos (Over.coord_mem _)]
  refine (exists_toChosen (Over.coord_mem _)).choose_spec.choose_spec.2.2.2 ?_ ?_ <;>
    rw [chosen_index_coord]

theorem turnChosen_index_coord (P : BifoldBundle A) (p : Bifold A) :
    turnChosen P (Over.index (lift p : Over A)) (Over.coord (lift p : Over A)) = 1 := by
  have := neBot_isFree (A.axes (Over.index (lift p : Over A))) (Over.coord (lift p : Over A))
  rw [turnChosen, toChosen_index_coord, chosen_index_coord]
  refine (tendsto_const_nhds.congr' ?_).limUnder_eq
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds ((A.isOpen_domain _).mem_nhds (Over.coord_mem _))] with x hx hxd
  exact (P.transition_self _ _ ⟨hxd, hx⟩).symm

variable {P : BifoldBundle A} {i : A.Index} {j : charts A} {U : Set (Coord n)}
  {φ : Coord n → Coord n} {r : Coord n}

theorem proj_mk_of_isLift (hl : A.IsLift i j U φ) (hr : r ∈ U) :
    (proj (Over.mk j (φ r)) : Bifold A) = A.chart i r :=
  (proj_mk (hl.2.2.1 hr)).trans (hl.2.2.2.2 r hr)

/-- At a free point each change of charts to the manifold over the bifold is the one to the chosen
point and then a move. -/
theorem exists_factor {h : Coord n → End3} (H : IsFrameChange P i j U φ h) (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) : ∃ W ψ k, IsFrameChange P (chosen i r).index j W ψ k ∧
      (chosen i r).coord ∈ W ∧
        k (chosen i r).coord = rotation P (base (Over.mk j (φ r))) (chosen i r) ∧
          (∀ x ∈ W, move (base (Over.mk j (φ r))) (Over.mk (chosen i r).index x) =
            Over.mk j (ψ x)) ∧ h r = k (chosen i r).coord * turnChosen P i r ∧
              jacobian φ r = jacobian ψ (chosen i r).coord * jacobian (toChosen i r) r := by
  have hd := H.isLift.2.2.1 hr
  have h1 : lift (proj (Over.mk j (φ r))) = chosen i r :=
    congrArg lift (proj_mk_of_isLift H.isLift hr)
  obtain ⟨W, ψ, k, hk, hW, hψ, hkr, hm⟩ :=
    exists_isFrameChange_move P (lift_mem_source (Over.mk j (φ r))) (move_base _)
  rw [Over.index_mk, h1] at hk hm
  rw [Over.coord_mk hd, h1] at hψ
  rw [h1] at hW hkr
  obtain ⟨V, t, ht, hV, htr, htc⟩ := exists_isFrameChange_toChosen P (H.isLift.2.1 hr)
  have h2 := ht.trans hk
  have h3 : r ∈ V ∩ toChosen i r ⁻¹' W := ⟨hV, by rwa [mem_preimage, htr]⟩
  have h4 := eventuallyEq_of_isFree H.isLift h2.isLift hr h3 hf (by
    rw [Function.comp_apply, htr, hψ])
  refine ⟨W, ψ, k, hk, hW, hkr, hm, ?_, ?_⟩
  · rw [H.eq_of_eventuallyEq h2 hr h3 h4, htr, htc]
  · have h5 := hk.contDiffAt hW
    rw [← htr] at h5 ⊢
    rw [jacobian_congr_of_eventuallyEq h4, jacobian_comp (h5.differentiableAt (by simp))
      ((ht.contDiffAt hV).differentiableAt (by simp))]

end FurtherProofs.Orbifold.Official
