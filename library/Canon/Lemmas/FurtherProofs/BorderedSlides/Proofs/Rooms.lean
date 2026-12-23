/-
Components of the complement of the curves off a closed set.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.FingerWay

/-!
# Rooms

A room of a curve system off a closed set is a component of the complement of the curves and of the
set.  Off the set, every point near a point of the curves is in a room that reaches that point, and
a set that no alpha curve meets joins its rooms through the beta curves.

## Main definitions

* `FurtherProofs.BorderedSlides.room`: the room of a point.

## Main results

* `FurtherProofs.BorderedSlides.exists_side_room`: the sides of the edges next to a room.
* `FurtherProofs.BorderedSlides.reflTransGen_room`: rooms are joined.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology
open Canon.Floer.Heegaard Canon.Floer.Heegaard.CurveSystem Canon.Floer.Heegaard.Nice
open Canon.Floer.Heegaard.Examples (E2)

noncomputable section

namespace FurtherProofs.BorderedSlides

section Basic

variable {S : Type*} [TopologicalSpace S] {m k : ℕ}

/-- The component of a point off the curves and off a set. -/
def room (H : CurveSystem S m k) (Z : Set S) (z : S) : Set S :=
  connectedComponentIn (H.complement \ Z) z

variable {H : CurveSystem S m k} {Z : Set S} {y z : S}

/-- Rooms are connected. -/
theorem isPreconnected_room : IsPreconnected (room H Z z) :=
  isPreconnected_connectedComponentIn

/-- Rooms are off the curves and off the set. -/
theorem room_subset : room H Z z ⊆ H.complement \ Z :=
  connectedComponentIn_subset _ _

/-- A point off the curves and the set is in its room. -/
theorem mem_room (hz : z ∈ H.complement) (hzZ : z ∉ Z) : z ∈ room H Z z :=
  mem_connectedComponentIn ⟨hz, hzZ⟩

/-- A room is the room of each of its points. -/
theorem room_eq (h : y ∈ room H Z z) : room H Z y = room H Z z :=
  (connectedComponentIn_eq h).symm

/-- A connected set off the curves and the set that meets a room lies in it. -/
theorem subset_room {T : Set S} (hT : IsPreconnected T) (hsub : T ⊆ H.complement \ Z)
    (hy : y ∈ T) (hyz : y ∈ room H Z z) : T ⊆ room H Z z :=
  room_eq hyz ▸ hT.subset_connectedComponentIn hy hsub

end Basic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {o : Canon.ManifoldOrientation (𝓡 2) S} {m k : ℕ}
  {H : CurveSystem S m k} (F : H.CurveFrame o) {Z : Set S} (hZ : IsClosed Z) {x z : S}

section Closure

include F hZ

/-- Rooms are open. -/
theorem isOpen_room : IsOpen (room H Z z) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  exact (F.isOpen_complement.sdiff hZ).connectedComponentIn

/-- A point off the curves and the set in the closure of a room is in the room. -/
theorem mem_room_of_mem_closure (hx : x ∈ H.complement) (hxZ : x ∉ Z)
    (h : x ∈ closure (room H Z z)) : x ∈ room H Z z := by
  obtain ⟨y, hy, hyz⟩ := mem_closure_iff.1 h _ (isOpen_room F hZ) (mem_room hx hxZ)
  rw [← room_eq hyz, room_eq hy]
  exact mem_room hx hxZ

/-- Near a point off the set all rooms reach the point. -/
theorem eventually_mem_closure_room (hx : x ∉ Z) :
    ∀ᶠ y in 𝓝 x, y ∈ H.complement → x ∈ closure (room H Z y) := by
  by_cases hxc : x ∈ H.complement
  · filter_upwards [(isOpen_room F hZ).mem_nhds (mem_room hxc hx)] with y hy _
    rw [room_eq hy]
    exact subset_closure (mem_room hxc hx)
  · obtain ⟨M, hM, hxM, hMZ, h⟩ := F.exists_germ_nhd hxc hZ.isOpen_compl hx
    filter_upwards [hM.mem_nhds hxM] with y hy hyc
    obtain ⟨f, L, hg, T, hTs, hT, hyT, hfT⟩ := h y ⟨hy, hyc⟩
    refine closure_mono (subset_room hT (hTs.trans fun q hq => ⟨hq.2, hMZ hq.1⟩) hyT
      (mem_room hyc (hMZ hy))) (mem_closure_of_tendsto hg.tendsto hfT)

/-- An edge that a room reaches has a side in the room. -/
theorem exists_side_room {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i)
    (huZ : F.core a i u ∉ Z) (hcl : F.core a i u ∈ closure (room H Z z)) :
    ∃ v, ∀ᶠ s in 𝓝[>] 0, F.band a i (u, sgn v * s) ∈ room H Z z := by
  have hy : F.core a i u ∉ H.complement := fun hc =>
    ((mem_complement_iff a).1 hc).1 (F.core_mem_circleUnion a i u)
  obtain ⟨M, hM, hyM, hMZ, hbox⟩ := F.exists_germ_nhd hy hZ.isOpen_compl huZ
  obtain ⟨y, hyM, hyz⟩ := mem_closure_iff.1 hcl M hM hyM
  obtain ⟨f, L, hg, T, hTs, hT, hyT, hfT⟩ := hbox y ⟨hyM, (room_subset hyz).1⟩
  have hTR : T ⊆ room H Z z :=
    subset_room hT (hTs.trans fun q hq => ⟨hq.2, hMZ hq.1⟩) hyT hyz
  cases hg with
  | corner d hd => exact absurd (show F.core a i u ∈ H.crossings from hd ▸ d.1.2) hu
  | side b j s v hs hsy =>
    obtain rfl : b = a := by
      by_contra hne
      obtain rfl : b = !a := by cases a <;> cases b <;> simp_all
      exact hu ((mem_crossings_iff a).2
        ⟨F.core_mem_circleUnion a i u, hsy ▸ F.core_mem_circleUnion (!a) j s⟩)
    obtain ⟨rfl, n, rfl⟩ := F.eq_of_core_eq hsy.symm
    exact ⟨v, hfT.mono fun w hw => F.band_add_int b i u _ n ▸ hTR hw⟩

/-- Next to an edge a side stays in a room. -/
theorem eventually_side_room {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i)
    (huZ : F.core a i u ∉ Z) {v : Bool}
    (hv : ∀ᶠ s in 𝓝[>] 0, F.band a i (u, sgn v * s) ∈ room H Z z) :
    ∀ᶠ u' in 𝓝 u, ∀ᶠ s in 𝓝[>] 0, F.band a i (u', sgn v * s) ∈ room H Z z := by
  obtain ⟨ε, hε, hbox⟩ := F.exists_box hu hZ.isOpen_compl huZ
  set g : ℝ × ℝ → S := fun q => F.band a i (q.1, sgn v * q.2)
  have hT : IsPreconnected (g '' (Ioo (u - ε) (u + ε) ×ˢ Ioo 0 ε)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ ((F.continuous_band a i).comp
      (continuous_fst.prodMk (continuous_const.mul continuous_snd))).continuousOn
  have hsub : g '' (Ioo (u - ε) (u + ε) ×ˢ Ioo 0 ε) ⊆ H.complement \ Z := by
    rintro _ ⟨⟨u', w⟩, ⟨⟨h1, h2⟩, hw, hwε⟩, rfl⟩
    have h := hbox u' (sgn v * w) (abs_lt.2 ⟨by linarith, by linarith⟩)
      (by rwa [abs_mul, show |sgn v| = 1 by cases v <;> simp, one_mul, abs_of_pos hw])
    exact ⟨F.band_mem_complement (mul_ne_zero (by cases v <;> simp) hw.ne') h.2, h.1⟩
  obtain ⟨s, hs, hsε⟩ := (hv.and (Ioo_mem_nhdsGT hε)).exists
  have hTR := subset_room hT hsub ⟨(u, s), ⟨⟨by linarith, by linarith⟩, hsε⟩, rfl⟩ hs
  filter_upwards [Ioo_mem_nhds (sub_lt_self u hε) (lt_add_of_pos_right u hε)] with u' hu'
  filter_upwards [Ioo_mem_nhdsGT hε] with w hw
  exact hTR ⟨(u', w), ⟨hu', hw⟩, rfl⟩

/-- If a side of an edge is in a room, all points of the curve next to it are reached. -/
theorem eventually_circle_mem_closure_room {a : Bool} {i : Fin m} {u : ℝ} (hu : u ∉ F.times a i)
    (huZ : F.core a i u ∉ Z) {v : Bool}
    (hv : ∀ᶠ s in 𝓝[>] 0, F.band a i (u, sgn v * s) ∈ room H Z z) :
    ∀ᶠ q in 𝓝 (F.core a i u), q ∈ H.circleUnion a → q ∈ closure (room H Z z) := by
  refine (F.isOrientedBand a i).1.isLocalDiffeomorph.isOpenMap.nhds_le (u, (0 : ℝ)) ?_
  have h1 : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, 0), ∀ᶠ s in 𝓝[>] 0,
      F.band a i (x.1, sgn v * s) ∈ room H Z z :=
    (continuous_fst.tendsto (u, (0 : ℝ))).eventually (eventually_side_room F hZ hu huZ hv)
  have h2 : ∀ᶠ x : ℝ × ℝ in 𝓝 (u, 0), F.band a i x ∈ F.avoid a i :=
    (F.continuous_band a i).continuousAt.eventually_mem
      ((F.isOpen_avoid a i).mem_nhds (F.core_mem_avoid hu))
  refine mem_map.2 ((h1.and h2).mono fun x ⟨hx, hx'⟩ hxa => ?_)
  obtain ⟨x, w⟩ := x
  obtain rfl : w = 0 := by_contra fun hw =>
    ((mem_complement_iff a).1 (F.band_mem_complement hw hx')).1 hxa
  refine mem_closure_of_tendsto (f := fun s : ℝ => F.band a i (x, sgn v * s)) (b := 𝓝[>] 0) ?_ hx
  exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
    (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))

end Closure

include F in
/-- The complement of the curves is dense. -/
theorem dense_complement : Dense H.complement := by
  have key : ∀ {a : Bool} {i : Fin m} {u : ℝ}, u ∉ F.times a i →
      F.core a i u ∈ closure H.complement := fun {a i u} hu => by
    obtain ⟨R, hR⟩ := F.exists_sideMem hu true
    refine mem_closure_of_tendsto (f := fun w : ℝ => F.band a i (u, sgn true * w)) (b := 𝓝[>] 0)
      ?_ (hR.mono fun w hw => regionSet_subset_complement R hw)
    exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
      (continuous_const.prodMk (continuous_const.mul continuous_id))).tendsto' 0 _ (by simp))
  intro x
  by_cases hx : x ∈ H.complement
  · exact subset_closure hx
  obtain ⟨a, ha⟩ := exists_circleUnion_of_notMem_complement hx
  obtain ⟨i, u, rfl⟩ := F.exists_core_eq ha
  refine isClosed_closure.mem_of_tendsto (f := fun s : ℝ => F.core a i (u + s)) (b := 𝓝[≠] 0) ?_
    ((F.eventually_notMem_times a i u).mono fun s hs => key hs)
  exact tendsto_nhdsWithin_of_tendsto_nhds (((F.continuous_band a i).comp
    ((continuous_const.add continuous_id).prodMk continuous_const)).tendsto' 0 _ (by simp))

/-- Two rooms are next to each other at a point off the alpha curves. -/
def RoomAdj (H : CurveSystem S m k) (Z : Set S) (y z : S) : Prop :=
  ∃ x ∉ Z, x ∉ H.alphaUnion ∧ x ∈ closure (room H Z y) ∧ x ∈ closure (room H Z z)

include F hZ in
/-- The rooms that reach a connected set off the alpha curves are joined. -/
theorem reflTransGen_room {T : Set S} (hT : IsPreconnected T) (hTZ : Disjoint T Z)
    (hTA : Disjoint T H.alphaUnion) {x y z z' : S} (hx : x ∈ T) (hy : y ∈ T)
    (hxz : x ∈ closure (room H Z z)) (hyz : y ∈ closure (room H Z z')) :
    Relation.ReflTransGen (RoomAdj H Z) z z' := by
  refine hT.induction₂' (fun x y => ∀ z z', x ∈ closure (room H Z z) → y ∈ closure (room H Z z') →
    Relation.ReflTransGen (RoomAdj H Z) z z') (fun x hx => ?_) (fun x y w hx hy hw h1 h2 z z' hz
      hz' => ?_) hx hy z z' hxz hyz
  · refine nhdsWithin_le_nhds ((eventually_mem_closure_room F hZ
      (Set.disjoint_left.1 hTZ hx)).eventually_nhds.mono fun y hy => ?_)
    have key : ∀ z, y ∈ closure (room H Z z) → x ∈ closure (room H Z z) := fun z hz => by
      obtain ⟨q, hq, hqz⟩ := (mem_closure_iff_frequently.1 hz).and_eventually hy |>.exists
      exact room_eq hq ▸ hqz (room_subset hq).1
    exact ⟨fun z z' hz hz' => .single ⟨x, Set.disjoint_left.1 hTZ hx, Set.disjoint_left.1 hTA hx,
      hz, key z' hz'⟩, fun z z' hz hz' => .single ⟨x, Set.disjoint_left.1 hTZ hx,
      Set.disjoint_left.1 hTA hx, key z hz, hz'⟩⟩
  · obtain ⟨q, hq, hqy⟩ := ((mem_closure_iff_frequently.1 (dense_complement F y)).and_eventually
      (eventually_mem_closure_room F hZ (Set.disjoint_left.1 hTZ hy))).exists
    exact (h1 z q hz (hqy hq)).trans (h2 q z' (hqy hq) hz')

end FurtherProofs.BorderedSlides
