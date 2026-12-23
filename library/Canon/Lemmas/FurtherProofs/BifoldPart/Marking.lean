/-
The part of a marked connection over an open set of a bifold without singular points.
-/
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.FurtherProofs.BifoldPart.Value

/-!
# Marked connections over open parts of a bifold

A marking of a bifold bundle by a curve restricts to an open part of the bifold without singular
points: an extension of the lift across the curve over the part would be one over the bifold.

## Main definition

* `FurtherProofs.BifoldPart.markedConnection`: the restriction of a marked connection.

## Main results

* `FurtherProofs.BifoldPart.exists_spinLift`: lifts over the part are lifts over the bifold.
* `FurtherProofs.BifoldPart.isMarking_spinLift`: the restriction of a marking.
-/

open scoped Topology
open Set InstantonWeb TopologicalSpace
open FarTopology.Excision.ParallelFrame (lifts_mul)
open GaugeAnalysis (lift_self)
open GaugeAnalysis.Marking (isCodimTwoAt_preimage)

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S)

/-- A lift over a subset of the part is one over a subset of the bifold, with the same pieces. -/
theorem exists_spinLift {P : BifoldBundle A} {N : Set O} (hN : N.Nonempty)
    (L : SpinLift (bundle hO P) N) : ∃ (L' : SpinLift P (Subtype.val '' N))
      (s : A.Index × Set (Coord n) → Piece A O × Set (Coord n)), ∀ p ∈ L'.pieces, s p ∈ L.pieces ∧
        (s p).1.index = p.1 ∧ (s p).2 = p.2 ∧ ∀ q, L'.lift p q = L.lift (s p) (s q) := by
  let Q : Set (A.Index × Set (Coord n)) :=
    (fun q : Piece A O × Set (Coord n) => (q.1.index, q.2)) '' L.pieces
  obtain ⟨m, hm⟩ := hN
  obtain ⟨q₀, -, -⟩ := L.exists_piece m hm
  have : Nonempty (Piece A O × Set (Coord n)) := ⟨q₀⟩
  choose! s hs hs' using fun (p : A.Index × Set (Coord n)) (hp : p ∈ Q) => hp
  have h1 {p} (hp : p ∈ Q) : (s p).1.index = p.1 ∧ (s p).2 = p.2 :=
    ⟨congrArg Prod.fst (hs' p hp), congrArg Prod.snd (hs' p hp)⟩
  have hreg {p} (hp : p ∈ Q) {x} (hx : x ∈ p.2) : x ∈ (s p).1.domain ∧ (s p).1.chart x ∈ N :=
    have h2 := (L.isOpen_piece _ (hs p hp)).2 x ((h1 hp).2 ▸ hx)
    ⟨h2.1.1, h2.2⟩
  have hcoe {p} (hp : p ∈ Q) {x} (hx : x ∈ p.2) : A.chart p.1 x = (s p).1.chart x := by
    rw [(s p).1.coe_chart (hreg hp hx).1, (h1 hp).1]
  have heq {p q} (hp : p ∈ Q) (hq : q ∈ Q) {x y} (hx : x ∈ p.2) (hy : y ∈ q.2)
      (h : A.chart p.1 x = A.chart q.1 y) : (s p).1.chart x = (s q).1.chart y := by
    rw [hcoe hp hx, hcoe hq hy] at h
    exact Subtype.ext h
  refine ⟨⟨Q, fun p hp => ?_, ?_, fun p q => L.lift (s p) (s q), fun p hp q hq x hx y hy h => ?_,
    fun p hp q hq o ho x hx y hy z hz h h' => ?_, fun p hp q hq V ψ h => ?_⟩, s, fun p hp =>
      ⟨hs p hp, (h1 hp).1, (h1 hp).2, fun q => rfl⟩⟩
  · exact ⟨(h1 hp).2 ▸ (L.isOpen_piece _ (hs p hp)).1, fun x hx => ⟨(h1 hp).1 ▸
      (s p).1.isRegularPoint (hreg hp hx).1, _, (hreg hp hx).2, (hcoe hp hx).symm⟩⟩
  · rintro _ ⟨m, hm, rfl⟩
    obtain ⟨q, hq, x, hx, h⟩ := L.exists_piece m hm
    refine ⟨_, mem_image_of_mem _ hq, x, hx, ?_⟩
    rw [← h]
    exact (q.1.coe_chart ((L.isOpen_piece _ hq).2 x hx).1.1).symm
  · rw [← (h1 hp).1, ← (h1 hq).1]
    exact L.liftsRotation _ (hs p hp) _ (hs q hq) x ((h1 hp).2 ▸ hx) y ((h1 hq).2 ▸ hy)
      (heq hp hq hx hy h)
  · exact L.lift_comp _ (hs p hp) _ (hs q hq) _ (hs o ho) x ((h1 hp).2 ▸ hx) y ((h1 hq).2 ▸ hy) z
      ((h1 ho).2 ▸ hz) (heq hp hq hx hy h) (heq hq ho hy hz h')
  · have hp' := (h1 hp).2 ▸ (L.isOpen_piece _ (hs p hp)).1
    have hq' := (h1 hq).2 ▸ (L.isOpen_piece _ (hs q hq)).1
    have h2 := L.continuousOn_lift _ (hs p hp) _ (hs q hq) (V ∩ ψ ⁻¹' q.2 ∩ p.2) ψ
      ⟨(h.2.2.2.1.continuousOn.isOpen_inter_preimage h.1 hq').inter hp',
        fun r hr => (hreg hp hr.2).1, fun r hr => (hreg hq hr.1.2).1,
        h.2.2.2.1.mono fun r hr => hr.1.1,
        fun r hr => heq hq hp hr.1.2 hr.2 (h.2.2.2.2 r hr.1.1)⟩
    rw [(h1 hp).2, (h1 hq).2] at h2
    exact h2.mono fun r hr => ⟨⟨⟨⟨hr.1.1, hr.2⟩, hr.1.2⟩, hr.1.2⟩, hr.2⟩

/-- **The restriction of a marking** to an open part without singular points. -/
theorem isMarking_spinLift {P : BifoldBundle A} {L : SpinLift P (U \ (S ∪ w))}
    (h : L.IsMarking U w) :
    (spinLift hO L (marked_eq hO)).IsMarking (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' w) := by
  refine ⟨rfl, fun m hm => ?_⟩
  obtain ⟨hmw, hL⟩ := h.2 m ⟨hm.1, disjoint_left.1 hO m.2⟩
  refine ⟨isCodimTwoAt_preimage O.isOpen.isOpenEmbedding_subtypeVal hmw hm.1.1
    (Filter.mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds hmw.1)
      fun z hz => ⟨hz.1, id⟩), fun N hN hmN hNU L₁ ⟨u, hu₁, hu₂, hu₃⟩ => ?_⟩
  obtain ⟨L₂, s, hs⟩ := exists_spinLift hO ⟨m, hmN⟩ L₁
  have hR (p : A.Index × Set (Coord n)) (x : Coord n) (hp : p ∈ L.pieces) (hx : x ∈ p.2)
      (hxO : A.chart p.1 x ∈ O) : ∃ r ∈ subpieces O L, r.1.index = p.1 ∧ x ∈ r.2 := by
    obtain ⟨h1, h2⟩ := L.isOpen_piece p hp
    obtain ⟨r, hr, hxr, hrp⟩ := exists_piece (h2 x hx).1 hxO (h1.mem_nhds hx)
    exact ⟨(r, r.domain), ⟨r.isOpen_domain, Subset.rfl, p.2, hr ▸ hp, hrp⟩, hr, hxr⟩
  have : Nonempty (Piece A O × Set (Coord n)) := by
    obtain ⟨q, -, -⟩ := L₁.exists_piece m hmN
    exact ⟨q⟩
  choose! R hR using hR
  have hq {q} (hq : q ∈ L₂.pieces) {y} (hy : y ∈ q.2) :
      y ∈ (s q).2 ∧ ((s q).1.chart y : M) = A.chart q.1 y := by
    obtain ⟨h1, h2, h3, -⟩ := hs q hq
    rw [← h3] at hy
    exact ⟨hy, h2 ▸ (s q).1.coe_chart ((L₁.isOpen_piece _ h1).2 y hy).1.1⟩
  have hr {r} (hr : r ∈ subpieces O L) {x} (hx : x ∈ r.2) :
      (r.1.chart x : M) = A.chart r.1.index x := r.1.coe_chart (hr.2.1 hx)
  have hNO {z : M} (hz : z ∈ Subtype.val '' N) : z ∈ O := by
    obtain ⟨z, -, rfl⟩ := hz
    exact z.2
  have hN' {r} (hr₀ : r ∈ subpieces O L) {x} (hx : x ∈ r.2)
      (h : A.chart r.1.index x ∈ Subtype.val '' N \ w) : r.1.chart x ∈ N \ Subtype.val ⁻¹' w := by
    obtain ⟨⟨z, hz, hzx⟩, hw⟩ := h
    rw [← hr hr₀ hx] at hzx hw
    exact ⟨Subtype.ext hzx ▸ hz, hw⟩
  have hG {p p' r r' q q'} {x x' y y' : Coord n} (hp : p ∈ L.pieces) (hp' : p' ∈ L.pieces)
      (hr₀ : r ∈ subpieces O L) (hr₀' : r' ∈ subpieces O L) (hri : r.1.index = p.1)
      (hri' : r'.1.index = p'.1) (hq₀ : q ∈ L₂.pieces) (hq₀' : q' ∈ L₂.pieces) (hx : x ∈ p.2)
      (hxr : x ∈ r.2) (hx' : x' ∈ p'.2) (hxr' : x' ∈ r'.2) (hy : y ∈ q.2) (hy' : y' ∈ q'.2)
      (h1 : A.chart p.1 x = A.chart p'.1 x') (h2 : A.chart p.1 x = A.chart q.1 y)
      (h3 : A.chart p.1 x = A.chart q'.1 y') (h4 : A.chart p.1 x ∈ Subtype.val '' N \ w) :
      u r' (s q') x' y' * L.lift p' (origin L r') x' x' * L.lift p p' x x' =
        L₂.lift q q' y y' * (u r (s q) x y * L.lift p (origin L r) x x) := by
    obtain ⟨p, V⟩ := p
    obtain ⟨p', V'⟩ := p'
    obtain rfl : r.1.index = p := hri
    obtain rfl : r'.1.index = p' := hri'
    have key := hu₂ r hr₀ r' hr₀' (s q) (hs q hq₀).1 (s q') (hs q' hq₀').1 x hxr x' hxr' y
      (hq hq₀ hy).1 y' (hq hq₀' hy').1
      (Subtype.ext ((hr hr₀ hxr).trans (h1.trans (hr hr₀' hxr').symm)))
      (Subtype.ext ((hr hr₀ hxr).trans (h2.trans (hq hq₀ hy).2.symm)))
      (Subtype.ext ((hr hr₀ hxr).trans (h3.trans (hq hq₀' hy').2.symm))) (hN' hr₀ hxr h4)
    rw [mul_assoc, L.lift_comp _ hp _ hp' _ (origin_mem hr₀') x hx x' hx' x'
      (subset_origin hr₀' hxr') h1 rfl, ← L.lift_comp _ hp _ (origin_mem hr₀) _ (origin_mem hr₀') x
        hx x (subset_origin hr₀ hxr) x' (subset_origin hr₀' hxr') rfl h1, ← mul_assoc, ← mul_assoc,
      (hs q hq₀).2.2.2, ← key]
    rfl
  have hA {p r q} {x y : Coord n} (hp : p ∈ L.pieces) (hr₀ : r ∈ subpieces O L)
      (hri : r.1.index = p.1) (hq₀ : q ∈ L₂.pieces) (hx : x ∈ p.2) (hxr : x ∈ r.2) (hy : y ∈ q.2)
      (h2 : A.chart p.1 x = A.chart q.1 y) (h4 : A.chart p.1 x ∈ Subtype.val '' N \ w) :
      LiftsRotation (u r (s q) x y * L.lift p (origin L r) x x) (P.transition p.1 q.1 x y * 1) := by
    obtain ⟨p, V⟩ := p
    obtain rfl : r.1.index = p := hri
    have h5 := hu₁ r hr₀ (s q) (hs q hq₀).1 x hxr y (hq hq₀ hy).1
      (Subtype.ext ((hr hr₀ hxr).trans (h2.trans (hq hq₀ hy).2.symm))) (hN' hr₀ hxr h4)
    have h6 := lifts_mul h5
      (L.liftsRotation _ hp _ (origin_mem hr₀) x hx x (subset_origin hr₀ hxr) rfl)
    have h7 : P.transition r.1.index (origin L r).1 x x = 1 :=
      P.transition_self _ x (r.1.isRegularPoint (hr₀.2.1 hxr))
    rw [h7, mul_one] at h6
    exact (hs q hq₀).2.1 ▸ h6
  have hB {p r} (hp : p ∈ L.pieces) (hr₀ : r ∈ subpieces O L) (hri : r.1.index = p.1) :
      ContinuousOn (fun x => L.lift p (origin L r) x x) (p.2 ∩ r.2) := by
    obtain ⟨p, V⟩ := p
    obtain rfl : r.1.index = p := hri
    refine (L.continuousOn_lift _ hp _ (origin_mem hr₀) (A.domain r.1.index) id
      ⟨A.isOpen_domain _, Subset.rfl, fun _ => id, contDiffOn_id, fun _ _ => rfl⟩).mono fun x hx =>
        ⟨⟨((L.isOpen_piece _ hp).2 x hx.1).1.1, hx.1⟩, subset_origin hr₀ hx.2⟩
  refine hL _ (O.isOpen.isOpenMap_subtype_val N hN) ⟨m, hmN, rfl⟩ ?_ L₂
    ⟨fun p q x y => u (R p x) (s q) x y * L.lift p (origin L (R p x)) x x, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨(hNU hz).1, disjoint_left.1 hO z.2⟩
  · intro p hp q hq₀ x hx y hy h1 h2
    obtain ⟨h3, h4, h5⟩ := hR p x hp hx (hNO h2.1)
    exact hA hp h3 h4 hq₀ hx h5 hy h1 h2
  · intro p hp p' hp' q hq₀ q' hq₀' x hx x' hx' y hy y' hy' h1 h2 h3 h4
    obtain ⟨h5, h6, h7⟩ := hR p x hp hx (hNO h4.1)
    obtain ⟨h5', h6', h7'⟩ := hR p' x' hp' hx' (hNO (h1 ▸ h4.1))
    exact hG hp hp' h5 h5' h6 h6' hq₀ hq₀' hx h7 hx' h7' hy hy' h1 h2 h3 h4
  · intro p hp q hq₀ V ψ hψ x₀ hx₀
    obtain ⟨h1, h2, h3⟩ := hR p x₀ hp hx₀.1.2 (hNO hx₀.2.2.1)
    generalize R p x₀ = r at h1 h2 h3
    have hq₁ := hs q hq₀
    have hV : IsOpen (V ∩ ψ ⁻¹' q.2 ∩ r.2) :=
      (hψ.2.2.2.1.continuousOn.isOpen_inter_preimage hψ.1 (L₂.isOpen_piece q hq₀).1).inter h1.1
    have h5 := hu₃ r h1 (s q) hq₁.1 (V ∩ ψ ⁻¹' q.2 ∩ r.2) ψ
      ⟨hV, fun x hx => h1.2.1 hx.2, fun x hx => ?_, hψ.2.2.2.1.mono fun x hx => hx.1.1,
        fun x hx => Subtype.ext ?_⟩
    · have h6 {x} (hx : x ∈ {x ∈ V ∩ p.2 | ψ x ∈ q.2 ∧ A.chart p.1 x ∈ Subtype.val '' N \ w})
          (hxr : x ∈ r.2) : x ∈ {x ∈ V ∩ ψ ⁻¹' q.2 ∩ r.2 ∩ r.2 | ψ x ∈ (s q).2 ∧
            (atlas A O hO).chart r.1 x ∈ N \ Subtype.val ⁻¹' w} :=
        ⟨⟨⟨⟨hx.1.1, hx.2.1⟩, hxr⟩, hxr⟩, (hq hq₀ hx.2.1).1, hN' h1 hxr (h2 ▸ hx.2.2)⟩
      have h7 : ∀ᶠ x in 𝓝[{x ∈ V ∩ p.2 | ψ x ∈ q.2 ∧ A.chart p.1 x ∈ Subtype.val '' N \ w}] x₀,
          x ∈ r.2 := nhdsWithin_le_nhds (h1.1.mem_nhds h3)
      refine (((h5 x₀ (h6 hx₀ h3)).mono_of_mem_nhdsWithin ?_).mul
        ((hB hp h1 h2 x₀ ⟨hx₀.1.2, h3⟩).mono_of_mem_nhdsWithin ?_)).congr_of_eventuallyEq_of_mem
          ?_ hx₀
      · filter_upwards [h7, self_mem_nhdsWithin] with x hxr hx using h6 hx hxr
      · filter_upwards [h7, self_mem_nhdsWithin] with x hxr hx using ⟨hx.1.2, hxr⟩
      · filter_upwards [h7, self_mem_nhdsWithin] with x hxr hx
        obtain ⟨h1', h2', h3'⟩ := hR p x hp hx.1.2 (hNO hx.2.2.1)
        have h8 := hψ.2.2.2.2 x hx.1.1
        have h9 := hG hp hp h1' h1 h2' h2 hq₀ hq₀ hx.1.2 h3' hx.1.2 hxr hx.2.1 hx.2.1 rfl h8.symm
          h8.symm hx.2.2
        rw [lift_self L hp hx.1.2, mul_one, lift_self L₂ hq₀ hx.2.1, one_mul] at h9
        exact h9.symm
    · exact ((L₁.isOpen_piece _ hq₁.1).2 _ (hq hq₀ hx.1.2).1).1.1
    · exact (hq hq₀ hx.1.2).2.trans ((hψ.2.2.2.2 x hx.1.1).trans (h2 ▸ (hr h1 hx.2).symm))

/-- **The restriction of a marked connection** to an open part without singular points. -/
def markedConnection (c : MarkedConnection A U w) :
    MarkedConnection (atlas A O hO) (Subtype.val ⁻¹' U) (Subtype.val ⁻¹' w) where
  bundle := bundle hO c.bundle
  form := oneForm A O hO c.form
  isConnection := isConnection_oneForm hO c.isConnection
  spin := spinLift hO c.spin (marked_eq hO)
  isMarking := isMarking_spinLift hO c.isMarking

end FurtherProofs.BifoldPart
