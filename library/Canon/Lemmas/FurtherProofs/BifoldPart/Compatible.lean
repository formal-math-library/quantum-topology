/-
Lifts to `SU(2)` which are compatible over an open part of a bifold without singular points.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Comparison
import Canon.Lemmas.FurtherProofs.BifoldPart.Lift

/-!
# Compatible lifts over open parts of a bifold

Two lifts of a bifold bundle to `SU(2)` over a set of an open part without singular points are
compatible if their restrictions to the part are.

## Main result

* `FurtherProofs.BifoldPart.isCompatible_of_spinLift`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb TopologicalSpace
open GaugeAnalysis (lift_self)
open GaugeAnalysis.Marking (IsComparison isCompatible_one_iff)
open FarTopology.Excision.ParallelFrame (lifts_mul)

noncomputable section

namespace FurtherProofs.BifoldPart

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {O : Opens M}
  (hO : Disjoint (O : Set M) S) {P : BifoldBundle A} {R : Set M} {R' : Set O}

/-- The subpiece `a` of the part lies in the chart of the piece `p` and contains `x`. -/
private structure IsAt (L : SpinLift P R) (p : A.Index × Set (Coord n)) (x : Coord n)
    (a : Piece A O × Set (Coord n)) : Prop where
  mem_pieces : p ∈ L.pieces
  mem : x ∈ p.2
  mem_subpieces : a ∈ subpieces O L
  index_eq : a.1.index = p.1
  mem_subpiece : x ∈ a.2

namespace IsAt

variable {L : SpinLift P R} {p : A.Index × Set (Coord n)} {x : Coord n}
  {a : Piece A O × Set (Coord n)} (h : IsAt L p x a)
include h

private theorem coe_chart : (a.1.chart x : M) = A.chart p.1 x :=
  h.index_eq ▸ a.1.coe_chart (h.mem_subpieces.2.1 h.mem_subpiece)

private theorem coe_chart_mem : (a.1.chart x : M) ∈ R :=
  h.coe_chart ▸ ((L.isOpen_piece p h.mem_pieces).2 x h.mem).2

private theorem chart_eq : A.chart p.1 x = A.chart (origin L a).1 x := by
  rw [origin, h.index_eq]

private theorem isRegularPoint : A.IsRegularPoint (origin L a).1 x :=
  a.1.isRegularPoint (h.mem_subpieces.2.1 h.mem_subpiece)

private theorem mem_origin : x ∈ (origin L a).2 := subset_origin h.mem_subpieces h.mem_subpiece

end IsAt

private theorem exists_isAt (hRO : R ⊆ O) (L : SpinLift P R) {p : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) :
    ∃ a : Piece A O × Set (Coord n), IsAt L p x a := by
  obtain ⟨h1, h2⟩ := L.isOpen_piece p hp
  obtain ⟨a, ha, hxa, hap⟩ := exists_piece (O := O) (h2 x hx).1 (hRO (h2 x hx).2) (h1.mem_nhds hx)
  exact ⟨(a, a.domain), hp, hx, ⟨a.isOpen_domain, Subset.rfl, p.2, ha ▸ hp, hap⟩, ha, hxa⟩

/-- The comparison `u` of the restrictions in the pieces `p` and `q`. -/
private def carry (L L' : SpinLift P R)
    (u : Piece A O × Set (Coord n) → Piece A O × Set (Coord n) → Coord n → Coord n → ℍ[ℝ])
    (a b : Piece A O × Set (Coord n)) (p q : A.Index × Set (Coord n)) (x y : Coord n) : ℍ[ℝ] :=
  L'.lift (origin L' b) q y y * u a b x y * L.lift p (origin L a) x x

variable {L L' : SpinLift P R} {hR : R' = Subtype.val ⁻¹' R}
  {u : Piece A O × Set (Coord n) → Piece A O × Set (Coord n) → Coord n → Coord n → ℍ[ℝ]}

private theorem carry_mul (hu : IsComparison (spinLift hO L hR) (spinLift hO L' hR) R' u)
    {p p' q q' : A.Index × Set (Coord n)} {x x' y y' : Coord n}
    {a a' b b' : Piece A O × Set (Coord n)} (ha : IsAt L p x a) (ha' : IsAt L p' x' a')
    (hb : IsAt L' q y b) (hb' : IsAt L' q' y' b') (e : A.chart p.1 x = A.chart p'.1 x')
    (e' : A.chart p.1 x = A.chart q.1 y) (e'' : A.chart p.1 x = A.chart q'.1 y') :
    carry L L' u a' b' p' q' x' y' * L.lift p p' x x' =
      L'.lift q q' y y' * carry L L' u a b p q x y := by
  have h1 : u a' b' x' y' * L.lift (origin L a) (origin L a') x x' =
      L'.lift (origin L' b) (origin L' b') y y' * u a b x y :=
    hu.comp_lift a ha.mem_subpieces a' ha'.mem_subpieces b hb.mem_subpieces b' hb'.mem_subpieces x
      ha.mem_subpiece x' ha'.mem_subpiece y hb.mem_subpiece y' hb'.mem_subpiece
      (Subtype.ext (ha.coe_chart.trans (e.trans ha'.coe_chart.symm)))
      (Subtype.ext (ha.coe_chart.trans (e'.trans hb.coe_chart.symm)))
      (Subtype.ext (ha.coe_chart.trans (e''.trans hb'.coe_chart.symm))) (hR ▸ ha.coe_chart_mem)
  have h2 := L.lift_comp p ha.mem_pieces p' ha'.mem_pieces _ (origin_mem ha'.mem_subpieces) x ha.mem
    x' ha'.mem x' ha'.mem_origin e ha'.chart_eq
  have h3 := L.lift_comp p ha.mem_pieces _ (origin_mem ha.mem_subpieces) _
    (origin_mem ha'.mem_subpieces) x ha.mem x ha.mem_origin x' ha'.mem_origin ha.chart_eq
      (ha.chart_eq.symm.trans (e.trans ha'.chart_eq))
  have h4 := L'.lift_comp _ (origin_mem hb.mem_subpieces) _ (origin_mem hb'.mem_subpieces) q'
    hb'.mem_pieces y hb.mem_origin y' hb'.mem_origin y' hb'.mem
      (hb.chart_eq.symm.trans (e'.symm.trans (e''.trans hb'.chart_eq))) hb'.chart_eq.symm
  have h5 := L'.lift_comp _ (origin_mem hb.mem_subpieces) q hb.mem_pieces q' hb'.mem_pieces y
    hb.mem_origin y hb.mem y' hb'.mem hb.chart_eq.symm (e'.symm.trans e'')
  rw [carry, carry, mul_assoc, h2, ← h3, mul_assoc, ← mul_assoc (u a' b' x' y'), h1, ← mul_assoc,
    ← mul_assoc, h4, ← h5]
  simp only [mul_assoc]

/-- At one point the lift is continuous. -/
private theorem continuousAt_lift (L : SpinLift P R) {p q : A.Index × Set (Coord n)}
    (hp : p ∈ L.pieces) (hq : q ∈ L.pieces) (h : p.1 = q.1) {x : Coord n} (hx : x ∈ p.2)
    (hx' : x ∈ q.2) : ContinuousAt (fun y => L.lift p q y y) x := by
  obtain ⟨i, V⟩ := p
  obtain ⟨j, W⟩ := q
  obtain rfl : i = j := h
  refine (L.continuousOn_lift _ hp _ hq (A.domain i) id ⟨A.isOpen_domain i, Subset.rfl,
    fun _ h => h, contDiffOn_id, fun _ _ => rfl⟩).continuousAt ?_
  obtain ⟨h1, h2⟩ := L.isOpen_piece _ hp
  filter_upwards [(A.isOpen_domain i).mem_nhds (h2 x hx).1.1, h1.mem_nhds hx,
    (L.isOpen_piece _ hq).1.mem_nhds hx'] with y h3 h4 h5 using ⟨⟨h3, h4⟩, h5⟩

/-- **Lifts are compatible** over a set without singular points if their restrictions are. -/
theorem isCompatible_of_spinLift (hRO : R ⊆ O) {L L' : SpinLift P R} (hR : R' = Subtype.val ⁻¹' R)
    (h : (spinLift hO L hR).IsCompatible (spinLift hO L' hR) R' fun _ _ => 1) :
    L.IsCompatible L' R fun _ _ => 1 := by
  obtain ⟨u, hu⟩ := isCompatible_one_iff.1 h
  have h1 (p q : A.Index × Set (Coord n)) (x y : Coord n) : ∃ z,
      ∀ a b : Piece A O × Set (Coord n), IsAt L p x a → IsAt L' q y b →
        A.chart p.1 x = A.chart q.1 y → z = carry L L' u a b p q x y := by
    by_cases h : ∃ a b : Piece A O × Set (Coord n), IsAt L p x a ∧ IsAt L' q y b
    · obtain ⟨a, b, ha, hb⟩ := h
      refine ⟨carry L L' u a b p q x y, fun a' b' ha' hb' e => ?_⟩
      have h1 := carry_mul hO hu ha ha' hb hb' rfl e e
      rw [lift_self L ha.mem_pieces ha.mem,
        lift_self L' hb.mem_pieces hb.mem, mul_one, one_mul] at h1
      exact h1.symm
    · exact ⟨0, fun a b ha hb => absurd ⟨a, b, ha, hb⟩ h⟩
  choose v hv using h1
  refine ⟨v, fun p hp q hq x hx y hy e _ => ?_, fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy'
    e e' e'' _ => ?_, fun p hp q hq U ψ hl r hr => ?_⟩
  · obtain ⟨a, ha⟩ := exists_isAt hRO L hp hx
    obtain ⟨b, hb⟩ := exists_isAt hRO L' hq hy
    rw [hv p q x y a b ha hb e, mul_one]
    have h1 := lifts_mul (lifts_mul (L'.liftsRotation _ (origin_mem hb.mem_subpieces) q hq y
      hb.mem_origin y hy hb.chart_eq.symm) (hu.liftsRotation a ha.mem_subpieces b hb.mem_subpieces x
        ha.mem_subpiece y hb.mem_subpiece (Subtype.ext (ha.coe_chart.trans
          (e.trans hb.coe_chart.symm))) (hR ▸ ha.coe_chart_mem)))
      (L.liftsRotation p hp _ (origin_mem ha.mem_subpieces) x hx x ha.mem_origin ha.chart_eq)
    have hxr := ((L.isOpen_piece p hp).2 x hx).1
    have hyr := ((L'.isOpen_piece q hq).2 y hy).1
    have h2 := P.transition_comp (origin L a).1 (origin L' b).1 q.1 x y y ha.isRegularPoint
      hb.isRegularPoint hyr (ha.chart_eq.symm.trans (e.trans hb.chart_eq)) hb.chart_eq.symm
    have h3 := P.transition_comp p.1 (origin L a).1 q.1 x x y hxr ha.isRegularPoint hyr ha.chart_eq
      (ha.chart_eq.symm.trans e)
    rw [← h3, ← h2]
    exact h1
  · obtain ⟨a, ha⟩ := exists_isAt hRO L hp hx
    obtain ⟨b, hb⟩ := exists_isAt hRO L' hq hy
    obtain ⟨a', ha'⟩ := exists_isAt hRO L hp' hx'
    obtain ⟨b', hb'⟩ := exists_isAt hRO L' hq' hy'
    rw [hv p q x y a b ha hb e', hv p' q' x' y' a' b' ha' hb' (e.symm.trans e'')]
    exact carry_mul hO hu ha ha' hb hb' e e' e''
  · obtain ⟨a, ha⟩ := exists_isAt hRO L hp hr.1.2
    obtain ⟨b, hb⟩ := exists_isAt hRO L' hq hr.2.1
    have hψ : ContinuousAt ψ r := hl.2.2.2.1.continuousOn.continuousAt (hl.1.mem_nhds hr.1.1)
    have h1 : ∀ᶠ x in 𝓝 r, x ∈ a.2 ∧ ψ x ∈ b.2 :=
      (ha.mem_subpieces.1.eventually_mem ha.mem_subpiece).and
        (hψ.eventually (hb.mem_subpieces.1.mem_nhds hb.mem_subpiece))
    have h3 {x : Coord n} (hx : x ∈ {x ∈ U ∩ p.2 | ψ x ∈ q.2 ∧ A.chart p.1 x ∈ R})
        (hx' : x ∈ a.2 ∧ ψ x ∈ b.2) : x ∈ {x ∈ U ∩ ψ ⁻¹' b.1.domain ∩ a.1.domain ∩ a.2 |
          ψ x ∈ b.2 ∧ a.1.chart x ∈ R'} :=
      ⟨⟨⟨⟨hx.1.1, hb.mem_subpieces.2.1 hx'.2⟩, ha.mem_subpieces.2.1 hx'.1⟩, hx'.1⟩, hx'.2,
        hR ▸ IsAt.coe_chart_mem ⟨hp, hx.1.2, ha.mem_subpieces, ha.index_eq, hx'.1⟩⟩
    have h2 : ContinuousWithinAt (fun x => carry L L' u a b p q x (ψ x))
        {x ∈ U ∩ p.2 | ψ x ∈ q.2 ∧ A.chart p.1 x ∈ R} r := by
      refine ContinuousWithinAt.mul (ContinuousWithinAt.mul ?_ ?_) ?_
      · exact ((continuousAt_lift L' (origin_mem hb.mem_subpieces) hq hb.index_eq hb.mem_origin
          hr.2.1).comp (f := ψ) hψ).continuousWithinAt
      · have h2 : (atlas A O hO).IsLift a.1 b.1 (U ∩ ψ ⁻¹' b.1.domain ∩ a.1.domain) ψ := by
          refine ⟨(hl.2.2.2.1.continuousOn.isOpen_inter_preimage hl.1 b.1.isOpen_domain).inter
            a.1.isOpen_domain, fun x hx => hx.2, fun x hx => hx.1.2,
            hl.2.2.2.1.mono fun x hx => hx.1.1, fun x hx => Subtype.ext ?_⟩
          refine (b.1.coe_chart hx.1.2).trans (Eq.trans ?_ (a.1.coe_chart hx.2).symm)
          rw [ha.index_eq, hb.index_eq, hl.2.2.2.2 x hx.1.1]
        refine (hu.continuousOn a ha.mem_subpieces b hb.mem_subpieces _ ψ h2 r
          (h3 hr h1.self_of_nhds)).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with x hx hx' using h3 hx hx'
      · exact (continuousAt_lift L hp (origin_mem ha.mem_subpieces) ha.index_eq.symm hr.1.2
          ha.mem_origin).continuousWithinAt
    refine h2.congr_of_eventuallyEq ?_ (hv p q r (ψ r) a b ha hb (hl.2.2.2.2 r hr.1.1).symm)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h1] with x hx hx'
    exact hv p q x (ψ x) a b ⟨hp, hx.1.2, ha.mem_subpieces, ha.index_eq, hx'.1⟩
      ⟨hq, hx.2.1, hb.mem_subpieces, hb.index_eq, hx'.2⟩ (hl.2.2.2.2 x hx.1.1).symm

end FurtherProofs.BifoldPart
