/-
The lift to SU(2) of a bifold bundle with a frame.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Compatible
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.GaugeAnalysis.WebRegularChart

/-!
# The lift of a frame

A frame of a bifold bundle over a set of regular points makes the bundle trivial there, and so gives
a lift to `SU(2)`.  If this lift extends to a larger set, then the frame, read in a chart, comes
from a function with values in the unit quaternions.

## Main definitions

* `GaugeAnalysis.Marking.IsFrameOver`: frames over a set.
* `GaugeAnalysis.Marking.frameLift`: the lift of a frame.

## Main results

* `GaugeAnalysis.Marking.exists_quaternion_nhds`: the quaternions over the frame.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonWeb FarTopology.Excision.ParallelFrame

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P : BifoldBundle A} {R T N : Set M}
  {e : FrameZeroForm A}

/-- The regular points of a chart over an open set form an open set. -/
theorem isOpen_setOf_isRegularPoint (A : BifoldAtlas n I M S) (i : A.Index) (hT : IsOpen T) :
    IsOpen {x | A.IsRegularPoint i x ∧ A.chart i x ∈ T} := by
  have h := (((A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) hT).inter
    (isOpen_setOf_isFree (A.axes i)))
  convert h using 1
  ext x
  exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

/-- The rotations `e` of the frames of the charts are a frame of the bundle over the set `R`. -/
structure IsFrameOver (P : BifoldBundle A) (R : Set M) (e : FrameZeroForm A) : Prop where
  /-- They are continuous. -/
  continuousOn : ∀ i, ContinuousOn (e i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ R}
  /-- They are rotations. -/
  isRotation : ∀ i x, A.IsRegularPoint i x → A.chart i x ∈ R → IsRotation (e i x)
  /-- They turn with the frames. -/
  transition_mul : ∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y →
    A.chart i x = A.chart j y → A.chart i x ∈ R → P.transition i j x y * e i x = e j y

/-- The function `c` on the piece `p` consists of quaternions over the frame. -/
def IsOverFrame (e : FrameZeroForm A) (p : A.Index × Set (Coord n)) (c : Coord n → ℍ[ℝ]) : Prop :=
  ContinuousOn c p.2 ∧ ∀ x ∈ p.2, LiftsRotation (c x) (e p.1 x)

open Classical in
/-- Quaternions over the frame on a piece. -/
def frameQuaternion (e : FrameZeroForm A) (p : A.Index × Set (Coord n)) : Coord n → ℍ[ℝ] :=
  if h : ∃ c, IsOverFrame e p c then h.choose else 0

/-- The pieces on which a frame comes from quaternions. -/
def framePieces (R : Set M) (e : FrameZeroForm A) : Set (A.Index × Set (Coord n)) :=
  {p | (IsOpen p.2 ∧ ∀ x ∈ p.2, A.IsRegularPoint p.1 x ∧ A.chart p.1 x ∈ R) ∧
    ∃ c, IsOverFrame e p c}

theorem isOverFrame_frameQuaternion {p : A.Index × Set (Coord n)} (hp : p ∈ framePieces R e) :
    IsOverFrame e p (frameQuaternion e p) := by
  rw [frameQuaternion, dif_pos hp.2]
  exact hp.2.choose_spec

/-- Each regular point lies in small such pieces. -/
theorem IsFrameOver.exists_piece (he : IsFrameOver P R e) (hR : IsOpen R) {i : A.Index}
    {x : Coord n} (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ R) :
    ∃ V, (i, V) ∈ framePieces R e ∧ x ∈ V := by
  obtain ⟨V, c, hV, hxV, hVR, hc, hcl⟩ := exists_continuousOn_lifts
    (isOpen_setOf_isRegularPoint A i hR) (he.continuousOn i)
    (fun x hx => he.isRotation i x hx.1 hx.2) ⟨hx, hm⟩
  exact ⟨V, ⟨⟨hV, fun x hx => hVR hx⟩, c, hc, hcl⟩, hxV⟩

/-- **The lift of a frame.** -/
def frameLift (he : IsFrameOver P R e) (hR : IsOpen R) (hRS : R ⊆ Sᶜ) : SpinLift P R where
  pieces := framePieces R e
  isOpen_piece p hp := hp.1
  exists_piece m hm := by
    obtain ⟨i, x, hx, rfl⟩ := exists_isRegularPoint A (hRS hm)
    obtain ⟨V, hV, hxV⟩ := he.exists_piece hR hx hm
    exact ⟨_, hV, x, hxV, rfl⟩
  lift p q x y := frameQuaternion e q y * star (frameQuaternion e p x)
  liftsRotation p hp q hq x hx y hy h := by
    have hx' := hp.1.2 x hx
    have hl := lifts_mul ((isOverFrame_frameQuaternion hq).2 y hy)
      (lifts_star ((isOverFrame_frameQuaternion hp).2 x hx)).1
    rwa [← he.transition_mul _ _ _ _ hx'.1 (hq.1.2 y hy).1 h hx'.2, mul_assoc,
      (lifts_star ((isOverFrame_frameQuaternion hp).2 x hx)).2, mul_one] at hl
  lift_comp p _ q hq o _ x _ y hy z _ _ _ := by
    rw [mul_assoc, ← mul_assoc (star _),
      (unit_mul_star ((isOverFrame_frameQuaternion hq).2 y hy).1).2, one_mul]
  continuousOn_lift p hp q hq U ψ hl :=
    ((isOverFrame_frameQuaternion hq).1.comp (hl.2.2.2.1.continuousOn.mono fun _ hr => hr.1.1)
      fun _ hr => hr.2).mul ((isOverFrame_frameQuaternion hp).1.mono fun _ hr => hr.1.2).star

/-- **Extensions of the lift of a frame** to lifts over other sets give quaternions over the frame
on the pieces of these. -/
theorem exists_quaternion_of_isCompatible {he : IsFrameOver P R e} {hR : IsOpen R} {hRS : R ⊆ Sᶜ}
    {L' : SpinLift P N} (hT : T ⊆ R)
    (h : (frameLift he hR hRS).IsCompatible L' T fun _ _ => 1) {q : A.Index × Set (Coord n)}
    (hq : q ∈ L'.pieces) : ∃ g, IsOverFrame e (q.1, {x ∈ q.2 | A.chart q.1 x ∈ T}) g := by
  obtain ⟨u, h1, h2, h3⟩ := h
  have hreg : ∀ x ∈ q.2, A.IsRegularPoint q.1 x := fun x hx => ((L'.isOpen_piece q hq).2 x hx).1
  have hex : ∀ x, ∃ g : ℍ[ℝ], x ∈ q.2 → A.chart q.1 x ∈ T → ∀ V, (q.1, V) ∈ framePieces R e →
      x ∈ V → g = u (q.1, V) q x x * frameQuaternion e (q.1, V) x := fun x => by
    by_cases hx : x ∈ q.2 ∧ A.chart q.1 x ∈ T
    · obtain ⟨V, hV, hxV⟩ := he.exists_piece hR (hreg x hx.1) (hT hx.2)
      refine ⟨u (q.1, V) q x x * frameQuaternion e (q.1, V) x, fun _ _ V' hV' hxV' => ?_⟩
      have k := h2 _ hV _ hV' q hq q hq x hxV x hxV' x hx.1 x hx.1 rfl rfl rfl hx.2
      rw [lift_self L' hq hx.1, one_mul] at k
      rw [← k]
      show u (q.1, V') q x x * (frameQuaternion e (q.1, V') x *
        star (frameQuaternion e (q.1, V) x)) * _ = _
      rw [mul_assoc, mul_assoc, (unit_mul_star ((isOverFrame_frameQuaternion hV).2 x hxV).1).2,
        mul_one]
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hx⟩
  choose g hg using hex
  refine ⟨g, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨V, hV, hxV⟩ := he.exists_piece hR (hreg x hx.1) (hT hx.2)
    have hc := h3 _ hV q hq (A.domain q.1) id
      ⟨A.isOpen_domain _, Subset.rfl, mapsTo_id _, contDiffOn_id, fun _ _ => rfl⟩
    refine (continuousWithinAt_inter (hV.1.1.mem_nhds hxV)).1 (ContinuousWithinAt.congr
      (f := fun r => u (q.1, V) q r r * frameQuaternion e (q.1, V) r) ?_
        (fun r hr => hg r hr.1.1 hr.1.2 V hV hr.2) (hg x hx.1 hx.2 V hV hxV))
    exact ((hc.mono fun r hr => ⟨⟨(hreg r hr.1.1).1, hr.2⟩, hr.1.1, hr.1.2⟩).mul
      ((isOverFrame_frameQuaternion hV).1.mono inter_subset_right)) x ⟨hx, hxV⟩
  · obtain ⟨V, hV, hxV⟩ := he.exists_piece hR (hreg x hx.1) (hT hx.2)
    have k := lifts_mul (h1 _ hV q hq x hxV x hx.1 rfl hx.2)
      ((isOverFrame_frameQuaternion hV).2 x hxV)
    rw [P.transition_self _ _ (hreg x hx.1), one_mul, one_mul] at k
    exact hg x hx.1 hx.2 V hV hxV ▸ k

/-- The same near each point of each chart. -/
theorem exists_quaternion_nhds {he : IsFrameOver P R e} {hR : IsOpen R} {hRS : R ⊆ Sᶜ}
    {L' : SpinLift P N} (hT : T ⊆ R)
    (h : (frameLift he hR hRS).IsCompatible L' T fun _ _ => 1) {i : A.Index} {x : Coord n}
    (hx : A.IsRegularPoint i x) (hm : A.chart i x ∈ N) :
    ∃ V ∈ 𝓝 x, ∃ g, IsOverFrame e (i, {y ∈ V | A.chart i y ∈ T}) g := by
  obtain ⟨q, hq, y, hy, hxy⟩ := L'.exists_piece _ hm
  obtain ⟨g, hg, hgl⟩ := exists_quaternion_of_isCompatible hT h hq
  obtain ⟨U, ψ, hψ, hxU, hψx, hreg⟩ :=
    exists_lift_regular hx ((L'.isOpen_piece q hq).2 y hy).1.1 hxy.symm
  obtain ⟨f, hf, hfr⟩ := P.exists_extension _ _ U ψ hψ
  have hψc : ContinuousOn ψ U := hψ.2.2.2.1.continuousOn
  obtain ⟨V, c, hV, hxV, hVU, hc, hcl⟩ := exists_continuousOn_lifts
    (hψc.isOpen_inter_preimage hψ.1 (L'.isOpen_piece q hq).1)
    (f := fun r => P.transition i q.1 r (ψ r))
    ((hf.continuousOn.mono inter_subset_left).congr fun r hr => (hfr r hr.1 (hreg r hr.1).1.2).symm)
    (fun r hr => P.isRotation _ _ _ _ (hreg r hr.1).1 (hreg r hr.1).2 (hψ.2.2.2.2 r hr.1).symm)
    ⟨hxU, show ψ x ∈ q.2 from hψx ▸ hy⟩
  refine ⟨V, hV.mem_nhds hxV, fun r => star (c r) * g (ψ r), ?_, fun r hr => ?_⟩
  · exact (hc.mono fun r hr => hr.1).star.mul (hg.comp (hψc.mono fun r hr => (hVU hr.1).1)
      fun r hr => ⟨(hVU hr.1).2, show A.chart q.1 (ψ r) ∈ T from
        (hψ.2.2.2.2 r (hVU hr.1).1).symm ▸ hr.2⟩)
  · have e' := hψ.2.2.2.2 r (hVU hr.1).1
    have hr' := hreg r (hVU hr.1).1
    have k := lifts_mul (lifts_star (hcl r hr.1)).1 (hgl (ψ r) ⟨(hVU hr.1).2,
      show A.chart q.1 (ψ r) ∈ T from e'.symm ▸ hr.2⟩)
    rwa [← he.transition_mul _ _ _ _ hr'.1 hr'.2 e'.symm (hT hr.2), ← mul_assoc,
      (P.isRotation _ _ _ _ hr'.1 hr'.2 e'.symm).1, one_mul] at k

end GaugeAnalysis.Marking
