/-
Frames of a lift to SU(2) over the frames of a section of a chart.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.SimplyConnected
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.SmoothLift

/-!
# Frames of a lift

A lift of a bundle to `SU(2)` is trivialised on pieces of charts.  Choose over each point of its
set one of the pieces, without asking for continuity.  Then the frames of the lift that lie over
those of a section of a chart are functions with values in the quaternions.  They exist over simply
connected sets, two of them differ by a continuous sign, and a frame off a curve that is defined
all round it extends the lift over the curve.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.sectionLift`: the lift that is trivial over a section.
* `FurtherProofs.InstantonKnot.Official.Anchor`: a piece of a lift over each point.
* `FurtherProofs.InstantonKnot.Official.Anchor.IsFrame`: frames of the lift.

## Main results

* `FurtherProofs.InstantonKnot.Official.Anchor.exists_isFrame`: frames on simply connected sets.
* `FurtherProofs.InstantonKnot.Official.Anchor.IsFrame.isCompatible`: a frame makes the lift
  trivial.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.Marking
open FarTopology.Excision.ParallelFrame InstantonWeb.FlatModel

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)} {P : BifoldBundle A} {R T : Set M}

/-- A section is injective. -/
theorem eq_of_chart_eq {σ : ChartSection A} {x y : Coord n} (hx : x ∈ σ.toFun '' σ.baseSet)
    (hy : y ∈ σ.toFun '' σ.baseSet) (h : A.chart σ.index x = A.chart σ.index y) : x = y := by
  obtain ⟨m, hm, rfl⟩ := hx
  obtain ⟨m', hm', rfl⟩ := hy
  rw [σ.chart_toFun m hm, σ.chart_toFun m' hm'] at h
  rw [h]

section

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The values of a section are an open set. -/
theorem isOpen_image_section (σ : ChartSection A) : IsOpen (σ.toFun '' σ.baseSet) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨m, hm, rfl⟩
  obtain ⟨-, -, -, -, W, hW, hinj, -⟩ := exists_injOn_chartSection σ.index (σ.mapsTo hm)
  have e := σ.chart_toFun m hm
  have hc : ContinuousAt (A.chart σ.index) (σ.toFun m) :=
    (A.continuousOn_chart _).continuousAt ((A.isOpen_domain _).mem_nhds (σ.mapsTo hm))
  have h1 : ContinuousAt (fun r => σ.toFun (A.chart σ.index r)) (σ.toFun m) :=
    ContinuousAt.comp (g := σ.toFun) (e.symm ▸ σ.continuousAt_toFun hm) hc
  filter_upwards [hW, hc.preimage_mem_nhds (σ.isOpen_baseSet.mem_nhds (e.symm ▸ hm)),
    h1.preimage_mem_nhds (by rwa [e])] with r hr hrb hrW
  exact ⟨_, hrb, hinj hrW hr (σ.chart_toFun _ hrb)⟩

/-- The lift that is trivial in the frames of a section. -/
def sectionLift (P : BifoldBundle A) (σ : ChartSection A) : SpinLift P σ.baseSet where
  pieces := {(σ.index, σ.toFun '' σ.baseSet)}
  isOpen_piece p hp := by
    obtain rfl := mem_singleton_iff.1 hp
    refine ⟨isOpen_image_section σ, ?_⟩
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨σ.isRegularPoint hm, (σ.chart_toFun m hm).symm ▸ hm⟩
  exists_piece m hm := ⟨_, rfl, _, mem_image_of_mem _ hm, σ.chart_toFun m hm⟩
  lift _ _ _ _ := 1
  liftsRotation p hp q hq x hx y hy e := by
    rw [mem_singleton_iff] at hp hq
    subst hp hq
    obtain rfl := eq_of_chart_eq hx hy e
    obtain ⟨m, hm, rfl⟩ := hx
    rw [P.transition_self _ _ (σ.isRegularPoint hm)]
    exact liftsRotation_one
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The piece of the trivial lift presents the section. -/
theorem presents_sectionLift (P : BifoldBundle A) (σ : ChartSection A) {m : M}
    (hm : m ∈ σ.baseSet) :
    Presents (sectionLift P σ) (σ.index, σ.toFun '' σ.baseSet) σ m :=
  ⟨rfl, rfl, hm, mem_image_of_mem _ hm⟩

end

/-- Over each point of its set a piece of the lift, and a point in it. -/
structure Anchor (L : SpinLift P R) where
  /-- The piece. -/
  piece : M → A.Index × Set (Coord n)
  /-- The point of the piece. -/
  point : M → Coord n
  piece_mem : ∀ m ∈ R, piece m ∈ L.pieces
  point_mem : ∀ m ∈ R, point m ∈ (piece m).2
  chart_point : ∀ m ∈ R, A.chart (piece m).1 (point m) = m

/-- Every lift has an anchor. -/
theorem nonempty_anchor (L : SpinLift P R) : Nonempty (Anchor L) := by
  have h : ∀ m, ∃ (p : A.Index × Set (Coord n)) (x : Coord n), m ∈ R →
      p ∈ L.pieces ∧ x ∈ p.2 ∧ A.chart p.1 x = m := fun m => by
    by_cases hm : m ∈ R
    · obtain ⟨p, hp, x, hx, e⟩ := L.exists_piece m hm
      exact ⟨p, x, fun _ => ⟨hp, hx, e⟩⟩
    · obtain ⟨i, x, -⟩ := A.exists_chart m
      exact ⟨(i, ∅), x, fun h => absurd h hm⟩
  choose p x h using h
  exact ⟨⟨p, x, fun m hm => (h m hm).1, fun m hm => (h m hm).2.1, fun m hm => (h m hm).2.2⟩⟩

namespace Anchor

variable {L : SpinLift P R} (a : Anchor L) {σ σ' : ChartSection A} {c c' : M → ℍ[ℝ]}

/-- The quaternion that turns the frame of the anchor at `m` into that of the piece `p` at `y`. -/
def turn (m : M) (p : A.Index × Set (Coord n)) (y : Coord n) : ℍ[ℝ] :=
  L.lift (a.piece m) p (a.point m) y

/-- The quaternions `c` are a frame of the lift on the set `T` over the frames of the section `σ`:
they turn these into the frames of the anchor, and read in the pieces they are continuous. -/
structure IsFrame (σ : ChartSection A) (T : Set M) (c : M → ℍ[ℝ]) : Prop where
  liftsRotation : ∀ m ∈ T, LiftsRotation (c m)
    (P.transition σ.index (a.piece m).1 (σ.toFun m) (a.point m))
  continuousWithinAt : ∀ m ∈ T, ∀ p τ, Presents L p τ m →
    ContinuousWithinAt (fun z => a.turn z p (τ.toFun z) * c z) T m

variable {a}

/-- The anchor is a regular point. -/
theorem isRegularPoint {m : M} (hm : m ∈ R) : A.IsRegularPoint (a.piece m).1 (a.point m) :=
  ((L.isOpen_piece _ (a.piece_mem m hm)).2 _ (a.point_mem m hm)).1

/-- The turns lie over the changes of frames. -/
theorem liftsRotation_turn {m : M} (hm : m ∈ R) {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces)
    {y : Coord n} (hy : y ∈ p.2) (h : A.chart p.1 y = m) :
    LiftsRotation (a.turn m p y) (P.transition (a.piece m).1 p.1 (a.point m) y) :=
  L.liftsRotation _ (a.piece_mem m hm) _ hp _ (a.point_mem m hm) _ hy
    ((a.chart_point m hm).trans h.symm)

/-- The changes of frames of the lift are quotients of turns. -/
theorem lift_mul_turn {m : M} (hm : m ∈ R) {p q : A.Index × Set (Coord n)} (hp : p ∈ L.pieces)
    (hq : q ∈ L.pieces) {x y : Coord n} (hx : x ∈ p.2) (hy : y ∈ q.2) (hxm : A.chart p.1 x = m)
    (hym : A.chart q.1 y = m) : L.lift p q x y * a.turn m p x = a.turn m q y :=
  L.lift_comp _ (a.piece_mem m hm) _ hp _ hq _ (a.point_mem m hm) _ hx _ hy
    ((a.chart_point m hm).trans hxm.symm) (hxm.trans hym.symm)

namespace IsFrame

/-- A frame restricts to smaller sets. -/
theorem mono {T' : Set M} (h : a.IsFrame σ T c) (hT : T' ⊆ T) : a.IsFrame σ T' c :=
  ⟨fun m hm => h.1 m (hT hm), fun m hm p τ hp => (h.2 m (hT hm) p τ hp).mono hT⟩

/-- Frames are glued from frames on the sets of an open cover. -/
theorem of_local (h : ∀ m ∈ T, ∃ N, IsOpen N ∧ m ∈ N ∧ ∃ c', a.IsFrame σ (T ∩ N) c' ∧
    EqOn c c' (T ∩ N)) : a.IsFrame σ T c := by
  refine ⟨fun m hm => ?_, fun m hm p τ hp => ?_⟩ <;> obtain ⟨N, hN, hmN, c', hc, e⟩ := h m hm
  · rw [e ⟨hm, hmN⟩]
    exact hc.1 m ⟨hm, hmN⟩
  · refine (continuousWithinAt_inter (hN.mem_nhds hmN)).1
      ((hc.2 m ⟨hm, hmN⟩ p τ hp).congr (fun z hz => ?_) ?_)
    · rw [e hz]
    · rw [e ⟨hm, hmN⟩]

/-- A frame times a continuous sign is a frame. -/
theorem smul (h : a.IsFrame σ T c) {ε : M → ℝ} (hε : ContinuousOn ε T)
    (hε' : ∀ m ∈ T, ε m = 1 ∨ ε m = -1) : a.IsFrame σ T fun m => ε m • c m := by
  refine ⟨fun m hm => ?_, fun m hm p τ hp => ?_⟩
  · rcases hε' m hm with e | e <;> rw [e]
    · rw [one_smul]
      exact h.1 m hm
    · simpa using lifts_mul liftsRotation_neg_one (h.1 m hm)
  · simp only [mul_smul_comm]
    exact (hε m hm).smul (h.2 m hm p τ hp)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Changes of frames.**  The quotient of two frames lies over the change of frames of the
sections and is continuous. -/
theorem quotient (h : a.IsFrame σ T c) (h' : a.IsFrame σ' T c') (hT : T ⊆ R)
    (hσ : T ⊆ σ.baseSet) (hσ' : T ⊆ σ'.baseSet) :
    (∀ m ∈ T, LiftsRotation (star (c m) * c' m) (cocycle P σ σ' m)) ∧
      ContinuousOn (fun m => star (c m) * c' m) T := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · have hr := isRegularPoint (a := a) (hT hm)
    have e1 := σ.chart_toFun m (hσ hm)
    have e2 := σ'.chart_toFun m (hσ' hm)
    have e3 := a.chart_point m (hT hm)
    have h1 := lifts_mul (lifts_star (h.1 m hm)).1 (h'.1 m hm)
    rwa [← P.transition_comp σ'.index σ.index (a.piece m).1 _ _ _ (σ'.isRegularPoint (hσ' hm))
      (σ.isRegularPoint (hσ hm)) hr (e2.trans e1.symm) (e1.trans e3.symm), ← mul_assoc,
      star_mul_self_of_lifts (h.1 m hm), one_mul] at h1
  · obtain ⟨p, τ, hp⟩ := exists_presents_of_mem L (hT hm)
    have key : ∀ z ∈ T, Presents L p τ z → star (c z) * c' z =
        star (a.turn z p (τ.toFun z) * c z) * (a.turn z p (τ.toFun z) * c' z) := fun z hzT hz => by
      have h1 := liftsRotation_turn (a := a) (hT hzT) hz.mem_pieces hz.toFun_mem hz.chart_eq
      rw [star_mul, mul_assoc, ← mul_assoc _ _ (c' z), (unit_mul_star h1.1).2, one_mul]
    refine ((h.2 m hm p τ hp).star.mul (h'.2 m hm p τ hp)).congr_of_eventuallyEq ?_ (key m hm hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp.eventually, self_mem_nhdsWithin] with z hz hzT
    exact key z hzT hz

/-- Two frames over one section differ by a continuous sign. -/
theorem exists_sign (h : a.IsFrame σ T c) (h' : a.IsFrame σ T c') (hT : T ⊆ R)
    (hσ : T ⊆ σ.baseSet) : ∃ ε : M → ℝ, ContinuousOn ε T ∧ (∀ m ∈ T, ε m = 1 ∨ ε m = -1) ∧
      ∀ m ∈ T, c' m = ε m • c m := by
  obtain ⟨h1, h2⟩ := h.quotient h' hT hσ hσ
  obtain ⟨ε, h3, h4, h5⟩ := exists_sign_of_lifts (f := fun _ => 1) (h := fun _ => 1)
    continuousOn_const h2 (fun _ _ => liftsRotation_one) fun m hm => by
      simpa only [cocycle_self (hσ hm)] using h1 m hm
  refine ⟨ε, h3, h4, fun m hm => ?_⟩
  rw [← one_mul (c' m), ← (unit_mul_star (h.1 m hm).1).1, mul_assoc, h5 m hm, mul_smul_comm,
    mul_one]

end IsFrame

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

variable (a) in
/-- A comparison with the trivial lift gives a frame. -/
theorem exists_isFrame_of_isComparison {u : A.Index × Set (Coord n) → A.Index × Set (Coord n) →
    Coord n → Coord n → ℍ[ℝ]} (hu : IsComparison (sectionLift P σ) L T u) (hT : T ⊆ R)
    (hσ : T ⊆ σ.baseSet) : ∃ c, a.IsFrame σ T c := by
  refine ⟨fun m => u (σ.index, σ.toFun '' σ.baseSet) (a.piece m) (σ.toFun m) (a.point m),
    fun m hm => ?_, fun m hm p τ hp => ?_⟩
  · have e := (σ.chart_toFun m (hσ hm)).trans (a.chart_point m (hT hm)).symm
    exact hu.liftsRotation _ rfl _ (a.piece_mem m (hT hm)) _ (mem_image_of_mem _ (hσ hm)) _
      (a.point_mem m (hT hm)) e ((σ.chart_toFun m (hσ hm)).symm ▸ hm)
  · have key : ∀ z ∈ T, Presents L p τ z → a.turn z p (τ.toFun z) *
        u (σ.index, σ.toFun '' σ.baseSet) (a.piece z) (σ.toFun z) (a.point z) =
          u (σ.index, σ.toFun '' σ.baseSet) p (σ.toFun z) (τ.toFun z) := fun z hz hpz => by
      have e := σ.chart_toFun z (hσ hz)
      have h := hu.comp_lift _ rfl _ rfl _ (a.piece_mem z (hT hz)) _ hpz.mem_pieces _
        (mem_image_of_mem _ (hσ hz)) _ (mem_image_of_mem _ (hσ hz)) _ (a.point_mem z (hT hz)) _
        hpz.toFun_mem rfl (e.trans (a.chart_point z (hT hz)).symm) (e.trans hpz.chart_eq.symm)
        (e.symm ▸ hz)
      exact h.symm.trans (mul_one _)
    refine (hu.continuousWithinAt (presents_sectionLift P σ (hσ hm)) hp
      hm).congr_of_eventuallyEq ?_ (key m hm hp)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hp.eventually, self_mem_nhdsWithin] with z hz hzT
    exact key z hzT hz

variable (a) in
/-- **Frames over simply connected sets.** -/
theorem exists_isFrame {O : Set M} (hO : IsOpen O) [SimplyConnectedSpace O]
    [LocallyPathConnectedSpace O] (hR : O ⊆ R) (hσ : O ⊆ σ.baseSet) : ∃ c, a.IsFrame σ O c := by
  obtain ⟨u, hu⟩ := exists_isComparison_of_simplyConnected (sectionLift P σ) L hO hσ hR
  exact a.exists_isFrame_of_isComparison hu hR hσ

/-- **A frame makes the lift trivial**: over the set of the frame the lift is compatible with the
trivial one. -/
theorem IsFrame.isCompatible (h : a.IsFrame σ T c) (hT : T ⊆ R) :
    L.IsCompatible (sectionLift P σ) T fun _ _ => 1 := by
  suffices hu : IsComparison (sectionLift P σ) L T
      fun _ q _ y => a.turn (A.chart q.1 y) q y * c (A.chart q.1 y) from
    isCompatible_one_iff.2 ⟨_, hu.symm⟩
  refine IsComparison.of_sections (fun p hp q hq x hx y hy e hm => ?_)
    (fun p hp p' hp' q hq q' hq' x hx x' hx' y hy y' hy' e e' e'' hm => ?_)
    fun m hm hmσ hmR => ?_
  · obtain rfl := mem_singleton_iff.1 hp
    obtain ⟨m, hmσ, rfl⟩ := hx
    have e1 := σ.chart_toFun m hmσ
    have e2 : A.chart q.1 y = m := e.symm.trans e1
    have hm' : m ∈ T := e1 ▸ hm
    have h1 := lifts_mul (liftsRotation_turn (a := a) (hT hm') hq hy e2) (h.1 m hm')
    rw [P.transition_comp _ _ _ _ _ _ (σ.isRegularPoint hmσ) (isRegularPoint (a := a) (hT hm'))
      ((L.isOpen_piece q hq).2 y hy).1 (e1.trans (a.chart_point m (hT hm')).symm)
      ((a.chart_point m (hT hm')).trans e2.symm)] at h1
    rwa [e2]
  · have e3 : A.chart q'.1 y' = A.chart q.1 y := e''.symm.trans e'
    have hm' : A.chart q.1 y ∈ T := e' ▸ hm
    show _ * 1 = _
    rw [mul_one, e3, ← mul_assoc, lift_mul_turn (hT hm') hq hq' hy hy' rfl e3]
  · obtain ⟨q, τ, hq⟩ := exists_presents_of_mem L hmR
    refine ⟨_, σ, q, τ, presents_sectionLift P σ hmσ, hq, ?_⟩
    refine (h.2 m hm q τ hq).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [mem_nhdsWithin_of_mem_nhds hq.eventually] with z hz
      rw [hz.chart_eq]
    · rw [hq.chart_eq]

end Anchor

end FurtherProofs.InstantonKnot.Official
