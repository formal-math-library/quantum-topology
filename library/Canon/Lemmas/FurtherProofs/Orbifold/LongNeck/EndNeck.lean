/-
An end of an orbifold as the neck between the orbifold and the whole cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.LateTime

/-!
# Ends as necks

An orbifold with a cylindrical end does not change if the end is cut off far out and a whole
cylinder is joined to it.  So a far part of the end is a long neck, whose halves are the orbifold
itself and the cylinder.  A bundle over the cylinder which is invariant under translations and is
identified with the bundle on the end belongs to the second half.

## Main definitions

* `FurtherProofs.Orbifold.IsEndSystem.neck`: the neck.
* `FurtherProofs.Orbifold.IsEndSystem.pieces`,
  `FurtherProofs.Orbifold.IsEndSystem.piecesSwap`: sections are cut far out on the end.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.isExhausting_pieces`,
  `FurtherProofs.Orbifold.IsEndSystem.isExhausting_piecesSwap`: the places of the cuts move
  away.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (IsExhausting Pieces translate)
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {T : MetricFrame I M (n + 1)} {κ : Type*} {τ : M → ℝ}
  {Φ : κ → T.End J}

omit [I.Boundaryless] in
/-- The time up to a constant. -/
theorem MetricFrame.IsNeckTime.sub_const {n : ℕ} {T : MetricFrame I M n} {σ : M → ℝ}
    (h : T.IsNeckTime σ) (c : ℝ) : T.IsNeckTime fun x => σ x - c where
  contMDiff := h.contMDiff.sub contMDiff_const
  sum_sq_frameDeriv_le x := by
    have h1 := h.sum_sq_frameDeriv_comp_le one_pos (p := fun t => t - c) (D := 1)
      (contDiff_id.sub contDiff_const) (fun t => by simp) x
    simpa using h1

/-- The time on a cylinder, up to the sign. -/
theorem MetricFrame.isNeckTime_cylinder {N : Type*} [TopologicalSpace N] [OrbifoldSpace J N]
    (T : MetricFrame J N n) {ε : ℝ} (hε : ε * ε = 1) :
    T.cylinder.IsNeckTime fun p => ε * p.1 where
  contMDiff := contMDiff_const.mul contMDiff_fst
  sum_sq_frameDeriv_le p := by
    have h1 : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) fun q : ℝ × N => ε * q.1 :=
      contMDiff_const.mul contMDiff_fst
    have h2 := h1.isDiffFunctionAt p
    have h3 (i : Fin n) : T.cylinder.frameDeriv i.succ (fun q : ℝ × N => ε * q.1) p = 0 :=
      (T.frameDeriv_cylinder_succ i h2).trans (T.frameDeriv_fun_const i (ε * p.1) p.2)
    have h4 : T.cylinder.frameDeriv 0 (fun q : ℝ × N => ε * q.1) p = ε :=
      (T.frameDeriv_cylinder_zero h2).trans (by simp)
    rw [Fin.sum_univ_succ, h4]
    simp [h3, sq, hε]

namespace IsEndSystem

variable (h : IsEndSystem τ Φ) (k : κ) {r : ℝ} (hr : 0 < r)

omit [I.Boundaryless] in
private theorem isNeckHalf_left : T.IsNeckHalf T (.ofSet {x | lateTimeOn τ Φ {k} x < 2 * r}
    (isOpen_lt (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous continuous_const))
      (lateTimeOn τ Φ {k}) (fun x => lateTimeOn τ Φ {k} x - r) r where
  toIsIdentification :=
    ((MetricBundle.trivial T ℝ).isIdentification_ofSet _).toIsIdentification
  source_eq := rfl
  target_eq := ext fun x => by
    show lateTimeOn τ Φ {k} x < 2 * r ↔ lateTimeOn τ Φ {k} x - r < r
    constructor <;> intro hx <;> linarith
  apply_eq _ _ := rfl

/-- The cylinder is joined to the end `k` at the time `2 * r + 3`. -/
private def right (Φ : κ → T.End J) (k : κ) (r : ℝ) : OpenPartialHomeomorph (ℝ × (Φ k).Slice) M :=
  ((translate (Φ k).Slice ((Φ k).sign * (2 * r + 3))).trans (Φ k).map).restrOpen
    {p | -(Φ k).sign * p.1 < 2 * r} (isOpen_lt (by fun_prop) continuous_const)

omit [I.Boundaryless] in
private theorem sign_mul_add (p : ℝ × (Φ k).Slice) :
    (Φ k).sign * (p.1 + (Φ k).sign * (2 * r + 3)) = (Φ k).sign * p.1 + (2 * r + 3) := by
  rw [mul_add, ← mul_assoc, (Φ k).sign_mul_self, one_mul]

omit [I.Boundaryless] in
include h in
private theorem mem_target_right {x : M} :
    x ∈ (right Φ k r).target ↔ 0 < lateTimeOn τ Φ {k} x := by
  rw [h.lateTimeOn_pos_iff]
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ (right Φ k r).source, right Φ k r p = x :=
      ⟨_, (right Φ k r).map_target hx, (right Φ k r).right_inv hx⟩
    refine ⟨k, rfl, (p.1 + (Φ k).sign * (2 * r + 3), p.2), ?_, rfl⟩
    have h1 : -(Φ k).sign * p.1 < 2 * r := hp.2
    rw [sign_mul_add]
    linarith
  · rintro ⟨l, rfl, p, hp, rfl⟩
    have h0 : p.1 + -((Φ l).sign * (2 * r + 3)) + (Φ l).sign * (2 * r + 3) = p.1 :=
      neg_add_cancel_right _ _
    have h1 : (p.1 + -((Φ l).sign * (2 * r + 3)), p.2) ∈ (right Φ l r).source := by
      refine ⟨⟨trivial, ((Φ l).mem_source_map _).2 ?_⟩, ?_⟩
      · change 0 < (Φ l).sign * (p.1 + -((Φ l).sign * (2 * r + 3)) + (Φ l).sign * (2 * r + 3))
        rw [h0]
        linarith
      · have h2 := sign_mul_add (Φ := Φ) l (r := r) (p.1 + -((Φ l).sign * (2 * r + 3)), p.2)
        rw [h0] at h2
        change -(Φ l).sign * (p.1 + -((Φ l).sign * (2 * r + 3))) < 2 * r
        linarith
    have h2 := (right Φ l r).map_source h1
    change (Φ l).map (p.1 + -((Φ l).sign * (2 * r + 3)) + (Φ l).sign * (2 * r + 3), p.2) ∈ _ at h2
    rwa [h0] at h2

omit [I.Boundaryless] in
include h in
private theorem isNeckHalf_right : (Φ k).frame.cylinder.IsNeckHalf T (right Φ k r)
    (fun p => -(Φ k).sign * p.1) (fun x => -(lateTimeOn τ Φ {k} x - r)) r where
  toIsIdentification := ((((Φ k).frame.isIdentification_translate _).trivial (V := ℝ)).trans
    (Φ k).isIdentification.trivial).restrOpen _ |>.toIsIdentification
  source_eq := by
    refine Set.inter_eq_right.2 fun p hp => ⟨trivial, ((Φ k).mem_source_map _).2 ?_⟩
    have hp' : -(Φ k).sign * p.1 < 2 * r := hp
    have h1 := sign_mul_add (Φ := Φ) k (r := r) p
    change 0 < (Φ k).sign * (p.1 + (Φ k).sign * (2 * r + 3))
    linarith
  target_eq := ext fun x => by
    rw [h.mem_target_right k]
    show _ ↔ -(lateTimeOn τ Φ {k} x - r) < r
    constructor <;> intro hx <;> linarith
  apply_eq p hp := by
    have h1 := sign_mul_add (Φ := Φ) k (r := r) p
    have h2 : lateTimeOn τ Φ {k} (right Φ k r p) =
        lateTime ((Φ k).sign * (p.1 + (Φ k).sign * (2 * r + 3)) - 1) :=
      h.lateTimeOn_map (S := {k}) rfl (((Φ k).mem_source_map (p.1 + (Φ k).sign * (2 * r + 3),
        p.2)).2 (by linarith))
    rw [h2, h1, lateTime_of_ge (by linarith)]
    ring

/-- A far part of an end as a neck. -/
def neck : LongNeck T (lateTimeOn τ Φ {k}) (Φ k).frame.cylinder (fun p => -(Φ k).sign * p.1) T
    r where
  left := .ofSet {x | lateTimeOn τ Φ {k} x < 2 * r}
    (isOpen_lt (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous continuous_const)
  right := right Φ k r
  time x := lateTimeOn τ Φ {k} x - r
  pos := hr
  isNeckTime := (h.isNeckTime_lateTimeOn {k}).sub_const r
  isNeckTime_left := h.isNeckTime_lateTimeOn {k}
  isNeckTime_right := (Φ k).frame.isNeckTime_cylinder (by simp [(Φ k).sign_mul_self])
  isNeckHalf_left := h.isNeckHalf_left k
  isNeckHalf_right := h.isNeckHalf_right k

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {F' : MetricBundle (Φ k).frame.cylinder V}

omit [I.Boundaryless] in
theorem isIdentification_neck_left (F : MetricBundle T V) :
    F.IsIdentification F (h.neck k hr).left := F.isIdentification_ofSet _

omit [I.Boundaryless] in
theorem isIdentification_neck_right (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
    (hF : F'.IsIdentification F (Φ k).map) : F'.IsIdentification F (h.neck k hr).right :=
  ((hF' _).trans hF).restrOpen (isOpen_lt (by fun_prop) continuous_const)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] (W : Type*) [NormedAddCommGroup W]
  [NormedSpace ℝ W] (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map)

/-- Sections are cut at the time `2 * r + 3` of an end into sections over the orbifold and over the
cylinder. -/
def pieces (r : Ioi (0 : ℝ)) : Pieces F.jets (Lp W 2 T.volume) (F.jets × F'.jets)
    (Lp W 2 T.volume × Lp W 2 (Φ k).frame.cylinder.volume) :=
  (h.neck k r.2).pieces W (h.isIdentification_neck_left k r.2 F)
    (h.isIdentification_neck_right k r.2 hF' hF)

/-- The same with the cylinder in the first place, for ends with negative times. -/
def piecesSwap (r : Ioi (0 : ℝ)) : Pieces F.jets (Lp W 2 T.volume) (F'.jets × F.jets)
    (Lp W 2 (Φ k).frame.cylinder.volume × Lp W 2 T.volume) :=
  (h.neck k r.2).swap.pieces W (h.isIdentification_neck_right k r.2 hF' hF)
    (h.isIdentification_neck_left k r.2 F)

/-- **The places of the cuts move away.** -/
theorem isExhausting_pieces : IsExhausting atTop (h.pieces k W hF' hF) :=
  LongNeck.isExhausting_pieces W (fun r : Ioi (0 : ℝ) => h.neck k r.2)
    (map_val_Ioi_atTop 0).le (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable
      (measurable_const.mul measurable_fst) (fun r => h.isIdentification_neck_left k r.2 F)
        fun r => h.isIdentification_neck_right k r.2 hF' hF

theorem isExhausting_piecesSwap : IsExhausting atTop (h.piecesSwap k W hF' hF) :=
  LongNeck.isExhausting_pieces W (fun r : Ioi (0 : ℝ) => (h.neck k r.2).swap)
    (map_val_Ioi_atTop 0).le (measurable_const.mul measurable_fst)
      (h.isNeckTime_lateTimeOn {k}).contMDiff.continuous.measurable
        (fun r => h.isIdentification_neck_right k r.2 hF' hF)
          fun r => h.isIdentification_neck_left k r.2 F

end IsEndSystem

end FurtherProofs.Orbifold
