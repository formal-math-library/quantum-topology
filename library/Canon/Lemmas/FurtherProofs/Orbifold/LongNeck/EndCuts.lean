/-
The ends of a manifold are cut at two places.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.TwoNecks

/-!
# The cuts of ends

An end of a manifold is cut at two places, or two ends are cut.  After the first cut of an end there
is a whole cylinder, and the second cut is a cut of this cylinder.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.End.laterNeck`,
  `FurtherProofs.Orbifold.MetricFrame.End.laterPieces`: the second cut of an end.

## Main results

* `FurtherProofs.Orbifold.IsEndSystem.isTwoCuts_laterPieces`: one end is cut at two places.
* `FurtherProofs.Orbifold.IsEndSystem.isTwoCuts_pieces`: two ends are cut.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (IsExhausting Pieces neckSlope translate)

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {κ : Type*}
  {τ : M → ℝ} {Φ : κ → T.End J}

namespace MetricFrame.End

open FurtherProofs.InstantonKnot (IsExhausting Pieces neckSlope translate)

section Neck

variable (Ψ : T.End J) (a : ℝ) {b : ℝ} (hb : 0 < b)

private theorem isNeckTime (c : ℝ) : Ψ.frame.cylinder.IsNeckTime fun p => Ψ.sign * p.1 + c := by
  simpa using (Ψ.frame.isNeckTime_cylinder Ψ.sign_mul_self).sub_const (-c)

/-- **The second neck of an end**, which has a first neck of length `2 * a` already.  It lies on the
cylinder which is the second half of the first neck. -/
def laterNeck : LongNeck Ψ.frame.cylinder (fun p => Ψ.sign * p.1 + 2 * a) Ψ.frame.cylinder
    (fun p => -Ψ.sign * p.1) Ψ.frame.cylinder b where
  left := .ofSet {p | Ψ.sign * p.1 + 2 * a < 2 * b} (isOpen_lt (by fun_prop) continuous_const)
  right := (translate Ψ.Slice (Ψ.sign * (2 * b - 2 * a))).restrOpen {p | -Ψ.sign * p.1 < 2 * b}
    (isOpen_lt (by fun_prop) continuous_const)
  time p := Ψ.sign * p.1 + 2 * a - b
  pos := hb
  isNeckTime := (Ψ.isNeckTime _).sub_const b
  isNeckTime_left := Ψ.isNeckTime _
  isNeckTime_right := Ψ.frame.isNeckTime_cylinder (by simp [Ψ.sign_mul_self])
  isNeckHalf_left := {
    toIsIdentification :=
      ((MetricBundle.trivial Ψ.frame.cylinder ℝ).isIdentification_ofSet _).toIsIdentification
    source_eq := rfl
    target_eq := ext fun p => by
      show Ψ.sign * p.1 + 2 * a < 2 * b ↔ Ψ.sign * p.1 + 2 * a - b < b
      constructor <;> intro hp <;> linarith
    apply_eq _ _ := rfl }
  isNeckHalf_right := {
    toIsIdentification :=
      ((Ψ.frame.isIdentification_translate _).trivial (V := ℝ)).restrOpen _ |>.toIsIdentification
    source_eq := univ_inter _
    target_eq := ext fun p => by
      have h1 : -Ψ.sign * (p.1 + -(Ψ.sign * (2 * b - 2 * a))) =
          -Ψ.sign * p.1 + (2 * b - 2 * a) := by
        linear_combination (2 * b - 2 * a) * Ψ.sign_mul_self
      show True ∧ -Ψ.sign * (p.1 + -(Ψ.sign * (2 * b - 2 * a))) < 2 * b ↔
        -(Ψ.sign * p.1 + 2 * a - b) < b
      rw [h1, true_and]
      constructor <;> intro hp <;> linarith
    apply_eq p _ := by
      show -(Ψ.sign * (p.1 + Ψ.sign * (2 * b - 2 * a)) + 2 * a - b) = _
      linear_combination (2 * a - 2 * b) * Ψ.sign_mul_self }

end Neck

variable {Ψ : T.End J} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F' : MetricBundle Ψ.frame.cylinder V}

omit [FiniteDimensional ℝ V] in
private theorem isIdentification_right (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c))
    (a : ℝ) {b : ℝ} (hb : 0 < b) : F'.IsIdentification F' (Ψ.laterNeck a hb).right :=
  (hF' _).restrOpen (isOpen_lt (by fun_prop) continuous_const)

variable [MeasurableSpace E'] [BorelSpace E'] (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
  (hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)) (a : ℝ)

/-- Sections over the cylinder after the first cut of an end are cut again. -/
def laterPieces (b : Ioi (0 : ℝ)) : Pieces F'.jets (Lp W 2 Ψ.frame.cylinder.volume)
    (F'.jets × F'.jets) (Lp W 2 Ψ.frame.cylinder.volume × Lp W 2 Ψ.frame.cylinder.volume) :=
  (Ψ.laterNeck a b.2).pieces W (F'.isIdentification_ofSet _) (isIdentification_right hF' a b.2)

/-- **The places of the second cut move away.** -/
theorem isExhausting_laterPieces : IsExhausting atTop (laterPieces W hF' a) :=
  LongNeck.isExhausting_pieces W (fun b : Ioi (0 : ℝ) => Ψ.laterNeck a b.2)
    (map_val_Ioi_atTop 0).le ((measurable_const.mul measurable_fst).add_const _)
      (measurable_const.mul measurable_fst) (fun _ => F'.isIdentification_ofSet _)
        fun b => isIdentification_right hF' a b.2

theorem isBoundedBy_laterPieces {b : Ioi (0 : ℝ)} (hb : neckSlope ≤ b) :
    (laterPieces W hF' a b).IsBoundedBy 4 := by
  exact LongNeck.isBoundedBy_pieces hb

end MetricFrame.End

namespace IsEndSystem

open FurtherProofs.InstantonKnot (IsExhausting Pieces neckSlope translate)

variable (h : IsEndSystem τ Φ)

/-- The second neck of an end is later than the first one. -/
theorem isLater_laterNeck (k : κ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : 3 * a ≤ b) :
    (h.neck k hb).IsLater (h.neck k ha) ((Φ k).laterNeck a hb) where
  isSelf := ⟨fun _ => rfl, fun _ => rfl⟩
  isSelf' := ⟨fun _ => rfl, fun _ => rfl⟩
  eq_one y hy := by
    have h1 : (lateTimeOn τ Φ {k} y - a) / a < 1 / 2 := not_le.1 fun h1 => hy (neckLeft_eq_zero h1)
    rw [div_lt_iff₀ ha] at h1
    refine neckLeft_eq_one ((div_le_iff₀ hb).2 ?_)
    show lateTimeOn τ Φ {k} y - b ≤ _
    linarith
  time_right p hp := by
    have h1 : -(lateTimeOn τ Φ {k} ((h.neck k ha).right p) - a) = -(Φ k).sign * p.1 - a :=
      (h.neck k ha).isNeckHalf_right.apply_eq p ((h.neck k ha).isNeckHalf_right.source_eq.subset hp)
    show lateTimeOn τ Φ {k} ((h.neck k ha).right p) - b = (Φ k).sign * p.1 + 2 * a - b
    linarith
  right_right p hp := by
    have h1 : -(Φ k).sign * p.1 < 2 * b := by
      have h1 : p ∈ (h.neck k hb).right.source :=
        not_not.1 fun h1 => hp ((h.neck k hb).swap.isSharedCutoff.eq_zero h1)
      rwa [(h.neck k hb).isNeckHalf_right.source_eq] at h1
    have h2 : -(Φ k).sign * (p.1 + (Φ k).sign * (2 * b - 2 * a)) =
        -(Φ k).sign * p.1 - (2 * b - 2 * a) := by
      linear_combination (2 * a - 2 * b) * (Φ k).sign_mul_self
    refine ⟨?_, ?_⟩
    · rw [(h.neck k ha).isNeckHalf_right.source_eq]
      show -(Φ k).sign * (p.1 + (Φ k).sign * (2 * b - 2 * a)) < 2 * a
      linarith
    · show (Φ k).map (p.1 + (Φ k).sign * (2 * b - 2 * a) + (Φ k).sign * (2 * a + 3), p.2) =
        (Φ k).map (p.1 + (Φ k).sign * (2 * b + 3), p.2)
      ring_nf

include h in
private theorem lateTimeOn_nonpos {j k : κ} (hjk : j ≠ k) {x : M}
    (hx : 0 < lateTimeOn τ Φ {j} x) : lateTimeOn τ Φ {k} x ≤ 0 := by
  by_contra! h1
  obtain ⟨_, rfl, p, hp, rfl⟩ := h.lateTimeOn_pos_iff.1 hx
  obtain ⟨l, rfl, q, hq, hqp⟩ := h.lateTimeOn_pos_iff.1 h1
  exact disjoint_left.1 (h.disjoint hjk)
    ((Φ _).map.map_source (((Φ _).mem_source_map p).2 (by linarith)))
      (hqp ▸ (Φ l).map.map_source (((Φ l).mem_source_map q).2 (by linarith)))

/-- A cut of one end is far away from a cut of another end. -/
theorem isLater_neck {j k : κ} (hjk : j ≠ k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (h.neck k hb).IsLater (h.neck j ha).swap (h.neck k hb) where
  isSelf := ⟨fun _ => rfl, fun _ => rfl⟩
  isSelf' := ⟨fun _ => rfl, fun _ => rfl⟩
  eq_one y hy := by
    have h1 : -(lateTimeOn τ Φ {j} y - a) / a < 1 / 2 :=
      not_le.1 fun h1 => hy (neckLeft_eq_zero h1)
    rw [div_lt_iff₀ ha] at h1
    have h2 := h.lateTimeOn_nonpos hjk (x := y) (by linarith)
    refine neckLeft_eq_one ((div_le_iff₀ hb).2 ?_)
    show lateTimeOn τ Φ {k} y - b ≤ _
    linarith
  time_right _ _ := rfl
  right_right p hp := by
    have h1 : p ∈ (h.neck k hb).right.source :=
      not_not.1 fun h1 => hp ((h.neck k hb).swap.isSharedCutoff.eq_zero h1)
    have h2 : -(lateTimeOn τ Φ {k} ((h.neck k hb).right p) - b) < b :=
      (h.neck k hb).isNeckHalf_right.target_eq.subset ((h.neck k hb).right.map_source h1)
    have h3 := h.lateTimeOn_nonpos hjk.symm (x := (h.neck k hb).right p) (by linarith)
    exact ⟨(h3.trans_lt (by linarith) : _ < 2 * a), rfl⟩

section Pieces

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [MeasurableSpace E'] [BorelSpace E'] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} (W : Type*) [NormedAddCommGroup W]
  [NormedSpace ℝ W] {k : κ} {F' : MetricBundle (Φ k).frame.cylinder V}
  (hF' : ∀ c, F'.IsIdentification F' (translate (Φ k).Slice c))
  (hF : F'.IsIdentification F (Φ k).map)

/-- The halves in the other order. -/
theorem piecesSwap_eq (r : Ioi (0 : ℝ)) :
    h.piecesSwap k W hF' hF r = (h.pieces k W hF' hF r).swap :=
  (h.neck k r.2).pieces_swap W _ _

/-- **An end is cut at two places.** -/
theorem isTwoCuts_laterPieces {a b : Ioi (0 : ℝ)} (hab : 3 * (a : ℝ) ≤ b) :
    InstantonKnot.Pieces.IsTwoCuts (h.pieces k W hF' hF b) (h.pieces k W hF' hF a)
        (h.pieces k W hF' hF a)
      (MetricFrame.End.laterPieces W hF' a b) :=
  (h.isLater_laterNeck k a.2 b.2 hab).isTwoCuts W _ _ _ _ _ _

variable {j : κ} {F'' : MetricBundle (Φ j).frame.cylinder V}
  (hF'' : ∀ c, F''.IsIdentification F'' (translate (Φ j).Slice c))
  (hFj : F''.IsIdentification F (Φ j).map)

/-- **Two ends are cut.** -/
theorem isTwoCuts_pieces (hjk : j ≠ k) (a b : Ioi (0 : ℝ)) :
    InstantonKnot.Pieces.IsTwoCuts (h.pieces k W hF' hF b) (h.pieces j W hF'' hFj a).swap
      (h.pieces j W hF'' hFj a).swap (h.pieces k W hF' hF b) := by
  rw [← piecesSwap_eq]
  exact (h.isLater_neck hjk a.2 b.2).isTwoCuts W _ _ _ _ _ _

end Pieces

end IsEndSystem

end FurtherProofs.Orbifold
