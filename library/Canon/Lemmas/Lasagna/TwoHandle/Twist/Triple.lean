/-
The diagrams from a cable to the cable with one more pair made of a sheet with three lanes.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Twist.PairChart
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Pieces
import Canon.Lemmas.Lasagna.TwoHandle.Twist.TripleSheet

/-!
# Triple sheets among straight strands

For a strand `a` of a cable and coordinates `Φ` about it and a further pair, a triple sheet in
these coordinates and straight strands elsewhere, with turning fields, form a diagram from the
cable to the cable with one more pair of copies of the component of `a`.

## Main definitions and results

* `Lasagna.TwistModel.strandPiece b n`: a straight strand whose field turns `n` times.
* `Lasagna.TwistModel.triplePieces a Φ H N n`: the sheets.
* `Lasagna.TwistModel.exists_triple`: the diagram.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function

noncomputable section

namespace Lasagna.TwistModel

open LevelSheet

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The differential of the coordinates of a pair is bijective. -/
theorem IsPairChart.det_ne {a : Strand k} {Φ : ℂ → ℂ} (hΦ : IsPairChart a Φ) (z : ℂ) :
    (fderiv ℝ Φ z).det ≠ 0 := fun h => (hΦ.det_pos z).ne' (by rw [h, mul_zero])

/-- The radius of a point of the slice, continued smoothly over the axis. -/
def sliceRadius (q : Slice) : ℝ := 2 - root (‖q.1‖ ^ 2)

/-- The straight strand `b` whose field turns `n` times. -/
def strandPiece (b : Strand k) (n : ℤ) : Piece m where
  idx := b.1
  dir := b.direction
  coord z := b.point + z
  fn q := q.2
  field q := ((0 : ℂ), turnVec n (sliceRadius q))

theorem turnVec_of_edge (n : ℤ) {q : Slice} (h : windowFun q = 0) :
    turnVec n (sliceRadius q) = Complex.I := by
  rcases norm_sq_eq_of_windowFun_eq_zero h with e | e
  · rw [turnVec, sliceRadius, e, root_of_le (by norm_num), Real.sqrt_one,
      turnProfile_eq_one (by norm_num), mul_one,
      show ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by
        push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [turnVec, sliceRadius, e, root_of_le (by norm_num),
      show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      turnProfile_eq_zero (by norm_num), mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one]

/-- The coordinates of a straight strand are a translation. -/
theorem fderiv_strand_coord (p z : ℂ) : fderiv ℝ (fun z => p + z) z = ContinuousLinearMap.id ℝ ℂ :=
  ((hasFDerivAt_id (𝕜 := ℝ) z).const_add p).fderiv

/-- The angle of the field of a straight strand. -/
def strandAngle (n : ℤ) (q : Slice) : ℝ :=
  -(2 * Real.pi * n * turnProfile (sliceRadius q))

theorem contDiff_sliceRadius : ContDiff ℝ ∞ sliceRadius :=
  contDiff_const.sub (contDiff_root.comp ((contDiff_norm_sq ℝ).comp contDiff_fst))

theorem hasAngle_strandPiece (b : Strand k) (n : ℤ) :
    HasAngle (strandPiece b n).fn (strandPiece b n).field (strandAngle n) := by
  refine ⟨((continuous_const.mul
    (contDiff_turnProfile.continuous.comp contDiff_sliceRadius.continuous)).neg).continuousOn,
    fun q _ => ⟨1, one_pos, ?_⟩⟩
  rw [code_apply, one_smul, angleDir, strandAngle, Real.sin_neg, Real.cos_neg]
  simp only [strandPiece, turnVec]
  apply Complex.ext <;> simp [proj, height, fderiv_snd, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul]

theorem isValid_strandPiece (b : Strand k) (n : ℤ) : (strandPiece b n).IsValid where
  dir_eq := b.direction_eq
  contDiff_coord := contDiff_const.add contDiff_id
  injective_coord _ _ h := add_left_cancel h
  det_ne z := by
    show (fderiv ℝ (fun z => b.point + z) z).det ≠ 0
    rw [fderiv_strand_coord]
    simp [ContinuousLinearMap.det]
  isSheet := isSheet_snd
  contDiff_field := contDiff_const.prodMk (contDiff_const.mul
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_turnProfile.comp contDiff_sliceRadius))).mul contDiff_const)))
  isTransverse := (hasAngle_strandPiece b n).isTransverse

/-- The index of the sheet of a strand. -/
def laneIndex (a b : Strand k) : Option {c : Strand k // c ≠ a} :=
  if h : b = a then none else some ⟨b, h⟩

/-- The sheets: the triple sheet at `a` and straight strands elsewhere. -/
def triplePieces (a : Strand k) (Φ : ℂ → ℂ) (H : Slice → ℝ) (N : Slice → ℂ × ℂ)
    (n : Strand k → ℤ) : Option {c : Strand k // c ≠ a} → Piece m
  | none => ⟨a.1, a.direction, Φ, tripleFn H, N⟩
  | some c => strandPiece c.1 (n c.1)

/-- The lanes at the inner sphere. -/
def innerLane (a b : Strand k) : Option {c : Strand k // c ≠ a} × ℝ :=
  (laneIndex a b, if b = a then -1 else 0)

open Classical in
/-- The lanes at the outer sphere. -/
def outerLane (a : Strand k) (e : Strand (addPair k a.1)) :
    Option {c : Strand k // c ≠ a} × ℝ :=
  if h : ∃ b, e = Strand.old a.1 b then innerLane a h.choose
  else (none, if e.direction = a.direction then 1 else 0)

theorem outerLane_old (a b : Strand k) : outerLane a (Strand.old a.1 b) = innerLane a b := by
  classical
  have h : ∃ c, Strand.old a.1 b = Strand.old a.1 c := ⟨b, rfl⟩
  rw [outerLane, dif_pos h, ← Strand.old_injective h.choose_spec]

theorem outerLane_born (a : Strand k) (b : Bool) :
    outerLane a (Strand.born k a.1 b) =
      (none, if (if b then 1 else -1 : ℝ) = a.direction then 1 else 0) := by
  classical
  rw [outerLane, dif_neg fun ⟨c, hc⟩ => Strand.old_ne_born c b hc.symm, Strand.direction_born]

variable {T : Knot.Tube L} {a : Strand k} {Φ : ℂ → ℂ} {H : Slice → ℝ} {N : Slice → ℂ × ℂ}

theorem isValid_triplePieces (hΦ : IsPairChart a Φ) (hH : IsTriple H) (hN : ContDiff ℝ ∞ N)
    (hNt : IsTransverse (tripleFn H) N) (n : Strand k → ℤ) :
    ∀ j, (triplePieces a Φ H N n j).IsValid
  | none => ⟨a.direction_eq, hΦ.contDiff, hΦ.injective,
      hΦ.det_ne, hH.isSheet, hN, hNt⟩
  | some c => isValid_strandPiece c.1 _

/-- The points of a straight strand. -/
theorem point_eq_of_mem_strandPiece {b : Strand k} {n : ℤ} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ (strandPiece b n).points T) :
    ∃ w : ℂ, (w, (0 : ℂ)) ∈ radialDomain ∧
      x = sheetMap T b.1 b.direction (fun z => b.point + z) (w, 0) := by
  obtain ⟨-, ⟨q, hq, rfl⟩, rfl⟩ := hx
  have h2 : q.2 = 0 := hq.1
  refine ⟨q.1, ?_, ?_⟩
  · simpa [lift_apply, h2] using lift_mem_radialDomain hq
  · simp [strandPiece, lift_apply, h2]

/-- The strands avoid the coordinates about `a` and the pair. -/
theorem disjoint_strandPiece (hΦ : IsPairChart a Φ) {b : Strand k} (hb : b ≠ a) (n : ℤ) :
    Disjoint (sheetMap T a.1 a.direction Φ '' radialDomain) ((strandPiece b n).points T) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨w, hw, e⟩ := point_eq_of_mem_strandPiece hx'
  obtain ⟨hi, hq⟩ := (radialTube_eq_iff T a.1 (spin_mem_radialDomain a.direction_eq hp (Φ p.2))
    (spin_mem_radialDomain b.direction_eq hw (b.point + 0))).1 e
  have h2 : Φ p.2 = b.point + 0 := congrArg Prod.snd hq
  rw [add_zero] at h2
  exact hΦ.ne_point _ b hi.symm hb h2

/-- The sheets have no common points. -/
theorem disjoint_triplePieces (hΦ : IsPairChart a Φ) (n : Strand k → ℤ) :
    Pairwise fun i j => Disjoint ((triplePieces a Φ H N n i).points T)
      ((triplePieces a Φ H N n j).points T) := by
  have h0 : ∀ c : {c : Strand k // c ≠ a}, Disjoint ((triplePieces a Φ H N n none).points T)
      ((strandPiece c.1 (n c.1)).points T) := fun c => by
    refine (disjoint_strandPiece (T := T) hΦ c.2 _).mono_left ?_
    rintro _ ⟨-, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, lift_mem_radialDomain hq, rfl⟩
  intro i j hij
  match i, j with
  | none, none => exact absurd rfl hij
  | none, some c => exact h0 c
  | some c, none => exact (h0 c).symm
  | some c, some c' =>
    refine disjoint_left.2 fun x hx hx' => hij ?_
    obtain ⟨w, hw, rfl⟩ := point_eq_of_mem_strandPiece hx
    obtain ⟨w', hw', e⟩ := point_eq_of_mem_strandPiece hx'
    obtain ⟨hi, hq⟩ := (radialTube_eq_iff T c.1.1
      (spin_mem_radialDomain c.1.direction_eq hw (c.1.point + 0))
      (spin_mem_radialDomain c'.1.direction_eq hw' (c'.1.point + 0))).1 e
    have h2 : c.1.point + 0 = c'.1.point + 0 := congrArg Prod.snd hq
    rw [add_zero, add_zero] at h2
    exact congrArg some (Subtype.ext (Strand.point_injective hi h2))

/-- A straight strand at a sphere. -/
theorem fn_triplePieces_some (n : Strand k → ℤ) (c : {c : Strand k // c ≠ a}) :
    (triplePieces a Φ H N n (some c)).fn = fun q => q.2 := rfl

/-- At the inner sphere the lanes are the strands of the cable. -/
theorem isEdge_inner (hΦ : IsPairChart a Φ) (hH : IsTriple H) (n : Strand k → ℤ)
    (hN : ∀ q : Slice, tripleFn H q = 0 → windowFun q = 0 → N q = ((0 : ℂ), laneField Φ q.2)) :
    IsEdge (triplePieces a Φ H N n) (3 / 2) (innerLane a) := by
  have hu : ∀ w : ℂ, ‖w‖ = 3 / 2 → (223 / 100 : ℝ) < ‖w‖ ^ 2 := fun w h => by
    rw [h]; norm_num
  have hw0 : ∀ (w : ℂ) (x : ℝ), ‖w‖ = 3 / 2 → windowFun (w, x) = 0 := fun w x h => by
    rw [windowFun, h]; norm_num
  have hlane : ∀ b, (b = a ∧ innerLane a b = (none, -1)) ∨
      ∃ h : b ≠ a, innerLane a b = (some ⟨b, h⟩, 0) := fun b => by
    by_cases h : b = a
    · exact Or.inl ⟨h, by simp [innerLane, laneIndex, h]⟩
    · exact Or.inr ⟨h, by simp [innerLane, laneIndex, h]⟩
  refine ⟨fun j q hq => ?_, fun e => ?_, fun e => ?_, fun e w hw v => ?_, fun e w hw => ?_,
    fun e w hw => ?_⟩
  · match j with
    | none =>
      show tripleFn H q = 0 ↔ _
      rw [(hH.high_zero (hu _ hq)).1]
      constructor
      · exact fun h => ⟨a, by simp [innerLane, laneIndex, h]⟩
      · rintro ⟨e, he⟩
        rcases hlane e with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at he <;> simp at he
        exact he.symm
    | some c =>
      show q.2 = 0 ↔ _
      constructor
      · exact fun h => ⟨c.1, by simp [innerLane, laneIndex, c.2, h]⟩
      · rintro ⟨e, he⟩
        rcases hlane e with ⟨-, h⟩ | ⟨h', h⟩ <;> rw [h] at he <;> simp at he
        exact he.2.symm
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h] <;> rfl
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show Φ ((-1 : ℝ) : ℂ) = _
      rw [Complex.ofReal_neg, Complex.ofReal_one, hΦ.apply_neg_one]
    · simp [triplePieces, strandPiece]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show fderiv ℝ (tripleFn H) _ _ = 0
      rw [(hH.high_zero (hu w hw)).2]
      simp
    · simp [fn_triplePieces_some, fderiv_snd]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · show 0 < e.direction * e.direction * fderiv ℝ (tripleFn H) _ _
      rw [(hH.high_zero (hu w hw)).2]
      rcases e.direction_eq with hd | hd <;> simp [hd]
    · rcases e.direction_eq with hd | hd <;> simp [triplePieces, strandPiece, fderiv_snd, hd]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨h', h⟩ <;> rw [h]
    · refine ⟨laneField Φ (-1), hN _ (((hH.high_zero (hu w hw)).1).2 rfl) (hw0 w _ hw), ?_⟩
      rw [laneField_apply Φ (Or.inl rfl)]
      exact fderiv_laneVec hΦ.det_ne _
    · refine ⟨Complex.I, by simp [triplePieces, strandPiece, turnVec_of_edge _ (hw0 w 0 hw)], ?_⟩
      simp [triplePieces, strandPiece, fderiv_strand_coord]

/-- At the outer sphere the lanes are the strands of the cable with the further pair. -/
theorem isEdge_outer (hΦ : IsPairChart a Φ) (hH : IsTriple H) (n : Strand k → ℤ)
    (hN : ∀ q : Slice, tripleFn H q = 0 → windowFun q = 0 → N q = ((0 : ℂ), laneField Φ q.2)) :
    IsEdge (triplePieces a Φ H N n) 1 (outerLane a) := by
  have hu : ∀ w : ℂ, ‖w‖ = 1 → ‖w‖ ^ 2 < (21 / 20 : ℝ) := fun w h => by rw [h]; norm_num
  have hw0 : ∀ (w : ℂ) (x : ℝ), ‖w‖ = 1 → windowFun (w, x) = 0 := fun w x h => by
    rw [windowFun, h]; norm_num
  set d := a.direction with hd'
  have hd : d = 1 ∨ d = -1 := a.direction_eq
  -- the four kinds of lanes
  have hlane : ∀ e : Strand (addPair k a.1),
      (e = Strand.old a.1 a ∧ outerLane a e = (none, -1)) ∨
      (∃ b, ∃ h : b ≠ a, e = Strand.old a.1 b ∧ outerLane a e = (some ⟨b, h⟩, 0)) ∨
      (∃ b : Bool, ∃ x : ℝ, (x = 0 ∨ x = 1) ∧ (if b then 1 else -1 : ℝ) = (2 * x - 1) * d ∧
        e = Strand.born k a.1 b ∧ outerLane a e = (none, x)) := fun e => by
    rcases Strand.old_or_born e with ⟨b, rfl⟩ | ⟨b, rfl⟩
    · by_cases h : b = a
      · subst h
        exact Or.inl ⟨rfl, by simp [outerLane_old, innerLane, laneIndex]⟩
      · exact Or.inr (Or.inl ⟨b, h, rfl, by simp [outerLane_old, innerLane, laneIndex, h]⟩)
    · refine Or.inr (Or.inr ⟨b, _, ?_, ?_, rfl, outerLane_born a b⟩)
      · split_ifs <;> simp
      · rcases hd with h | h <;> cases b <;> norm_num [← hd', h]
  have hmem : ∀ q : Slice, ‖q.1‖ = 1 → (tripleFn H q = 0 ↔ ∃ e, outerLane a e = (none, q.2)) := by
    intro q hq
    rw [(hH.low_zero (hu _ hq)).1]
    constructor
    · intro h
      rcases h with h | h | h
      · exact ⟨Strand.old a.1 a, by simp [outerLane_old, innerLane, laneIndex, h]⟩
      · rcases hd with e | e
        · exact ⟨Strand.born k a.1 false, by norm_num [outerLane_born, ← hd', e, h]⟩
        · exact ⟨Strand.born k a.1 true, by norm_num [outerLane_born, ← hd', e, h]⟩
      · rcases hd with e | e
        · exact ⟨Strand.born k a.1 true, by norm_num [outerLane_born, ← hd', e, h]⟩
        · exact ⟨Strand.born k a.1 false, by norm_num [outerLane_born, ← hd', e, h]⟩
    · rintro ⟨e, he⟩
      rcases hlane e with ⟨-, h⟩ | ⟨b, hb, -, h⟩ | ⟨b, x, hx, -, -, h⟩ <;> rw [h] at he <;>
        simp at he
      · exact Or.inl he.symm
      · rw [← he]
        exact Or.inr hx
  have hzero : ∀ (w : ℂ) (x : ℝ), ‖w‖ = 1 → (x = -1 ∨ x = 0 ∨ x = 1) → tripleFn H (w, x) = 0 :=
    fun w x hw hx => ((hH.low_zero (hu w hw)).1).2 hx
  refine ⟨fun j q hq => ?_, fun e => ?_, fun e => ?_, fun e w hw v => ?_, fun e w hw => ?_,
    fun e w hw => ?_⟩
  · match j with
    | none => exact hmem q hq
    | some c =>
      show q.2 = 0 ↔ _
      constructor
      · exact fun h => ⟨Strand.old a.1 c.1, by simp [outerLane_old, innerLane, laneIndex, c.2, h]⟩
      · rintro ⟨e, he⟩
        rcases hlane e with ⟨-, h⟩ | ⟨b, hb, -, h⟩ | ⟨b, x, hx, -, -, h⟩ <;> rw [h] at he <;>
          simp at he
        exact he.2.symm
  · rcases hlane e with ⟨rfl, h⟩ | ⟨b, hb, rfl, h⟩ | ⟨b, x, hx, -, rfl, h⟩ <;> rw [h] <;>
      simp [triplePieces, strandPiece]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨b, hb, rfl, h⟩ | ⟨b, x, hx, hb, rfl, h⟩ <;> rw [h]
    · show Φ ((-1 : ℝ) : ℂ) = _
      rw [Complex.ofReal_neg, Complex.ofReal_one, hΦ.apply_neg_one, Strand.point_old]
    · simp [triplePieces, strandPiece]
    · show Φ (x : ℂ) = _
      rw [hΦ.apply_ofReal x (by rcases hx with rfl | rfl <;> norm_num), Strand.point_born, ← hd']
      congr 1
      rcases hx with rfl | rfl <;> rcases hd with e | e <;> cases b <;>
        first | (norm_num [e] at hb; done) | norm_num [pairArg_zero, pairArg_one, e]
  · rcases hlane e with ⟨-, h⟩ | ⟨b, hb, -, h⟩ | ⟨b, x, -, -, -, h⟩ <;> rw [h]
    · show fderiv ℝ (tripleFn H) _ _ = 0
      rw [(hH.low_zero (hu w hw)).2]
      simp
    · simp [fn_triplePieces_some, fderiv_snd]
    · show fderiv ℝ (tripleFn H) _ _ = 0
      rw [(hH.low_zero (hu w hw)).2]
      simp
  · rcases hlane e with ⟨rfl, h⟩ | ⟨b, hb, rfl, h⟩ | ⟨b, x, hx, hb, rfl, h⟩ <;> rw [h]
    · show 0 < _ * a.direction * fderiv ℝ (tripleFn H) _ _
      rw [(hH.low_zero (hu w hw)).2, Strand.direction_old]
      rcases a.direction_eq with e | e <;> norm_num [e]
    · rcases b.direction_eq with e | e <;> simp [triplePieces, strandPiece, fderiv_snd, e]
    · show 0 < _ * a.direction * fderiv ℝ (tripleFn H) _ _
      rw [(hH.low_zero (hu w hw)).2, Strand.direction_born, hb, ← hd']
      rcases hx with rfl | rfl <;> rcases hd with e | e <;> norm_num [e]
  · rcases hlane e with ⟨rfl, h⟩ | ⟨b, hb, rfl, h⟩ | ⟨b, x, hx, -, rfl, h⟩ <;> rw [h]
    · refine ⟨laneField Φ (-1), hN _ (hzero w _ hw (Or.inl rfl)) (hw0 w _ hw), ?_⟩
      rw [laneField_apply Φ (Or.inl rfl)]
      exact fderiv_laneVec hΦ.det_ne _
    · refine ⟨Complex.I, by simp [triplePieces, strandPiece, turnVec_of_edge _ (hw0 w 0 hw)], ?_⟩
      simp [triplePieces, strandPiece, fderiv_strand_coord]
    · refine ⟨laneField Φ x, hN _ (hzero w _ hw (Or.inr hx)) (hw0 w _ hw), ?_⟩
      rw [laneField_apply Φ (Or.inr hx)]
      exact fderiv_laneVec hΦ.det_ne _

/-- **The diagram of a triple sheet.** -/
theorem exists_triple (hΦ : IsPairChart a Φ) (hH : IsTriple H) (n : Strand k → ℤ)
    (hN : ContDiff ℝ ∞ N) (hNt : IsTransverse (tripleFn H) N)
    (hNe : ∀ q : Slice, tripleFn H q = 0 → windowFun q = 0 →
      N q = ((0 : ℂ), laneField Φ q.2)) :
    ∃ D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k a.1)),
      IsPieces T (triplePieces a Φ H N n) D :=
  exists_isPieces (isValid_triplePieces hΦ hH hN hNt n) (disjoint_triplePieces hΦ n)
    (isEdge_inner hΦ hH n hNe) (isEdge_outer hΦ hH n hNe)

/-- The field of given turns is an admissible field. -/
theorem tripleField_edge (p q r s : ℤ) {y : Slice} (h : windowFun y = 0) :
    tripleField Φ H p q r s y = ((0 : ℂ), laneField Φ y.2) := sheetField_edge h

end Lasagna.TwistModel

end
