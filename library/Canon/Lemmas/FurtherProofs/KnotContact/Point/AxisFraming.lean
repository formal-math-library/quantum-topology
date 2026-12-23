/-
Coordinates of the ends of the chords of a thin knot and a point of its axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisChords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisTriple
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksClosure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutPaths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.StepNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Link

/-!
# Capping paths for a thin knot and a point of its axis

The coordinates of the ends of the chords are unique up to whole turns.  The first one is chosen
along the knot cut at one place.  The covector has an angle in the normal plane, which is chosen
between `-π` and `π` where a chord ends, and between `0` and `2π` where it begins.  So chords from a
point of the axis end near the angle `0`, chords to it begin near the angle `π`, and a short chord
begins with the angle at its end, plus a full turn if it goes down.

## Main definitions

* `KnotContact.Thin.IsAxisFraming`: framed chords with such coordinates.
* `KnotContact.Thin.axisChoice`: the choices of the triple that belong to them.

## Main results

* `KnotContact.Thin.exists_isAxisFraming`: such framed chords exist.
* `KnotContact.Thin.IsAxisFraming.down_axisChoice`: the short chords at the ends of the blocks.
* `KnotContact.Thin.Blocks.HasNumber.class_eq`: how often a way through a step passes the cut.
-/

open Braid.ClosedBraid Set

noncomputable section

namespace KnotContact.Thin

variable {n m : ℕ} {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {θ₀ : ℝ}
  {Θ : (Fin 3 → ℝ) → ℝ}

variable (n) in
/-- The ends of the framed chords `F` have coordinates along the knot cut at the angle `θ₀`.  The
covectors have angles `Θ` between `-π` and `π` where a chord ends, and between `0` and `2π` where it
begins. -/
structure IsAxisFraming (θ₀ : ℝ) (Θ : (Fin 3 → ℝ) → ℝ) (F : LinkChord K p → S.FramedChord) :
    Prop where
  left_mem : ∀ c, c.finish ∈ unitConormal K → n * (F c).left 0 ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n) ∧
    Θ (F c).left ∈ Ico (-Real.pi) Real.pi
  right_mem : ∀ c, c.start ∈ unitConormal K → n * (F c).right 0 ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n) ∧
    Θ (F c).right ∈ Ico 0 (2 * Real.pi)

/-- Whole turns bring a point of the torus to the cut knot, with an angle in a given range. -/
private theorem exists_torusPoint_eq_mem {N : ℝ → Space} (hN : IsSeifertNormal K N) (hn : 0 < n)
    {e : ℤ} (hΘ : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) (θ₀ t : ℝ)
    (a : ℝ × ℝ) :
    ∃ b : ℝ × ℝ, torusPoint K N b.1 b.2 = torusPoint K N a.1 a.2 ∧
      n * b.1 ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n) ∧ Θ ![b.1, b.2, 0] ∈ Ico t (t + 2 * Real.pi) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico (mul_pos Real.two_pi_pos hn') (n * a.1) θ₀
  obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos
    (Θ ![a.1, a.2, 0] + 2 * Real.pi * (e * k)) t
  refine ⟨(a.1 + 2 * Real.pi * k, a.2 - 2 * Real.pi * l),
    hN.torusPoint_eq_iff.2 ⟨-k, l, by push_cast; ring, by push_cast; ring⟩, ?_, ?_⟩
  · rwa [mul_add, mul_left_comm, ← mul_assoc (2 * Real.pi), mul_comm _ (k : ℝ), ← zsmul_eq_mul]
  · have h3 := hΘ ![a.1, a.2, 0] ![k, -l, 0]
    have h4 : ![a.1, a.2, 0] + turns ![k, -l, 0] =
        ![a.1 + 2 * Real.pi * k, a.2 - 2 * Real.pi * l, 0] := by
      ext j
      fin_cases j <;> simp [turns, sub_eq_add_neg]
    rw [h4] at h3
    rw [h3]
    convert hl using 1
    simp only [Matrix.cons_val, zsmul_eq_mul]
    push_cast
    ring

/-- **Coordinates along a cut knot.**  There are capping paths with framed chords that have such
coordinates. -/
theorem exists_isAxisFraming (hn : 0 < n) (hΘ : Continuous Θ)
    (hΘ' : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) {e : ℤ}
    (hturn : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) (θ₀ : ℝ) :
    ∃ (coord : LinkChord K p → Bool → ℝ × ℝ) (F : LinkChord K p → S.FramedChord),
      IsEndCoordinates K S.normal p coord ∧ S.IsChordFraming coord F ∧ IsAxisFraming n θ₀ Θ F := by
  have key (c : LinkChord K p) (b : Bool) : ∃ a : ℝ × ℝ, c.endAt b ∈ unitConormal K →
      torusPoint K S.normal a.1 a.2 = c.endAt b ∧ n * a.1 ∈ Ico θ₀ (θ₀ + 2 * Real.pi * n) ∧
        Θ ![a.1, a.2, 0] ∈ Ico (bif b then -Real.pi else 0)
          ((bif b then -Real.pi else 0) + 2 * Real.pi) := by
    by_cases h : c.endAt b ∈ unitConormal K
    · obtain ⟨a, ha⟩ := exists_torusPoint S.isSeifertNormal h
      obtain ⟨a', h1, h2⟩ := exists_torusPoint_eq_mem S.isSeifertNormal hn hturn θ₀
        (bif b then -Real.pi else 0) a
      exact ⟨a', fun _ => ⟨h1.trans ha, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose coord h using key
  obtain ⟨F, hF⟩ := S.exists_isChordFraming (coord := coord)
    ⟨S.isSeifertNormal, fun c b hc => (h c b hc).1⟩
  have hv (v : Fin 3 → ℝ) : Θ v = Θ ![v 0, v 1, 0] := by
    rw [← angle_eq_of_continuous S.isSeifertNormal hΘ hΘ' (v 0) (v 1) (v 2)]
    congr 1
    ext j
    fin_cases j <;> rfl
  refine ⟨coord, F, ⟨S.isSeifertNormal, fun c b hc => (h c b hc).1⟩, hF, fun c hc => ?_,
    fun c hc => ?_⟩
  · obtain ⟨-, h1, h2⟩ := h c true hc
    rw [← (hF c).2.2.2 hc] at h1 h2
    refine ⟨h1, hv _ ▸ ⟨h2.1, h2.2.trans_eq ?_⟩⟩
    rw [cond_true]
    ring
  · obtain ⟨-, h1, h2⟩ := h c false hc
    rw [← (hF c).2.2.1 hc] at h1 h2
    refine ⟨h1, hv _ ▸ ?_⟩
    simpa using h2

/-- A short chord begins with the angle at its end, plus a full turn if it goes down. -/
theorem IsAxisFraming.right_eq {F : LinkChord K p → S.FramedChord} (h : IsAxisFraming n θ₀ Θ F)
    (hΘ : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2)
    {coord : LinkChord K p → Bool → ℝ × ℝ} (hcoord : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {c : LinkChord K p} (hc : c.IsPure) {q : ℤ}
    (hq : n * (F c).right 0 - n * (F c).left 0 = q * (2 * Real.pi)) :
    Θ (F c).right = Θ (F c).left + if Θ (F c).left < 0 then 2 * Real.pi else 0 := by
  have h1 := hΘ (F c).left
  have h2 := hΘ (F c).right
  have h3 := hcoord.torusPoint_eq c true hc.2
  have h4 := hcoord.torusPoint_eq c false hc.1
  rw [← (hF c).2.2.2 hc.2] at h3
  rw [← (hF c).2.2.1 hc.1] at h4
  rw [h3] at h1
  rw [h4] at h2
  obtain ⟨k, hk⟩ := h1.exists_int h2 (by
    rw [sub_eq_iff_eq_add'.1 hq, cyl, cyl, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi])
  obtain ⟨-, h5, h6⟩ := h.left_mem c hc.2
  obtain ⟨-, h7, h8⟩ := h.right_mem c hc.1
  have hpi := Real.pi_pos
  have h9 : (-1 : ℝ) < k := by by_contra! h9; nlinarith
  have h10 : (k : ℝ) < 2 := by by_contra! h9; nlinarith
  obtain rfl | rfl : k = 0 ∨ k = 1 := by
    have h11 : -1 < k := by exact_mod_cast h9
    have h12 : k < 2 := by exact_mod_cast h10
    omega
  · rw [if_neg (by push_cast at hk; linarith)]
    push_cast at hk
    linarith
  · rw [if_pos (by push_cast at hk; linarith)]
    push_cast at hk
    linarith

section Choice

open NgDGA Multiplicative

variable (β : Blocks n) (Θ : (Fin 3 → ℝ) → ℝ) (f : ZMod (2 * m) → OffDiag (Fin n) → S.FramedChord)
  (σ : ZMod (2 * m) → Fin n → ℤˣ)

open Classical in
/-- The choices of the triple, for a knot that is cut on the strand `0` in the step `1`.  The short
chords at the narrow slices have the frames `f`. -/
def axisChoice : AxisChoice n m where
  passage s i := if s = 1 ∧ i.val = 0 then ofAdd (1, β.exponent) else 1
  sign := σ
  down s x := if Θ (f s x).left < 0 then 1 else 0

/-- The class of the way along the knot. -/
theorem prod_passage_axisChoice (hm : 0 < m) (hn : 0 < n) :
    ∏ s ∈ Finset.range (2 * m), ∏ i, (axisChoice β Θ f σ).passage s i = ofAdd (1, β.exponent) := by
  have h1 : (1 : ℕ) < 2 * m := by omega
  rw [Finset.prod_eq_single_of_mem 1 (Finset.mem_range.2 h1), Fintype.prod_eq_single ⟨0, hn⟩]
  · simp [axisChoice]
  · exact fun i hi => if_neg fun h => hi (Fin.ext h.2)
  · refine fun s hs hs' => Finset.prod_eq_one fun i _ => if_neg fun h => hs' ?_
    have h2 := congrArg ZMod.val h.1
    rwa [ZMod.val_natCast_of_lt (Finset.mem_range.1 hs), ← Nat.cast_one,
      ZMod.val_natCast_of_lt h1] at h2

end Choice

/-- At the ends of the blocks the strands rest at their places. -/
theorem Blocks.turn_narrowAngle {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) {q : ℕ}
    (hq : 3 ≤ q) (hm : β.length * q = m) (hm0 : 0 < m) {s : ZMod (2 * m)} (hs : q ∣ s.val)
    (i : Fin n) : β.turn δ (β.strandAt q s i) (narrowAngle s) = i.val := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hpi := Real.pi_pos
  obtain ⟨j, hj⟩ := hs
  have h1 : (s.val : ℝ) + 1 ≤ 2 * m := by exact_mod_cast ZMod.val_lt s
  have h2 : β.length * (narrowAngle s / Real.pi) = j + 1 / (2 * q) := by
    have h3 : (β.length * q : ℝ) = m := by exact_mod_cast hm
    have h4 : (s.val : ℝ) = q * j := by exact_mod_cast hj
    rw [narrowAngle, h4]
    field_simp
    linear_combination h3
  have h3 : (1 : ℝ) / (2 * q) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : (0 : ℝ) ≤ 1 / (2 * q) := by positivity
  have h5 : ⌊(j + 1 / (2 * q) : ℝ)⌋₊ = j := by
    rw [Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  have h6 : Int.fract (j + 1 / (2 * q) : ℝ) = 1 / (2 * q) := by
    rw [Int.fract_natCast_add, Int.fract_eq_self]
    constructor <;> linarith
  have h7 : β.slot j (β.strandAt q s i) = i := by
    rw [strandAt, hj, Nat.mul_div_cancel_left _ (by omega)]
    exact Equiv.apply_symm_apply _ _
  rw [turn_of_mem_Icc hδ _ _ ⟨by rw [narrowAngle]; positivity, ?_⟩, h2, place, h5, h6]
  · split
    · rw [h7]
    · rw [h7, Braid.halfTurn_of_nonpos _ _ (by linarith [hδ.1])]
  · rw [narrowAngle]
    have h8 : (2 * s.val + 1) * (Real.pi / (2 * m)) ≤ 4 * m * (Real.pi / (2 * m)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine h8.trans_eq ?_
    field_simp
    norm_num

/-- At the ends of the blocks a short chord goes down if it begins above its end. -/
theorem IsAxisFraming.down_axisChoice {F : LinkChord K p → S.FramedChord}
    (h : IsAxisFraming n θ₀ Θ F)
    (hΘ : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2)
    {coord : LinkChord K p → Bool → ℝ × ℝ} (hcoord : IsEndCoordinates K S.normal p coord)
    (hF : S.IsChordFraming coord F) {δ b z₀ ε : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2)) {β : Blocks n}
    {q : ℕ} (hq : 3 ≤ q) (hm : β.length * q = m) (hm0 : 0 < m) (hb : |b| < m) (hε : 0 < ε)
    {r : Fin n → ℝ → ℝ} {N : SlicedChord n m → ReebChord K}
    (hN : IsNaming r (ripple m b 0 fun i θ => β.height δ i θ + z₀) ε (β.strandAt q) N)
    (σ : ZMod (2 * m) → Fin n → ℤˣ) {s : ZMod (2 * m)} (hs : q ∣ s.val)
    (x : NgDGA.OffDiag (Fin n)) :
    (axisChoice β Θ (fun s x => F ((N (.a s x)).toLinkChord p)) σ).down s x =
      if x.1.2 < x.1.1 then 1 else 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  set c := N (.a s x) with hc
  have hpure := c.isPure_toLinkChord (p := p)
  have h1 := hcoord.torusPoint_eq (c.toLinkChord p) true hpure.2
  rw [← (hF _).2.2.2 hpure.2] at h1
  obtain ⟨u, hu, -, h2⟩ := hΘ (F (c.toLinkChord p)).left
  rw [h1] at h2
  change c.start.2 2 = _ at h2
  obtain ⟨h3, h4, -⟩ := sin_narrowAngle hm0 s
  have h5 (i : Fin n) : point r (ripple m b 0 fun i θ => β.height δ i θ + z₀) ε (β.strandAt q s i)
      (narrowAngle s) 2 = ε * ((1 - b / m) * (z₀ - i)) := by
    have h6 : Real.sin (4 * m * narrowAngle s) = 0 := by
      rw [show 4 * m * narrowAngle s = 2 * (2 * m * narrowAngle s) by ring, Real.sin_two_mul, h3,
        mul_zero, zero_mul]
    simp only [point, cyl, ripple, h6, h4, zero_div, sub_zero, Blocks.height,
      Blocks.turn_narrowAngle hδ β hq hm hm0 hs, PiLp.toLp_apply, Matrix.cons_val,
      Complex.natCast_re]
    ring
  have h6 : c.length * c.start.2 2 = ε * (1 - b / m) * (x.1.2 - x.1.1) := by
    have h7 := congrArg (fun v : Space => v 2) (hN.start (.a s x))
    have h8 := congrArg (fun v : Space => v 2) (hN.finish (.a s x))
    change c.start.1 2 + c.length * c.start.2 2 = _ at h8
    change c.start.1 2 = _ at h7
    simp only [SlicedChord.startAt, SlicedChord.finishAt, h5] at h7 h8
    linear_combination h8 - h7
  have h7 : 0 < ε * (1 - b / m) :=
    mul_pos hε (sub_pos.2 ((div_lt_one hm').2 ((le_abs_self b).trans_lt hb)))
  obtain ⟨-, h8, h9⟩ := h.left_mem _ hpure.2
  refine if_congr ?_ rfl rfl
  rw [← Fin.val_fin_lt, ← Nat.cast_lt (α := ℝ)]
  constructor
  · intro h10
    have h11 := Real.sin_nonpos_of_nonpos_of_neg_pi_le h10.le h8
    have h12 : c.length * c.start.2 2 ≤ 0 := by
      rw [h2]
      exact mul_nonpos_of_nonneg_of_nonpos c.length_pos.le
        (mul_nonpos_of_nonneg_of_nonpos hu.le h11)
    have h13 : (x.1.2 : ℝ) ≠ x.1.1 := fun e => x.2 (Fin.ext (by exact_mod_cast e.symm))
    rw [h6] at h12
    exact lt_of_le_of_ne (sub_nonpos.1 (nonpos_of_mul_nonpos_right h12 h7)) h13
  · intro h10
    by_contra! h11
    have h12 := Real.sin_nonneg_of_nonneg_of_le_pi h11 h9.le
    have h13 : 0 ≤ c.length * c.start.2 2 := mul_nonneg c.length_pos.le (by rw [h2]; positivity)
    rw [h6] at h13
    nlinarith

/-- **The way through a step** passes the cut if it begins on the strand `0` in the step `1` and
goes forwards. -/
theorem Blocks.HasNumber.class_eq {β : Blocks n} {q : ℕ} {i₀ i : Fin n} {s : ZMod (2 * m)}
    (hρ : ∀ i j, (β.slot β.length).SameCycle i j) (h0 : i₀.val = 0) (hm0 : 1 < m) (hq : 1 < q)
    {T T' g : ℝ} (hT : T ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n))
    (hT' : T' ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n))
    (hg : |g| = Real.pi / (2 * m)) (h : β.HasNumber q i₀ T s 0 i) (h' : β.HasNumber q i₀ T' s g i)
    {A : ℤ} (hA : T' + 2 * Real.pi * n * A = T + g) :
    A = if 0 < g ∧ s = 1 ∧ i.val = 0 then 1 else 0 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hn : (0 : ℤ) < n := by exact_mod_cast i₀.pos
  have hval : (1 : ZMod (2 * m)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨l, rfl, hl⟩ := h'
  have hs := ZMod.val_lt s
  set u := Real.pi / (2 * m) with hu
  have hu0 : 0 < u := by positivity
  have h1 : 2 * Real.pi = 4 * m * u := by rw [hu]; field_simp; norm_num
  have h2 : 9 * Real.pi / (4 * m) = 9 / 2 * u := by rw [hu]; field_simp; norm_num
  rw [wideAngle, ← hu, h1, h2] at hT hT'
  -- the slices of the two ends
  have key {c d : ℤ} (h : (c : ℝ) * u + d * (4 * m * u) ∈
      Ico (9 / 2 * u) (9 / 2 * u + 4 * m * u * n)) :
      5 ≤ c + 4 * (m * d) ∧ c + 4 * (m * d) < 5 + 4 * (m * n : ℤ) := by
    have h3 : (9 / 2 : ℝ) ≤ c + 4 * (m * d) := le_of_mul_le_mul_right (by linarith [h.1]) hu0
    have h4 : (c + 4 * (m * d) : ℝ) < 9 / 2 + 4 * (m * n) :=
      lt_of_mul_lt_mul_right (by linarith [h.2]) hu0.le
    have h5 : (4 : ℝ) < (c + 4 * (m * d) : ℤ) := by push_cast; linarith
    have h6 : ((c + 4 * (m * d) : ℤ) : ℝ) < (5 + 4 * (m * n) : ℤ) := by push_cast; linarith
    exact ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
  have h3 := key (c := 2 * s.val + 2) (d := k) (by push_cast; simpa using hT)
  have h4 : k = l + n * A := by
    have h5 : (k : ℝ) = l + n * A := mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)
    exact_mod_cast h5
  have h5 : (m * k : ℤ) = m * l + m * n * A := by rw [h4]; ring
  have hN : (0 : ℤ) < m * n := mul_pos (by exact_mod_cast hm0.le.trans_lt' zero_lt_one) hn
  have h6 : A = 0 ∨ (A < 0 ∧ m * n * A ≤ -(m * n : ℤ)) ∨ A = 1 ∨ 2 * (m * n : ℤ) ≤ m * n * A := by
    obtain h7 | rfl | h7 := lt_trichotomy A 0
    · exact .inr (.inl ⟨h7, by nlinarith⟩)
    · exact .inl rfl
    · obtain rfl | h8 := (Int.add_one_le_iff.2 h7).eq_or_lt
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (by nlinarith)))
  obtain rfl | rfl := ((abs_eq hu0.le).1 hg).symm
  · have h7 := key (c := 2 * s.val + 1) (d := l) (by
      push_cast
      convert hT' using 1
      ring)
    rw [if_neg fun h => by linarith [h.1]]
    obtain h8 | h8 | rfl | h8 := h6
    · exact h8
    all_goals omega
  · have h7 := key (c := 2 * s.val + 3) (d := l) (by
      push_cast
      convert hT' using 1
      ring)
    have h8 : β.strandAt q (1 : ZMod (2 * m)) = 1 := by
      rw [strandAt, hval, Nat.div_eq_of_lt hq]
      rfl
    obtain rfl | h9 | rfl | h9 := h6
    · refine (if_neg ?_).symm
      rintro ⟨-, rfl, hi⟩
      rw [h8, Equiv.Perm.one_apply, show i = i₀ from Fin.ext (hi.trans h0.symm)] at hk
      have h9 : (β.slot β.length).IsCycleOn (Finset.univ : Finset (Fin n)) :=
        ⟨by simp [Set.bijOn_univ], fun i _ j _ => hρ i j⟩
      obtain ⟨c, rfl⟩ := (h9.zpow_apply_eq (Finset.mem_univ i₀)).1 hk
      rw [Finset.card_univ, Fintype.card_fin] at h3 h5
      rw [hval] at h3 h7
      have h10 : (m * (n * c) : ℤ) = m * n * c := by ring
      obtain h11 | rfl | h11 := lt_trichotomy c 1
      · have : (m * n * c : ℤ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by omega)
        omega
      · omega
      · have : 2 * (m * n : ℤ) ≤ m * n * c := by nlinarith
        omega
    · omega
    · have h9 : l = 0 := by
        obtain h10 | h10 | h10 := lt_trichotomy l 0
        · have : (m * l : ℤ) ≤ -m := by nlinarith
          omega
        · exact h10
        · have : (m : ℤ) ≤ m * l := by nlinarith
          omega
      subst h9
      obtain rfl : s = 1 := ZMod.val_injective _ (by omega)
      rw [h8, Equiv.Perm.one_apply, zpow_zero, Equiv.Perm.one_apply] at hl
      exact (if_pos ⟨hu0, rfl, hl ▸ h0⟩).symm
    · omega

end KnotContact.Thin

end
