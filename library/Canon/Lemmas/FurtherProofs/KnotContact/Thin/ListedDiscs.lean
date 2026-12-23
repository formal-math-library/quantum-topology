/-
For structures near the model the discs of thin knots are known from their chords.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingFibres
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CutClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ModelSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.NearDiscs

/-!
# The discs of thin knots

For structures near that of the quadric the words of discs are those of buildings of its discs.  So
every disc of a thin knot is flat or makes half a turn round the axis, and its weight is known from
the places of its chords on the cut knot.

## Main result

* `KnotContact.Thin.KnotFamily.eventually_isListed`
-/

open Filter Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

variable {n m k M q : ℕ}

open Classical in
/-- A flat word has a long letter if its chord is long, and only one. -/
private theorem Blocks.FlatWord.sum_isLong {β : Blocks n} {length : SlicedChord n m → ℝ}
    {x : SlicedChord n m} {w : List (SlicedChord n m)} (h : β.FlatWord q length x w) :
    (w.map fun y => if y.IsLong then (1 : ℝ) else 0).sum = if x.IsLong then 1 else 0 := by
  have hshort {s p y} (h : y ∈ β.beside q (m := m) s p) : ¬ y.IsLong := by
    rcases h with rfl | rfl | rfl <;> exact id
  have hlong {s i j y} (h : y ∈ β.besideLong q (m := m) s i j) : y.IsLong := by
    rcases h with rfl | rfl | rfl <;> trivial
  have hb {s p} : ¬ (SlicedChord.b (n := n) (m := m) s p).IsLong := id
  have he {s i j} : (SlicedChord.e (n := n) (m := m) s i j).IsLong := trivial
  rcases h with _ | h | ⟨-, -, -, -, h⟩ | h | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
  · simp
  · simp [hshort h, hb]
  · rw [if_neg hb]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
    obtain ⟨p', -, hy'⟩ := h y hy
    exact if_neg (hshort hy')
  · simp [hlong h, he]
  · simp [hshort h, hlong h', he]
  · simp [hlong h, hshort h', he]

/-- The discs at narrow slices do not move. -/
private theorem Blocks.FlatWord.eq_singleton {β : Blocks n} {length : SlicedChord n m → ℝ}
    {x : SlicedChord n m} {w : List (SlicedChord n m)} (h : β.FlatWord q length x w)
    (hx : (∃ s p, x = .a s p) ∨ ∃ s i j, x = .c s i j) : w = [x] := by
  rcases h with _ | h | ⟨-, -, -, -, h⟩ | h | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
  · rfl
  all_goals simp at hx

section Weight

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {θ₀ : ℝ} {Θ : (Fin 3 → ℝ) → ℝ}
  {γ : ℝ × ℝ → ℝ} {F : SlicedChord n m → S.FramedChord} {x : SlicedChord n m}
  {y : Fin k → SlicedChord n m} {A : Fin (k + 1) → Fin 3 → ℤ} {e : ℤ}

/-- The turn of the covectors along a disc from its classes and its long chords. -/
private theorem abs_sum_arcChange_sub_le (hF : IsCutFraming θ₀ Θ γ F)
    (hΘ : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) {l : SlicedChord n m → ℝ}
    (hl : ∀ x, (¬ x.IsLong → l x = 0) ∧ (x.IsLong → l x = 1)) :
    |∑ j, arcChange Θ (fun x => (F x).left) (fun x => (F x).right) x y A j -
      (2 * Real.pi * (e * ∑ j, A j 0 - ∑ j, A j 1 : ℤ) + Real.pi * (l x - ∑ i, l (y i)))| ≤
        l x + ∑ i, l (y i) := by
  have key (x) : |Θ (F x).left - Θ (F x).right + Real.pi * l x| ≤ l x := by
    by_cases hx : x.IsLong
    · obtain ⟨h1, h2⟩ := hF.long x hx
      rw [(hl x).2 hx, mul_one]
      rw [abs_lt] at h1 h2
      rw [_root_.abs_le]
      constructor <;> linarith
    · rw [(hl x).1 hx, (hF.short x hx).2]
      simp
  let φ : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' (fun a => 2 * Real.pi * (e * a.1 - a.2)) fun a b => by
    push_cast [Prod.fst_add, Prod.snd_add]
    ring
  have h1 : φ (A 0 0, A 0 1) + ∑ j : Fin k, φ (A j.succ 0, A j.succ 1) =
      2 * Real.pi * (e * ∑ j, A j 0 - ∑ j, A j 1 : ℤ) := by
    rw [← Fin.sum_univ_succ fun j => φ (A j 0, A j 1)]
    simp [φ, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have h2 := Finset.abs_sum_le_sum_abs (fun i => Θ (F (y i)).left - Θ (F (y i)).right +
    Real.pi * l (y i)) Finset.univ |>.trans (Finset.sum_le_sum fun i _ => key (y i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h3 := _root_.abs_le.1 h2
  have h4 := _root_.abs_le.1 (key x)
  rw [sum_arcChange (φ := φ) hΘ, Finset.sum_add_distrib, ← h1, _root_.abs_le]
  constructor <;> linarith

variable {β : Blocks n} {i₀ : Fin n}

/-- The arcs of a disc in the places of the ends of its chords. -/
private theorem arcChange_mul_eq (j : Fin (k + 1)) :
    arcChange (fun v => n * v 0) (fun x => (F x).left) (fun x => (F x).right) x y A j =
      (Fin.snoc (fun i => n * (F (y i)).left 0) (n * (F x).right 0) : Fin (k + 1) → ℝ) j +
        2 * Real.pi * n * A j 0 -
      (Fin.cons (n * (F x).left 0) fun i => n * (F (y i)).right 0 : Fin (k + 1) → ℝ) j := by
  have h1 : n * (Fin.snoc (fun i => (F (y i)).left) (F x).right : Fin (k + 1) → Fin 3 → ℝ) j 0 =
      (Fin.snoc (fun i => n * (F (y i)).left 0) (n * (F x).right 0) : Fin (k + 1) → ℝ) j := by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [Fin.snoc_last]
    · simp only [Fin.snoc_castSucc]
  have h2 : n * (Fin.cons (F x).left fun i => (F (y i)).right : Fin (k + 1) → Fin 3 → ℝ) j 0 =
      (Fin.cons (n * (F x).left 0) fun i => n * (F (y i)).right 0 : Fin (k + 1) → ℝ) j :=
    Fin.cases rfl (fun i => rfl) j
  rw [arcChange, Pi.add_apply, mul_add, h1, h2, turns]
  ring

/-- The weight of a flat disc. -/
private theorem weight_eq_flatClass (hβ : β.IsClosed M) (hm0 : 2 < M * q) (hq : 2 < q)
    (hi : i₀.val = 0) {F : SlicedChord n (M * q) → S.FramedChord}
    {x : SlicedChord n (M * q)} {y : Fin k → SlicedChord n (M * q)}
    (hF : IsCutFraming (9 * Real.pi / (4 * (M * q : ℕ))) Θ γ F)
    (hΘ : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (β.loopClass 1 * A 0 - A 1))
    (hj : ∀ c, β.Joins q i₀ (n * (F c).right 0) (n * (F c).left 0) c)
    (hG : ∀ j, |∑ i ∈ Finset.Iic j, arcChange (fun v => n * v 0) (fun x => (F x).left)
      (fun x => (F x).right) x y A i| ≤ Real.pi / (2 * (M * q : ℕ)))
    (h1 : ∑ j, arcChange (fun v => n * v 0) (fun x => (F x).left) (fun x => (F x).right) x y A j =
      0)
    (h2 : |∑ j, arcChange Θ (fun x => (F x).left) (fun x => (F x).right) x y A j| < 1)
    {length : SlicedChord n (M * q) → ℝ} (h3 : β.FlatWord q length x (List.ofFn y))
    (h4 : 2 * Real.pi * ∑ j, (A j 2 : ℝ) = 2 * Real.pi * β.loopClass 2 * ∑ j, (A j 0 : ℝ)) :
    (fun l => ∑ j, A j l) = β.flatClass x (List.ofFn y) := by
  classical
  let l (y : SlicedChord n (M * q)) : ℝ := if y.IsLong then 1 else 0
  have h5 := abs_sum_arcChange_sub_le (x := x) (y := y) (A := A) hF hΘ (l := l)
    fun x => ⟨fun h => if_neg h, fun h => if_pos h⟩
  have h6 : ∑ i, l (y i) = l x := by
    have h7 := h3.sum_isLong
    rwa [List.map_ofFn, List.sum_ofFn] at h7
  have hl : 0 ≤ l x ∧ l x ≤ 1 := by
    simp only [l]
    split_ifs <;> norm_num
  have h7 : ∑ j, A j 1 = β.loopClass 1 * ∑ j, A j 0 := by
    rw [h6, sub_self, mul_zero, add_zero, _root_.abs_le] at h5
    rw [abs_lt] at h2
    by_contra! h8
    have hpi := Real.pi_gt_three
    obtain h9 | h9 := h8.lt_or_gt
    · have h10 : (1 : ℝ) ≤ (β.loopClass 1 * ∑ j, A j 0 - ∑ j, A j 1 : ℤ) := by
        exact_mod_cast (by omega : 1 ≤ β.loopClass 1 * ∑ j, A j 0 - ∑ j, A j 1)
      nlinarith
    · have h10 : (β.loopClass 1 * ∑ j, A j 0 - ∑ j, A j 1 : ℤ) ≤ (-1 : ℝ) := by
        exact_mod_cast (by omega : β.loopClass 1 * ∑ j, A j 0 - ∑ j, A j 1 ≤ -1)
      nlinarith
  have h8 : ∑ j, A j 2 = β.loopClass 2 * ∑ j, A j 0 := by
    rw [mul_assoc (2 * Real.pi)] at h4
    exact_mod_cast mul_left_cancel₀ Real.two_pi_pos.ne' h4
  have h9 : ∑ j, A j 0 = if (∃ p, x = .b 1 p) ∨ ∃ i j, x = .e 1 i j ∨ x = .e (opposite 1) i j then
      ((List.ofFn y).map (SlicedChord.firstEnds 2)).sum else 0 := by
    have hI : (9 * Real.pi / (4 * (M * q : ℕ)) : ℝ) =
        9 / 2 * (Real.pi / (2 * (M * q : ℕ))) := by ring
    have hL := hF.left_mem
    have hR := hF.right_mem
    rw [hI] at hL hR
    have hwide (hx : (∃ s p, x = .b s p) ∨ ∃ s i j, x = .e s i j) :=
      Blocks.sum_class_eq (β := β) (q := q) (i₀ := i₀) (L := fun c => n * (F c).left 0)
        (R := fun c => n * (F c).right 0) (x := x) (y := y) (A := fun j => A j 0)
        (hβ.length_eq ▸ hβ.sameCycle) hi (by omega) hq rfl hL hR hj (fun hx i hi => ?_) hx rfl rfl
        (by simpa only [arcChange_mul_eq] using hG)
    · have hnarrow (h : List.ofFn y = [x]) : ∑ j, A j 0 = 0 := by
        let φ : ℤ × ℤ →+ ℝ := AddMonoidHom.mk' (fun a => 2 * Real.pi * n * a.1) fun a b => by
          push_cast [Prod.fst_add]
          ring
        have h10 : ∑ i, (n * (F (y i)).left 0 - n * (F (y i)).right 0) =
            n * (F x).left 0 - n * (F x).right 0 := by
          have h11 := congrArg
            (fun w => (w.map fun x => n * (F x).left 0 - n * (F x).right 0).sum) h
          simpa [List.map_ofFn, List.sum_ofFn] using h11
        rw [sum_arcChange (φ := φ) fun v m => by simp [φ, turns]; ring, Finset.sum_add_distrib, h10,
          add_sub_assoc, add_sub_cancel_left, ← Fin.sum_univ_succ fun j => φ (A j 0, A j 1)] at h1
        have h11 : 2 * Real.pi * n * (∑ j, A j 0 : ℤ) = 0 := by
          simpa [φ, ← Finset.mul_sum] using h1
        have h12 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 i₀.pos.ne'
        exact_mod_cast (mul_eq_zero.1 h11).resolve_left (by positivity)
      rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
      · rw [hnarrow (h3.eq_singleton (.inl ⟨s, p, rfl⟩)), if_neg (by simp)]
      · exact hwide (.inl ⟨s, p, rfl⟩)
      · rw [hnarrow (h3.eq_singleton (.inr ⟨s, i, j, rfl⟩)), if_neg (by simp)]
      · exact hwide (.inr ⟨s, i, j, rfl⟩)
    · have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
        simp only [l]
        split_ifs <;> norm_num).1 (h6.trans (if_neg hx)) i (Finset.mem_univ i)
      exact absurd ((if_pos hi).symm.trans h10) one_ne_zero
  have h10 : β.flatClass x (List.ofFn y) = (∑ j, A j 0) • β.loopClass := by
    rw [h9, Blocks.flatClass]
    split_ifs
    · rfl
    · rw [zero_smul]
  rw [h10]
  funext l
  fin_cases l
  · simp [Blocks.loopClass]
  · exact h7.trans (mul_comm _ _)
  · exact h8.trans (mul_comm _ _)

/-- The weight of a half turn over the resting half. -/
private theorem weight_eq_turnClass (hm0 : 2 < m) (hF : IsCutFraming (9 * Real.pi / (4 * m)) Θ γ F)
    (hΘ : ∀ v A, Θ (v + turns A) = Θ v + 2 * Real.pi * (e * A 0 - A 1)) {q : ℕ}
    (hj : ∀ c, β.Joins q i₀ (n * (F c).right 0) (n * (F c).left 0) c) (hy : ∀ i, ¬ (y i).IsLong)
    {σ δ : ℤˣ} {a b : Fin n} (hx : x = .c (restSlice m σ) a b)
    (hG : ∀ j, σ * ∑ i ∈ Finset.Iic j, arcChange (fun v => n * v 0) (fun x => (F x).left)
      (fun x => (F x).right) x y A i ∈ Icc (-(Real.pi / m)) (Real.pi + Real.pi / m))
    (h2 : |∑ j, arcChange Θ (fun x => (F x).left) (fun x => (F x).right) x y A j - δ * Real.pi| < 1)
    {κ : ℤ} (h4 : 2 * Real.pi * ∑ j, (A j 2 : ℝ) = 2 * Real.pi * κ * ∑ j, (A j 0 : ℝ) +
      if σ = -1 ∧ δ = 1 then 2 * Real.pi else 0) : (fun l => ∑ j, A j l) = turnClass σ δ := by
  classical
  let l (y : SlicedChord n m) : ℝ := if y.IsLong then 1 else 0
  have h5 := abs_sum_arcChange_sub_le (x := x) (y := y) (A := A) hF hΘ (l := l)
    fun x => ⟨fun h => if_neg h, fun h => if_pos h⟩
  have hI : (9 * Real.pi / (4 * m) : ℝ) = 9 / 2 * (Real.pi / (2 * m)) := by ring
  have hL := hF.left_mem
  have hR := hF.right_mem
  rw [hI] at hL hR
  have h0 (j) : A j 0 = 0 := Blocks.class_eq_zero (β := β) (q := q) (i₀ := i₀)
    (L := fun c => n * (F c).left 0) (R := fun c => n * (F c).right 0) (A := fun j => A j 0) hm0 rfl
    hL hR hj hy hx rfl rfl (by simpa only [arcChange_mul_eq] using hG) j
  have h6 : ∑ i, l (y i) = 0 := Finset.sum_eq_zero fun i _ => if_neg (hy i)
  have h7 : l x = 1 := by
    rw [hx]
    exact if_pos trivial
  have hpi := Real.pi_gt_three
  have h8 : ∑ j, A j 1 = if δ = 1 then 0 else 1 := by
    simp only [h6, h7, h0, Finset.sum_const_zero, mul_zero, zero_sub, sub_zero, mul_one, add_zero,
      Int.cast_neg, _root_.abs_le] at h5
    rw [abs_lt] at h2
    have key {N : ℤ} (h1 : (-1 : ℝ) < N) (h2 : (N : ℝ) < 1) : N = 0 := by
      have h3 : -1 < N := by exact_mod_cast h1
      have h4 : N < 1 := by exact_mod_cast h2
      omega
    rcases Int.units_eq_one_or δ with rfl | rfl
    · rw [if_pos rfl]
      norm_num at h2
      refine key ?_ ?_ <;> nlinarith
    · rw [if_neg (by decide), ← sub_eq_zero]
      norm_num at h2
      refine key ?_ ?_ <;> rw [Int.cast_sub, Int.cast_one] <;> nlinarith
  have h9 : ∑ j, A j 2 = if σ = -1 ∧ δ = 1 then 1 else 0 := by
    simp only [h0, Int.cast_zero, Finset.sum_const_zero, mul_zero, zero_add] at h4
    refine Int.cast_injective (α := ℝ) (mul_left_cancel₀ Real.two_pi_pos.ne' ?_)
    push_cast
    rw [h4]
    split_ifs <;> simp
  funext l
  fin_cases l
  · simp [h0, turnClass]
  · exact h8
  · exact h9

end Weight

namespace KnotFamily

/-- **Near the model every disc of a thin knot is listed.** -/
theorem eventually_isListed (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ} (hδ : δ ∈ Icc (1 / 2) (3 / 2))
    (b : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q, T.IsThin δ b ε →
      ∀ β : Blocks n, β.IsClosed M → HasMorseChords (T.knot β) →
      (∀ s, ‖T.knot β 0 s‖ ≤ 3) → ∀ J : ℕ → Phase → Phase →L[ℝ] Phase,
      StructureTendsto 3 J modelStructure → (∀ j, IsCylindrical (J j)) →
      ∀ᶠ j in atTop, ∀ (D : ConeDisc (T.knot β) (J j)) (x : SlicedChord n (M * q))
        (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
        (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y := by
  filter_upwards [Blocks.eventually_words n hM hδ b, eventually_gt_atTop 2] with q hwords hq
  have hm0 : 2 < M * q := by nlinarith
  have hfin : {β : Blocks n | β.length = M}.Finite := List.finite_length_eq _ M
  suffices h : ∀ β ∈ {β : Blocks n | β.length = M}, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ T : KnotFamily n M q,
      T.IsThin δ b ε → β.IsClosed M → HasMorseChords (T.knot β) →
      (∀ s, ‖T.knot β 0 s‖ ≤ 3) → ∀ J : ℕ → Phase → Phase →L[ℝ] Phase,
      StructureTendsto 3 J modelStructure → (∀ j, IsCylindrical (J j)) →
      ∀ᶠ j in atTop, ∀ (D : ConeDisc (T.knot β) (J j)) (x : SlicedChord n (M * q))
        (y : Fin D.arity → SlicedChord n (M * q)), D.positive = T.name β x →
        (∀ i, D.negative i = T.name β (y i)) → T.IsListed β D x y by
    filter_upwards [(eventually_all_finite hfin).2 h] with ε hε T hT β hβ
    exact hε β hβ.length_eq T hT hβ
  intro β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 (β.height δ))
  swap
  · exact .of_forall fun ε T hT hβ => absurd (hT.isSliced β hβ) hsl
  obtain rfl : β.length = M := hβM
  have hm0' : 0 < β.length * q := by omega
  obtain ⟨C, -, htame⟩ := hsl.exists_isTame hm0'
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, hwords β _ _ rfl rfl rfl hsl hk hk₀ hk₁,
    IsTame.eventually_building_turns (n := n) hm0' C hk hk₀ hk₁,
    IsTame.eventually_building_fibreClass (n := n) hm0' C hk hk₀ hk₁,
    Blocks.eventually_hasEnds (β := β) (q := q) hm0' C one_pos]
    with ε (hε : 0 < ε) hwords hturn hfibre hends T hT hβ hK hR J hJ hJn
  obtain ⟨Θ, γ, hΘ, hΘ', hΘt, hγ, hcut⟩ := hT.isCutFraming β hβ
  have hstd (x : Phase) (hx : x.2 ≠ 0) (h : 3 < ‖x.1‖) := modelStructure_apply hx h.le
  filter_upwards [hJ.eventually_isBuildingWord_disc hJn isCylindrical_modelStructure hstd hR hK
    (T.path β)] with j hword D x y hx hy
  have hK' := hT.knot_eq β hβ
  have hN := hT.isNaming β hβ
  let F (c : Chord (conormalCone (T.knot β))) : (T.coordinates β).FramedChord :=
    (T.path β c.toReebChord).framedChord (T.coordinates β)
  have hF (c) : (F c).IsExact ∧ (F c).IsOver (stripCylinder (c, false)) :=
    ⟨(T.path β _).isExact_framedChord _, isOver_framedChord _⟩
  let G (c : ReebChord (T.knot β)) : (T.coordinates β).FramedChord :=
    (T.path β c).framedChord (T.coordinates β)
  obtain ⟨A, hA⟩ := (D.isFramedDisc _ (T.path β)).exists_hasClasses D.puncture_strictMono
  have hweight := (D.hasFramedWeight_of_hasClasses _ _ hA).2
  have hw := hword D A hA
  change (T.coordinates β).HasClasses D.toFun D.puncture (fun i => G (D.negative i))
    (G D.positive) A at hA
  simp only [hx, hy] at hA hw
  have hrot := hA.rotatesBy (F := fun x => G (T.name β x)) hsl.toIsConfLoop hε.le hK'
  have htilt := hA.tiltsBy (F := fun x => G (T.name β x)) hsl.toIsConfLoop hε.le hK' hΘ hΘ'
  obtain ⟨hflat, hhalf⟩ := hwords _ _ _ hK' _ hN _ Θ hΘ hΘ' F (fun c => (hF c).2) x _ y A hw
  obtain ⟨hturn, hturn'⟩ := hturn htame _ _ _ hK' _ Θ hΘ hΘ' F (fun c => (hF c).2) _ _ _ A hw _ _
    rfl rfl
  obtain ⟨hfibre, hfibre'⟩ := hfibre htame _ _ _ hK' _ Θ hΘ hΘ' _ γ hγ F hF _ _ _ A hw _ _ rfl rfl
  replace hends := hends htame _ _ _ hK' _ hN _ Θ hΘ hΘ' F (fun c => (hF c).2)
  have h0 : turns 0 = 0 := by
    funext i
    simp [turns]
  have hends' (c) := hends c 0 0
  simp only [h0, add_zero] at hends'
  simp only [mul_sub] at hturn hturn'
  have hzero (x) : (F (.ofReebChord (T.name β x))).turn γ = 0 := hcut.turn_eq_zero x
  simp only [hzero, Finset.sum_const_zero, add_zero, sub_zero] at hfibre hfibre'
  by_cases hlong : x.IsLong → ∃ i, (y i).IsLong
  · obtain ⟨h1, h2, h3⟩ := hflat hlong
    refine .inl ⟨congrArg D.RotatesBy h1 ▸ hrot, h3, ?_⟩
    have h4 : (Chord.ofReebChord (T.name β x)).length < 1 ∨
        ∃ i, 1 ≤ (Chord.ofReebChord (T.name β (y i))).length := by
      by_cases h4 : x.IsLong
      · obtain ⟨i, hi⟩ := hlong h4
        exact .inr ⟨i, one_le_two.trans ((hends' _).long hi).1⟩
      · exact .inl ((hends' _).short h4).1
    have h5 := weight_eq_flatClass (x := x) (y := y) (A := A) (F := fun x => G (T.name β x)) hβ hm0
      hq (i₀ := ⟨0, hT.pos⟩) rfl hcut hΘt (fun c => (hends' c).joins) (hturn h4).2.2.1 h1 h2 h3 ?_
    · exact h5 ▸ hweight
    · exact hfibre h4
  · push Not at hlong
    obtain ⟨σ, τ, h1, h2, h3, h4⟩ := hhalf hlong.1 hlong.2
    refine .inr ⟨σ, τ, _, congrArg D.RotatesBy h1 ▸ hrot, htilt, h2, hlong.1, h3,
      fun i j hxc => ?_⟩
    obtain ⟨h5, h6, h7⟩ := h4 hβ.first hβ.last i j hxc
    have h8 := one_le_two.trans ((hends' x).long hlong.1).1
    have h9 (i) := ((hends' _).short (hlong.2 i)).1
    refine ⟨?_, h5, h6, fun r => ?_⟩
    · obtain ⟨σ', -, -, h10, -, h11⟩ := hturn' h8 h9
      obtain rfl : σ' = σ := by
        have h12 : (σ' * Real.pi : ℝ) = σ * Real.pi := h10.symm.trans h1
        exact Units.ext (by exact_mod_cast mul_right_cancel₀ Real.pi_ne_zero h12)
      have h12 := (hends' x).joins
      rw [hxc] at h12
      have h13 := weight_eq_turnClass (x := x) (y := y) (A := A) (F := fun x => G (T.name β x)) hm0
        hcut hΘt (fun c => (hends' c).joins) hlong.2 hxc (h11 ?_) h2 (κ := β.loopClass 2) ?_
      · exact h13 ▸ hweight
      · have h14 := h12.2.cos_eq hm0'
        rw [← hxc] at h14
        exact h14.trans_lt (by norm_num)
      · refine hfibre' h8 h9 σ' τ h2 ?_
        simp only [mul_sub]
        exact h1
    · obtain ⟨s, o, h10, h11, h12, h13⟩ := h7 r
      refine ⟨s, o, h10, h11, ?_⟩
      rcases Int.units_eq_one_or τ with rfl | rfl
      exacts [h12 rfl, h13 rfl]

end KnotFamily

end KnotContact.Thin

end
