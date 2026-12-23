/-
The algebra of a thin knot is stable tame isomorphic to the algebra of its closure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ClosureMap
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Matching
import Canon.Lemmas.NgDGA.SwapTame

/-!
# The closure of a thin knot

When the strands of a thin knot pass through letters over one half of the circle only, its algebra
is stable tame isomorphic to that of the twist of this half: the map to this algebra matches the
long chords at the two slices where the halves meet, and all other chords cancel in pairs.

## Main result

* `KnotContact.Thin.IsAnnular.isStableTameIsomorphic`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {R : Type*} [CommRing R] {n m : ℕ} {t : ZMod (2 * m) → Twist R (Fin n)}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} {w : Weight R (Fin n)}

/-- The chords that cancel in pairs: the short chords at wide slices, but the last one, and the long
chords at the other slices. -/
abbrev PairName (n m : ℕ) : Type :=
  {s : ZMod (2 * m) // s ≠ -1} × OffDiag (Fin n) ⊕
    {s : ZMod (2 * m) // s ≠ 0 ∧ s ≠ opposite 0} × (Fin n × Fin n)

/-- The chords that persist in the closure, and the pairs. -/
def matchedChord (n m : ℕ) : Gen (Fin n) ⊕ (PairName n m ⊕ PairName n m) → SlicedChord n m
  | .inl (.a p) => .a (opposite 0) p
  | .inl (.b p) => .b (-1) p
  | .inl (.c i j) => .c (opposite 0) i j
  | .inl (.d i j) => .c 0 i j
  | .inl (.e i j) => .e (opposite 0) i j
  | .inl (.f i j) => .e 0 i j
  | .inr (.inl (.inl (s, p))) => .b s p
  | .inr (.inl (.inr (s, i, j))) => .e s i j
  | .inr (.inr (.inl (s, p))) => .a (if s.1.val < m then s else s + 1) p
  | .inr (.inr (.inr (s, i, j))) => .c s i j

theorem matchedChord_bijective [NeZero m] : Function.Bijective (matchedChord n m) := by
  have hm := NeZero.pos m
  have h0 := val_opposite_zero (m := m)
  have h1 : opposite (0 : ZMod (2 * m)) ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at h0
    omega
  have h2 (s : ZMod (2 * m)) (hs : s ≠ -1) : (if s.val < m then s else s + 1) ≠ opposite 0 :=
    fun h => by
    split_ifs at h with h3
    · rw [h, h0] at h3
      exact lt_irrefl _ h3
    · have h4 := val_add_one hs
      rw [h, h0] at h4
      omega
  have h3 (s s' : ZMod (2 * m)) (hs : s ≠ -1) (hs' : s' ≠ -1)
      (h : (if s.val < m then s else s + 1) = if s'.val < m then s' else s' + 1) : s = s' := by
    have h4 := val_add_one hs
    have h5 := val_add_one hs'
    have h6 := congrArg ZMod.val h
    refine ZMod.val_injective _ ?_
    split_ifs at h6 <;> omega
  constructor
  · rintro ((p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩) |
        ((⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩) | (⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩)))
      ((p' | p' | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩ | ⟨i', j'⟩) |
        ((⟨⟨s', hs'⟩, p'⟩ | ⟨⟨s', hs'⟩, i', j'⟩) | (⟨⟨s', hs'⟩, p'⟩ | ⟨⟨s', hs'⟩, i', j'⟩))) h <;>
    simp only [matchedChord, SlicedChord.a.injEq, SlicedChord.b.injEq, SlicedChord.c.injEq,
      SlicedChord.e.injEq, reduceCtorEq] at h
    all_goals first
      | exact absurd h.1 h1
      | exact absurd h.1.symm h1
      | exact absurd h.1 (h2 _ hs)
      | exact absurd h.1.symm (h2 _ hs')
      | exact absurd h.1 hs
      | exact absurd h.1.symm hs'
      | exact absurd h.1 hs.1
      | exact absurd h.1.symm hs'.1
      | exact absurd h.1 hs.2
      | exact absurd h.1.symm hs'.2
      | (obtain ⟨-, rfl⟩ := h; rfl)
      | (obtain ⟨-, rfl, rfl⟩ := h; rfl)
      | (obtain ⟨rfl, rfl⟩ := h; rfl)
      | (obtain ⟨rfl, rfl, rfl⟩ := h; rfl)
      | (obtain rfl := h3 _ _ hs hs' h.1; obtain rfl := h.2; rfl)
  · rintro (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩)
    · rcases lt_trichotomy s.val m with h | h | h
      · have hs : s ≠ -1 := fun h' => by
          rw [h', val_neg_one] at h
          omega
        exact ⟨.inr (.inr (.inl (⟨s, hs⟩, p))), by rw [matchedChord, if_pos h]⟩
      · exact ⟨.inl (.a p), by rw [ZMod.val_injective _ (h.trans h0.symm)]; rfl⟩
      · have hs : s - 1 ≠ -1 := fun h' => by
          rw [sub_eq_neg_self.1 h', ZMod.val_zero] at h
          omega
        have h5 := val_add_one hs
        rw [sub_add_cancel] at h5
        exact ⟨.inr (.inr (.inl (⟨s - 1, hs⟩, p))), by
          rw [matchedChord, if_neg (show ¬(s - 1).val < m by omega), sub_add_cancel]⟩
    · by_cases hs : s = -1
      · exact ⟨.inl (.b p), by rw [hs]; rfl⟩
      · exact ⟨.inr (.inl (.inl (⟨s, hs⟩, p))), rfl⟩
    · by_cases hs : s = 0
      · exact ⟨.inl (.d i j), by rw [hs]; rfl⟩
      · by_cases hs' : s = opposite 0
        · exact ⟨.inl (.c i j), by rw [hs']; rfl⟩
        · exact ⟨.inr (.inr (.inr (⟨s, hs, hs'⟩, i, j))), rfl⟩
    · by_cases hs : s = 0
      · exact ⟨.inl (.f i j), by rw [hs]; rfl⟩
      · by_cases hs' : s = opposite 0
        · exact ⟨.inl (.e i j), by rw [hs']; rfl⟩
        · exact ⟨.inr (.inl (.inr (⟨s, hs, hs'⟩, i, j))), rfl⟩

/-- The windows of the chords. -/
def chordWindow {n m : ℕ} : SlicedChord n m → ℕ
  | .a s _ => m - s.val + (s.val - m)
  | .b s _ => if s = -1 then m + 1 else if s.val < m then m - s.val else s.val + 1 - m
  | .c s _ _ => m + 2 + (-s).val % m
  | .e s _ _ => if s = 0 ∨ s = opposite 0 then 2 * m + 2 else m + 2 + (-s).val % m

/-- The windows of the generators of the closure. -/
def genWindow (m : ℕ) {n : ℕ} : Gen (Fin n) → ℕ
  | .a _ => 0
  | .b _ => m + 1
  | .c _ _ => m + 2
  | .d _ _ => m + 2
  | .e _ _ => 2 * m + 2
  | .f _ _ => 2 * m + 2

theorem chordWindow_a_le [NeZero m] (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    chordWindow (.a s p) ≤ m := by
  have h := ZMod.val_lt s
  rw [chordWindow]
  omega

theorem chordWindow_b_le [NeZero m] (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    chordWindow (.b s p) ≤ m + 1 := by
  have h := ZMod.val_lt s
  rw [chordWindow]
  split_ifs <;> omega

theorem arc_le_below [NeZero m] (s : ZMod (2 * m)) (l : ℕ) :
    arc R s l ≤ below R (chordWindow (n := n)) (m + 2) := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩)
  · exact ι_mem_below ((chordWindow_a_le _ _).trans_lt (by omega))
  · exact ι_mem_below ((chordWindow_b_le _ _).trans_lt (by omega))

theorem cords_mem_below {s : ZMod (2 * m)} {k : ℕ} (h : m - s.val + (s.val - m) < k)
    (x : CordAlg R (Fin n)) : cords R s x ∈ below R (chordWindow (n := n)) k := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 p => rw [cords, FreeAlgebra.lift_ι_apply]; exact ι_mem_below h
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem short_mem_below (x : FreeAlgebra R (SlicedChord n m)) :
    short t x ∈ below R (genWindow m) (m + 2) := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
  | grade1 x =>
    rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
    · rw [short_a]
      exact incl_mem_below (fun _ => Nat.succ_pos _) _
    · rw [short_b]
      split_ifs
      · exact ι_mem_below (Nat.lt_succ_self _)
      · exact zero_mem _
    · rw [short, FreeAlgebra.lift_ι_apply]
      exact zero_mem _
    · rw [short, FreeAlgebra.lift_ι_apply]
      exact zero_mem _
  | mul x y hx hy => rw [map_mul]; exact mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem moved_longChords_mem [NeZero m] {s : ZMod (2 * m)} {k : ℕ}
    (hk : m + 2 + (-(s + 1)).val % m < k)
    (i j : Fin n) : moved t s (longChords R (s + 1)) i j ∈ below R chordWindow k := by
  have h1 (s : ZMod (2 * m)) : m - s.val + (s.val - m) < k := by
    have := ZMod.val_lt s
    omega
  have h2 (i j : Fin n) : chordWindow (.c (s + 1) i j : SlicedChord n m) < k := hk
  refine moved_mem (fun x => cords_mem_below (h1 _) x) (fun x => cords_mem_below (h1 _) x)
    (fun i j => ?_) i j
  exact ι_mem_below (h2 i j)

theorem mod_val_neg [NeZero m] {s : ZMod (2 * m)} (h0 : s ≠ 0) (h1 : s ≠ opposite 0) :
    (-s).val % m = (-(s + 1)).val % m + 1 := by
  have h2 := ZMod.val_lt s
  have h3 : s.val ≠ 0 := (ZMod.val_ne_zero s).2 h0
  have h4 : s.val ≠ m := fun h => h1 (ZMod.val_injective _ (h.trans val_opposite_zero.symm))
  have h5 : (-(s + 1)).val = 2 * m - s.val - 1 := by
    by_cases h : s = -1
    · rw [h, neg_add_cancel, neg_zero, ZMod.val_zero, val_neg_one]
      omega
    · rw [ZMod.neg_val, if_neg fun h' => h (eq_neg_of_add_eq_zero_left h'), val_add_one h]
      omega
  rw [h5, ZMod.neg_val, if_neg h0]
  rcases lt_or_gt_of_ne h4 with h | h
  · rw [show 2 * m - s.val = m - s.val + m by omega,
      show m - s.val + m - 1 = m - s.val - 1 + m by omega, Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem matHomog_leadingC (s : ZMod (2 * m)) : MatHomog Gen.deg 1 (leadingC t s) := by
  rw [leadingC]
  split_ifs
  · exact fun i j => neg_mem ((matHomog_gC.mul (matHomog_incl (toEnd t s).R')) i j)
  · have h := (matHomog_incl (toEnd t (opposite s)).L).mul (matHomog_gD (R := R))
    rwa [zero_add] at h

theorem matHomog_leadingE (s : ZMod (2 * m)) : MatHomog Gen.deg 2 (leadingE (n := n) R s) := by
  rw [leadingE]
  split_ifs
  · exact fun i j => ι_mem_homog Gen.deg (Gen.e i j)
  · exact fun i j => neg_mem (ι_mem_homog Gen.deg (Gen.f i j))
  · exact fun i j => zero_mem _

theorem opposite_zero_ne [NeZero m] : opposite (0 : ZMod (2 * m)) ≠ 0 := fun h => by
  have h1 := val_opposite_zero (m := m)
  rw [h, ZMod.val_zero] at h1
  exact NeZero.ne m h1.symm

theorem leadingC_opposite [NeZero m] (i j : Fin n) :
    leadingC t (opposite 0) i j = -FreeAlgebra.ι R (Gen.c i j) := by
  rw [leadingC, if_pos ⟨opposite_zero_ne, val_opposite_zero.le⟩, toEnd_of_le val_opposite_zero.ge]
  simp [gC]

theorem leadingC_zero [NeZero m] (i j : Fin n) :
    leadingC t (0 : ZMod (2 * m)) i j = FreeAlgebra.ι R (Gen.d i j) := by
  rw [leadingC, if_neg fun h => h.1 rfl, toEnd_of_le val_opposite_zero.ge]
  simp [gD]

theorem leadingC_mem_below (s : ZMod (2 * m)) :
    MatBelow (genWindow m) (m + 3) (leadingC t s) := by
  have h1 (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
      MatBelow (genWindow m) (m + 3) (M.map incl) :=
    fun i j => incl_mem_below (fun _ => Nat.succ_pos _) (M i j)
  have h2 : MatBelow (genWindow m) (m + 3) (gC : Matrix (Fin n) (Fin n) (Alg R (Fin n))) :=
    fun i j => ι_mem_below (Nat.lt_succ_self (m + 2))
  have h3 : MatBelow (genWindow m) (m + 3) (gD : Matrix (Fin n) (Fin n) (Alg R (Fin n))) :=
    fun i j => ι_mem_below (Nat.lt_succ_self (m + 2))
  rw [leadingC]
  split_ifs
  · exact fun i j => neg_mem (h2.mul (h1 _) i j)
  · exact (h1 _).mul h3

theorem weighted_mem_below {X : Type*} {rank : X → ℕ} {r : ℕ} (α : Fin n → Fin n → R)
    {v : OffDiag (Fin n) → FreeAlgebra R X} (hv : ∀ p, v p ∈ below R rank r) :
    MatBelow rank r (weighted α 0 v) := fun i j => by
  by_cases h : i = j
  · subst h
    rw [weighted_self, map_zero]
    exact zero_mem _
  · rw [weighted_ne _ _ _ h]
    exact Subalgebra.smul_mem _ (hv _) _

/-- The differential of the closure respects the windows. -/
theorem dGen_mem_below [NeZero m] {u : Twist R (Fin n)} (x : Gen (Fin n)) :
    u.dGen w x ∈ below R (genWindow m) (genWindow m x) := by
  have hm := NeZero.pos m
  have h1 : MatBelow (genWindow m) (2 * m + 2) (gC : Matrix (Fin n) (Fin n) (Alg R (Fin n))) :=
    fun i j => ι_mem_below (show m + 2 < 2 * m + 2 by omega)
  have h2 : MatBelow (genWindow m) (2 * m + 2) (gD : Matrix (Fin n) (Fin n) (Alg R (Fin n))) :=
    fun i j => ι_mem_below (show m + 2 < 2 * m + 2 by omega)
  have h3 (α : Fin n → Fin n → R) :
      MatBelow (genWindow m) (2 * m + 2) (weighted α 0 fun p => FreeAlgebra.ι R (Gen.b p)) :=
    weighted_mem_below α fun p => ι_mem_below (show m + 1 < 2 * m + 2 by omega)
  have h4 {r : ℕ} (hr : 0 < r) (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
      MatBelow (genWindow m) r (M.map incl) := fun i j => incl_mem_below (fun _ => hr) (M i j)
  rcases x with p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩
  · exact zero_mem _
  · exact incl_mem_below (fun _ => Nat.succ_pos _) _
  · exact sub_mem (h4 (Nat.succ_pos _) w.mH i j)
      ((h4 (Nat.succ_pos _) u.L).mul (h4 (Nat.succ_pos _) w.mA) i j)
  · exact sub_mem (h4 (Nat.succ_pos _) w.mA i j)
      ((h4 (Nat.succ_pos _) w.mH).mul (h4 (Nat.succ_pos _) u.R') i j)
  · exact sub_mem (sub_mem (h3 w.β i j) (h1 i j)) ((h4 (Nat.succ_pos _) u.L).mul h2 i j)
  · exact sub_mem (sub_mem (h3 w.α i j) (h2 i j)) (h1.mul (h4 (Nat.succ_pos _) u.R') i j)

/-- **The closure of a thin knot.**  The algebra of a thin knot that moves over one half of the
circle only is stable tame isomorphic to that of the twist of this half. -/
theorem IsAnnular.isStableTameIsomorphic [CharZero R] (ε : R →+* ℤ) (hm : 3 < m)
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsAnnular t d X Y ξ η) (ht : IsConstantHalf t) (hw : (steps t 0 m).IsValid w)
    (hX : (X (opposite 0)).map (collapse R) = -w.mH) (hY : (Y 0).map (collapse R) = w.mA) :
    IsStableTameIsomorphic SlicedChord.degree d Gen.deg ((steps t 0 m).dGen w) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨γ, ω, hγ, hω, hf⟩ := h.exists_closureMap hm ht hw hX hY
  have hd' : IsSemifree Gen.deg ((steps t 0 m).dGen w) := ⟨Twist.dGen_mem_homog, fun x hx => by
    cases x with
    | a p => rfl
    | _ => exact absurd hx (by simp [Gen.deg]), fun x => by
    have h1 := Twist.diff_diff hw (FreeAlgebra.ι R x)
    rwa [Twist.diff, signedDer_ι] at h1⟩
  have hc (s : ZMod (2 * m)) (i j : Fin n) : d (.c s i j) ∈ below R chordWindow (m + 2) := by
    rw [h.c]
    exact add_mem (arc_le_below _ _ (h.X_mem s i j)) (arc_le_below _ _ (h.Y_mem s i j))
  have he {s : ZMod (2 * m)} {k : ℕ} (hk : m + 2 + (-(s + 1)).val % m < k) (i j : Fin n) :
      d (.e s i j) - FreeAlgebra.ι R (.c s i j) ∈ below R chordWindow k := by
    have h1 := below_mono (R := R) (rank := chordWindow (n := n) (m := m)) (show m + 2 ≤ k by omega)
    rw [h.e, show ∀ a b c e : FreeAlgebra R (SlicedChord n m), a - b + c + e - a = c + e - b by
      intros; abel]
    exact sub_mem (add_mem (h1 (arc_le_below _ _ (h.ξ_mem s i j)))
      (h1 (arc_le_below _ _ (h.η_mem s i j)))) (moved_longChords_mem hk i j)
  have he' (s : ZMod (2 * m)) (i j : Fin n) : d (.e s i j) ∈ below R chordWindow (2 * m + 2) := by
    have h1 (s : ZMod (2 * m)) := Nat.mod_lt (-s).val (NeZero.pos m)
    have h2 : chordWindow (.c s i j) < 2 * m + 2 := by
      have := h1 s
      rw [chordWindow]
      omega
    have h3 := add_mem (he (s := s) (k := 2 * m + 2) (by have := h1 (s + 1); omega) i j)
      (ι_mem_below (R := R) h2)
    rwa [sub_add_cancel] at h3
  refine isStableTameIsomorphic_of_matching ε h.isSemifree hd' (f := closureMap t γ ω) ?_ hf
    (w := chordWindow) (w' := genWindow m) (P := PairName n m) (Q := Empty)
    (Equiv.ofBijective _ matchedChord_bijective) (Equiv.sumEmpty _ _)
    (a := Sum.elim (fun p => if p.1.1.val < m then 1 else -1) fun _ => 1) (b := fun _ => 1)
    (c := fun x => match x with | .c _ _ => -1 | .f _ _ => -1 | _ => 1)
    ?_ ?_ nofun ?_ ?_ ?_ ?_ nofun nofun ?_ ?_
  · rintro (⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩)
    · rw [closureMap_a]
      exact short_mem_homog (ι_mem_homog SlicedChord.degree (.a s p : SlicedChord n m))
    · rw [closureMap_b]
      exact short_mem_homog (ι_mem_homog SlicedChord.degree (.b s p : SlicedChord n m))
    · rw [closureMap_c]
      exact add_mem (matHomog_leadingC s i j) (short_mem_homog (hγ s i j))
    · rw [closureMap_e]
      exact add_mem (matHomog_leadingE s i j) (short_mem_homog (hω s i j))
  · have h1 : (-opposite (0 : ZMod (2 * m))).val % m = 0 := by
      rw [ZMod.neg_val, val_opposite_zero]
      split_ifs
      · rfl
      · rw [show 2 * m - m = m by omega, Nat.mod_self]
    rintro (p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · simp [genWindow, matchedChord, chordWindow, val_opposite_zero]
    · simp [genWindow, matchedChord, chordWindow]
    · simp [genWindow, matchedChord, chordWindow, h1]
    · simp [genWindow, matchedChord, chordWindow]
    · simp [genWindow, matchedChord, chordWindow]
    · simp [genWindow, matchedChord, chordWindow]
  · rintro (⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩)
    · change chordWindow (.a (if s.val < m then s else s + 1) p) = chordWindow (.b s p)
      rw [chordWindow, chordWindow, if_neg hs]
      split_ifs with h1
      · omega
      · rw [val_add_one hs]
        omega
    · change chordWindow (.c s i j) = chordWindow (.e s i j)
      rw [chordWindow, chordWindow, if_neg (by tauto)]
  · rintro (p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · change d (.a (opposite 0) p) ∈ _
      rw [h.isSemifree.eq_zero _ rfl]
      exact zero_mem _
    · change d (.b (-1) p) ∈ below R chordWindow (if -1 = (-1 : ZMod (2 * m)) then _ else _)
      rw [h.b, if_pos rfl]
      have h1 (s : ZMod (2 * m)) := ZMod.val_lt s
      exact sub_mem (ι_mem_below ((chordWindow_a_le _ _).trans_lt (Nat.lt_succ_self _)))
        (cords_mem_below (by have := h1 (-1 + 1); omega) _)
    · exact below_mono (Nat.le_add_right _ _) (hc (opposite 0) i j)
    · exact below_mono (Nat.le_add_right _ _) (hc 0 i j)
    · change d (.e (opposite 0) i j) ∈ below R chordWindow
        (if opposite 0 = (0 : ZMod (2 * m)) ∨ opposite 0 = (opposite 0 : ZMod (2 * m))
          then _ else _)
      rw [if_pos (.inr rfl)]
      exact he' _ _ _
    · change d (.e 0 i j) ∈ below R chordWindow
        (if 0 = (0 : ZMod (2 * m)) ∨ 0 = (opposite 0 : ZMod (2 * m)) then _ else _)
      rw [if_pos (.inl rfl)]
      exact he' _ _ _
  · rintro (⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩)
    · change d (.b s p) - ((if s.val < m then 1 else -1 : Rˣ) : R) •
        FreeAlgebra.ι R (.a (if s.val < m then s else s + 1) p) ∈
          below R chordWindow
            (if s = -1 then m + 1 else if s.val < m then m - s.val else s.val + 1 - m)
      have h1 := val_add_one hs
      rw [h.b, if_neg hs]
      split_ifs with h2
      · rw [Units.val_one, one_smul, sub_sub_cancel_left]
        exact neg_mem (cords_mem_below (by omega) _)
      · rw [ht.eq_one (by omega), Twist.one_φ, AlgHom.id_apply, cords, FreeAlgebra.lift_ι_apply,
          Units.val_neg, Units.val_one, neg_one_smul, sub_neg_eq_add, sub_add_cancel]
        exact ι_mem_below (show m - s.val + (s.val - m) < s.val + 1 - m by omega)
    · change d (.e s i j) - ((1 : Rˣ) : R) • FreeAlgebra.ι R (.c s i j) ∈ below R chordWindow
        (if s = 0 ∨ s = opposite 0 then _ else _)
      rw [if_neg (by tauto), Units.val_one, one_smul]
      exact he (by rw [mod_val_neg hs.1 hs.2]; omega) i j
  · rintro (⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩)
    · change d (.a _ p) ∈ _
      rw [h.isSemifree.eq_zero _ rfl]
      exact zero_mem _
    · exact below_mono (Nat.le_add_right _ _) (hc s i j)
  · exact dGen_mem_below
  · have h1 {k : ℕ} (hk : m + 2 ≤ k) (x : FreeAlgebra R (SlicedChord n m)) :
      short t x ∈ below R (genWindow m) k := below_mono hk (short_mem_below x)
    rintro (p | p | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · change closureMap t γ ω (FreeAlgebra.ι R (.a (opposite 0) p)) -
        ((1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.a p) ∈ _
      rw [closureMap_a, short_a, toEnd_of_le val_opposite_zero.ge]
      simp
    · change closureMap t γ ω (FreeAlgebra.ι R (.b (-1) p)) -
        ((1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.b p) ∈ _
      rw [closureMap_b, short_b, if_pos rfl]
      simp
    · change closureMap t γ ω (FreeAlgebra.ι R (.c (opposite 0) i j)) -
        ((-1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.c i j) ∈ _
      rw [closureMap_c, leadingC_opposite, Units.val_neg, Units.val_one, neg_one_smul,
        add_sub_cancel_left]
      exact h1 (Nat.le_add_right _ _) _
    · change closureMap t γ ω (FreeAlgebra.ι R (.c 0 i j)) -
        ((1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.d i j) ∈ _
      rw [closureMap_c, leadingC_zero, Units.val_one, one_smul, add_sub_cancel_left]
      exact h1 (Nat.le_add_right _ _) _
    · change closureMap t γ ω (FreeAlgebra.ι R (.e (opposite 0) i j)) -
        ((1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.e i j) ∈ below R (genWindow m)
          (if opposite 0 = (0 : ZMod (2 * m)) ∨ opposite 0 = (opposite 0 : ZMod (2 * m))
            then 2 * m + 2 else _)
      rw [closureMap_e, leadingE, if_pos rfl, Units.val_one, one_smul, if_pos (.inr rfl), gE,
        add_sub_cancel_left]
      exact h1 (by omega) _
    · change closureMap t γ ω (FreeAlgebra.ι R (.e 0 i j)) -
        ((-1 : Rˣ) : R) • FreeAlgebra.ι R (Gen.f i j) ∈ below R (genWindow m)
          (if 0 = (0 : ZMod (2 * m)) ∨ 0 = (opposite 0 : ZMod (2 * m)) then 2 * m + 2 else _)
      rw [closureMap_e, leadingE, if_neg opposite_zero_ne.symm, if_pos rfl, Units.val_neg,
        Units.val_one,
        neg_one_smul, if_pos (.inl rfl), Matrix.neg_apply, gF, add_sub_cancel_left]
      exact h1 (by omega) _
  · rintro ((⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩) | (⟨⟨s, hs⟩, p⟩ | ⟨⟨s, hs⟩, i, j⟩))
    · change closureMap t γ ω (FreeAlgebra.ι R (.b s p)) ∈ _
      rw [closureMap_b, short_b, if_neg hs]
      exact zero_mem _
    · change closureMap t γ ω (FreeAlgebra.ι R (.e s i j)) ∈ below R (genWindow m)
        (if s = 0 ∨ s = opposite 0 then _ else m + 2 + (-s).val % m)
      rw [closureMap_e, leadingE, if_neg hs.2, if_neg hs.1, if_neg (by tauto), Matrix.zero_apply,
        zero_add]
      exact below_mono (Nat.le_add_right _ _) (short_mem_below _)
    · have h1 := val_add_one hs
      change closureMap t γ ω (FreeAlgebra.ι R (.a (if s.val < m then s else s + 1) p)) ∈ _
      rw [closureMap_a, short_a]
      refine incl_mem_below (fun _ => ?_) _
      change 0 < m - (if s.val < m then s else s + 1).val +
        ((if s.val < m then s else s + 1).val - m)
      split_ifs <;> omega
    · have h1 := mod_val_neg hs.1 hs.2
      change closureMap t γ ω (FreeAlgebra.ι R (.c s i j)) ∈
        below R (genWindow m) (m + 2 + (-s).val % m)
      rw [closureMap_c]
      exact add_mem (below_mono (by omega) (leadingC_mem_below s i j))
        (below_mono (Nat.le_add_right _ _) (short_mem_below _))

end KnotContact.Thin
