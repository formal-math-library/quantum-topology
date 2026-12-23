/-
Half turns of a thin knot in normal form.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatHalves
import Mathlib.Algebra.Algebra.Subalgebra.Matrix

/-!
# Half turns in normal form

Over the half circle at rest the half turns of a thin knot are matrices in the cords of one slice.
Moved to the other slices, as words in the cords of the two slices at the ends of the half circle at
rest, they are flat.  The map of the short chords to the algebra of the closure carries them to the
entries of its differential.

## Main definitions

* `KnotContact.Thin.short t`: the map of the short chords to the algebra of the closure.
* `KnotContact.Thin.imageTurn t q M`: the images of the half turns.

## Main results

* `KnotContact.Thin.short_signedDer`: it is a chain map.
* `KnotContact.Thin.exists_normalTurn`: the half turns in normal form.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {R : Type*} [CommRing R] {n m : ℕ}

section Slices

variable [NeZero m] {s : ZMod (2 * m)}

theorem val_add_one (hs : s ≠ -1) : (s + 1).val = s.val + 1 := by
  have hm := NeZero.pos m
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have h1 : (1 : ZMod (2 * m)).val = 1 := ZMod.val_one _
  have h2 := ZMod.val_lt s
  have h3 : s.val + 1 ≠ 2 * m := fun h => hs <| eq_neg_of_add_eq_zero_left <| by
    rw [← ZMod.natCast_zmod_val s, ← Nat.cast_one, ← Nat.cast_add, h, ZMod.natCast_self]
  rw [ZMod.val_add_of_lt (by omega), h1]

theorem val_neg_one : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
  have hm := NeZero.pos m
  obtain ⟨k, hk⟩ : ∃ k, 2 * m = k + 1 := ⟨2 * m - 1, by omega⟩
  rw [hk]
  simp [ZMod.val_neg_one]

omit [NeZero m] in
theorem val_opposite_of_lt (hs : s.val < m) : (opposite s).val = s.val + m := by
  have h1 : ((m : ℕ) : ZMod (2 * m)).val = m := ZMod.val_natCast_of_lt (by omega)
  rw [opposite, ZMod.val_add_of_lt (by omega), h1]

theorem val_opposite_of_le (hs : m ≤ s.val) : (opposite s).val = s.val - m := by
  have hm := NeZero.pos m
  have h1 : ((m : ℕ) : ZMod (2 * m)).val = m := ZMod.val_natCast_of_lt (by omega)
  have h2 := ZMod.val_lt s
  rw [opposite, ZMod.val_add, h1, show s.val + m = s.val - m + 2 * m by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

end Slices

/-- The passage from a slice of the half circle that begins at `0` to its end. -/
def toEnd (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) : Twist R (Fin n) :=
  steps t s (m - s.val)

variable {t : ZMod (2 * m) → Twist R (Fin n)} {s : ZMod (2 * m)}

theorem toEnd_zero : toEnd t 0 = steps t 0 m := by
  rw [toEnd, ZMod.val_zero, Nat.sub_zero]

theorem toEnd_of_le (hs : m ≤ s.val) : toEnd t s = 1 := by
  rw [toEnd, Nat.sub_eq_zero_of_le hs, steps]

theorem IsConstantHalf.eq_one [NeZero m] (ht : IsConstantHalf t) (hs : m ≤ s.val + 1) :
    t s = 1 := by
  rw [← ZMod.natCast_zmod_val s]
  exact ht _ hs (ZMod.val_lt s).le

theorem IsConstantHalf.zero (ht : IsConstantHalf t) : t 0 = 1 := by
  simpa using ht (2 * m) (by omega) le_rfl

theorem toEnd_eq [NeZero m] (ht : IsConstantHalf t) (hs : s ≠ -1) :
    toEnd t s = toEnd t (s + 1) * t s := by
  by_cases h : s.val < m
  · rw [toEnd, toEnd, val_add_one hs, show m - s.val = m - (s.val + 1) + 1 by omega, steps]
  · rw [toEnd_of_le (by omega), toEnd_of_le (by rw [val_add_one hs]; omega), ht.eq_one (by omega),
      one_mul]

/-- The map of the short chords to the algebra of the closure: all cords go on to the end of the
half circle that moves, and only the last wide slice is not constant. -/
def short (t : ZMod (2 * m) → Twist R (Fin n)) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] Alg R (Fin n) :=
  FreeAlgebra.lift R fun
    | .a s p => incl ((toEnd t s).φ (FreeAlgebra.ι R p))
    | .b s p => if s = -1 then FreeAlgebra.ι R (.b p) else 0
    | _ => 0

@[simp]
theorem short_a (p : OffDiag (Fin n)) :
    short t (FreeAlgebra.ι R (.a s p)) = incl ((toEnd t s).φ (FreeAlgebra.ι R p)) :=
  FreeAlgebra.lift_ι_apply ..

@[simp]
theorem short_b (p : OffDiag (Fin n)) :
    short t (FreeAlgebra.ι R (.b s p)) = if s = -1 then FreeAlgebra.ι R (.b p) else 0 :=
  FreeAlgebra.lift_ι_apply ..

@[simp]
theorem short_cords (x : CordAlg R (Fin n)) : short t (cords R s x) = incl ((toEnd t s).φ x) := by
  suffices h : (short t).comp (cords R s) = incl.comp (toEnd t s).φ from DFunLike.congr_fun h x
  ext p
  simp [cords]

theorem short_mem_homog {k : ℕ} {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ homog R SlicedChord.degree k) : short t x ∈ homog R Gen.deg k := by
  refine map_mem_homog (fun y => ?_) hx
  rcases y with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · rw [short_a]
    exact incl_mem_homog _
  · rw [short_b]
    split_ifs
    · exact ι_mem_homog Gen.deg (Gen.b p)
    · exact zero_mem _
  all_goals
    rw [short, FreeAlgebra.lift_ι_apply]
    exact zero_mem _

/-- The map of the short chords is a chain map. -/
theorem short_signedDer [NeZero m] (ht : IsConstantHalf t) (w : Weight R (Fin n))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {l : ℕ} {x : FreeAlgebra R (SlicedChord n m)} (hx : x ∈ arc R s l) :
    short t (signedDer SlicedChord.degree d x) = (steps t 0 m).diff w (short t x) := by
  have h1 : (parity R Gen.deg).comp (short t) = (short t).comp (parity R SlicedChord.degree) := by
    ext y
    have h := parity_of_mem_homog (short_mem_homog (t := t) (ι_mem_homog SlicedChord.degree y))
    simpa using h
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩
    · rw [signedDer_ι, hd.eq_zero _ rfl, map_zero, short_a, Twist.diff_incl]
    · generalize s + (k : ZMod (2 * m)) = s
      rw [signedDer_ι, hb, map_sub, short_a, short_cords, short_b,
        ← AlgHom.comp_apply (toEnd t _).φ,
        ← Twist.mul_φ]
      split_ifs with hs
      · subst hs
        have h2 : toEnd t (-1) = 1 := toEnd_of_le (by rw [val_neg_one]; omega)
        rw [neg_add_cancel, ht.eq_one (by rw [val_neg_one]; omega), mul_one, toEnd_zero, h2]
        simp [Twist.diff, Twist.dGen]
      · rw [← toEnd_eq ht hs, sub_self, map_zero]
  | algebraMap r => simp [Twist.diff]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    have h2 := DFunLike.congr_fun h1 x
    simp only [AlgHom.comp_apply] at h2
    rw [signedDer_mul, map_add, map_mul, map_mul, hx, hy, ← h2, map_mul, Twist.diff, signedDer_mul]


theorem steps_add (s : ZMod (2 * m)) (k l : ℕ) :
    steps t s (k + l) = steps t (s + (k : ZMod (2 * m))) l * steps t s k := by
  induction k generalizing s with
  | zero => simp [steps]
  | succ k ih =>
    rw [Nat.succ_add, steps, steps, ih, mul_assoc, Nat.cast_succ, add_comm (k : ZMod (2 * m)),
      add_assoc]

theorem arc_le_of_val [NeZero m] {s' : ZMod (2 * m)} {l l' : ℕ} (h : (s' - s).val + l' ≤ l) :
    arc R s' l' ≤ (arc R s l : Subalgebra R (FreeAlgebra R (SlicedChord n m))) := by
  have h1 := arc_le (R := R) (n := n) (s := s) h
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

theorem val_add_natCast [NeZero m] {k : ℕ} (h : s.val + k < 2 * m) :
    (s + (k : ZMod (2 * m))).val = s.val + k := by
  have h1 : (k : ZMod (2 * m)).val = k := ZMod.val_natCast_of_lt (by omega)
  rw [ZMod.val_add_of_lt (by omega), h1]

/-- The map of the short chords on an arc of the half circle that moves. -/
theorem short_eq [NeZero m] {l : ℕ} (hl : s.val + l ≤ m) {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ arc R s l) :
    short t x = incl ((toEnd t (s + (l : ZMod (2 * m)))).φ (endValue t s l x)) := by
  have hm := NeZero.pos m
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · have h1 := endValue_cords (t := t) (s := s) (by omega) hk (FreeAlgebra.ι R p)
      rw [cords, FreeAlgebra.lift_ι_apply] at h1
      have h2 : toEnd t (s + (k : ZMod (2 * m))) =
          toEnd t (s + (l : ZMod (2 * m))) * steps t (s + (k : ZMod (2 * m))) (l - k) := by
        rw [toEnd, toEnd, val_add_natCast (by omega), val_add_natCast (by omega),
          show m - (s.val + k) = l - k + (m - (s.val + l)) by omega, steps_add, add_assoc,
          ← Nat.cast_add, Nat.add_sub_of_le hk]
      rw [short_a, h1, h2, Twist.mul_φ, AlgHom.comp_apply]
    · have h1 : s + (k : ZMod (2 * m)) ≠ -1 := fun h => by
        have h2 := congrArg ZMod.val h
        rw [val_add_natCast (by omega), val_neg_one] at h2
        omega
      rw [short_b, if_neg h1, endValue, FreeAlgebra.lift_ι_apply, map_zero, map_zero]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

theorem incl_injective {ι : Type*} : Function.Injective (incl (R := R) (ι := ι)) := by
  let g : Alg R ι →ₐ[R] CordAlg R ι := FreeAlgebra.lift R fun
    | .a p => FreeAlgebra.ι R p
    | _ => 0
  have h : g.comp incl = AlgHom.id R _ := by
    ext p
    simp [g]
  exact Function.LeftInverse.injective (DFunLike.congr_fun h)

theorem φ_injective {u : Twist R (Fin n)} (hu : IsUnit u) : Function.Injective u.φ := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  exact Function.LeftInverse.injective (DFunLike.congr_fun (congrArg Twist.φ hv))

theorem isUnit_steps (ht : ∀ s, IsUnit (t s)) (s : ZMod (2 * m)) (l : ℕ) :
    IsUnit (steps t s l) := by
  induction l generalizing s with
  | zero => exact isUnit_one
  | succ l ih => exact (ih _).mul (ht s)

theorem isUnit_toEnd (ht : ∀ s, IsUnit (t s)) (s : ZMod (2 * m)) : IsUnit (toEnd t s) :=
  isUnit_steps ht _ _

/-- A word of degree zero in an arc of the half circle that moves is a boundary there if its image
is zero. -/
theorem exists_boundary [NeZero m] (ht : ∀ s, IsUnit (t s))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {l : ℕ} (hl : s.val + l ≤ m) {x : FreeAlgebra R (SlicedChord n m)} (hx : x ∈ arc R s l)
    (hx' : x ∈ homog R SlicedChord.degree 0) (h : short t x = 0) :
    ∃ y ∈ arc R s l, y ∈ homog R SlicedChord.degree 1 ∧ signedDer SlicedChord.degree d y = x ∧
      short t y = 0 := by
  have hm := NeZero.pos m
  rw [short_eq hl hx, map_eq_zero_iff _ incl_injective,
    map_eq_zero_iff _ (φ_injective (isUnit_toEnd ht _))] at h
  obtain ⟨y, hy, hy', hy''⟩ := exists_signedDer_eq (fun s p => hd.eq_zero _ rfl) hb (by omega) hx
    (signedDer_eq_zero_of_mem_homog_zero hd.eq_zero hx') h
  refine ⟨y, hy, hy'' 0 hx', hy', ?_⟩
  rw [short_eq hl hy, endValue_eq_zero one_ne_zero (hy'' 0 hx'), map_zero, map_zero]

theorem map_cords_mem {σ : ZMod (2 * m)} {l : ℕ} [NeZero m] (h : (σ - s).val ≤ l)
    (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
    M.map (cords R σ) ∈ (arc R s l).matrix (n := Fin n) := fun i j => by
  have h1 := cords_mem_arc (s := s) h (M i j)
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h1

theorem matHomog_cords (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
    MatHomog SlicedChord.degree 0 (M.map (cords R s)) :=
  fun i j => cords_mem_homog s (M i j)

theorem opposite_opposite (s : ZMod (2 * m)) : opposite (opposite s) = s := by
  have h := ZMod.natCast_self (2 * m)
  push_cast at h
  rw [opposite, opposite, add_assoc, ← two_mul, h, add_zero]

/-- Cords at two slices of the half circle that moves lie in an arc of it. -/
theorem exists_arc [NeZero m] {p r : ZMod (2 * m)} (hp : p = 0 ∨ p = opposite 0) (h0 : r ≠ 0)
    (h1 : r.val < m) : ∃ (s : ZMod (2 * m)) (l : ℕ), s.val + l ≤ m ∧ (p - s).val ≤ l ∧
      (r + 1 - s).val ≤ l ∧ (s - (r + opposite p - 1)).val + l ≤ m + 3 := by
  have hm := NeZero.pos m
  have h2 : r ≠ -1 := fun h => by rw [h, val_neg_one] at h1; omega
  have h3 := val_add_one h2
  have h4 := ZMod.natCast_self (2 * m)
  have h5 : (r.val : ZMod (2 * m)) = r := ZMod.natCast_zmod_val r
  have h6 : r.val ≠ 0 := (ZMod.val_ne_zero r).2 h0
  push_cast at h4
  rcases hp with rfl | rfl
  · refine ⟨0, r.val + 1, by rw [ZMod.val_zero]; omega, by rw [sub_zero, ZMod.val_zero]; omega,
      by rw [sub_zero, h3], ?_⟩
    have h7 : (0 : ZMod (2 * m)) - (r + opposite 0 - 1) = ((m + 1 - r.val : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega), h5, opposite]
      push_cast
      linear_combination -h4
    rw [h7, ZMod.val_natCast_of_lt (by omega)]
    omega
  · have h7 : opposite 0 - (r + 1) = ((m - (r.val + 1) : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, h5, opposite]
      push_cast
      ring
    have h8 : r + 1 - (r + opposite (opposite 0) - 1) = ((2 : ℕ) : ZMod (2 * m)) := by
      rw [opposite_opposite]
      push_cast
      ring
    refine ⟨r + 1, m - (r.val + 1), by rw [h3]; omega, ?_, by rw [sub_self, ZMod.val_zero]; omega,
      ?_⟩
    · rw [h7, ZMod.val_natCast_of_lt (by omega)]
    · rw [h8, ZMod.val_natCast_of_lt (by omega)]
      omega

/-- The same for matrices. -/
theorem exists_boundary_matrix [NeZero m] (ht : ∀ s, IsUnit (t s))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {l : ℕ} (hl : s.val + l ≤ m) {M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hM : M ∈ (arc R s l).matrix (n := Fin n)) (hM' : MatHomog SlicedChord.degree 0 M)
    (h : M.map (short t) = 0) :
    ∃ K ∈ (arc R s l).matrix (n := Fin n), MatHomog SlicedChord.degree 1 K ∧
      K.map (signedDer SlicedChord.degree d) = M ∧ K.map (short t) = 0 := by
  choose K h1 h2 h3 h4 using fun i j =>
    exists_boundary ht hd hb hl (hM i j) (hM' i j) (congrFun (congrFun h i) j)
  exact ⟨K, h1, h2, Matrix.ext h3, Matrix.ext h4⟩

/-- The half turns `M` over constant strands, moved to all slices: as words in the cords of the
slices `q` and `opposite q`. -/
def normalTurn (t : ZMod (2 * m) → Twist R (Fin n)) (q : ZMod (2 * m)) (g g' : Twist R (Fin n))
    (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) (s : ZMod (2 * m)) :
    Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) :=
  if s ≠ 0 ∧ s.val ≤ m then (M * (g * toEnd t s).R').map (cords R q)
  else ((g' * toEnd t (opposite s)).L * M).map (cords R (opposite q))

/-- The images of the half turns in the algebra of the closure. -/
def imageTurn (t : ZMod (2 * m) → Twist R (Fin n)) (q : ZMod (2 * m))
    (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) (s : ZMod (2 * m)) :
    Matrix (Fin n) (Fin n) (Alg R (Fin n)) :=
  if s ≠ 0 ∧ s.val ≤ m then ((toEnd t q).L * M * (toEnd t s).R').map incl
  else ((toEnd t (opposite s)).L * M * (toEnd t (opposite q)).R').map incl

theorem map_short_map_cords (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
    (M.map (cords R s)).map (short t) = (M.map (toEnd t s).φ).map incl := by
  ext i j
  simp

variable {q : ZMod (2 * m)} {g g' : Twist R (Fin n)}
  {M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))}

theorem map_short_normalTurn
    (hM : M.map (toEnd t q).φ = (toEnd t q).L * M * (toEnd t q).R')
    (hM' : M.map (toEnd t (opposite q)).φ =
      (toEnd t (opposite q)).L * M * (toEnd t (opposite q)).R')
    (hg : toEnd t q * g = 1) (hg' : toEnd t (opposite q) * g' = 1) (s : ZMod (2 * m)) :
    (normalTurn t q g g' M s).map (short t) = imageTurn t q M s := by
  rw [normalTurn, imageTurn]
  split_ifs
  · rw [map_short_map_cords, Matrix.map_mul, hM, Matrix.mul_assoc, ← Twist.mul_R', ← mul_assoc, hg,
      one_mul]
  · rw [map_short_map_cords, Matrix.map_mul, hM', Matrix.mul_assoc (toEnd t (opposite q)).L,
      ← Matrix.mul_assoc, ← Twist.mul_L, ← mul_assoc (toEnd t (opposite q)), hg', one_mul,
      Matrix.mul_assoc]

theorem map_short_moved (s : ZMod (2 * m))
    (N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    (moved t s N).map (short t) =
      ((t (opposite s)).L.map (toEnd t (opposite s + 1)).φ).map incl * N.map (short t) *
        ((t s).R'.map (toEnd t (s + 1)).φ).map incl := by
  rw [moved, Matrix.map_mul, Matrix.map_mul, map_short_map_cords, map_short_map_cords]

theorem opposite_add_one (s : ZMod (2 * m)) : opposite (s + 1) = opposite s + 1 := by
  rw [opposite, opposite]
  ring

/-- The images of the half turns are flat, but for one slice. -/
theorem map_short_moved_normalTurn [NeZero m] (ht : IsConstantHalf t) (hq : q = 0 ∨ q = opposite 0)
    (hs : s ≠ q) {N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hN : N.map (short t) = imageTurn t q M (s + 1)) :
    (moved t s N).map (short t) = imageTurn t q M s := by
  have hm := NeZero.pos m
  have h1 : toEnd t (1 : ZMod (2 * m)) = toEnd t 0 := by
    rw [toEnd_eq ht (s := 0) fun h => ?_, ht.zero, mul_one, zero_add]
    have h2 := congrArg ZMod.val h
    rw [val_neg_one, ZMod.val_zero] at h2
    omega
  have h2 : (opposite (0 : ZMod (2 * m))).val = m := by
    rw [val_opposite_of_lt (by rw [ZMod.val_zero]; exact hm), ZMod.val_zero, zero_add]
  have h3 : toEnd t (opposite 0) = 1 := toEnd_of_le h2.ge
  rw [map_short_moved, hN, imageTurn, imageTurn]
  have h4 (h : s ≠ -1) : s + 1 ≠ 0 := fun h' => h (eq_neg_of_add_eq_zero_left h')
  have h5 (h : s = -1) : s.val = 2 * m - 1 := by rw [h, val_neg_one]
  rcases lt_trichotomy s.val m with h | h | h
  · have h6 : s ≠ -1 := fun h' => by have := h5 h'; omega
    rw [if_pos ⟨h4 h6, by rw [val_add_one h6]; omega⟩,
      ht.eq_one (s := opposite s) (by rw [val_opposite_of_lt h]; omega)]
    by_cases h0 : s = 0
    · subst h0
      obtain rfl := hq.resolve_left hs.symm
      rw [if_neg fun h => h.1 rfl, opposite_opposite, h3, ht.zero, zero_add, h1]
      simp
    · rw [if_pos ⟨h0, h.le⟩, toEnd_eq ht h6, Twist.mul_R']
      simp [Matrix.map_mul, Matrix.mul_assoc]
  · obtain rfl : s = opposite 0 := ZMod.val_injective _ (h.trans h2.symm)
    obtain rfl := hq.resolve_right (Ne.symm hs)
    rw [if_neg fun h' => ?_, if_pos ⟨hs, h.le⟩, opposite_add_one, opposite_opposite, h3,
      ht.eq_one (s := opposite 0) (by omega), ht.zero, zero_add, h1]
    · simp
    · by_cases h6 : opposite (0 : ZMod (2 * m)) = -1
      · rw [h6, neg_add_cancel] at h'
        exact h'.1 rfl
      · rw [val_add_one h6] at h'
        omega
  · have h6 := val_opposite_of_le h.le
    have h7 := ZMod.val_lt s
    have h8 : opposite s ≠ -1 := fun h' => by rw [h', val_neg_one] at h6; omega
    rw [if_neg fun h' => ?_, if_neg fun h' => h'.2.not_gt h, opposite_add_one,
      ht.eq_one (s := s) (by omega),
      toEnd_eq ht h8, Twist.mul_L]
    · simp [Matrix.map_mul, Matrix.mul_assoc]
    · by_cases h9 : s = -1
      · rw [h9, neg_add_cancel] at h'
        exact h'.1 rfl
      · rw [val_add_one h9] at h'
        omega

theorem matHomog_normalTurn (s : ZMod (2 * m)) :
    MatHomog SlicedChord.degree 0 (normalTurn t q g g' M s) := by
  rw [normalTurn]
  split_ifs
  · exact matHomog_cords _
  · exact matHomog_cords _

theorem normalTurn_mem_low [NeZero m] {σ : ZMod (2 * m)} {l : ℕ} (hs : s ≠ 0 ∧ s.val ≤ m)
    (h : (q - σ).val ≤ l) : normalTurn t q g g' M s ∈ (arc R σ l).matrix (n := Fin n) := by
  rw [normalTurn, if_pos hs]
  exact map_cords_mem h _

theorem normalTurn_mem_high [NeZero m] {σ : ZMod (2 * m)} {l : ℕ} (hs : ¬(s ≠ 0 ∧ s.val ≤ m))
    (h : (opposite q - σ).val ≤ l) : normalTurn t q g g' M s ∈ (arc R σ l).matrix (n := Fin n) := by
  rw [normalTurn, if_neg hs]
  exact map_cords_mem h _

/-- The half turns in normal form are flat, but for one slice, up to boundaries that vanish in the
algebra of the closure. -/
theorem exists_correction [NeZero m] (ht : IsConstantHalf t) (hu : ∀ s, IsUnit (t s))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (hq : q = 0 ∨ q = opposite 0) (hs : s ≠ q)
    (hN : ∀ s, (normalTurn t q g g' M s).map (short t) = imageTurn t q M s) :
    ∃ κ ∈ (arc R (s + (opposite q - 1)) (m + 3)).matrix (n := Fin n),
      MatHomog SlicedChord.degree 1 κ ∧ κ.map (short t) = 0 ∧
      normalTurn t q g g' M s - moved t s (normalTurn t q g g' M (s + 1)) +
        κ.map (signedDer SlicedChord.degree d) = 0 := by
  suffices h : ∃ (σ : ZMod (2 * m)) (l : ℕ), σ.val + l ≤ m ∧
      (σ - (s + (opposite q - 1))).val + l ≤ m + 3 ∧
      normalTurn t q g g' M s ∈ (arc R σ l).matrix (n := Fin n) ∧
      moved t s (normalTurn t q g g' M (s + 1)) ∈ (arc R σ l).matrix (n := Fin n) by
    obtain ⟨σ, l, h1, h2, h3, h4⟩ := h
    have h5 : (moved t s (normalTurn t q g g' M (s + 1)) - normalTurn t q g g' M s).map
        (short t) = 0 := by
      rw [Matrix.map_sub _ (map_sub _), hN, map_short_moved_normalTurn ht hq hs (hN _), sub_self]
    obtain ⟨κ, h6, h7, h8, h9⟩ := exists_boundary_matrix hu hd hb h1 (sub_mem h4 h3)
      ((matHomog_moved (matHomog_normalTurn _)).sub (matHomog_normalTurn _)) h5
    exact ⟨κ, fun i j => arc_le_of_val h2 (h6 i j), h7, h9, by rw [h8]; abel⟩
  have hm := NeZero.pos m
  have h2 : (opposite (0 : ZMod (2 * m))).val = m := by
    rw [val_opposite_of_lt (by rw [ZMod.val_zero]; exact hm), ZMod.val_zero, zero_add]
  have h5 (h : s = -1) : s.val = 2 * m - 1 := by rw [h, val_neg_one]
  have h1 : (1 : ZMod (2 * m)).val = 1 := by
    have : Fact (1 < 2 * m) := ⟨by omega⟩
    exact ZMod.val_one _
  have h3 (h : m ≤ s.val) : ¬(s + 1 ≠ 0 ∧ (s + 1).val ≤ m) := fun h' => by
    by_cases h4 : s = -1
    · exact h'.1 (by rw [h4, neg_add_cancel])
    · rw [val_add_one h4] at h'
      omega
  rw [moved]
  rcases lt_trichotomy s.val m with h | h | h
  · have h6 : s ≠ -1 := fun h' => by have := h5 h'; omega
    have h7 : s + 1 ≠ 0 ∧ (s + 1).val ≤ m :=
      ⟨fun h' => h6 (eq_neg_of_add_eq_zero_left h'), by rw [val_add_one h6]; omega⟩
    rw [ht.eq_one (s := opposite s) (by rw [val_opposite_of_lt h]; omega), Twist.one_L,
      Matrix.map_one _ (map_zero _) (map_one _), one_mul]
    by_cases h0 : s = 0
    · subst h0
      obtain rfl := hq.resolve_left hs.symm
      refine ⟨0, m, by rw [ZMod.val_zero, zero_add], ?_, normalTurn_mem_high (fun h => h.1 rfl) ?_,
        ?_⟩
      · rw [opposite_opposite, zero_add, zero_sub, zero_sub, neg_neg, h1]
        omega
      · rw [opposite_opposite, sub_zero, ZMod.val_zero]
        omega
      · rw [ht.zero, Twist.one_R', Matrix.map_one _ (map_zero _) (map_one _), mul_one]
        exact normalTurn_mem_low h7 (by rw [sub_zero, h2])
    · obtain ⟨σ, l, h8, h9, h10, h11⟩ := exists_arc hq h0 h
      exact ⟨σ, l, h8, by rwa [← add_sub_assoc], normalTurn_mem_low ⟨h0, h.le⟩ h9,
        mul_mem (normalTurn_mem_low h7 h9) (map_cords_mem h10 _)⟩
  · obtain rfl : s = opposite 0 := ZMod.val_injective _ (h.trans h2.symm)
    obtain rfl := hq.resolve_right (Ne.symm hs)
    have h6 : (0 : ZMod (2 * m)) - (opposite 0 + (opposite 0 - 1)) = 1 := by
      have h7 := opposite_opposite (0 : ZMod (2 * m))
      rw [opposite] at h7 ⊢
      rw [opposite] at h7
      linear_combination -h7
    refine ⟨0, m, by rw [ZMod.val_zero, zero_add], by rw [h6, h1]; omega,
      normalTurn_mem_low ⟨hs, h.le⟩ (by rw [sub_zero, ZMod.val_zero]; omega), ?_⟩
    rw [opposite_opposite, ht.zero, ht.eq_one (s := opposite 0) (by omega), Twist.one_L,
      Twist.one_R',
      Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), one_mul,
      mul_one]
    exact normalTurn_mem_high (h3 h.ge) (by rw [sub_zero, h2])
  · have h6 := val_opposite_of_le h.le
    have h7 := ZMod.val_lt s
    obtain ⟨σ, l, h8, h9, h10, h11⟩ := exists_arc (p := opposite q) (r := opposite s)
      (by rcases hq with rfl | rfl <;> simp [opposite_opposite])
      (fun h' => by rw [h', ZMod.val_zero] at h6; omega) (by omega)
    have h12 : opposite s + opposite (opposite q) - 1 = s + (opposite q - 1) := by
      rw [opposite_opposite, opposite, opposite]
      ring
    rw [h12] at h11
    refine ⟨σ, l, h8, h11, normalTurn_mem_high (fun h' => h'.2.not_gt h) h9, ?_⟩
    rw [ht.eq_one (s := s) (by omega), Twist.one_R', Matrix.map_one _ (map_zero _) (map_one _),
      mul_one]
    exact mul_mem (map_cords_mem h10 _) (normalTurn_mem_high (h3 h.le) h9)

/-- The sum of the short chords at the wide slices of the half circle at rest. -/
def restSum (R : Type*) [CommRing R] {n m : ℕ} (p : OffDiag (Fin n)) :
    FreeAlgebra R (SlicedChord n m) :=
  ∑ l ∈ Finset.range m, FreeAlgebra.ι R (.b (opposite 0 + (l : ZMod (2 * m))) p)

theorem val_rest [NeZero m] {l : ℕ} (hl : l < m) :
    (opposite 0 + (l : ZMod (2 * m))).val = m + l := by
  have h : (opposite (0 : ZMod (2 * m))).val = m := by
    rw [val_opposite_of_lt (by rw [ZMod.val_zero]; omega), ZMod.val_zero, zero_add]
  rw [val_add_natCast (by omega), h]

theorem signedDer_restSum [NeZero m] (ht : IsConstantHalf t)
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (p : OffDiag (Fin n)) :
    signedDer SlicedChord.degree d (restSum R p) =
      FreeAlgebra.ι R (.a (opposite 0) p) - FreeAlgebra.ι R (.a 0 p) := by
  have h1 : opposite (0 : ZMod (2 * m)) + (m : ZMod (2 * m)) = 0 := opposite_opposite 0
  have h2 := Finset.sum_range_sub'
    (fun l : ℕ => FreeAlgebra.ι R (SlicedChord.a (opposite 0 + (l : ZMod (2 * m))) p)) m
  rw [h1, Nat.cast_zero, add_zero] at h2
  rw [restSum, map_sum, ← h2]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h3 := Finset.mem_range.1 hl
  rw [signedDer_ι, hb, ht.eq_one (by rw [val_rest h3]; omega), Twist.one_φ, AlgHom.id_apply, cords,
    FreeAlgebra.lift_ι_apply, Nat.cast_succ, add_assoc]

theorem short_restSum [NeZero m] (p : OffDiag (Fin n)) :
    short t (restSum R p) = FreeAlgebra.ι R (Gen.b p) := by
  have hm := NeZero.pos m
  rw [restSum, map_sum, Finset.sum_eq_single (m - 1) (fun l hl h => ?_)
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), short_b, if_pos ?_]
  · refine ZMod.val_injective _ ?_
    rw [val_rest (by omega), val_neg_one]
    omega
  · have h3 := Finset.mem_range.1 hl
    rw [short_b, if_neg fun h' => ?_]
    have h4 := congrArg ZMod.val h'
    rw [val_rest h3, val_neg_one] at h4
    omega

theorem restSum_mem [NeZero m] (p : OffDiag (Fin n)) :
    restSum R p ∈ (arc R (opposite 0) m : Subalgebra R (FreeAlgebra R (SlicedChord n m))) :=
  Subalgebra.sum_mem _ fun l hl =>
    Algebra.subset_adjoin (.inr ⟨l, Finset.mem_range.1 hl, p, rfl⟩)

theorem restSum_mem_homog (p : OffDiag (Fin n)) :
    restSum R p ∈ homog R (SlicedChord.degree (n := n) (m := m)) 1 :=
  Submodule.sum_mem _ fun l _ => ι_mem_homog SlicedChord.degree
    (.b (opposite 0 + (l : ZMod (2 * m))) p)

theorem toEnd_one [NeZero m] (ht : IsConstantHalf t) : toEnd t (1 : ZMod (2 * m)) = toEnd t 0 := by
  have hm := NeZero.pos m
  rw [toEnd_eq ht (s := 0) fun h => ?_, ht.zero, mul_one, zero_add]
  have h2 := congrArg ZMod.val h
  rw [val_neg_one, ZMod.val_zero] at h2
  omega

theorem val_opposite_zero [NeZero m] : (opposite (0 : ZMod (2 * m))).val = m := by
  simpa using val_rest (m := m) (l := 0) (NeZero.pos m)

theorem normalTurn_self [NeZero m] (hq : q = 0 ∨ q = opposite 0) (hg : g * toEnd t q = 1)
    (hg' : g' * toEnd t (opposite q) = 1) :
    normalTurn t q g g' M q = M.map (cords R (opposite 0)) := by
  rcases hq with rfl | rfl
  · rw [normalTurn, if_neg fun h => h.1 rfl, hg', Twist.one_L, one_mul]
  · have h : opposite (0 : ZMod (2 * m)) ≠ 0 := fun h => by
      have h1 := val_opposite_zero (m := m)
      rw [h, ZMod.val_zero] at h1
      exact NeZero.ne m h1.symm
    rw [normalTurn, if_pos ⟨h, val_opposite_zero.le⟩, hg, Twist.one_R', mul_one]

theorem normalTurn_self_add_one [NeZero m] (ht : IsConstantHalf t) (hq : q = 0 ∨ q = opposite 0)
    (hg : g * toEnd t q = 1) (hg' : g' * toEnd t (opposite q) = 1) :
    normalTurn t q g g' M (q + 1) = M.map (cords R 0) := by
  have hm := NeZero.pos m
  rcases hq with rfl | rfl
  · have h1 : (1 : ZMod (2 * m)).val = 1 := by
      have : Fact (1 < 2 * m) := ⟨by omega⟩
      exact ZMod.val_one _
    have h2 : (1 : ZMod (2 * m)) ≠ 0 := fun h => by simp [h] at h1
    rw [zero_add, normalTurn, if_pos ⟨h2, by omega⟩, toEnd_one ht, hg, Twist.one_R', mul_one]
  · rw [normalTurn, if_neg fun h => ?_, opposite_add_one, opposite_opposite, zero_add, toEnd_one ht,
      ← opposite_opposite (0 : ZMod (2 * m)), hg', Twist.one_L, one_mul]
    by_cases h4 : opposite (0 : ZMod (2 * m)) = -1
    · exact h.1 (by rw [h4, neg_add_cancel])
    · rw [val_add_one h4, val_opposite_zero] at h
      omega

/-- **Half turns in normal form.**  Half turns `M` over constant strands extend to flat half turns
`N` at all slices with a known image in the algebra of the closure. -/
theorem exists_normalTurn [NeZero m] (ht : IsConstantHalf t) (hu : ∀ s, IsUnit (t s))
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    (hq : q = 0 ∨ q = opposite 0) {α : Fin n → Fin n → R} {δ : R}
    (hM : M = weighted α δ (FreeAlgebra.ι R))
    (hM' : M.map (toEnd t 0).φ = (toEnd t 0).L * M * (toEnd t 0).R') :
    ∃ N κ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)),
      (∀ s i j, N s i j ∈ arc R (s + (opposite q - 1)) (m + 2)) ∧
      (∀ s, MatHomog SlicedChord.degree 0 (N s)) ∧
      (∀ s i j, κ s i j ∈ arc R (s + (opposite q - 1)) (m + 3)) ∧
      (∀ s, MatHomog SlicedChord.degree 1 (κ s)) ∧
      (∀ s, N s - moved t s (N (s + 1)) + (κ s).map (signedDer SlicedChord.degree d) = 0) ∧
      N q = M.map (cords R (opposite 0)) ∧
      (∀ s, (N s).map (short t) = imageTurn t q M s) ∧
      ∀ s, (κ s).map (short t) =
        if s = q then -weighted α 0 (fun p => FreeAlgebra.ι R (Gen.b p)) else 0 := by
  obtain ⟨u, hu₁⟩ := isUnit_toEnd hu q
  obtain ⟨v, hv₁⟩ := isUnit_toEnd hu (opposite q)
  have hp (p : ZMod (2 * m)) (hp : p = 0 ∨ p = opposite 0) :
      M.map (toEnd t p).φ = (toEnd t p).L * M * (toEnd t p).R' := by
    rcases hp with rfl | rfl
    · exact hM'
    · rw [toEnd_of_le val_opposite_zero.ge]
      simp
  have hN := map_short_normalTurn (hp q hq)
    (hp (opposite q) (by rcases hq with rfl | rfl <;> simp [opposite_opposite]))
    (by rw [← hu₁, Units.mul_inv]) (by rw [← hv₁, Units.mul_inv])
  have hκ (s : ZMod (2 * m)) : ∃ κ : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)),
      (∀ i j, κ i j ∈ arc R (s + (opposite q - 1)) (m + 3)) ∧ MatHomog SlicedChord.degree 1 κ ∧
      normalTurn t q (u⁻¹ : (Twist R (Fin n))ˣ) (v⁻¹ : (Twist R (Fin n))ˣ) M s -
        moved t s (normalTurn t q (u⁻¹ : (Twist R (Fin n))ˣ) (v⁻¹ : (Twist R (Fin n))ˣ) M (s + 1)) +
        κ.map (signedDer SlicedChord.degree d) = 0 ∧ κ.map (short t) =
        if s = q then -weighted α 0 (fun p => FreeAlgebra.ι R (Gen.b p)) else 0 := by
    by_cases hs : s = q
    · subst hs
      have h1 : (opposite 0 - (s + (opposite s - 1))).val + m ≤ m + 3 := by
        have h2 : opposite 0 - (s + (opposite s - 1)) = ((1 : ℕ) : ZMod (2 * m)) := by
          rcases hq with rfl | rfl
          · push_cast
            ring
          · rw [opposite_opposite]
            push_cast
            ring
        rw [h2, ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
        omega
      have h2 : moved t s (normalTurn t s (u⁻¹ : (Twist R (Fin n))ˣ) (v⁻¹ : (Twist R (Fin n))ˣ) M
          (s + 1)) = M.map (cords R 0) := by
        rw [normalTurn_self_add_one ht hq (by rw [← hu₁, Units.inv_mul])
          (by rw [← hv₁, Units.inv_mul]), moved]
        have h3 : t s = 1 ∧ t (opposite s) = 1 := by
          have h3 := ht.eq_one (s := opposite 0) (by rw [val_opposite_zero]; omega)
          rcases hq with rfl | rfl
          · exact ⟨ht.zero, h3⟩
          · exact ⟨h3, by rw [opposite_opposite, ht.zero]⟩
        rw [h3.1, h3.2, Twist.one_L, Twist.one_R', Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one]
      refine ⟨-weighted α 0 (restSum R), fun i j => ?_, fun i j => ?_, ?_, ?_⟩
      · refine neg_mem ?_
        by_cases h : i = j
        · subst h
          rw [weighted_self, map_zero]
          exact zero_mem _
        · rw [weighted_ne _ _ _ h]
          exact Subalgebra.smul_mem _ (arc_le_of_val h1 (restSum_mem _)) _
      · refine neg_mem ?_
        by_cases h : i = j
        · subst h
          rw [weighted_self, map_zero]
          exact zero_mem _
        · rw [weighted_ne _ _ _ h]
          exact Submodule.smul_mem _ _ (restSum_mem_homog _)
      · rw [normalTurn_self hq (by rw [← hu₁, Units.inv_mul]) (by rw [← hv₁, Units.inv_mul]), h2,
          hM,
          weighted_map, weighted_map]
        ext i j
        by_cases h : i = j
        · subst h
          simp
        · simp [weighted_ne _ _ _ h, signedDer_restSum ht hb, cords, smul_sub]
      · rw [if_pos rfl]
        ext i j
        by_cases h : i = j
        · subst h
          simp
        · simp [weighted_ne _ _ _ h, short_restSum]
    · obtain ⟨κ, h1, h2, h3, h4⟩ := exists_correction ht hu hd hb hq hs hN
      exact ⟨κ, h1, h2, h4, by rw [h3, if_neg hs]⟩
  choose κ h1 h2 h3 h4 using hκ
  refine ⟨_, κ, fun s => ?_, fun s => matHomog_normalTurn s, h1, h2, h3,
    normalTurn_self hq (by rw [← hu₁, Units.inv_mul]) (by rw [← hv₁, Units.inv_mul]), hN, h4⟩
  have hm := NeZero.pos m
  have h5 := ZMod.val_lt s
  have h6 : (s.val : ZMod (2 * m)) = s := ZMod.natCast_zmod_val s
  have h7 := ZMod.natCast_self (2 * m)
  push_cast at h7
  by_cases hs : s ≠ 0 ∧ s.val ≤ m
  · have h8 : s.val ≠ 0 := (ZMod.val_ne_zero s).2 hs.1
    have h9 : q - (s + (opposite q - 1)) = ((m + 1 - s.val : ℕ) : ZMod (2 * m)) := by
      rw [Nat.cast_sub (by omega), h6, opposite]
      push_cast
      linear_combination -h7
    exact normalTurn_mem_low hs (by rw [h9, ZMod.val_natCast_of_lt (by omega)]; omega)
  · have h8 : opposite q - (s + (opposite q - 1)) = 1 - s := by ring
    refine normalTurn_mem_high hs ?_
    rw [h8]
    by_cases h9 : s = 0
    · have : Fact (1 < 2 * m) := ⟨by omega⟩
      rw [h9, sub_zero, ZMod.val_one]
      omega
    · have h10 : 1 - s = ((2 * m + 1 - s.val : ℕ) : ZMod (2 * m)) := by
        rw [Nat.cast_sub (by omega), h6]
        push_cast
        linear_combination -h7
      have h11 : m < s.val := by
        by_contra h
        exact hs ⟨h9, by omega⟩
      rw [h10, ZMod.val_natCast_of_lt (by omega)]
      omega

end KnotContact.Thin
