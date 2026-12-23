/-
The map from the algebra of a thin knot to the algebra of the closure.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NormalTurns

/-!
# The map to the algebra of the closure

The algebra of a thin knot has long chords at all slices.  Up to homotopy the half turns at one
slice determine all others, so the algebra maps to that of the twist through which the strands pass
on the half circle that moves.

## Main definition

* `KnotContact.Thin.closureMap t γ ω`: the map, with corrections `γ` and `ω` in the short chords.

## Main result

* `KnotContact.Thin.IsAnnular.exists_closureMap`: for some corrections it is a chain map.
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {R : Type*} [CommRing R] {n m : ℕ} {t : ZMod (2 * m) → Twist R (Fin n)}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}

@[simp]
theorem collapse_cords (s : ZMod (2 * m)) (x : CordAlg R (Fin n)) :
    collapse R (cords R s x) = x := by
  suffices h : (collapse R).comp (cords R s) = AlgHom.id R _ from DFunLike.congr_fun h x
  ext p
  simp [collapse, cords]

/-- Over the half circle at rest the value of a word is that for equal slices. -/
theorem endValue_eq_collapse (hm : 3 < m) (ht : IsConstantHalf t)
    {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ arc R (opposite 0 - 1) (m + 2)) :
    endValue t (opposite 0 - 1) (m + 2) x = collapse R x := by
  have h1 (l : ℕ) (s : ZMod (2 * m)) (h : ∀ j < l, t (s + (j : ZMod (2 * m))) = 1) :
      steps t s l = 1 := by
    induction l generalizing s with
    | zero => rfl
    | succ l ih =>
      have h0 := h 0 (by omega)
      rw [Nat.cast_zero, add_zero] at h0
      rw [steps, h0, mul_one, ih]
      intro j hj
      have h2 := h (j + 1) (by omega)
      rwa [Nat.cast_succ, add_comm (j : ZMod (2 * m)), ← add_assoc] at h2
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [endValue_ι_a (by omega) hk, h1 _ _ fun j hj => ?_]
      · simp [collapse]
      · have h2 := ht (m - 1 + k + j) (by omega) (by omega)
        have h3 : opposite 0 - 1 + (k : ZMod (2 * m)) + (j : ZMod (2 * m)) =
            ((m - 1 + k + j : ℕ) : ZMod (2 * m)) := by
          rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), opposite]
          push_cast
          ring
        rw [h3, h2]
    · simp [endValue, collapse]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

theorem moved_sub (s : ZMod (2 * m))
    (M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    moved t s (M - N) = moved t s M - moved t s N := by
  simp only [moved, mul_sub, sub_mul]

theorem moved_add (s : ZMod (2 * m))
    (M N : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    moved t s (M + N) = moved t s M + moved t s N := by
  simp only [moved, mul_add, add_mul]

/-- Half turns of a thin knot over one of the two halves, up to boundaries. -/
theorem exists_half (hm : 3 < m) (ht : IsConstantHalf t) (hu : ∀ s, IsUnit (t s))
    (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {q : ZMod (2 * m)} (hq : q = 0 ∨ q = opposite 0) {α : Fin n → Fin n → R} {δ : R}
    {M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))} (hM : M = weighted α δ (FreeAlgebra.ι R))
    (hM' : M.map (steps t 0 m).φ = (steps t 0 m).L * M * (steps t 0 m).R')
    {Z ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hZ : ∀ s i j, Z s i j ∈ arc R (s + (opposite q - 1)) (m + 2))
    (hZ' : ∀ s, MatHomog SlicedChord.degree 0 (Z s))
    (hζ : ∀ s i j, ζ s i j ∈ arc R (s + (opposite q - 1)) (m + 3))
    (hζ' : ∀ s, MatHomog SlicedChord.degree 1 (ζ s))
    (hflat : ∀ s, Z s - moved t s (Z (s + 1)) + (ζ s).map (signedDer SlicedChord.degree d) = 0)
    (h₀ : (Z q).map (collapse R) = M) (w : Weight R (Fin n)) :
    ∃ γ ω : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)),
      (∀ s, MatHomog SlicedChord.degree 1 (γ s)) ∧ (∀ s, MatHomog SlicedChord.degree 2 (ω s)) ∧
      (∀ s, (Z s).map (short t) =
        imageTurn t q M s + ((γ s).map (short t)).map ((steps t 0 m).diff w)) ∧
      ∀ s, (γ s).map (short t) - (moved t s (γ (s + 1))).map (short t) + (ζ s).map (short t) =
        ((ω s).map (short t)).map ((steps t 0 m).diff w) +
          if s = q then -weighted α 0 (fun p => FreeAlgebra.ι R (Gen.b p)) else 0 := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨N, κ, hN, hN', hκ, hκ', hflat', hNq, hNs, hκs⟩ :=
    exists_normalTurn ht hu hd hb hq hM (by rwa [toEnd_zero])
  have h1 : q + (opposite q - 1) = opposite 0 - 1 := by
    rcases hq with rfl | rfl
    · rw [zero_add]
    · rw [opposite_opposite]
      ring
  have h2 (s : ZMod (2 * m)) : Z s - N s - moved t s (Z (s + 1) - N (s + 1)) +
      (ζ s - κ s).map (signedDer SlicedChord.degree d) = 0 := by
    rw [moved_sub, Matrix.map_sub _ (map_sub _), ← sub_eq_zero.2 ((hflat s).trans (hflat' s).symm)]
    abel
  have h3 (i j : Fin n) : endValue t (q + (opposite q - 1)) (m + 2) ((Z q - N q) i j) = 0 := by
    have h4 := sub_mem (hZ q i j) (hN q i j)
    rw [h1] at h4 ⊢
    have h5 : collapse R (Z q i j) = M i j := congrFun (congrFun h₀ i) j
    rw [Matrix.sub_apply, endValue_eq_collapse hm ht h4, map_sub, hNq, h5, Matrix.map_apply,
      collapse_cords, sub_self]
  obtain ⟨γ, ω, hγ, hγ', hω, hω', h4, h5⟩ := exists_flat_eq hm hd hu hb (o := opposite q - 1)
    (by rcases hq with rfl | rfl <;> simp [opposite_opposite]) (Z := fun s => Z s - N s)
    (ζ := fun s => ζ s - κ s) (fun s i j => sub_mem (hZ s i j) (hN s i j))
    (fun s => (hZ' s).sub (hN' s)) (fun s i j => sub_mem (hζ s i j) (hκ s i j))
    (fun s => (hζ' s).sub (hκ' s)) h2 (s₀ := q) h3
  refine ⟨γ, ω, hγ', hω', fun s => ?_, fun s => ?_⟩
  · rw [← hNs]
    ext i j
    have h6 : signedDer SlicedChord.degree d (γ s i j) = Z s i j - N s i j :=
      congrFun (congrFun (h4 s) i) j
    simp [← short_signedDer ht w hd hb (hγ s i j), h6]
  · ext i j
    have h6 : signedDer SlicedChord.degree d (ω s i j) =
        γ s i j - moved t s (γ (s + 1)) i j + (ζ s i j - κ s i j) := congrFun (congrFun (h5 s) i) j
    rw [← hκs]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      ← short_signedDer ht w hd hb (hω s i j), h6, map_add, map_sub]
    abel

/-- The leading parts of the images of the long chords in the algebra of the closure. -/
def leadingC (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) :
    Matrix (Fin n) (Fin n) (Alg R (Fin n)) :=
  if s ≠ 0 ∧ s.val ≤ m then -(gC * (toEnd t s).R'.map incl)
  else (toEnd t (opposite s)).L.map incl * gD

/-- The same at the wide slices. -/
def leadingE (R : Type*) [CommRing R] {n m : ℕ} (s : ZMod (2 * m)) :
    Matrix (Fin n) (Fin n) (Alg R (Fin n)) :=
  if s = opposite 0 then gE else if s = 0 then -gF else 0

variable {w : Weight R (Fin n)}

theorem map_diff_leadingC [NeZero m] (s : ZMod (2 * m)) :
    (leadingC t s).map ((steps t 0 m).diff w) =
      imageTurn t (opposite 0) (-w.mH) s + imageTurn t 0 w.mA s := by
  have h : toEnd t (opposite 0) = 1 := toEnd_of_le val_opposite_zero.ge
  rw [leadingC, imageTurn, imageTurn]
  split_ifs
  · rw [h, Matrix.map_neg _ (map_neg _), Twist.map_diff_mul_incl matHomog_gC, Twist.map_diff_gC,
      toEnd_zero, Weight.gH, Weight.gA]
    simp [Matrix.map_mul, Matrix.map_neg, sub_mul, Matrix.mul_assoc]
    abel
  · rw [h, opposite_opposite, Twist.map_diff_incl_mul, Twist.map_diff_gD, toEnd_zero, Weight.gH,
      Weight.gA]
    simp [Matrix.map_mul, Matrix.map_neg, mul_sub, Matrix.mul_assoc]
    abel

theorem map_diff_leadingE [NeZero m] (ht : IsConstantHalf t) (s : ZMod (2 * m)) :
    (leadingE R s).map ((steps t 0 m).diff w) =
      leadingC t s - ((t (opposite s)).L.map (toEnd t (opposite s + 1)).φ).map incl *
        leadingC t (s + 1) * ((t s).R'.map (toEnd t (s + 1)).φ).map incl +
      ((if s = opposite 0 then w.gBH else 0) + if s = 0 then -w.gB else 0) := by
  have hm := NeZero.pos m
  have h0 := val_opposite_zero (m := m)
  have h1 : toEnd t (opposite 0) = 1 := toEnd_of_le h0.ge
  have h2 : t (opposite 0) = 1 := ht.eq_one (by omega)
  have h3 : opposite (0 : ZMod (2 * m)) ≠ 0 := fun h => by
    rw [h, ZMod.val_zero] at h0
    omega
  have h4 (h : m ≤ s.val) : ¬(s + 1 ≠ 0 ∧ (s + 1).val ≤ m) := fun h' => by
    by_cases h4 : s = -1
    · exact h'.1 (by rw [h4, neg_add_cancel])
    · rw [val_add_one h4] at h'
      omega
  have h5 (h : s.val < m) : s ≠ -1 := fun h' => by
    rw [h', val_neg_one] at h
    omega
  have h6 (h : s.val < m) : s + 1 ≠ 0 ∧ (s + 1).val ≤ m :=
    ⟨fun h' => h5 h (eq_neg_of_add_eq_zero_left h'), by rw [val_add_one (h5 h)]; omega⟩
  rw [leadingE, leadingC, leadingC]
  rcases lt_trichotomy s.val m with h | h | h
  · have h7 : s ≠ opposite 0 := fun h' => by rw [h', h0] at h; exact lt_irrefl _ h
    rw [if_neg h7, if_neg h7, if_pos (h6 h)]
    by_cases h8 : s = 0
    · subst h8
      rw [if_pos rfl, if_pos rfl, if_neg fun h => h.1 rfl, h1, h2, ht.zero, zero_add, toEnd_one ht,
        toEnd_zero, Matrix.map_neg _ (map_neg _), Twist.map_diff_gF]
      simp
      abel
    · rw [if_neg h8, if_neg h8, if_pos ⟨h8, h.le⟩,
        ht.eq_one (s := opposite s) (by rw [val_opposite_of_lt h]; omega), toEnd_eq ht (h5 h),
        Twist.mul_R']
      simp [Matrix.map_mul, Matrix.mul_assoc]
  · obtain rfl : s = opposite 0 := ZMod.val_injective _ (h.trans h0.symm)
    rw [if_pos rfl, if_pos rfl, if_neg h3, if_pos ⟨h3, h.le⟩, if_neg (h4 h.ge), opposite_add_one,
      opposite_opposite, h1, h2, ht.zero, zero_add, toEnd_one ht, toEnd_zero, Twist.map_diff_gE]
    simp
    abel
  · have h6 := val_opposite_of_le h.le
    have h7 := ZMod.val_lt s
    have h8 : opposite s ≠ -1 := fun h' => by rw [h', val_neg_one] at h6; omega
    have h9 : s ≠ opposite 0 := fun h' => by rw [h', h0] at h; exact lt_irrefl _ h
    have h10 : s ≠ 0 := fun h' => by rw [h', ZMod.val_zero] at h; omega
    rw [if_neg h9, if_neg h9, if_neg h10, if_neg h10, if_neg fun h' => h'.2.not_gt h,
      if_neg (h4 h.le), opposite_add_one, ht.eq_one (s := s) (by omega), toEnd_eq ht h8,
        Twist.mul_L]
    simp [Matrix.map_mul, Matrix.mul_assoc]

/-- The map to the algebra of the closure, with corrections `γ` and `ω` in the short chords. -/
def closureMap (t : ZMod (2 * m) → Twist R (Fin n))
    (γ ω : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    FreeAlgebra R (SlicedChord n m) →ₐ[R] Alg R (Fin n) :=
  FreeAlgebra.lift R fun
    | .a s p => short t (FreeAlgebra.ι R (.a s p))
    | .b s p => short t (FreeAlgebra.ι R (.b s p))
    | .c s i j => leadingC t s i j + short t (γ s i j)
    | .e s i j => leadingE R s i j + short t (ω s i j)

section

variable {γ ω : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}

theorem closureMap_a (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    closureMap t γ ω (FreeAlgebra.ι R (.a s p)) = short t (FreeAlgebra.ι R (.a s p)) :=
  FreeAlgebra.lift_ι_apply ..

theorem closureMap_b (s : ZMod (2 * m)) (p : OffDiag (Fin n)) :
    closureMap t γ ω (FreeAlgebra.ι R (.b s p)) = short t (FreeAlgebra.ι R (.b s p)) :=
  FreeAlgebra.lift_ι_apply ..

theorem closureMap_c (s : ZMod (2 * m)) (i j : Fin n) :
    closureMap t γ ω (FreeAlgebra.ι R (.c s i j)) = leadingC t s i j + short t (γ s i j) :=
  FreeAlgebra.lift_ι_apply ..

theorem closureMap_e (s : ZMod (2 * m)) (i j : Fin n) :
    closureMap t γ ω (FreeAlgebra.ι R (.e s i j)) = leadingE R s i j + short t (ω s i j) :=
  FreeAlgebra.lift_ι_apply ..

theorem closureMap_of_mem {s : ZMod (2 * m)} {l : ℕ} {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ arc R s l) : closureMap t γ ω x = short t x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, -, p, rfl⟩ | ⟨k, -, p, rfl⟩
    · exact closureMap_a _ _
    · exact closureMap_b _ _
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | mul x y _ _ hx hy => simp only [map_mul, hx, hy]

theorem closureMap_cords (s : ZMod (2 * m)) (x : CordAlg R (Fin n)) :
    closureMap t γ ω (cords R s x) = incl ((toEnd t s).φ x) := by
  have h := cords_mem_arc (s := s) (l := 0) le_rfl x
  rw [Nat.cast_zero, add_zero] at h
  rw [closureMap_of_mem h, short_cords]

theorem map_closureMap_moved (s : ZMod (2 * m)) :
    (moved t s (longChords R (s + 1))).map (closureMap t γ ω) =
      ((t (opposite s)).L.map (toEnd t (opposite s + 1)).φ).map incl * leadingC t (s + 1) *
        ((t s).R'.map (toEnd t (s + 1)).φ).map incl + (moved t s (γ (s + 1))).map (short t) := by
  have h1 : (longChords R (s + 1)).map (closureMap t γ ω) =
      leadingC t (s + 1) + (γ (s + 1)).map (short t) := by
    ext i j
    exact closureMap_c _ _ _
  have h2 (σ : ZMod (2 * m)) (M : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
      (M.map (cords R σ)).map (closureMap t γ ω) = (M.map (toEnd t σ).φ).map incl := by
    ext i j
    exact closureMap_cords _ _
  rw [map_short_moved, moved, Matrix.map_mul, Matrix.map_mul, h1, h2, h2, mul_add, add_mul]

end

/-- **The map to the algebra of the closure.** -/
theorem IsAnnular.exists_closureMap (hm : 3 < m)
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsAnnular t d X Y ξ η) (ht : IsConstantHalf t) (hw : (steps t 0 m).IsValid w)
    (hX : (X (opposite 0)).map (collapse R) = -w.mH) (hY : (Y 0).map (collapse R) = w.mA) :
    ∃ γ ω : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)),
      (∀ s, MatHomog SlicedChord.degree 1 (γ s)) ∧ (∀ s, MatHomog SlicedChord.degree 2 (ω s)) ∧
      ∀ x, closureMap t γ ω (d x) =
        (steps t 0 m).diff w (closureMap t γ ω (FreeAlgebra.ι R x)) := by
  have : NeZero m := ⟨by omega⟩
  have h1 (s : ZMod (2 * m)) : s + (opposite (opposite 0) - 1) = s - 1 := by
    rw [opposite_opposite]
    ring
  have h2 (s : ZMod (2 * m)) : s + (opposite 0 - 1) = opposite s - 1 := by
    rw [opposite, opposite]
    ring
  obtain ⟨γ₁, ω₁, hγ₁, hω₁, h3, h4⟩ := exists_half hm ht h.isUnit h.isSemifree h.b (.inr rfl)
    (M := -w.mH) (α := fun i j => -w.β i j) (δ := -w.γ) (by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Weight.mH]
      · simp [Weight.mH, weighted_ne _ _ _ hij])
    (by rw [Matrix.map_neg _ (map_neg _), hw.mapH, mul_neg, neg_mul])
    (fun s i j => by rw [h1]; exact h.X_mem s i j) h.X_homog
    (fun s i j => by rw [h1]; exact h.ξ_mem s i j) h.ξ_homog h.flat_X hX w
  obtain ⟨γ₂, ω₂, hγ₂, hω₂, h5, h6⟩ := exists_half hm ht h.isUnit h.isSemifree h.b (.inl rfl)
    (M := w.mA) rfl hw.mapA
    (fun s i j => by rw [h2]; exact h.Y_mem s i j) h.Y_homog
    (fun s i j => by rw [h2]; exact h.η_mem s i j) h.η_homog h.flat_Y hY w
  refine ⟨γ₁ + γ₂, ω₁ + ω₂, fun s => (hγ₁ s).add (hγ₂ s), fun s => (hω₁ s).add (hω₂ s), fun x => ?_⟩
  rcases x with ⟨s, p⟩ | ⟨s, p⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · rw [h.isSemifree.eq_zero _ rfl, map_zero, closureMap_a, short_a, Twist.diff_incl]
  · have h7 := short_signedDer ht w h.isSemifree h.b (x := FreeAlgebra.ι R (.b s p)) (s := s)
      (l := 1)
      (Algebra.subset_adjoin (.inr ⟨0, one_pos, p, by rw [Nat.cast_zero, add_zero]⟩))
    rw [signedDer_ι, h.b, map_sub, short_cords] at h7
    rw [h.b, closureMap_b, ← h7, map_sub, closureMap_a, closureMap_cords]
  · have h7 : short t (X s i j) = _ := congrFun (congrFun (h3 s) i) j
    have h8 : short t (Y s i j) = _ := congrFun (congrFun (h5 s) i) j
    have h9 : (steps t 0 m).diff w (leadingC t s i j) = _ :=
      congrFun (congrFun (map_diff_leadingC (w := w) s) i) j
    rw [h.c, map_add, closureMap_of_mem (h.X_mem s i j), closureMap_of_mem (h.Y_mem s i j), h7, h8,
      closureMap_c, map_add, h9]
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.map_apply, map_add]
    abel
  · have h7 : closureMap t (γ₁ + γ₂) (ω₁ + ω₂) (moved t s (longChords R (s + 1)) i j) = _ :=
      congrFun (congrFun (map_closureMap_moved s) i) j
    have h8 := congrFun (congrFun (h4 s) i) j
    have h9 := congrFun (congrFun (h6 s) i) j
    have h10 : (steps t 0 m).diff w (leadingE R s i j) = _ :=
      congrFun (congrFun (map_diff_leadingE (w := w) ht s) i) j
    rw [h.e, map_add, map_add, map_sub, closureMap_of_mem (h.ξ_mem s i j),
      closureMap_of_mem (h.η_mem s i j), h7, closureMap_c, closureMap_e, map_add, h10]
    have h11 : (-weighted (fun i j => -w.β i j) 0 fun p => FreeAlgebra.ι R (Gen.b p)) = w.gBH := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [Weight.gBH]
      · simp [Weight.gBH, weighted_ne _ _ _ hij]
    rw [h11] at h8
    simp only [Pi.add_apply, moved_add, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply,
      map_add] at h8 h9 ⊢
    change _ = _ + (if s = 0 then -w.gB else 0 : Matrix (Fin n) (Fin n) (Alg R (Fin n))) i j at h9
    linear_combination (norm := abel) h8 + h9

end KnotContact.Thin
