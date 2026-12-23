/-
Flat half turns over the rest are invariant under the passage through the word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatHalves

/-!
# Half turns over the half at rest

Over one half of the circle the strands of a thin knot rest, over the other one they follow a braid
word.  The half turns over the half at rest have a value in the cords of one slice.  When the half
circle moves around once, flatness gives the value again, changed by the passage through the word.

## Main results

* `KnotContact.Thin.IsAnnular.isValid`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {n m : ℕ} {R : Type*} [CommRing R] {t : ZMod (2 * m) → Twist R (Fin n)}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)}

/-- Steps that change nothing. -/
private theorem steps_eq_one {s : ZMod (2 * m)} {l : ℕ}
    (h : ∀ k < l, t (s + (k : ZMod (2 * m))) = 1) : steps t s l = 1 := by
  induction l with
  | zero => rfl
  | succ l ih => rw [steps_succ', h l l.lt_succ_self, one_mul, ih fun k hk => h k (by omega)]

/-- The value of a word of an arc in which nothing changes. -/
private theorem endValue_eq_collapse {s : ZMod (2 * m)} {l : ℕ} (hl : l < 2 * m)
    (h : ∀ k < l, t (s + (k : ZMod (2 * m))) = 1) {x : FreeAlgebra R (SlicedChord n m)}
    (hx : x ∈ arc R s l) : endValue t s l x = collapse R x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [endValue_ι_a hl hk, steps_eq_one fun i hi => ?_]
      · simp [collapse]
      · rw [add_assoc, ← Nat.cast_add]
        exact h _ (by omega)
    · simp [endValue, collapse]
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The values of a flat half turn, and of the one a step later. -/
private theorem endValue_flat (hm : 3 < m) (hd : IsSemifree SlicedChord.degree d)
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {s o : ZMod (2 * m)} {M N ζ : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hM : ∀ i j, M i j ∈ arc R o (m + 2)) (hN : ∀ i j, N i j ∈ arc R (o + 1) (m + 2))
    (hζ : ∀ i j, ζ i j ∈ arc R o (m + 3))
    (hflat : M - moved t s N + ζ.map (signedDer SlicedChord.degree d) = 0) {k l : ℕ}
    (hk : k ≤ m + 3) (hk' : opposite s + 1 = o + k) (hl : l ≤ m + 3) (hl' : s + 1 = o + l)
    {e : ZMod (2 * m)} (he : o + ((m + 2 : ℕ) : ZMod (2 * m)) = e) :
    (M.map (endValue t o (m + 2))).map (t e).φ =
      (t (opposite s)).L.map (steps t (opposite s + 1) (m + 3 - k)).φ *
        N.map (endValue t (o + 1) (m + 2)) * (t s).R'.map (steps t (s + 1) (m + 3 - l)).φ := by
  ext i j
  have h := congrArg (endValue t o (m + 3)) (congrFun (congrFun hflat i) j)
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, map_add, map_sub,
    endValue_signedDer (fun s p => hd.eq_zero _ rfl) hb (by omega) (hζ i j), add_zero,
    endValue_succ (by omega) (hM i j), he, Matrix.zero_apply, map_zero, sub_eq_zero] at h
  rw [Matrix.map_apply, Matrix.map_apply, h, moved, hk', hl']
  simp only [Matrix.mul_apply, map_sum, map_mul, Matrix.map_apply,
    endValue_cords (t := t) (show m + 3 < 2 * m by omega) hk,
    endValue_cords (t := t) (show m + 3 < 2 * m by omega) hl,
    endValue_add_one (t := t) (show m + 2 + 1 < 2 * m by omega) (hN _ _)]

/-- **The half turns over the half at rest are invariant under the passage through the other
one.** -/
theorem IsAnnular.isValid
    {X Y ξ η : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (h : IsAnnular t d X Y ξ η) (ht : IsConstantHalf t) (hm : 3 < m) {w : Weight R (Fin n)}
    (hX : (X m).map (collapse R) = -w.mH) (hY : (Y 0).map (collapse R) = w.mA) :
    (steps t 0 m).IsValid w := by
  have hm2 : (m : ZMod (2 * m)) + m = 0 := by rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have h0 : t 0 = 1 := by simpa using ht (2 * m) (by omega) le_rfl
  have h1 : t m = 1 := ht m (by omega) (by omega)
  have h2 : steps t 1 m = steps t 0 m := by
    have := steps_succ' t 0 m
    rwa [steps, h0, mul_one, zero_add, zero_add, h1, one_mul] at this
  have h3 : steps t 0 (m + 1) = steps t 0 m := by rw [steps_succ', zero_add, h1, one_mul]
  have h4 : steps t m (m + 1) = 1 := steps_eq_one fun k hk => by
    rw [← Nat.cast_add]
    exact ht _ (by omega) (by omega)
  have h5 (k : ℕ) (hk : k < m) : steps t k (m + 1) = steps t (k + 1) (m + 1) * t k := by
    have := steps_succ' t k (m + 1)
    rwa [← Nat.cast_add, ht (k + (m + 1)) (by omega) (by omega), one_mul, steps, eq_comm] at this
  -- the values of the half turns at the slices after their ends
  obtain ⟨V, hV⟩ : ∃ V, V = fun s => (X s).map (endValue t (s - 1) (m + 2)) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = fun s => (Y s).map (endValue t (opposite s - 1) (m + 2)) := ⟨_, rfl⟩
  have value_X (s : ZMod (2 * m)) : (V s).map (t (s + m + 1)).φ =
      (t (s + m)).L.map (t (s + m + 1)).φ * V (s + 1) *
        (t s).R'.map (steps t (s + 1) (m + 1)).φ := by
    have := endValue_flat hm h.isSemifree h.b (h.X_mem s) (by simpa using h.X_mem (s + 1))
      (h.ξ_mem s) (h.flat_X s) (k := m + 2) (by omega) (by rw [opposite]; push_cast; ring)
      (l := 2) (by omega) (by push_cast; ring) (e := s + m + 1) (by push_cast; ring)
    simpa [hV, opposite, steps] using this
  have value_Y (s : ZMod (2 * m)) : (W s).map (t (s + 1)).φ =
      (t (s + m)).L.map (steps t (s + m + 1) (m + 1)).φ * W (s + 1) *
        (t s).R'.map (t (s + 1)).φ := by
    have := endValue_flat hm h.isSemifree h.b (h.Y_mem s)
      (by simpa [opposite, add_right_comm] using h.Y_mem (s + 1)) (h.η_mem s)
      (h.flat_Y s) (k := 2) (by omega) (by push_cast; ring) (l := m + 2) (by omega)
      (by rw [opposite]; push_cast; linear_combination - hm2) (e := s + 1)
      (by rw [opposite]; push_cast; linear_combination hm2)
    simpa [hW, opposite, steps, add_right_comm] using this
  -- first one end of the half circle passes through the word, then the other one
  have h6 (k : ℕ) (hk : k ≤ m) : t (m + k) = 1 := by
    rw [← Nat.cast_add]
    exact ht _ (by omega) (by omega)
  have h7 (k : ZMod (2 * m)) : m + k + m = k := by linear_combination hm2
  have hX₁ {k : ℕ} (hk : k ≤ m) : V k = V m * (steps t k (m + 1)).R' := by
    induction hk using Nat.decreasingInduction with
    | self => rw [h4, Twist.one_R', mul_one]
    | of_succ k hk ih =>
      have := value_X k
      rw [add_comm (k : ZMod (2 * m)), h6 k hk.le, add_assoc, ← Nat.cast_succ, h6 _ hk, ih] at this
      rw [h5 k hk, Twist.mul_R', ← mul_assoc]
      simpa using this
  have hX₂ {k : ℕ} (hk : k ≤ m) :
      (V m).map (steps t 1 k).φ = (steps t 0 k).L.map (t k).φ * V (m + k) := by
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      have := value_X (m + k)
      rw [h6 k (by omega), h7] at this
      rw [steps_succ', steps_succ', Twist.mul_φ, AlgHom.coe_comp, ← Matrix.map_map, ih (by omega),
        add_comm 1, Matrix.map_mul, this, Twist.mul_L, Matrix.map_mul]
      simp [Matrix.mul_assoc, add_assoc]
  have hY₁ {k : ℕ} (hk : k ≤ m) : W (m + k) = (steps t k (m + 1)).L * W 0 := by
    induction hk using Nat.decreasingInduction with
    | self => rw [h4, Twist.one_L, one_mul, hm2]
    | of_succ k hk ih =>
      have := value_Y (m + k)
      rw [h7, h6 k hk.le, add_assoc, ← Nat.cast_succ, h6 _ hk, ih] at this
      rw [h5 k hk, Twist.mul_L, mul_assoc]
      simpa using this
  have hY₂ {k : ℕ} (hk : k ≤ m) :
      (W 0).map (steps t 1 k).φ = W k * (steps t 0 k).R'.map (t k).φ := by
    induction k with
    | zero => simp [steps]
    | succ k ih =>
      have := value_Y k
      rw [add_comm (k : ZMod (2 * m)) m, h6 k (by omega)] at this
      rw [steps_succ', steps_succ', Twist.mul_φ, AlgHom.coe_comp, ← Matrix.map_map, ih (by omega),
        add_comm 1, Matrix.map_mul, this, Twist.mul_R', Matrix.map_mul]
      simp [Matrix.mul_assoc]
  -- the values over the half at rest are the given ones
  have h8 (k : ℕ) (hk : k < m + 2) : t (m - 1 + k) = 1 := by
    have := ht (m - 1 + k) (by omega) (by omega)
    rwa [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at this
  have hVm : V m = -w.mH := by
    rw [← hX, hV]
    ext i j
    exact endValue_eq_collapse (by omega) h8 (h.X_mem m i j)
  have hW0 : W 0 = w.mA := by
    rw [← hY, hW]
    ext i j
    exact endValue_eq_collapse (by omega) (by simpa [opposite] using h8) (h.Y_mem 0 i j)
  have hX₀ := hX₁ m.zero_le
  have hX₃ := hX₂ le_rfl
  have hY₀ := hY₁ m.zero_le
  have hY₃ := hY₂ le_rfl
  rw [Nat.cast_zero, h3] at hX₀ hY₀
  rw [h2, h1] at hX₃ hY₃
  rw [hm2, hX₀, hVm] at hX₃
  rw [add_zero] at hY₀
  rw [hY₀, hW0] at hY₃
  constructor
  · simpa using hY₃
  · rw [Matrix.map_neg _ (map_neg _)] at hX₃
    simpa [mul_assoc] using hX₃

end KnotContact.Thin
