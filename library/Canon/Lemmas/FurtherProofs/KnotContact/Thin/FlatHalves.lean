/-
Flat half turns of a thin knot are determined by those at one slice.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Arcs

/-!
# Flat half turns

The discs over one half of the circle of a thin knot are words in the short chords of an open arc,
one for each slice, and they are flat: when the half moves on by one slice, they change by the
passages at its ends, up to boundaries.  So their values are zero at all slices once they are so at
one, and then all of them are boundaries, in a flat way.

## Main results

* `KnotContact.Thin.exists_flat_eq`
-/

noncomputable section

namespace KnotContact.Thin

open NgDGA Windows

variable {R : Type*} [CommRing R] {n m : ℕ} {t : ZMod (2 * m) → Twist R (Fin n)}
  {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} {s : ZMod (2 * m)} {l : ℕ}
  {x : FreeAlgebra R (SlicedChord n m)}

/-- The passage through one more step at the end. -/
theorem steps_succ' (t : ZMod (2 * m) → Twist R (Fin n)) (s : ZMod (2 * m)) (l : ℕ) :
    steps t s (l + 1) = t (s + (l : ZMod (2 * m))) * steps t s l := by
  induction l generalizing s with
  | zero => simp [steps]
  | succ l ih =>
    rw [steps, ih, steps, mul_assoc, Nat.cast_succ, add_assoc, add_comm (1 : ZMod (2 * m))]

/-- The arc of `l` steps that begins after `k` steps lies in each arc that ends later. -/
theorem arc_le {k l' : ℕ} (h : k + l ≤ l') :
    (arc R (s + (k : ZMod (2 * m))) l : Subalgebra R (FreeAlgebra R (SlicedChord n m))) ≤
      arc R s l' := by
  refine Algebra.adjoin_le ?_
  rintro _ (⟨j, hj, p, rfl⟩ | ⟨j, hj, p, rfl⟩)
  · exact Algebra.subset_adjoin (.inl ⟨k + j, by omega, p, by rw [Nat.cast_add, add_assoc]⟩)
  · exact Algebra.subset_adjoin (.inr ⟨k + j, by omega, p, by rw [Nat.cast_add, add_assoc]⟩)

/-- The value of one cord. -/
theorem endValue_ι_a (hl : l < 2 * m) {k : ℕ} (hk : k ≤ l) (p : OffDiag (Fin n)) :
    endValue t s l (FreeAlgebra.ι R (.a (s + (k : ZMod (2 * m))) p)) =
      (steps t (s + (k : ZMod (2 * m))) (l - k)).φ (FreeAlgebra.ι R p) := by
  simpa [cords] using endValue_cords (t := t) (s := s) hl hk (FreeAlgebra.ι R p)

/-- The value of a word after one step more. -/
theorem endValue_succ (hl : l + 1 < 2 * m) (hx : x ∈ arc R s l) :
    endValue t s (l + 1) x = (t (s + (l : ZMod (2 * m)))).φ (endValue t s l x) := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · rw [endValue_ι_a hl (by omega), endValue_ι_a (by omega) hk, Nat.succ_sub hk,
        steps_succ', Twist.mul_φ]
      simp [add_assoc, ← Nat.cast_add, Nat.add_sub_cancel' hk]
    · simp [endValue]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- The value of a word of the arc that begins one step later. -/
theorem endValue_add_one (hl : l + 1 < 2 * m) (hx : x ∈ arc R (s + 1) l) :
    endValue t s (l + 1) x = endValue t (s + 1) l x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨k, hk, p, rfl⟩ | ⟨k, hk, p, rfl⟩
    · have h := endValue_ι_a (t := t) (s := s) hl (k := k + 1) (by omega) p
      rw [Nat.cast_succ, add_comm (k : ZMod (2 * m)), ← add_assoc, Nat.add_sub_add_right] at h
      rw [h, endValue_ι_a (by omega) hk]
    · simp [endValue]
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | mul x y _ _ hx hy => simp [hx, hy]

/-- The differential of a word moved to the slice before. -/
theorem moved_map_signedDer (ha : ∀ s p, d (.a s p) = 0)
    (M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))) :
    (moved t s M).map (signedDer SlicedChord.degree d) =
      moved t s (M.map (signedDer SlicedChord.degree d)) := by
  ext i j
  simp [moved, Matrix.mul_apply, Finset.sum_mul, signedDer_mul, signedDer_cords ha,
    parity_of_mem_homog (cords_mem_homog _ _), map_sum]

/-- The entries of a word moved to the slice before lie in each algebra that contains those of the
word and the cords on both sides. -/
theorem moved_mem {S : Subalgebra R (FreeAlgebra R (SlicedChord n m))}
    (h : ∀ x, cords R (s + 1) x ∈ S) (h' : ∀ x, cords R (opposite s + 1) x ∈ S)
    {M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))} (hM : ∀ i j, M i j ∈ S)
    (i j : Fin n) : moved t s M i j ∈ S := by
  simp only [moved, Matrix.mul_apply]
  exact sum_mem fun k _ => mul_mem (sum_mem fun l _ => mul_mem (h' _) (hM l k)) (h _)

/-- Moving a word to the slice before keeps its degree. -/
theorem matHomog_moved {k : ℕ} {M : Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hM : MatHomog SlicedChord.degree k M) : MatHomog SlicedChord.degree k (moved t s M) := by
  have h (s) (L : Matrix (Fin n) (Fin n) (CordAlg R (Fin n))) :
      MatHomog SlicedChord.degree 0 (L.map (cords R (m := m) s)) := fun i j =>
    cords_mem_homog s (L i j)
  rw [moved]
  simpa using ((h _ _).mul hM).mul (h _ _)

/-- **Flat half turns are determined by those at one slice.**  Half turns `Z` over arcs that move
with the slices are flat up to the boundaries of `ζ`.  If their value is zero at one slice, then
they are boundaries of some `γ` at all slices, and these change by `ζ` up to boundaries of some
`ω`. -/
theorem exists_flat_eq (hm : 3 < m) {t : ZMod (2 * m) → Twist R (Fin n)}
    {d : SlicedChord n m → FreeAlgebra R (SlicedChord n m)} (hd : IsSemifree SlicedChord.degree d)
    (ht : ∀ s, IsUnit (t s))
    (hb : ∀ s p, d (.b s p) =
      FreeAlgebra.ι R (.a s p) - cords R (s + 1) ((t s).φ (FreeAlgebra.ι R p)))
    {o : ZMod (2 * m)} (ho : o = -1 ∨ o = opposite 0 - 1)
    {Z ζ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m))}
    (hZ : ∀ s i j, Z s i j ∈ arc R (s + o) (m + 2)) (hZ' : ∀ s, MatHomog SlicedChord.degree 0 (Z s))
    (hζ : ∀ s i j, ζ s i j ∈ arc R (s + o) (m + 3)) (hζ' : ∀ s, MatHomog SlicedChord.degree 1 (ζ s))
    (hflat : ∀ s, Z s - moved t s (Z (s + 1)) + (ζ s).map (signedDer SlicedChord.degree d) = 0)
    {s₀ : ZMod (2 * m)} (h₀ : ∀ i j, endValue t (s₀ + o) (m + 2) (Z s₀ i j) = 0) :
    ∃ γ ω : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)),
      (∀ s i j, γ s i j ∈ arc R (s + o) (m + 2)) ∧ (∀ s, MatHomog SlicedChord.degree 1 (γ s)) ∧
      (∀ s i j, ω s i j ∈ arc R (s + o) (m + 3)) ∧ (∀ s, MatHomog SlicedChord.degree 2 (ω s)) ∧
      (∀ s, (γ s).map (signedDer SlicedChord.degree d) = Z s) ∧
      ∀ s, (ω s).map (signedDer SlicedChord.degree d) = γ s - moved t s (γ (s + 1)) + ζ s := by
  have ha : ∀ s p, d (.a s p) = 0 := fun s p => hd.eq_zero _ rfl
  have : NeZero (2 * m) := ⟨by omega⟩
  have hm2 : (m : ZMod (2 * m)) + m = 0 := by
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  have key : ∀ {s σ : ZMod (2 * m)} {k : ℕ}, k ≤ m + 3 → σ = s + o + k →
      ∀ x : CordAlg R (Fin n), cords R σ x ∈ arc R (s + o) (m + 3) := fun hk h x => by
    rw [h]; exact cords_mem_arc hk x
  have h₁ : ∀ s (x : CordAlg R (Fin n)), cords R (s + 1) x ∈ arc R (s + o) (m + 3) := fun s => by
    rcases ho with rfl | rfl
    · exact key (k := 2) (by omega) (by push_cast; ring)
    · exact key (k := m + 2) (by omega) (by
        rw [opposite]; push_cast; linear_combination -hm2)
  have h₂ : ∀ s (x : CordAlg R (Fin n)), cords R (opposite s + 1) x ∈ arc R (s + o) (m + 3) :=
      fun s => by
    rcases ho with rfl | rfl
    · exact key (k := m + 2) (by omega) (by rw [opposite]; push_cast; ring)
    · exact key (k := 2) (by omega) (by rw [opposite, opposite]; push_cast; ring)
  have h₃ : ∀ s {x : FreeAlgebra R (SlicedChord n m)}, x ∈ arc R (s + o) (m + 2) →
      x ∈ arc R (s + o) (m + 3) := fun s x hx =>
    arc_le (s := s + o) (l := m + 2) (k := 0) (by omega) (by simpa using hx)
  have h₄ : ∀ s {x : FreeAlgebra R (SlicedChord n m)}, x ∈ arc R (s + 1 + o) (m + 2) →
      x ∈ arc R (s + o) (m + 3) := fun s x hx =>
    arc_le (s := s + o) (l := m + 2) (k := 1) (by omega) (by simpa [add_right_comm] using hx)
  have hφ : ∀ s, Function.Injective (t s).φ := fun s => by
    obtain ⟨u, hu⟩ := ht s
    have h : ((↑u⁻¹ : Twist R (Fin n)) * t s).φ = AlgHom.id R _ := by
      rw [← hu, Units.inv_mul, Twist.one_φ]
    exact Function.LeftInverse.injective (g := (↑u⁻¹ : Twist R (Fin n)).φ) (DFunLike.congr_fun h)
  have step : ∀ s, (∀ i j, endValue t (s + 1 + o) (m + 2) (Z (s + 1) i j) = 0) →
      ∀ i j, endValue t (s + o) (m + 2) (Z s i j) = 0 := fun s ih i j => by
    have h (k l) : endValue t (s + o) (m + 3) (Z (s + 1) k l) = 0 := by
      rw [endValue_add_one (by omega) (by rw [add_right_comm]; exact hZ (s + 1) k l),
        add_right_comm, ih]
    have h' := congrArg (endValue t (s + o) (m + 3)) (congrFun (congrFun (hflat s) i) j)
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, map_add, map_sub,
      endValue_signedDer ha hb (show m + 3 < 2 * m by omega) (hζ s i j), moved, Matrix.mul_apply,
      map_sum, map_mul, h, mul_zero, zero_mul, Finset.sum_const_zero, sub_zero, add_zero,
      Matrix.zero_apply, map_zero] at h'
    rw [endValue_succ (by omega) (hZ s i j)] at h'
    exact (map_eq_zero_iff _ (hφ _)).1 h'
  have hV : ∀ s i j, endValue t (s + o) (m + 2) (Z s i j) = 0 := fun s => by
    have h : ∀ k : ℕ, ∀ i j, endValue t (s₀ - k + o) (m + 2) (Z (s₀ - k) i j) = 0 := fun k => by
      induction k with
      | zero => simpa using h₀
      | succ k ih =>
        refine step _ ?_
        rwa [show s₀ - ((k + 1 : ℕ) : ZMod (2 * m)) + 1 = s₀ - k by push_cast; ring]
    simpa using h (s₀ - s).val
  choose γ hγ hdγ hγ' using fun s i j => exists_signedDer_eq ha hb (show m + 2 < 2 * m by omega)
    (hZ s i j) (signedDer_eq_zero_of_mem_homog_zero hd.eq_zero (hZ' s i j)) (hV s i j)
  let Γ : ZMod (2 * m) → Matrix (Fin n) (Fin n) (FreeAlgebra R (SlicedChord n m)) := γ
  have hΓ : ∀ s, MatHomog SlicedChord.degree 1 (Γ s) := fun s i j => hγ' s i j 0 (hZ' s i j)
  have hdΓ : ∀ s, (Γ s).map (signedDer SlicedChord.degree d) = Z s := fun s =>
    Matrix.ext (hdγ s)
  have hx : ∀ s i j, (Γ s - moved t s (Γ (s + 1)) + ζ s) i j ∈ arc R (s + o) (m + 3) := fun s i j =>
    add_mem (sub_mem (h₃ s (hγ s i j))
      (moved_mem (h₁ s) (h₂ s) (fun i j => h₄ s (hγ (s + 1) i j)) i j)) (hζ s i j)
  have hx' : ∀ s, MatHomog SlicedChord.degree 1 (Γ s - moved t s (Γ (s + 1)) + ζ s) := fun s =>
    ((hΓ s).sub (matHomog_moved (hΓ (s + 1)))).add (hζ' s)
  have hdx : ∀ s, (Γ s - moved t s (Γ (s + 1)) + ζ s).map (signedDer SlicedChord.degree d) = 0 :=
    fun s => by
      rw [Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _), moved_map_signedDer ha, hdΓ,
        hdΓ, hflat]
  choose ω hω hdω hω' using fun s i j => exists_signedDer_eq ha hb (show m + 3 < 2 * m by omega)
    (hx s i j) (congrFun (congrFun (hdx s) i) j) (endValue_eq_zero one_ne_zero (hx' s i j))
  exact ⟨Γ, ω, hγ, hΓ, hω, fun s i j => hω' s i j 1 (hx' s i j), hdΓ, fun s => Matrix.ext (hdω s)⟩

end KnotContact.Thin
