/-
The minors of frames and the positive triples and rows of flags used in proofs, compared with the
official ones.
-/
import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Canon.Lemmas.Links2.AffineFlags.Configuration
import Canon.Published2.AffineFlags

/-!
# Minors and positivity of frames in proofs

The proofs of the positivity of transport matrices give a frame by a matrix, whose columns are its
vectors.  Here the minors of four frames, the positive triples and the positive rows of frames of
these proofs are compared with the official notions.

## Main results

* `Published2.Links.AffineFlags.quadMinor_eq`: the minors of four frames.
* `Published2.Links.AffineFlags.isPositivePart_iff`: the sets of positive elements.
* `Published2.Links.AffineFlags.isPosTriple_iff`: the positive triples.
* `Published2.Links.AffineFlags.isPosWindow_iff`: the positive rows.
-/

open FockGoncharov HigherTeichmuller Matrix
open Published2.AffineFlags (wedgeMinor_eq_rowsDet exists_chart_iff pair_mem_of_triple IsSemifield
  IsPositiveTriple IsPositiveConfiguration)

namespace Published2.Links.AffineFlags

variable {K : Type*} [Field K] {m : ℕ}

/-- The minor `FockGoncharov.quadMinor` of four matrices agrees with the official function of four
affine flags, `Published2.AffineFlags.quadMinor`, of the columns of the matrices, for all indices
with the sum `m`. -/
theorem quadMinor_eq (A B C D : Matrix (Fin m) (Fin m) K) {a b c d : ℕ} (h : a + b + c + d = m) :
    FockGoncharov.quadMinor A B C D a b c d =
      Published2.AffineFlags.quadMinor Aᵀ Bᵀ Cᵀ Dᵀ a b c d := by
  refine Eq.trans ?_ (wedgeMinor_eq_rowsDet ![Aᵀ, Bᵀ, Cᵀ, Dᵀ] ![a, b, c, d]
    (by simpa [Fin.sum_univ_four] using h)).symm
  simp [List.ofFn_succ, Fin.succ, FockGoncharov.quadMinor]
  rfl

/-- The minor of three matrices is the official coordinate of the three affine flags. -/
private theorem frameMinor_eq (A B C : Matrix (Fin m) (Fin m) K) {a b c : ℕ} (h : a + b + c = m) :
    frameMinor ![A, B, C] a b c = wedgeMinor ![Aᵀ, Bᵀ, Cᵀ] ![a, b, c] := by
  rw [wedgeMinor_eq_rowsDet _ _ (by simpa [Fin.sum_univ_three] using h)]
  simp [List.ofFn_succ, Fin.succ, frameMinor]
  rfl

/-- The sets of positive elements of these proofs are the semifields in the field. -/
theorem isPositivePart_iff {P : Set K} : IsPositivePart P ↔ IsSemifield P :=
  ⟨fun h => ⟨h.one_mem, h.zero_notMem, fun _ hx _ hy => ⟨h.add_mem hx hy, h.mul_mem hx hy⟩,
    fun _ hx => h.inv_mem hx⟩,
    fun h => ⟨h.1, h.2.1, fun hx hy => (h.2.2.1 _ hx _ hy).1, fun hx hy => (h.2.2.1 _ hx _ hy).2,
      fun hx => h.2.2.2 _ hx⟩⟩

/-- Three matrices are a positive triple in the sense of `FockGoncharov.IsPosTriple` exactly when
the affine flags of their columns are one in the official sense of
`Published2.AffineFlags.IsPositiveTriple`, for every semifield `P` and every scalar `ε`. -/
theorem isPosTriple_iff {P : Set K} (hP : IsSemifield P) (ε : K)
    (A B C : Matrix (Fin m) (Fin m) K) :
    IsPosTriple P ε A B C ↔ IsPositiveTriple hP ε Aᵀ Bᵀ Cᵀ :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun h => by
    rw [frameMinor_eq A B C h]

/-- The matrices between the places `u` and `w` of a sequence are a positive row in the sense of
`FockGoncharov.IsPosWindow` exactly when the affine flags of the columns of every three of them are
positive in the official sense of `Published2.AffineFlags.IsPositiveTriple`. -/
theorem isPosWindow_iff_isPositiveTriple {P : Set K} (hP : IsSemifield P) (ε : K)
    (g : ℕ → Matrix (Fin m) (Fin m) K) (u w : ℕ) :
    IsPosWindow P ε g u w ↔ ∀ i j k, u ≤ i → i < j → j < k → k ≤ w →
      IsPositiveTriple hP ε (g i)ᵀ (g j)ᵀ (g k)ᵀ := by
  simp only [IsPosWindow, isPosTriple_iff hP]

/-- The matrices between the places `u` and `w` of a sequence are a positive row in the sense of
`FockGoncharov.IsPosWindow` exactly when the affine flags of their columns are a positive
configuration in the official sense of `Published2.AffineFlags.IsPositiveConfiguration`, for all
places with at least one other place between them.  The official notion asks for positive
coordinates in one triangulation only. -/
theorem isPosWindow_iff {P : Set K} (hP : IsSemifield P) (ε : K)
    (g : ℕ → Matrix (Fin m) (Fin m) K) {u w : ℕ} (h : u + 2 ≤ w) :
    IsPosWindow P ε g u w ↔
      IsPositiveConfiguration hP ε fun i : Fin (w + 1 - u) => (g (u + i))ᵀ := by
  rw [isPosWindow_iff_isPositiveTriple hP]
  refine Iff.trans ⟨fun H => ?_, fun H i j k h1 h2 h3 h4 => ?_⟩
    (exists_chart_iff (isPositivePart_iff.2 hP) fun i : Fin (w + 1 - u) => (g (u + i))ᵀ).symm
  · have H : ∀ i j k : Fin (w + 1 - u), i < j → j < k →
        IsPositiveTriple hP ε (g (u + i))ᵀ (g (u + j))ᵀ (g (u + k))ᵀ := fun i j k hij hjk =>
      H _ _ _ (by omega) (by omega) (by omega) (by omega)
    exact ⟨fun i j hij a b hab => pair_mem_of_triple H (by omega) hij hab, H⟩
  · have := H.2 ⟨i - u, by omega⟩ ⟨j - u, by omega⟩ ⟨k - u, by omega⟩
      (by simp only [Fin.lt_def]; omega) (by simp only [Fin.lt_def]; omega)
    simp only [Nat.add_sub_cancel' h1, Nat.add_sub_cancel' (h1.trans h2.le),
      Nat.add_sub_cancel' (h1.trans (h2.trans h3).le)] at this
    exact this

end Published2.Links.AffineFlags
