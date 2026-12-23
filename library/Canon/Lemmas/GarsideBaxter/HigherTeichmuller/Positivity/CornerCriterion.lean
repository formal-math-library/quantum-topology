/-
Total positivity from non-negative minors and non-zero corner minors.
-/
import Canon.FockGoncharov.HigherTeichmuller.Positive
import Canon.Lemmas.GarsideBaxter.Anosov.IntervalMap
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangleMinors
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.UnipotentMinors

/-!
# The corner criterion for total positivity

An upper unitriangular matrix with non-negative minors whose minors on the first rows and last
columns do not vanish is totally positive.  By induction on the size, a solid minor that vanished
would make its right neighbour vanish, by the relation of Desnanot and Jacobi with one further
row, and so also its upper neighbour, by the reflection in the antidiagonal; in the end a corner
minor would vanish.

## Main results

* `GarsideBaxter.HigherTeichmuller.isTotallyPositiveUnipotent_of_corner`: the criterion.
-/

open Matrix FockGoncharov
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {m : ℕ}

/-- A vanishing solid minor above the diagonal makes its right neighbour vanish, if the smaller
solid minors are positive. -/
private theorem windowMinor_right_eq_zero {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsUpperTriangular)
    (hA1 : ∀ i, A i i = 1)
    (hnn : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      0 ≤ (A.submatrix r c).det)
    {n : ℕ} (hsmall : ∀ (a b : ℕ) (ha : a + n ≤ m) (hb : b + n ≤ m), a ≤ b →
      0 < windowMinor A (window n a ha) b hb)
    {a b : ℕ} (ha : a + (n + 1) ≤ m) (hab : a < b) (hb : b + (n + 2) ≤ m)
    (h0 : windowMinor A (window (n + 1) a ha) b (by omega) = 0) :
    windowMinor A (window (n + 1) a ha) (b + 1) (by omega) = 0 := by
  -- the rows of the minor and one more
  set R : ℕ → ℕ := fun p => if p ≤ n then a + p else b + n
  set M : ℕ → ℕ → ℝ := fun p s => entryArray A (R p) (b + s)
  have hblock : ∀ (i j c : ℕ) (r : Fin c → Fin m) (hj : b + j + c ≤ m),
      (∀ p : Fin c, (r p : ℕ) = R (i + p)) →
      blockMinor M i j c = windowMinor A r (b + j) hj := fun i j c r hj hr => by
    rw [blockMinor, windowMinor]
    congr 1
    ext p s
    have hp := (r p).isLt
    rw [hr] at hp
    simp only [M, of_apply, submatrix_apply, entryArray,
      dif_pos (show R (i + p) < m ∧ b + (j + s) < m by omega)]
    congr 1
    · exact Fin.ext (hr p).symm
    · exact Fin.ext (by simp [window]; omega)
  have hcond := blockMinor_condensation M 0 0 n
  set r : Fin (n + 2) → Fin m := Fin.snoc (window (n + 1) a ha) ⟨b + n, by omega⟩
  set r₁ : Fin (n + 1) → Fin m := Fin.snoc (window n (a + 1) (by omega)) ⟨b + n, by omega⟩
  have hrv : ∀ p, (r p : ℕ) = R p := fun p => by
    cases p using Fin.lastCases with
    | last => simp only [r, R, Fin.snoc_last, Fin.val_last]; rw [if_neg (by omega)]
    | cast p =>
      simp only [r, R, Fin.snoc_castSucc, Fin.val_castSucc, window]
      rw [if_pos (by omega)]
  have hr : StrictMono r := fun i j hij => by
    rw [Fin.lt_def, hrv, hrv]
    simp only [R]
    rw [Fin.lt_def] at hij
    split_ifs <;> omega
  rw [hblock 0 0 (n + 2) r (by omega) (fun p => by rw [hrv, Nat.zero_add]),
    hblock (0 + 1) (0 + 1) n (window n (a + 1) (by omega)) (by omega) (fun p => by
      simp only [R, window]; rw [if_pos (by omega)]; omega),
    hblock 0 0 (n + 1) (window (n + 1) a ha) (by omega) (fun p => by
      simp only [R, window]; rw [if_pos (by omega)]; omega),
    hblock 0 (0 + 1) (n + 1) (window (n + 1) a ha) (by omega) (fun p => by
      simp only [R, window]; rw [if_pos (by omega)]; omega),
    hblock (0 + 1) 0 (n + 1) r₁ (by omega) (fun p => by
      cases p using Fin.lastCases with
      | last => simp only [r₁, R, Fin.snoc_last, Fin.val_last]; rw [if_neg (by omega)]
      | cast p =>
        simp only [r₁, R, Fin.snoc_castSucc, Fin.val_castSucc, window]
        rw [if_pos (by omega)]
        omega)] at hcond
  simp only [Nat.add_zero, Nat.zero_add] at hcond
  rw [h0, zero_mul, zero_sub] at hcond
  -- the minor with the further row and the first columns
  have hpos : 0 < windowMinor A r₁ b (by omega) := by
    rw [windowMinor, det_submatrix_eq_mul_of_lt (s := n) (l := 1) hA r₁
      (window (n + 1) b (by omega))
      fun i j => by
        rw [Subsingleton.elim j 0, show Fin.natAdd n (0 : Fin 1) = Fin.last n from rfl]
        simp [r₁, window, Fin.lt_def]]
    refine mul_pos ?_ ?_
    · have e₁ : r₁ ∘ Fin.castAdd 1 = window n (a + 1) (by omega) :=
        funext fun i => Fin.snoc_castSucc (α := fun _ => Fin m) _ _ i
      have e₂ : window (n + 1) b (by omega) ∘ Fin.castAdd 1 =
          window n b (show b + n ≤ m by omega) := funext fun i => Fin.ext (by simp [window])
      rw [e₁, e₂]
      exact hsmall _ _ _ _ (by omega)
    · rw [det_fin_one, submatrix_apply, Function.comp_apply, Function.comp_apply,
        show Fin.natAdd n (0 : Fin 1) = Fin.last n from rfl,
        show window (n + 1) b (show b + (n + 1) ≤ m by omega) (Fin.last n) = ⟨b + n, by omega⟩ from
          Fin.ext (by simp [window])]
      simp [r₁, hA1]
  have hge := mul_nonneg (hnn (n + 2) r (window (n + 2) b hb) hr (strictMono_window hb))
    (hsmall (a + 1) (b + 1) (by omega) (by omega) (by omega)).le
  have hD := hnn (n + 1) (window (n + 1) a ha) (window (n + 1) (b + 1) (by omega))
    (strictMono_window ha) (strictMono_window _)
  simp only [windowMinor] at hcond hge hpos hD ⊢
  nlinarith

/-- The reflection in the antidiagonal moves a solid minor to a solid minor. -/
private theorem windowMinor_antiTranspose (A : Matrix (Fin m) (Fin m) ℝ) {k a b : ℕ}
    (ha : a + k ≤ m) (hb : b + k ≤ m) :
    windowMinor (A.submatrix Fin.rev Fin.rev)ᵀ (window k a ha) b hb =
      windowMinor A (window k (m - b - k) (by omega)) (m - a - k) (by omega) := by
  have hrev : ∀ (t : ℕ) (ht : t + k ≤ m),
      Fin.rev ∘ window k t ht ∘ Fin.rev = window k (m - t - k) (by omega) := fun t ht =>
    funext fun i => Fin.ext (by simp [window, Fin.val_rev]; omega)
  rw [windowMinor, det_submatrix_antiTranspose, hrev a ha, hrev b hb, windowMinor]

/-- A solid minor depends on the values of the first indices only. -/
private theorem windowMinor_congr (A : Matrix (Fin m) (Fin m) ℝ) {k a b a' b' : ℕ}
    {ha : a + k ≤ m} {hb : b + k ≤ m} (ea : a = a') (eb : b = b') :
    windowMinor A (window k a ha) b hb =
      windowMinor A (window k a' (ea ▸ ha)) b' (eb ▸ hb) := by
  subst ea eb
  rfl

/-- The solid minors of a matrix with non-negative minors and non-zero corner minors are
positive. -/
private theorem windowMinor_pos_of_corner {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsUpperTriangular) (hA1 : ∀ i, A i i = 1)
    (hnn : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
      0 ≤ (A.submatrix r c).det)
    (hc : ∀ (k : ℕ) (hk : k ≤ m),
      windowMinor A (window k 0 (by omega)) (m - k) (by omega) ≠ 0) :
    ∀ (k a b : ℕ) (ha : a + k ≤ m) (hb : b + k ≤ m), a ≤ b →
      0 < windowMinor A (window k a ha) b hb := by
  intro k
  induction k with
  | zero => intro a b ha hb _; simp [windowMinor]
  | succ n ih =>
    intro a b ha hb hab
    refine (hnn _ _ _ (strictMono_window ha) (strictMono_window hb)).lt_of_ne' fun h0 => ?_
    replace hab : a < b := hab.lt_of_ne fun e => by
      subst e
      refine one_ne_zero (α := ℝ) (Eq.trans (Eq.symm ?_) h0)
      rw [det_of_isUpperTriangular (M := A.submatrix (window (n + 1) a ha)
        (window (n + 1) a ha)) fun i j hij => hA (strictMono_window ha hij)]
      simp [hA1]
    -- move to the last columns
    have hright : ∀ d, ∀ hd : b + d + (n + 1) ≤ m,
        windowMinor A (window (n + 1) a ha) (b + d) hd = 0 := fun d => by
      induction d with
      | zero => exact fun _ => h0
      | succ d ihd =>
        exact fun hd => windowMinor_right_eq_zero (b := b + d) hA hA1 hnn ih ha (by omega)
          (by omega) (ihd (by omega))
    -- move to the first rows, by the reflection
    set B := (A.submatrix Fin.rev Fin.rev)ᵀ with hB
    have hBt : B.IsUpperTriangular := fun i j hij => hA (by simpa using hij)
    have hB1 : ∀ i, B i i = 1 := fun i => hA1 _
    have hBnn : ∀ (k : ℕ) (r c : Fin k → Fin m), StrictMono r → StrictMono c →
        0 ≤ (B.submatrix r c).det := fun k r c hr hc' => by
      rw [hB, det_submatrix_antiTranspose]
      exact hnn _ _ _ (fun i j hij => by simpa using hc' (Fin.rev_lt_rev.2 hij))
        (fun i j hij => by simpa using hr (Fin.rev_lt_rev.2 hij))
    have hBsmall : ∀ (a b : ℕ) (ha : a + n ≤ m) (hb : b + n ≤ m), a ≤ b →
        0 < windowMinor B (window n a ha) b hb := fun a' b' ha' hb' hab' => by
      rw [hB, windowMinor_antiTranspose]
      exact ih _ _ _ _ (by omega)
    have hup : ∀ d, ∀ hd : m - a - (n + 1) + d + (n + 1) ≤ m,
        windowMinor B (window (n + 1) 0 (by omega)) (m - a - (n + 1) + d) hd = 0 := fun d => by
      induction d with
      | zero =>
        intro hd
        rw [hB, windowMinor_antiTranspose,
          windowMinor_congr A (a' := a) (b' := b + (m - (n + 1) - b)) (by omega) (by omega)]
        exact hright _ (by omega)
      | succ d ihd =>
        exact fun hd => windowMinor_right_eq_zero (b := m - a - (n + 1) + d) hBt hB1 hBnn hBsmall
          (by omega) (by omega) (by omega) (ihd (by omega))
    have := hup a (by omega)
    rw [hB, windowMinor_antiTranspose,
      windowMinor_congr A (a' := 0) (b' := m - (n + 1)) (by omega) (by omega)] at this
    exact hc (n + 1) (by omega) this

/-- **The corner criterion.**  An upper unitriangular matrix with non-negative minors whose
minors on the first rows and last columns do not vanish is totally positive. -/
theorem isTotallyPositiveUnipotent_of_corner {u : GL (Fin m) ℝ}
    (hu : (u : Matrix (Fin m) (Fin m) ℝ).BlockTriangular id) (hu1 : ∀ i, u i i = 1)
    (hnn : ∀ (n : ℕ) (r c : Fin n → Fin m), StrictMono r → StrictMono c →
      0 ≤ ((u : Matrix (Fin m) (Fin m) ℝ).submatrix r c).det)
    (hcorner : ∀ (n : ℕ) (hn : n ≤ m), ((u : Matrix (Fin m) (Fin m) ℝ).submatrix
      (Fin.castLE hn) (Anosov.trailing hn)).det ≠ 0) :
    IsTotallyPositiveUnipotent u := by
  refine ⟨hu1, isTotallyPositiveUpperTriangular_of_solid hu
    (windowMinor_pos_of_corner hu hu1 hnn fun k hk => ?_)⟩
  have e₁ : window k 0 (show 0 + k ≤ m by omega) = Fin.castLE hk :=
    funext fun i => Fin.ext (by simp [window])
  have e₂ : window k (m - k) (show m - k + k ≤ m by omega) = Anosov.trailing hk :=
    funext fun i => Fin.ext (Anosov.val_trailing hk i).symm
  rw [windowMinor, e₁, e₂]
  exact hcorner k hk

end GarsideBaxter.HigherTeichmuller
