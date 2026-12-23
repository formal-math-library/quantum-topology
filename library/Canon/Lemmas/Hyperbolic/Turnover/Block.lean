/-
The six traceless matrices of a block, and their two conjugacy classes.
-/
import Canon.Lemmas.Hyperbolic.Turnover.Traceless
import Mathlib.GroupTheory.Perm.Sign

/-!
# The rotations about the edges of a truncated tetrahedron

`W i j` is the traceless part of the rotation about the edge from the corner `i` to the corner
`j`, and `c i j` its cosine.  At each corner the three form a turnover, in the cyclic order of
the oriented boundary.  Such a system is determined by the triangle `01, 02, 12`, so by its Gram
matrix up to one sign, its chirality: the trace of the product of these three.

## Main results

* `Hyperbolic.Turnover.IsBlockSystem.exists_conj_of_chirality_eq`: conjugacy.
* `Hyperbolic.Turnover.IsBlockSystem.exists_conj_or_conj_map`: two classes, mirror images.
-/

open Matrix ComplexConjugate

noncomputable section

namespace Hyperbolic

namespace Turnover

/-- The conditions on the traceless parts `W` and cosines `c` at the six edges of a block. -/
def IsBlockSystem (W : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (c : Fin 4 → Fin 4 → ℂ) : Prop :=
  (∀ i j, i ≠ j → (W i j).trace = 0 ∧ W j i = -W i j ∧ c j i = c i j ∧
      c i j ^ 2 + dot (W i j) (W i j) = 1) ∧
    ∀ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ = 1 →
      dot (W (σ 0) (σ 1)) (W (σ 0) (σ 2)) =
          c (σ 0) (σ 1) * c (σ 0) (σ 2) + c (σ 0) (σ 3) ∧
        W (σ 0) (σ 3) = c (σ 0) (σ 1) • W (σ 0) (σ 2) + c (σ 0) (σ 2) • W (σ 0) (σ 1) +
          cross (W (σ 0) (σ 1)) (W (σ 0) (σ 2))

/-- The chirality: the trace of the product of the axes `01`, `02`, `12`. -/
def chirality (W : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) : ℂ :=
  (W 0 1 * W 0 2 * W 1 2).trace

/-- The Gram determinant of the axes `01`, `02`, `12` of a block as a function of the cosines. -/
def blockGram (c : Fin 4 → Fin 4 → ℂ) : ℂ :=
  (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2) * (1 - c 1 2 ^ 2) +
    2 * (c 0 1 * c 0 2 + c 0 3) * (-(c 1 2 * c 0 1 + c 1 3)) * (c 0 2 * c 1 2 + c 2 3) -
    (1 - c 0 1 ^ 2) * (c 0 2 * c 1 2 + c 2 3) ^ 2 -
    (1 - c 0 2 ^ 2) * (c 1 2 * c 0 1 + c 1 3) ^ 2 -
    (1 - c 1 2 ^ 2) * (c 0 1 * c 0 2 + c 0 3) ^ 2

namespace IsBlockSystem

variable {W W' : Fin 4 → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {c : Fin 4 → Fin 4 → ℂ}

/-- The square of the norm of an axis. -/
theorem dot_self (h : IsBlockSystem W c) {i j : Fin 4} (hij : i ≠ j) :
    dot (W i j) (W i j) = 1 - c i j ^ 2 := by
  linear_combination (h.1 i j hij).2.2.2

/-- The three products in the triangle `01, 02, 12`. -/
theorem dots (h : IsBlockSystem W c) :
    dot (W 0 1) (W 0 2) = c 0 1 * c 0 2 + c 0 3 ∧
      dot (W 0 1) (W 1 2) = -(c 1 2 * c 0 1 + c 1 3) ∧
      dot (W 0 2) (W 1 2) = c 0 2 * c 1 2 + c 2 3 := by
  have h2 := (h.2 (Equiv.swap 0 2 * Equiv.swap 1 2) (by decide)).1
  refine ⟨by simpa using (h.2 1 (by simp)).1, ?_, ?_⟩
  · have h4 := (h.2 (Equiv.swap 0 1 * Equiv.swap 2 3 * (Equiv.swap 2 3 * Equiv.swap 1 2))
      (by decide)).1
    simp [Equiv.swap_apply_def, (h.1 0 1 (by decide)).2.1, (h.1 0 1 (by decide)).2.2.1,
      dot_neg_right, dot_comm (W 1 2) (W 0 1)] at h4
    linear_combination -h4
  · simp [Equiv.swap_apply_def, (h.1 0 2 (by decide)).2.1, (h.1 0 2 (by decide)).2.2.1,
      (h.1 1 2 (by decide)).2.1, (h.1 1 2 (by decide)).2.2.1, dot_neg_left, dot_neg_right] at h2
    exact h2

/-- The square of the chirality is four times the Gram determinant. -/
theorem chirality_sq (h : IsBlockSystem W c) : chirality W ^ 2 = 4 * blockGram c := by
  obtain ⟨e1, e2, e3⟩ := h.dots
  rw [chirality, trace_mul_mul_sq (h.1 0 1 (by decide)).1 (h.1 0 2 (by decide)).1
    (h.1 1 2 (by decide)).1, h.dot_self (by decide), h.dot_self (by decide),
    h.dot_self (by decide), e1, e2, e3, blockGram]
  ring

/-- The axes outside the triangle `01, 02, 12`. -/
theorem others (h : IsBlockSystem W c) :
    W 0 3 = c 0 1 • W 0 2 + c 0 2 • W 0 1 + cross (W 0 1) (W 0 2) ∧
      W 1 3 = c 1 2 • -W 0 1 + c 0 1 • W 1 2 + cross (W 1 2) (-W 0 1) ∧
      W 2 3 = c 0 2 • -W 1 2 + c 1 2 • -W 0 2 + cross (-W 0 2) (-W 1 2) := by
  have h1 := (h.2 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide)).2
  have h2 := (h.2 (Equiv.swap 0 2 * Equiv.swap 1 2) (by decide)).2
  simp [Equiv.swap_apply_def, (h.1 0 1 (by decide)).2.1, (h.1 0 1 (by decide)).2.2.1] at h1
  simp [Equiv.swap_apply_def, (h.1 0 2 (by decide)).2.1, (h.1 0 2 (by decide)).2.2.1,
    (h.1 1 2 (by decide)).2.1, (h.1 1 2 (by decide)).2.2.1] at h2
  exact ⟨by simpa using (h.2 1 (by simp)).2, by simpa using h1, by simpa using h2⟩

/-- Entrywise conjugation of a block with real cosines is a block. -/
theorem map_conj (h : IsBlockSystem W c) (hc : ∀ i j, conj (c i j) = c i j) :
    IsBlockSystem (fun i j => (W i j).map conj) c := by
  have hd : ∀ X Y : Matrix (Fin 2) (Fin 2) ℂ,
      dot (X.map conj) (Y.map conj) = conj (dot X Y) := fun X Y => by
    simp [dot, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, map_div₀, map_ofNat]
  refine ⟨fun i j hij => ⟨?_, ?_, (h.1 i j hij).2.2.1, ?_⟩, fun σ hσ => ⟨?_, ?_⟩⟩
  · have := congrArg conj (h.1 i j hij).1
    simpa [trace_fin_two] using this
  · dsimp only
    rw [(h.1 i j hij).2.1]
    ext a b
    simp
  · rw [hd, ← hc i j, ← map_pow, ← map_add, (h.1 i j hij).2.2.2, map_one]
  · rw [hd, (h.2 σ hσ).1, map_add, map_mul, hc, hc, hc]
  · dsimp only
    rw [(h.2 σ hσ).2]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [cross, hd, Matrix.mul_apply, Fin.sum_univ_two, hc, -Equiv.Perm.coe_mul]

/-- **Blocks of one chirality are conjugate.** -/
theorem exists_conj_of_chirality_eq (h : IsBlockSystem W c) (h' : IsBlockSystem W' c)
    (hne : (c 0 1 * c 0 2 + c 0 3) ^ 2 ≠ (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2))
    (ht : chirality W' = chirality W) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ, ∀ i j, i ≠ j →
      (g : Matrix (Fin 2) (Fin 2) ℂ) * W i j = W' i j * g := by
  obtain ⟨d1, d2, d3⟩ := h.dots
  obtain ⟨d1', d2', d3'⟩ := h'.dots
  have n01 : (0 : Fin 4) ≠ 1 := by decide
  have n02 : (0 : Fin 4) ≠ 2 := by decide
  have n12 : (1 : Fin 4) ≠ 2 := by decide
  obtain ⟨g, g01, g02, g12⟩ := exists_conj_triple (h.1 _ _ n01).1 (h.1 _ _ n02).1
    (h.1 _ _ n12).1 (h'.1 _ _ n01).1 (h'.1 _ _ n02).1 (h'.1 _ _ n12).1
    (by rw [h'.dot_self n01, h.dot_self n01]) (by rw [h'.dot_self n02, h.dot_self n02])
    (d1'.trans d1.symm) (d2'.trans d2.symm) (d3'.trans d3.symm)
    (by rw [d1, h.dot_self n01, h.dot_self n02]; exact hne) ht
  set G : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ)
  have hu : IsUnit G.det := by rw [g.det_coe]; exact isUnit_one
  have hneg : ∀ {X Y : Matrix (Fin 2) (Fin 2) ℂ}, G * X = Y * G → G * -X = -Y * G :=
    fun e => by rw [mul_neg, e, neg_mul]
  have hout : ∀ {X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ} (p q : ℂ), G * X = X' * G →
      G * Y = Y' * G →
      G * (p • Y + q • X + cross X Y) = (p • Y' + q • X' + cross X' Y') * G := by
    intro X Y X' Y' p q hX hY
    rw [cross, cross, dot_conj hu hX hY]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hX, hY, ← mul_assoc, mul_one,
      one_mul]
    rw [mul_assoc X' G Y, hY, ← mul_assoc]
  obtain ⟨o1, o2, o3⟩ := h.others
  obtain ⟨o1', o2', o3'⟩ := h'.others
  have g03 : G * W 0 3 = W' 0 3 * G := by rw [o1, o1']; exact hout _ _ g01 g02
  have g13 : G * W 1 3 = W' 1 3 * G := by rw [o2, o2']; exact hout _ _ g12 (hneg g01)
  have g23 : G * W 2 3 = W' 2 3 * G := by rw [o3, o3']; exact hout _ _ (hneg g02) (hneg g12)
  refine ⟨g, fun i j hij => ?_⟩
  have hsym : ∀ {i j}, i ≠ j → G * W i j = W' i j * G → G * W j i = W' j i * G :=
    fun hij e => by rw [(h.1 _ _ hij).2.1, (h'.1 _ _ hij).2.1]; exact hneg e
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | assumption
      | exact hsym (by decide) ‹_›

/-- **The two classes of blocks with real cosines** are mirror images of each other. -/
theorem exists_conj_or_conj_map (h : IsBlockSystem W c) (h' : IsBlockSystem W' c)
    (hc : ∀ i j, conj (c i j) = c i j)
    (hne : (c 0 1 * c 0 2 + c 0 3) ^ 2 ≠ (1 - c 0 1 ^ 2) * (1 - c 0 2 ^ 2))
    (hG : (blockGram c).re < 0) :
    ∃ g : SpecialLinearGroup (Fin 2) ℂ,
      (∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) ℂ) * W i j = W' i j * g) ∨
        ∀ i j, i ≠ j → (g : Matrix (Fin 2) (Fin 2) ℂ) * (W i j).map conj = W' i j * g := by
  have hs : chirality W' ^ 2 = chirality W ^ 2 := by rw [h.chirality_sq, h'.chirality_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with e | e
  · obtain ⟨g, hg⟩ := h.exists_conj_of_chirality_eq h' hne e
    exact ⟨g, Or.inl hg⟩
  · have hre : (chirality W).re = 0 := by
      have h2 := congrArg Complex.re h.chirality_sq
      have h3 := congrArg Complex.im h.chirality_sq
      have him : (blockGram c).im = 0 := by
        rw [← Complex.conj_eq_iff_im]
        simp [blockGram, hc, map_ofNat]
      simp [sq, him] at h2 h3
      by_contra hr
      have : (chirality W).im = 0 := by
        have h4 : (chirality W).re * (chirality W).im = 0 := by linarith
        exact (mul_eq_zero.1 h4).resolve_left hr
      nlinarith [mul_self_nonneg (chirality W).re]
    have ht : chirality W' = chirality fun i j => (W i j).map conj := by
      have : (chirality fun i j => (W i j).map conj) = conj (chirality W) := by
        simp [chirality, trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, e]
      exact Complex.ext (by simp [hre]) (by simp)
    obtain ⟨g, hg⟩ := (h.map_conj hc).exists_conj_of_chirality_eq h' hne ht
    exact ⟨g, Or.inr hg⟩

end IsBlockSystem

end Turnover

end Hyperbolic
