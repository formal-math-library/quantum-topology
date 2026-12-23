import Canon.KZ.FormalEquation
import Canon.Lemmas.StrandChord.Chords
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.Flat
import Canon.StrandChord.KZConnection
import Canon.Topology.Knot.Kontsevich.KZOneForm

/-!
# The Knizhnik–Zamolodchikov form

The proof of the invariance of the Kontsevich integral uses the Knizhnik–Zamolodchikov form of some
of `N` moving points with coefficients in any algebra. It is the sum of the official one-forms
`d log (z_a - z_b)` times the coefficients. With the horizontal chords as coefficients it is `2πi`
times the form of the official formal equation, and its case of three points `0`, `z`, `1`, of which
the middle one moves, is `2πi` times the official connection form on three strands.

## Main results

* `Published2.Links.Kontsevich.kzForm_eq_sum_oneForm`
* `Published2.Links.Kontsevich.form_eq_kzForm`
* `Published2.Links.Kontsevich.kzConnectionForm_eq_kzForm`
-/

noncomputable section

open Finset

namespace Published2.Links.Kontsevich

variable {N : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] {T : Fin N → Fin N → A}

/-- The form of the points in `S` is the form of these points alone, numbered in increasing
order. -/
theorem kzForm_eq_comp (S : Finset (Fin N)) (z x : Fin N → ℂ) :
    Canon.Kontsevich.kzForm T S z x =
      Canon.Kontsevich.kzForm (fun i j ↦ T (S.orderEmbOfFin rfl i) (S.orderEmbOfFin rfl j)) univ
        (z ∘ S.orderEmbOfFin rfl) (x ∘ S.orderEmbOfFin rfl) := by
  have h : ∀ f : Fin N → A, ∑ a ∈ S, f a = ∑ i, f (S.orderEmbOfFin rfl i) := fun f ↦ by
    conv_lhs => rw [← S.map_orderEmbOfFin_univ rfl]
    exact sum_map _ _ _
  simp only [Canon.Kontsevich.kzForm, Canon.Kontsevich.gaudin, h, Function.comp_apply]

/-- For symmetric coefficients the form is the sum, over the pairs of points `a < b`, of the
logarithmic derivative of `z_a - z_b` times the coefficient. -/
theorem kzForm_univ_eq_sum (hT : ∀ a b, T a b = T b a) (z x : Fin N → ℂ) :
    Canon.Kontsevich.kzForm T univ z x =
      ∑ a, ∑ b, if a < b then ((z a - z b)⁻¹ * (x a - x b)) • T a b else 0 := by
  have h1 : ∀ a b, x a • (z a - z b)⁻¹ • T a b =
      (if a < b then (x a * (z a - z b)⁻¹) • T a b else 0) +
        if b < a then (x a * (z a - z b)⁻¹) • T a b else 0 := fun a b ↦ by
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.not_gt, smul_smul]
    · simp
    · simp [h, h.not_gt, smul_smul]
  have h2 : ∑ a, ∑ b, (if b < a then (x a * (z a - z b)⁻¹) • T a b else 0) =
      ∑ a, ∑ b, if a < b then (-(x b * (z a - z b)⁻¹)) • T a b else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    rw [hT b a, ← neg_sub (z a), inv_neg, mul_neg]
  simp only [Canon.Kontsevich.kzForm, Canon.Kontsevich.gaudin, smul_sum, h1, sum_add_distrib, h2]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ ↦ ?_
  split_ifs
  · rw [← add_smul]
    congr 1
    ring
  · exact add_zero 0

/-- For all points `z_a`, `a` in `S`, that are pairwise distinct, and all symmetric coefficients,
the form is the sum, over the pairs of these points, of the official one-form `d log (z_a - z_b)`
times the coefficient. The points of `S` are numbered in increasing order. -/
theorem kzForm_eq_sum_oneForm (hT : ∀ a b, T a b = T b a) {S : Finset (Fin N)} {z : Fin N → ℂ}
    (hz : Set.InjOn z S) (x : Fin N → ℂ) :
    Canon.Kontsevich.kzForm T S z x =
      ∑ p : {p : Fin S.card × Fin S.card // p.1 < p.2},
        KnizhnikZamolodchikov.oneForm p.1.1 p.1.2 p.2.ne
            ⟨z ∘ S.orderEmbOfFin rfl, fun i j hij h ↦ hij ((S.orderEmbOfFin rfl).injective
              (hz (S.orderEmbOfFin_mem rfl i) (S.orderEmbOfFin_mem rfl j) h))⟩
            (x ∘ S.orderEmbOfFin rfl) •
          T (S.orderEmbOfFin rfl p.1.1) (S.orderEmbOfFin rfl p.1.2) := by
  rw [kzForm_eq_comp, kzForm_univ_eq_sum fun _ _ ↦ hT _ _, ← Fintype.sum_prod_type',
    ← sum_filter, sum_subtype (p := fun p : Fin S.card × Fin S.card ↦ p.1 < p.2) _ (by simp)]
  rfl

open KZ in
/-- The form of the official formal Knizhnik–Zamolodchikov equation on `n` strands is `(2πi)⁻¹`
times the form with the horizontal chords as coefficients, at all points and tangent vectors. -/
theorem form_eq_kzForm (n : ℕ) (z x : Fin n → ℂ) :
    IsFormalSolutionOn.form n z x = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Canon.Kontsevich.kzForm
        (fun j k ↦ if h : j ≠ k then IsFormalSolutionOn.chord n j k h else 0) univ z x := by
  rw [kzForm_univ_eq_sum fun j k ↦ ?_, IsFormalSolutionOn.form, LinearMap.smul_apply]
  · congr 1
    simp only [LinearMap.sum_apply]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    split_ifs with h h'
    · simp
    · exact absurd h.ne h'
    · rfl
  · by_cases h : j = k
    · subst h
      rfl
    · rw [dif_pos h, dif_pos (Ne.symm h)]
      have e : ChordDiagram.HorizontalAlgebra.chord ℂ j k h =
          ChordDiagram.HorizontalAlgebra.chord ℂ k j (Ne.symm h) :=
        congrArg _ (Subtype.ext Sym2.eq_swap)
      simp only [IsFormalSolutionOn.chord, e]

open StrandChord CompletedChordAlgebra in
/-- The official connection form on three strands is `(2πi)⁻¹` times the form of the three points
`0`, `z`, `1` with the chords as coefficients, on the tangent vector that moves the middle point. -/
theorem kzConnectionForm_eq_kzForm (z v : ℂ) :
    kzConnectionForm z v = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
      Canon.Kontsevich.kzForm (fun i j : Fin 3 ↦ ofDiagram ℂ (Diagram.chord i j)) univ ![0, z, 1]
        ![0, v, 0] := by
  rw [kzForm_univ_eq_sum fun i j ↦ ?_]
  · simp [kzConnectionForm, Fin.sum_univ_three, smul_smul, mul_comm, mul_left_comm]
  · by_cases h : i = j
    · rw [h]
    · rw [Diagram.chord_comm h]

end Published2.Links.Kontsevich

end
