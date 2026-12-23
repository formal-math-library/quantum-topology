import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Cut
import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Frame

/-!
# Horizontal elements that can follow two covering ones

In a product `g b` of additive length the subspaces of both factors lie in that of the product
and are orthogonal, the later one first. So if the arcs below `g` or `g'` cover an orbit of
simple horizontal roots, the arcs below `b` or `b'` cannot cover it when the four products are
defined and each of them has its subspace vanishing at a coordinate of a rotation.

* `GarsideBaxter.HorizontalSystem.false_of_products`: the crossing lemma.
-/

namespace GarsideBaxter

open Module Submodule

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (hl : l.Nodup) (hmem : ∀ b, b ∈ l) (hker : finrank ℝ (LinearMap.ker (cartanForm M)) ≤ 1)

variable (hM : M.IsIrreducibleAffine)

namespace HorizontalSystem

variable (H : HorizontalSystem M l)

/-- The simples of an arc whose sum vanishes at a coordinate of a rotation vanish there. -/
theorem arc_subset_zeroSet {e : B → ℝ} {k : ℕ} (h : H.arc e k ⊆ H.simples) {n : ℤ} {s : B}
    (h0 : coordAt M l n s (H.arcSum e k) = 0) : H.arc e k ⊆ H.zeroSet n s := by
  intro x hx
  rw [arcSum, map_sum] at h0
  exact Finset.mem_filter.2 ⟨h hx,
    (Finset.sum_eq_zero_iff_of_nonneg fun g hg => H.coordAt_nonneg (h hg) n s).1 h0 x hx⟩

include hl hmem hker hM in
/-- **Crossing lemma.** Let `O` be a nonempty set of simples closed under the shift, covered both
by the arcs below `g` or `g'` and by those below `b` or `b'`. The products `g b`, `g b'`, `g' b`,
`g' b'` cannot all be of additive length in the interval with subspaces that vanish at a
coordinate of a rotation. -/
theorem false_of_products {g g' b b' : M.Group}
    (hprod : ∀ p ∈ ({g, g'} : Set M.Group), ∀ q ∈ ({b, b'} : Set M.Group),
      p * q ∈ reflectionInterval M.toCoxeterSystem (M.toCoxeterSystem.wordProd l) ∧
      reflectionLength M.toCoxeterSystem p + reflectionLength M.toCoxeterSystem q =
        reflectionLength M.toCoxeterSystem (p * q) ∧
      ∃ n s, ∀ x ∈ intervalSpace M (p * q), coordAt M l n s x = 0)
    (O : Finset (B → ℝ)) (hne : O.Nonempty)
    (hshift : ∀ x ∈ O, H.shift x ∈ O)
    (hP : ∀ x ∈ O, ∃ p ∈ ({g, g'} : Set M.Group), ∃ e k, x ∈ H.arc e k ∧
      H.arc e k ⊆ H.simples ∧ H.arcSum e k ∈ intervalSpace M p)
    (hQ : ∀ x ∈ O, ∃ q ∈ ({b, b'} : Set M.Group), ∃ e k, x ∈ H.arc e k ∧
      H.arc e k ⊆ H.simples ∧ H.arcSum e k ∈ intervalSpace M q) : False := by
  classical
  have himage : O.image H.shift = O := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 hshift) (Finset.card_image_of_injective O H.shift_injective).ge
  -- an arc that meets the orbit stays in it
  have hin : ∀ {e x : B → ℝ} {k : ℕ}, x ∈ H.arc e k → x ∈ O →
      e ∈ O ∧ H.shift^[k] e ∈ O := by
    intro e x k hx hxO
    obtain ⟨i, hi, rfl⟩ := H.mem_arc_iff.1 hx
    have back : ∀ j, H.shift^[j] e ∈ O → e ∈ O := by
      intro j
      induction j with
      | zero => exact id
      | succ j ih =>
        intro hj
        rw [Function.iterate_succ_apply', ← himage] at hj
        obtain ⟨y, hy, hye⟩ := Finset.mem_image.1 hj
        exact ih (H.shift_injective hye ▸ hy)
    refine ⟨back i hxO, ?_⟩
    have he := back i hxO
    clear hx hi
    induction k with
    | zero => exact he
    | succ k ih => rw [Function.iterate_succ_apply']; exact hshift _ ih
  obtain ⟨x₀, hx₀⟩ := hne
  let P : Set ((B → ℝ) × ℕ) := {a | a.1 ∈ O ∧ H.shift^[a.2] a.1 ∈ O ∧
    H.arc a.1 a.2 ⊆ H.simples ∧
      ∃ p ∈ ({g, g'} : Set M.Group), H.arcSum a.1 a.2 ∈ intervalSpace M p}
  let Q : Set ((B → ℝ) × ℕ) := {a | a.1 ∈ O ∧ H.shift^[a.2] a.1 ∈ O ∧
    H.arc a.1 a.2 ⊆ H.simples ∧
      ∃ q ∈ ({b, b'} : Set M.Group), H.arcSum a.1 a.2 ∈ intervalSpace M q}
  refine H.false_of_crossing P Q ?_ ?_ ?_ ?_ ?_
  · obtain ⟨p, hp, e, k, hx, hsub, hm⟩ := hP x₀ hx₀
    exact ⟨(e, k), (hin hx hx₀).1, (hin hx hx₀).2, hsub, p, hp, hm⟩
  · rintro a ⟨-, -, ha, p, hp, hpa⟩ c ⟨-, -, hc, q, hq, hqc⟩
    obtain ⟨h1, h2, n, s, hz⟩ := hprod p hp q hq
    rw [intervalSpace_mul hl hmem hker h1 h2] at hz
    exact HorizontalSystem.Proper.mono H (H.proper_zeroSet hmem hM hl n s) (Finset.union_subset
      (H.arc_subset_zeroSet hc (hz _ (mem_sup_right hqc)))
      (H.arc_subset_zeroSet ha (hz _ (mem_sup_left hpa))))
  · rintro a ⟨-, -, -, p, hp, hpa⟩ c ⟨-, -, -, q, hq, hqc⟩
    obtain ⟨h1, h2, -⟩ := hprod p hp q hq
    exact eulerForm_eq_zero_of_mul hl hmem hker h1 h2 hpa hqc
  · rintro c ⟨hcO, -, -, -⟩
    obtain ⟨p, hp, e, k, hx, hsub, hm⟩ := hP c.1 hcO
    exact ⟨(e, k), ⟨(hin hx hcO).1, (hin hx hcO).2, hsub, p, hp, hm⟩, hx⟩
  · rintro a ⟨-, haO, -, -⟩
    obtain ⟨q, hq, e, k, hx, hsub, hm⟩ := hQ _ haO
    exact ⟨(e, k), ⟨(hin hx haO).1, (hin hx haO).2, hsub, q, hq, hm⟩, hx⟩

end HorizontalSystem

end GarsideBaxter
