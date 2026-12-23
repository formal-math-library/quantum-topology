/-
Conjugate elements of the base of an HNN extension.
-/
import Mathlib.GroupTheory.HNNExtension
import Mathlib.Tactic.Group

/-!
# Conjugacy in the base of an HNN extension

An element of the base which is conjugate in it to no element of the two associated subgroups
stays alone in its class: its conjugates in the extension that lie in the base are conjugate to
it in the base.

## Main results

* `HNNExtension.isConj_of_isConj_of`
-/

namespace HNNExtension

open NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)

/-- Conjugacy in an HNN extension of elements of the base, one of them conjugate into neither of
the associated subgroups, is conjugacy in the base. -/
theorem isConj_of_isConj_of {v w : G} (hA : ∀ y ∈ A, ¬IsConj v y) (hB : ∀ y ∈ B, ¬IsConj v y)
    (h : IsConj (of v : HNNExtension G A B φ) (of w)) : IsConj v w := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h.symm
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  obtain ⟨n, rfl⟩ : ∃ n : NormalWord d, n.prod φ = c :=
    ⟨(NormalWord.equiv (d := d) φ) c, (NormalWord.equiv (d := d) φ).symm_apply_apply c⟩
  obtain ⟨⟨g, l, hl⟩, hset⟩ := n
  rcases List.eq_nil_or_concat l with rfl | ⟨l, ⟨u, a⟩, rfl⟩
  · refine (isConj_iff.2 ⟨g, of_injective φ ?_⟩ : IsConj w v).symm
    simpa [ReducedWord.prod] using hc
  exfalso
  simp only [List.concat_eq_append] at hl hc
  obtain ⟨h1, -, h3⟩ := List.isChain_append.1 hl
  have hl' : List.IsChain (fun x y : ℤˣ × G => x.2 ∈ toSubgroup A B x.1 → x.1 = y.1)
      (l ++ [(u, a * w)]) :=
    List.isChain_append.2 ⟨h1, List.isChain_singleton _, fun x hx y hy => by
      obtain rfl : (u, a * w) = y := by simpa using hy
      exact h3 x hx (u, a) (by simp)⟩
  have e : (⟨g, l ++ [(u, a * w)], hl'⟩ : ReducedWord G A B).prod φ =
      (⟨v * g, l ++ [(u, a)], hl⟩ : ReducedWord G A B).prod φ := by
    rw [mul_inv_eq_iff_eq_mul] at hc
    simpa [ReducedWord.prod, mul_assoc] using hc
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, s ∈ (l ++ [(u, a * w)]).head?.map Prod.fst := by
    cases l <;> simp
  have hmem := (ReducedWord.map_fst_eq_and_of_prod_eq φ e).2 s hs
  have hconj : IsConj v (g⁻¹ * (v * g)) := isConj_iff.2 ⟨g⁻¹, by group⟩
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact hB _ hmem hconj
  · exact hA _ (by rwa [neg_neg] at hmem) hconj

end HNNExtension
