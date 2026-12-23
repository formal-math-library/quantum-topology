/-
The dimension of discs with a sign.
-/
import Canon.KnotContact.LinkOrientation
import Canon.Lemmas.InstantonFloer.TransportCompose

/-!
# Discs with a sign are rigid

The sign of a disc compares two operators, so they have the same index.  That of the disc with its
ends is the index of the capping operator at infinity and the dimension of the disc less one.

## Main results

* `KnotContact.LinkDisc.HasSign.dimension_eq_one`
-/

noncomputable section

namespace KnotContact

open SingularInstanton

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J}
  {cap cocap : LinkChord K p → EndOperator} {σ : ℤˣ}

/-- **A disc with a sign is rigid**: the dimension of its moduli space is one, translation in the
symplectisation included. -/
theorem LinkDisc.HasSign.dimension_eq_one (h : D.HasSign cap cocap σ) : D.dimension = 1 := by
  obtain ⟨⟨htop, hcap⟩, ⟨Q, hQ⟩, hsig⟩ := h
  obtain ⟨ε₀, hε, hall⟩ := hsig Q hQ
  obtain ⟨⟨Φ, hΦ⟩, hT⟩ := hall (ε₀ / 2) ⟨by linarith, by linarith⟩
  have e := (hT Φ hΦ).index_eq σ.ne_zero
  have hterm (i) : ((D.insertedAt cap cocap i).index : ℤ) =
      2 - if D.isPositive i then ((D.chord i).degree : ℤ) else -((D.chord i).degree : ℤ) := by
    cases h : D.isPositive i
    · simp only [LinkDisc.insertedAt, h, cond_false, (hcap i).1.1, LinkChord.capIndex]
      push_cast; ring
    · have h1 := ((hcap i).2 h).1
      simp only [LinkDisc.insertedAt, h, cond_true, h1.2.1, LinkChord.cocapIndex]
      rw [Nat.cast_sub h1.1]
      simp
  simp only [Border.n, Border.m, LinkDisc.cappedForms, insertedForms, List.length_append,
    List.length_ofFn, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, htop.1,
    LinkChord.capIndex] at e
  zify at e
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at e
  rw [LinkDisc.dimension]
  linarith

end KnotContact

end
