/-
Noncrossing lists of chords over a line.
-/
import Canon.Other.Proofs.Lemmas.Skein.LeadTerm.Profile
import Canon.Published2.NoncrossingChords

/-!
# Noncrossing lists of chords over a line

The proofs write a family of chords over a linearly ordered set as a list of pairs, each from its
smaller to its larger end.  Officially a chord is an unordered pair of points of a circle, here the
linear order closed up at infinity.

## Main results

* `Published2.Links.LeadTerm.isNoncrossing_iff`: a list of chords is noncrossing in the proofs
  exactly when its family of unordered pairs is officially noncrossing.
-/

namespace Published2.Links.LeadTerm

/-- For a list of chords over a linear order, each written from its smaller to its larger end, the
chords are noncrossing in the proofs exactly when they are officially noncrossing on the circle
obtained by closing the order up at infinity. -/
theorem isNoncrossing_iff {P : Type*} [LinearOrder P] {s : List (P × P)}
    (hs : ∀ c ∈ s, c.1 ≤ c.2) :
    let _ := LinearOrder.toCircularOrder P
    Canon.Skein.LeadTerm.IsNoncrossing s ↔
      NoncrossingChords.IsNoncrossing fun i : Fin s.length => s(s[i].1, s[i].2) := by
  let _ := LinearOrder.toCircularOrder P
  constructor
  · intro h
    have key (i j : Fin s.length) (x y : P) (hj : s(s[j].1, s[j].2) = s(x, y))
        (hx : sbtw s[i].1 x s[i].2) : ¬ sbtw s[i].2 y s[i].1 := fun hy => by
      have hi := hs s[i] (List.getElem_mem i.2)
      have h₀ := hs s[j] (List.getElem_mem j.2)
      have h₁ := h s[i] (List.getElem_mem i.2) s[j] (List.getElem_mem j.2)
      have h₂ := h s[j] (List.getElem_mem j.2) s[i] (List.getElem_mem i.2)
      obtain ⟨hx₁, hx₂⟩ : s[i].1 < x ∧ x < s[i].2 :=
        hx.resolve_right fun h => h.elim (fun h => hi.not_gt h.2) fun h => hi.not_gt h.1
      have hy' : y < s[i].1 ∨ s[i].2 < y :=
        hy.elim (fun h => Or.inl h.2) (Or.imp And.left And.right)
      rcases Sym2.eq_iff.1 hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hy'.elim (fun h => h₀.not_gt (h.trans hx₁)) fun h => h₁ ⟨hx₁, hx₂, h⟩
      · exact hy'.elim (fun h => h₂ ⟨h, hx₁, hx₂⟩) fun h => h₀.not_gt (hx₂.trans h)
    intro i j a b x y hi hj hx hy
    rcases Sym2.eq_iff.1 hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact key i j x y hj hx hy
    · exact key i j y x (hj.trans Sym2.eq_swap) hy hx
  · intro h c hc d hd hcd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
    exact h ⟨i, hi⟩ ⟨j, hj⟩ _ _ _ _ rfl rfl (Or.inl ⟨hcd.1, hcd.2.1⟩)
      (Or.inr (Or.inr ⟨hcd.1.trans hcd.2.1, hcd.2.2⟩))

end Published2.Links.LeadTerm
