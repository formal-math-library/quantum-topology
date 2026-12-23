/-
A link picture determines the Morse link that it presents, up to isotopy.
-/
import Canon.Lemmas.Kontsevich.Invariance.PresentsReparam
import Canon.Lemmas.Knot.Reparam

/-!
# A link picture determines its link

A link picture presents a link when it is made of pictures of knots that present the components.
The pictures of the components are read off from the link picture, and two Morse knots presented
by one picture differ by a change of parameter
(`Kontsevich.Invariance.Picture.PresentsBy.exists_reparam`).  Hence two Morse links presented by
the same link picture have the same components up to changes of parameter, and they are
isotopic.

## Main statements

* `Kontsevich.LinkInvariance.LinkPicture.IsAssembly.block_eq`: the pictures of which a link
  picture is made are determined by the link picture.
* `Kontsevich.LinkInvariance.LinkPicture.Presents.isotopicB`: two Morse links presented by the
  same link picture are isotopic.
-/

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Invariance

/-- Two pictures with the same number of edges are equal if their edges of the same number have
the same direction, the same interval of heights and the same positions. -/
theorem Picture.eq_of_val_eq {A B : Picture} (hc : A.c = B.c)
    (hup : ∀ (a : Fin A.c) (b : Fin B.c), (a : ℕ) = b → A.up a = B.up b)
    (hlo : ∀ (a : Fin A.c) (b : Fin B.c), (a : ℕ) = b → A.lo a = B.lo b)
    (hhi : ∀ (a : Fin A.c) (b : Fin B.c), (a : ℕ) = b → A.hi a = B.hi b)
    (hpos : ∀ (a : Fin A.c) (b : Fin B.c), (a : ℕ) = b → A.pos a = B.pos b) : A = B := by
  obtain ⟨c, up, lo, hi, pos⟩ := A
  obtain ⟨c', up', lo', hi', pos'⟩ := B
  dsimp only at hc
  subst hc
  have h1 : up = up' := funext fun a => hup a a rfl
  have h2 : lo = lo' := funext fun a => hlo a a rfl
  have h3 : hi = hi' := funext fun a => hhi a a rfl
  have h4 : pos = pos' := funext fun a => hpos a a rfl
  rw [h1, h2, h3, h4]

end Invariance

namespace LinkInvariance

open Invariance

variable {k : ℕ}

/-- The pictures of which a link picture is made are determined by the link picture: the picture
of a component consists of the edges of the list of the component, in their order. -/
theorem LinkPicture.IsAssembly.block_eq {M : LinkPicture k} {P P' : Fin k → Picture}
    {φ : (Σ i, Fin (P i).c) ≃ Fin M.c} {φ' : (Σ i, Fin (P' i).c) ≃ Fin M.c}
    (h : M.IsAssembly P φ) (h' : M.IsAssembly P' φ') (i : Fin k) : P i = P' i := by
  have key : ∀ (a : Fin (P i).c) (b : Fin (P' i).c), (a : ℕ) = b → φ ⟨i, a⟩ = φ' ⟨i, b⟩ := by
    intro a b hab
    have ha : (a : ℕ) < (M.order i).length := by
      rw [h.length_order]
      exact a.isLt
    have e1 : (M.order i)[(a : ℕ)] = φ ⟨i, a⟩ := h.getElem_order i a ha
    have e2 : (M.order i)[(a : ℕ)] = φ' ⟨i, b⟩ := by
      rw [h'.getElem_order i a ha]
      exact congrArg (fun x => φ' ⟨i, x⟩) (Fin.ext hab)
    exact e1.symm.trans e2
  refine Picture.eq_of_val_eq ((h.length_order i).symm.trans (h'.length_order i))
    (fun a b hab => ?_) (fun a b hab => ?_) (fun a b hab => ?_) (fun a b hab => ?_)
  · rw [← h.up ⟨i, a⟩, ← h'.up ⟨i, b⟩, key a b hab]
  · rw [← h.lo ⟨i, a⟩, ← h'.lo ⟨i, b⟩, key a b hab]
  · rw [← h.hi ⟨i, a⟩, ← h'.hi ⟨i, b⟩, key a b hab]
  · rw [← h.pos ⟨i, a⟩, ← h'.pos ⟨i, b⟩, key a b hab]

/-- **A link picture determines its link.**  Two Morse links presented by the same link picture
are isotopic: each component of the second is the component of the first with the same number,
run through by an orientation-preserving diffeomorphism of the circle. -/
theorem LinkPicture.Presents.isotopicB {M : LinkPicture k} {L L' : Link3 k}
    (hL : M.Presents L) (hL' : M.Presents L') (hM : L.IsMorse) (hM' : L'.IsMorse) :
    L.IsotopicB L' := by
  obtain ⟨P, φ, hA, hPK⟩ := hL
  obtain ⟨P', φ', hA', hPK'⟩ := hL'
  have key : ∀ i, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + 2 * Real.pi) ∧ ∀ t, L' i t = L i (ψ t) := by
    intro i
    obtain ⟨s, hs⟩ := Picture.presents_iff.1 (hPK i)
    have h' : (P i).Presents (L'.component i) := by
      rw [hA.block_eq hA' i]
      exact hPK' i
    obtain ⟨s', hs'⟩ := Picture.presents_iff.1 h'
    exact hs.exists_reparam hs' (L.isMorse_iff_component.1 hM i)
      (L'.isMorse_iff_component.1 hM' i)
  choose ψ hψ hpos hper h using key
  exact Knot.Link.isotopic_of_reparam ψ hψ hpos hper h

end LinkInvariance

end Kontsevich

end
