/-
Signs of discs after an equation of a capping operator is reversed.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CoherentExists
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.OfficialSigns

/-!
# Reversed operators

The sign of a disc compares it with the capping operator of its chord at infinity.  So it changes
when an equation of this operator is reversed.

## Main results

* `KnotContact.LinkDisc.HasSign.negForm`: the reversed sign.
-/

open SingularInstanton

noncomputable section

namespace KnotContact

variable {k n : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} {r : Vec} {v : Fin n → ℂ → Vec}
  {top : EndOperator} {E : Fin k → EndOperator} {T : FramedTarget} {σ : ℤˣ}

/-- The sign is reversed with an equation of the operator at infinity. -/
theorem FramedTarget.HasSign.negForm (h : T.HasSign x u r v top E σ) (i : Fin top.index) :
    T.HasSign x u r v (top.negForm i) E (-σ) := by
  refine ⟨h.1, fun Q hQ => ?_⟩
  obtain ⟨ε₀, hε₀, h1⟩ := h.2 Q hQ
  refine ⟨ε₀, hε₀, fun ε hε => ⟨(h1 ε hε).1, fun Φ hΦ => ?_⟩⟩
  have h2 := (h1 ε hε).2 Φ hΦ
  have h3 := TransportSign.negRow_right
    (U0 := discSectionSpace (Fin.elim0 : Fin 0 → ℝ) top.frame r)
    (T0 := discTargetSpace (Fin.elim0 : Fin 0 → ℝ))
    ⟨fun ξ η => dbarOperator_add ξ.2.2.1 η.2.2.1, fun a ξ => dbarOperator_smul ξ.2.2.1 a⟩
    (fun q hq => Submodule.neg_mem (Submodule.span ℝ _) hq) h2 i
  have h4 : (0 : Matrix (Fin top.index) (Fin 0) ℝ).updateRow i (-0) = 0 := Subsingleton.elim _ _
  change TransportSign _ _ _ _ _ (⟨0, top.index, Fin.elim0, _, (0 : Matrix (Fin top.index)
    (Fin 0) ℝ).updateRow i (-0)⟩ : Border (ℂ → Vec) (ℂ → Vec)) _ at h3
  rw [h4, ← Units.val_neg] at h3
  exact h3

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {D : LinkDisc K p J}
  {cap cap' cocap : LinkChord K p → EndOperator}

/-- **The sign of a disc is reversed** with an equation of the capping operator of its chord at
infinity, if its other operators stay. -/
theorem LinkDisc.HasSign.negForm (h : D.HasSign cap cocap σ) {i : Fin (cap D.top).index}
    (htop : cap' D.top = (cap D.top).negForm i) (hch : ∀ j, cap' (D.chord j) = cap (D.chord j)) :
    D.HasSign cap' cocap (-σ) := by
  have hE : D.insertedAt cap' cocap = D.insertedAt cap cocap := funext fun j => by
    rw [insertedAt, insertedAt, hch]
  rw [hasSign_iff] at h ⊢
  rw [hE, htop]
  refine ⟨⟨?_, fun j => ?_⟩, h.2.negForm i⟩
  · rw [htop]
    exact h.1.1.negForm i
  · rw [hch]
    exact h.1.2 j

end KnotContact

end
