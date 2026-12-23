import Canon.Lescop.Invariant.Proofs.Walker

/-!
# Walker's invariant from Lescop's

The proof's `Lescop.walkerValue` is twice Lescop's invariant of a rational homology sphere, divided
by the order of its first homology. It is Walker's invariant.

## Main results

* `isWalkerInvariant_iff`: a function is Walker's invariant if and only if it is
  `Lescop.walkerValue`.
-/

open scoped Manifold

namespace Published3.Links.WalkerValue

/-- **Walker's invariant** is twice Lescop's invariant divided by the order of the first
homology. -/
theorem isWalkerInvariant_iff (lam : ∀ M : BordismB.ClosedOrientedManifold 3,
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ) :
    Casson.IsWalkerInvariant lam ↔ lam = Lescop.walkerValue := by
  obtain ⟨⟨w, hw, hu⟩, hv⟩ := Lescop.lescopInvariant_eq_walker_proved
  have h : w = Lescop.walkerValue := funext fun M => funext fun hM =>
    mul_left_cancel₀ (div_ne_zero (Lescop.firstHomologyOrder_cast_ne_zero hM) two_ne_zero)
      ((Lescop.isLescopInvariant_iff_walkerValue hM _).1 ((hv w hw M hM _).2 rfl))
  exact ⟨fun hl => (hu lam hl).trans h, fun hl => hl ▸ h ▸ hw⟩

end Published3.Links.WalkerValue
