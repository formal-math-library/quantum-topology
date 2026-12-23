/-
The SO(3) invariant of the proofs and the official one.
-/
import Canon.Bridge.Proofs.Export.Invariant.SO3KirbyMelvin
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.MultiplicativeValue
import Canon.WRT.ClosedVolume.Proofs.ConjectureProofs.Value

/-!
# The `SO(3)` invariant of 3-manifolds

The proofs define the `SO(3)` Reshetikhin–Turaev invariant `⟨M⟩'_r` at every primitive `2r`-th root
of unity, by the Kirby colour with the even colours.  The official `WRT.IsSO3Value` is made for the
root `exp(π i / r)` and uses all colours.  At this root the two agree for all manifolds.  At the
other roots the official notion is `Export.IsSO3KirbyMelvinValue`, normalised to be `1` on the
3-sphere; the invariant of the proofs is `η'_r` times it.

## Main results

* `Published2.Links.SurgeryInvariant.isSO3RTInvariant_iff`: at `exp(π i / r)`, for all manifolds.
* `Published2.Links.SurgeryInvariant.isSO3RTInvariant_iff_kirbyMelvin`: at every root of unity.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SurgeryInvariant

variable {M : Canon.ClosedOrientedManifold 3} {r : ℕ} {z : ℂ}

/-- At the root of unity `exp(π i / r)` the `SO(3)` invariant of the proofs is the official one, for
every closed oriented 3-manifold and every level `r`; each is defined when the other is. -/
theorem isSO3RTInvariant_iff :
    M.IsSO3RTInvariant r (WRT.IsSO3Value.root r) z ↔
      WRT.IsSO3Value r M.carrier (Manifold.Orientation.ofOther M.orientation) z := by
  have key : ∀ {x : ℂ}, WRT.IsSO3Value r M.carrier (Manifold.Orientation.ofOther M.orientation) x →
      M.IsSO3RTInvariant r (WRT.IsSO3Value.root r) x := fun h => h.isSO3RTInvariant (.refl _)
  refine ⟨fun h => ?_, key⟩
  have := h.connectedSpace
  obtain ⟨x, hx, -⟩ := ConjectureProofs.ChenYang.existsUnique_isSO3Value
    (Manifold.Orientation.ofOther M.orientation) h.1.2.1 h.1.1
  rwa [h.eq (key hx)]

/-- On a connected manifold the value of the proofs is `η'_r` times the official value that is
normalised on the 3-sphere. -/
private theorem eq_eta_mul {a : ℂˣ} {w : ℂ} (h : M.IsSO3RTInvariant r a z)
    (hw : Export.IsSO3KirbyMelvinValue r a M.carrier
      (Manifold.Orientation.ofOther M.orientation) w) :
    z = WRT.eta r a * w := by
  have := h.connectedSpace
  obtain ⟨⟨h3, hr, ha⟩, -⟩ := id h
  obtain ⟨-, k, U, v, hU, hc, hv, rfl⟩ := hw
  have hk : k = 1 := (Export.SO3Colours.card_eq_of_components hU hc).trans
    (Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩)
  subst hk
  have hm := Export.SO3Colours.isMultiplicativeSO3RTInvariant_of_components hr h3 ha
    (oM := Manifold.Orientation.ofOther M.orientation) hc
    (w := fun i => Canon.LinkDiagram.so3Eta r a * v i)
    (fun i T hT => by
      obtain ⟨D, o, f, hD, hi⟩ := hv i
      rw [hi]
      exact Export.SO3Colours.eta_mul_diagramValue_isSO3RTInvariant hr h3 ha hD hT)
    (X := M) (.refl _)
  rw [(M.existsUnique_isMultiplicativeSO3RTInvariant h3 hr ha).unique
    (Canon.ClosedOrientedManifold.IsMultiplicativeSO3RTInvariant.of_isSO3RTInvariant h) hm]
  simp [WRT.eta_eq_so3Eta]

/-- At every unit `a`, the number `z` is a value of the `SO(3)` invariant of the proofs on the
closed oriented 3-manifold `M` exactly when `M` is connected, `a` is a primitive `2r`-th root of
unity and `z` is `η'_r` times the official value of `M` that is normalised to be `1` on the
3-sphere. -/
theorem isSO3RTInvariant_iff_kirbyMelvin {a : ℂˣ} :
    M.IsSO3RTInvariant r a z ↔ ConnectedSpace M.carrier ∧ IsPrimitiveRoot (a : ℂ) (2 * r) ∧
      ∃ w, Export.IsSO3KirbyMelvinValue r a M.carrier
        (Manifold.Orientation.ofOther M.orientation) w ∧ z = WRT.eta r a * w := by
  constructor
  · intro h
    obtain ⟨w, hw, -⟩ := Export.SO3Colours.existsUnique_kirbyMelvinValue
      (BordismB.ClosedOrientedManifold.ofOther M) r h.1.1 h.1.2.1 a h.1.2.2
    exact ⟨h.connectedSpace, h.1.2.2, w, hw, eq_eta_mul h hw⟩
  · rintro ⟨_, ha, w, hw, rfl⟩
    obtain ⟨x, hx⟩ := M.exists_isSO3RTInvariant hw.1.1 hw.1.2.1 ha
    rwa [← eq_eta_mul hx hw]

end Published2.Links.SurgeryInvariant

end
