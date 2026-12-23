import Canon.Lemmas.SharedLemmasB.Proofs.StandardHandlebody

/-!
# The standard handlebody

The standard handlebody of genus `g` is the closed unit ball of `ℝ³` without `g` vertical tunnels in
`standardHandlebody g`, and the product of a disc with `g` holes and the unit interval in
`Canon.standardHandlebody g`. A homeomorphism of the ambient spaces carries the one onto the other,
so the same spaces are handlebodies of genus `g` for both.

## Main results

* `Published.Links.ThreeManifold.exists_homeomorph_image_standardHandlebody`: the two models agree.
* `Published.Links.ThreeManifold.isHandlebody_iff`: the handlebodies of genus `g` are the same.
-/

open Set

namespace Published.Links.ThreeManifold

/-- **The two standard handlebodies agree.** For each genus `g`, a homeomorphism of `ℝ³` with
`ℂ × ℝ` carries `standardHandlebody g`, the ball without `g` tunnels, onto
`Canon.standardHandlebody g`, the thickened disc with `g` holes. It carries the boundary surface
of the one onto the boundary surface of the other. -/
theorem exists_homeomorph_image_standardHandlebody (g : ℕ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ,
      Θ '' standardHandlebody g = Canon.standardHandlebody g ∧
        Θ '' frontier (standardHandlebody g) = frontier (Canon.standardHandlebody g) := by
  obtain ⟨Θ, hΘ⟩ := SharedLemmasB.exists_homeomorph_standardHandlebody g
  have h : Θ '' standardHandlebody g = Canon.standardHandlebody g := by
    rw [← show Θ ⁻¹' Canon.standardHandlebody g = standardHandlebody g from ext hΘ,
      image_preimage_eq _ Θ.surjective]
  exact ⟨Θ, h, by rw [Θ.image_frontier, h]⟩

/-- A space is a handlebody of genus `g` in the sense of `Canon.IsHandlebody` exactly when it is
homeomorphic to `standardHandlebody g`. -/
theorem isHandlebody_iff (g : ℕ) (X : Type*) [TopologicalSpace X] :
    Canon.IsHandlebody g X ↔ Nonempty (X ≃ₜ standardHandlebody g) := by
  obtain ⟨Θ, hΘ, -⟩ := exists_homeomorph_image_standardHandlebody g
  let e : standardHandlebody g ≃ₜ Canon.standardHandlebody g :=
    (Θ.image _).trans (Homeomorph.setCongr hΘ)
  exact ⟨fun ⟨φ⟩ => ⟨φ.trans e.symm⟩, fun ⟨φ⟩ => ⟨φ.trans e⟩⟩

end Published.Links.ThreeManifold
