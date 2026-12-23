import Canon.Lemmas.Links2.Surface.PairedCurves

/-!
# Paired curves and symplectic systems

The proofs consider closed curves of a manifold that cross in pairs, describing smoothness, the
absence of cusps and the crossings by the velocities of the curves.  For curves inside a surface
such a family is the same thing as a symplectic system, which consists of smooth embeddings of the
circle.  The proofs also use such families in manifolds that contain a surface.

## Main results

* `Published2.Links.Surface.isPairedCurves_iff`: inside a surface, paired curves are the symplectic
  systems.
* `Published2.Links.Surface.isPairedCurves_comp_iff`: the same for curves of a surface that is
  mapped into a manifold by an injective immersion.
-/

open Function Module Set
open scoped ContDiff Manifold

namespace Published2.Links.Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- **Paired curves inside a surface** are the symplectic systems. -/
theorem isPairedCurves_iff [T2Space S] [IsManifold J ∞ S] (hE : finrank ℝ E = 2) {g : ℕ}
    {c : Fin g ⊕ Fin g → C(Circle, S)} (hc : ∀ x z, J.IsInteriorPoint (c x z)) :
    _root_.Surface.IsPairedCurves J c ↔
      IsSymplecticSystem J (fun i => c (.inl i)) fun i => c (.inr i) :=
  SymplecticSystem.isPairedCurves_iff hE hc

/-- Smooth curves inside a surface are a symplectic system exactly when an injective
immersion into a manifold carries them to paired curves. -/
theorem isPairedCurves_comp_iff [T2Space S] [IsManifold J ∞ S] (hE : finrank ℝ E = 2) {g : ℕ}
    {c : Fin g ⊕ Fin g → C(Circle, S)} (hc : ∀ x z, J.IsInteriorPoint (c x z))
    (hsm : ∀ x, ContMDiff (𝓡 1) J ∞ (c x)) {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I : ModelWithCorners ℝ E' H'} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H' X] (Φ : C(S, X)) (hΦ : ContMDiff J I ∞ Φ)
    (hinj : Injective Φ) (hd : ∀ x, Injective (mfderiv J I Φ x)) :
    (_root_.Surface.IsPairedCurves I fun x => Φ.comp (c x)) ↔
      IsSymplecticSystem J (fun i => c (.inl i)) fun i => c (.inr i) := by
  rw [← isPairedCurves_iff hE hc]
  exact ⟨.of_comp Φ hΦ hinj fun x => SymplecticSystem.contMDiff_iff.1 (hsm x),
    fun h => h.map Φ hΦ hinj hd⟩

end Published2.Links.Surface
