import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Based.CONT.Family.Matching
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.OrientationPullback

/-!
# Hat classes carried to the image diagram

A diffeomorphism of the symmetric products that is entrywise a diffeomorphism of the surfaces on
the tori and homotopic to it on Whitney discs carries each class to its image class.  So it carries
hat classes to hat classes, and their orbits for a path to the orbits for the carried path.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.image_torus_push`: the tori.
* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.classImage_eq_pushClass`: the classes.
* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.isHatClass_pushClass_iff`: hat classes.
* `FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram.finite_unparametrizedModuli_of_pushClass`:
  finitely many orbits.
-/

open scoped Manifold ContDiff Topology

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.SymFamily

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram

open _root_.FarFloer.Based

open FurtherProofs.DInvariant

variable (D : BasedDiagram) {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  [RiemannSurface T] [Nonempty T] (h : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T)
  (hh : IsOrientationPreservingOn h univ)
  {Φ : SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace T D.d}

/-- A diffeomorphism that is entrywise `h` on a torus carries it onto the image torus. -/
theorem image_torus_push {c : Fin D.d → Circle → D.Surface}
    (hc : ∀ s ∈ torus (range ∘ c), Φ s = symmetricHomeomorph h s) :
    Φ '' torus (range ∘ c) = torus (range ∘ fun i => h ∘ c i) := by
  refine subset_antisymm (image_subset_iff.2 fun s hs => ?_) fun s hs => ?_
  · show Φ s ∈ torus (range ∘ fun i => h ∘ c i)
    rw [hc s hs]
    exact D.mapsTo_push h c hs
  · have h1 := D.mapsTo_push_symm h c hs
    exact ⟨_, h1, (hc _ h1).trans ((symmetricHomeomorph h).apply_symm_apply s)⟩

variable (hA : ∀ s ∈ torus (range ∘ D.lower), Φ s = symmetricHomeomorph h s)
  (hB : ∀ s ∈ torus (range ∘ D.upper), Φ s = symmetricHomeomorph h s)
  (hΦ : ∀ (x y : D.Generator)
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
    IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y u →
      ((Φ.toHomeomorph : C(_, _)).comp u).HomotopicWith
        ((symmetricMap h).comp u)
        (IsWhitneyDisk (torus (range ∘ (D.pushforward h hh).lower))
          (torus (range ∘ (D.pushforward h hh).upper))
          (symmetricHomeomorph h x.1) (symmetricHomeomorph h y.1)))

include hΦ in
/-- The image of a class is the image class. -/
theorem classImage_eq_pushClass (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    Sutured.classImage (Tα' := torus (range ∘ (D.pushforward h hh).lower))
        (Tβ' := torus (range ∘ (D.pushforward h hh).upper)) (D.image_torus_push h hA)
        (D.image_torus_push h hB) (hA _ x.2.1) (hA _ y.2.1) φ =
      D.pushClass h hh x.1 y.1 φ := by
  obtain ⟨u⟩ := φ
  exact Quot.sound (hΦ x y u.1 u.2)

/-- The image of a hat class is a hat class. -/
theorem isHatClass_pushClass_iff (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) :
    IsHatClass (D.pushforward h hh) (D.pushGenerator h hh x) (D.pushGenerator h hh y)
      (D.pushClass h hh x.1 y.1 φ) ↔ IsHatClass D x y φ :=
  and_congr (forall_congr' fun μ => iff_congr (D.isMaslovIndex_pushClass_iff h hh x y φ μ) Iff.rfl)
    (forall₂_congr fun i n =>
      iff_congr (D.isClassMultiplicity_pushClass_iff h hh x.1 y.1 φ (D.w i) n) Iff.rfl)

include hA hB hΦ in
/-- **Finitely many orbits.**  When the carried path has finitely many orbits in the image class,
so has the path in the class. -/
theorem finite_unparametrizedModuli_of_pushClass
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace T D.d)}
    (hJ : ModuliTransport.Intertwines Φ J J') (x y : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
    (hfin : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J' (torus (range ∘ (D.pushforward h hh).lower))
      (torus (range ∘ (D.pushforward h hh).upper)) (symmetricHomeomorph h x.1)
      (symmetricHomeomorph h y.1) (D.pushClass h hh x.1 y.1 φ)).Finite) :
    (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x.1 y.1 φ).Finite := by
  have key : ∀ (a' b' : SymmetricProductSpace T D.d) (ha : Φ x.1 = a') (hb : Φ y.1 = b'),
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J'
        (torus (range ∘ (D.pushforward h hh).lower)) (torus (range ∘ (D.pushforward h hh).upper))
        a' b' (Sutured.classImage (D.image_torus_push h hA) (D.image_torus_push h hB) ha hb
          φ)).Finite →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Finite := by
    rintro _ _ rfl rfl hf
    rw [Sutured.unparametrizedModuli_classImage (D.image_torus_push h hA)
      (D.image_torus_push h hB) hJ φ] at hf
    exact hf.of_finite_image (image_injective.2 (ModuliTransport.compEquiv Φ).injective).injOn
  refine key _ _ (hA _ x.2.1) (hA _ y.2.1) ?_
  have h0 := hfin
  rw [← D.classImage_eq_pushClass h hh hA hB hΦ x y φ] at h0
  exact h0

end FurtherProofs.DInvariant.FarFloer.Based.BasedDiagram

end
