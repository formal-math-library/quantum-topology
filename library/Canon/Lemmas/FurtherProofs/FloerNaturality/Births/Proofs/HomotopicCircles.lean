/-
Homotopic circles of a based surface are carried to each other by trivial diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Bridge.Proofs.Sutured.Moves.Slides.PlaneTransfer
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.GenericStructureExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Isotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedSurface

/-!
# Homotopic circles of a based surface

A based surface is diffeomorphic to a closed Riemann surface. Isotopies of circles there give based
diffeomorphisms that are isotopic to the identity.

## Main results

* `FurtherProofs.FloerNaturality.BasedSurface.exists_complexStructure`: the Riemann surface.
* `FurtherProofs.FloerNaturality.BasedSurface.exists_isTrivial_of_diffeotopy`: ends of isotopies.
* `FurtherProofs.FloerNaturality.BasedSurface.exists_isTrivial_of_homotopic`: homotopic circles.
-/

noncomputable section

open FurtherProofs.DInvariant
open Set Function Topology Canon FloerAnalysis
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.FloerNaturality

namespace BasedSurface

/-- A based surface is diffeomorphic to a closed Riemann surface. -/
theorem exists_complexStructure (F : BasedSurface) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : CompactSpace S) (_ : ConnectedSpace S), Nonempty (S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) := by
  obtain ⟨n, e, -⟩ := StandardSurface.exists_diffeomorph_standardSurface F.surface
  obtain ⟨S, _, _, _, _, _, _, _, -, Φ, -⟩ :=
    FloerAnalysis.Diag.exists_generic_complexStructure
      ((StableMappingClass.isOfType_closedModel n).of_homeomorph e.toHomeomorph.symm)
      (.ofOther F.surface.orientation) (finite_empty (α := F))
  exact ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ⟨Φ⟩⟩

variable {F : BasedSurface} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The end of an isotopy of a diffeomorphic surface that fixes the basepoint. -/
theorem exists_isTrivial_of_diffeotopy (Φ : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F)
    (D : ℝ → S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S)
    (hD : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => D p.1 p.2)
    (hD' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => (D p.1).symm p.2)
    (h0 : ∀ x, D 0 x = x) (hw : ∀ t, D t (Φ.symm F.point) = Φ.symm F.point) :
    ∃ g : F.Diffeo F, g.IsTrivial ∧ ∀ x, g (Φ x) = Φ (D 1 x) := by
  have h : IsSmoothlyIsotopicToId (𝓡 2) {F.point} ((Φ.symm.trans (D 1)).trans Φ) := by
    refine ⟨fun p => Φ (D p.1 (Φ.symm p.2)), fun p => Φ ((D p.1).symm (Φ.symm p.2)),
      Φ.contMDiff.comp (hD.comp (contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd))),
      Φ.contMDiff.comp (hD'.comp (contMDiff_fst.prodMk (Φ.symm.contMDiff.comp contMDiff_snd))),
      fun t x => by simp, fun t x => by simp, ?_, fun x => by simp [h0], fun x => rfl⟩
    rintro t _ rfl
    simp [hw]
  exact ⟨⟨(Φ.symm.trans (D 1)).trans Φ, h.isOrientationPreserving _,
    by simp [hw]⟩, h, fun x => congrArg (fun y => Φ (D 1 y)) (Φ.symm_apply_apply x)⟩

/-- **Homotopic circles.** A circle that does not separate the surface and is homotopic to a second
one off a closed set with the basepoint is carried there by a trivial diffeomorphism that fixes the
set. -/
theorem exists_isTrivial_of_homotopic {c c' : SimpleClosedCurve (𝓡 2) F} {W : Set F}
    (hW : IsClosed W) (hw : F.point ∈ W) (hc : IsPreconnected c.rangeᶜ) {H : I × Circle → F}
    (hH : Continuous H) (hi0 : Injective fun u => H (0, u)) (hi1 : Injective fun u => H (1, u))
    (hr0 : (range fun u => H (0, u)) = c.range) (hr1 : (range fun u => H (1, u)) = c'.range)
    (hHW : ∀ p, H p ∉ W) :
    ∃ g : F.Diffeo F, g.IsTrivial ∧ g '' c.range = c'.range ∧ ∀ x ∈ W, g x = x := by
  obtain ⟨S, _, _, _, _, _, ⟨Φ⟩⟩ := F.exists_complexStructure
  have hS : IsManifold 𝓘(ℝ, ℂ) ∞ S := RiemannSurface.isManifold_real
  obtain ⟨d, hd, hdr⟩ := Sutured.Slides.exists_circle_of_curve Φ c
  obtain ⟨d', hd', hdr'⟩ := Sutured.Slides.exists_circle_of_curve Φ c'
  have hback : ∀ A : Set S, Φ.symm '' (Φ '' A) = A := fun A => by
    rw [image_image]
    simp
  have hr : ∀ (r : I) (e : Circle → S) (z : SimpleClosedCurve (𝓡 2) F),
      (range fun u => H (r, u)) = z.range → Φ '' range e = z.range →
        (range fun u => Φ.symm (H (r, u))) = range e := fun r e z h h' => by
    rw [range_comp' Φ.symm fun u => H (r, u), h, ← h', hback]
  obtain ⟨L, hL, hLW, A, hA⟩ := FloerTheory.AbsoluteGrading.exists_ambientIsotopy_of_homotopic
    (W := Φ ⁻¹' W) (hW.preimage Φ.continuous) ⟨Φ.symm F.point, by simpa using hw⟩ hd hd'
    (by
      rw [← hback (range d), hdr, show (Φ.symm '' c.range)ᶜ = Φ.symm '' c.rangeᶜ from
        (image_compl_eq Φ.symm.bijective).symm]
      exact hc.image _ Φ.symm.continuous.continuousOn)
    (F := fun p => Φ.symm (H p)) (Φ.symm.continuous.comp hH) (Φ.symm.injective.comp hi0)
    (Φ.symm.injective.comp hi1) (hr 0 d c hr0 hdr) (hr 1 d' c' hr1 hdr')
    (fun p h => hHW p (by simpa using h))
  have hfix : ∀ t, ∀ x ∈ Φ ⁻¹' W, A.map t x = x := fun t x hx =>
    A.map_eq_self t x fun h => disjoint_left.1 hLW h hx
  obtain ⟨g, hg, hgA⟩ := exists_isTrivial_of_diffeotopy Φ A.map A.contMDiff_map A.contMDiff_symm
    A.map_zero fun t => hfix t _ (by simpa using hw)
  refine ⟨g, hg, ?_, fun x hx => ?_⟩
  · rw [← hdr, ← hdr', ← hA, image_image, image_image]
    exact image_congr fun x _ => hgA x
  · have h := hgA (Φ.symm x)
    rwa [hfix 1 _ (by simpa using hx), Φ.apply_symm_apply] at h

end BasedSurface

end FurtherProofs.FloerNaturality
