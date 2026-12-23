import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Twists.Smooth
import Canon.Surface.HomeoDehnTwist
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation

/-!
# Transport of twists along homeomorphisms of closed oriented surfaces

An orientation-preserving homeomorphism `h : S → S'` of closed oriented surfaces carries the
left-handed Dehn twist about a curve to that about the image curve, under the conjugation
`Surface.homeoModEquiv`.

## Main results

* `FurtherProofs.DInvariant.Surface.IsLeftDehnTwist.transport`: twists are carried.
-/

open Set Function Topology

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S']
  {o : Manifold.Orientation (𝓡 2) S} {o' : Manifold.Orientation (𝓡 2) S'} {g : ℕ}

omit [T2Space S] in
/-- A diffeomorphism preserving orientation carries the conjugated right-handed twist: the
annulus and the diffeomorphism supported in it go to such data about the image curve. -/
theorem exists_isDehnTwist_image (D : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S') (hD : o.Preserves o' D) [T2Space S]
    {c : Set S} {φ : Surface.Mod o (∅ : Set S)} (h : IsDehnTwist o ∅ c φ) :
    ∃ (f : diffeoGroup o (∅ : Set S)) (f' : diffeoGroup o' (∅ : Set S')),
      QuotientGroup.mk f = φ ∧ (f' : S' ≃ₜ S') = conjHomeo D.symm.toHomeomorph (f : S ≃ₜ S) ∧
      IsDehnTwist o' ∅ (D '' c) (QuotientGroup.mk f') := by
  obtain ⟨e, f, he, hsm, hor, -, hc, hfe, hfo, hcl⟩ := h
  have hmem : conjHomeo D.symm.toHomeomorph (f : S ≃ₜ S) ∈ diffeoGroup o' (∅ : Set S') :=
    conjHomeo_mem_diffeoGroup D.symm (preserves_diffeomorph_symm D hD) f.2
  refine ⟨f, ⟨_, hmem⟩, hcl, rfl, D ∘ e, ⟨_, hmem⟩, D.toHomeomorph.isEmbedding.comp he,
    D.contMDiff.comp hsm, fun x => ?_, disjoint_empty _, ?_, fun p => ?_, fun x hx => ?_, rfl⟩
  · exact Manifold.Orientation.PreservesAt.comp (hD (e x)) (hor x)
      (D.mdifferentiable (by simp) _) (hsm.mdifferentiableAt (by simp))
  · rw [← hc, image_image]
    rfl
  · show D ((f : S ≃ₜ S) (D.symm (D (e p)))) = _
    rw [D.symm_apply_apply, hfe]
    rfl
  · show D ((f : S ≃ₜ S) (D.symm x)) = x
    rw [hfo _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, D.apply_symm_apply]

/-- A homeomorphism preserving orientation carries left-handed Dehn twists to left-handed Dehn
twists about the image curves. -/
theorem IsLeftDehnTwist.transport {Sg : ClosedOriented S g} {Sg' : ClosedOriented S' g}
    {h : S ≃ₜ S'} (hh : Sg.orientation.HomeomorphPreserves Sg'.orientation h) {a : Set S}
    {φ : HomeoMod Sg.orientation (∅ : Set S)} (hφ : IsLeftDehnTwist Sg.orientation a φ) :
    IsLeftDehnTwist Sg'.orientation (h '' a) (homeoModEquiv hh φ) := by
  obtain ⟨k, f, f', c₀, hf', hpos, hkc, rfl⟩ := hφ
  obtain ⟨D, hD⟩ := Sg.exists_diffeomorph_preserves Sg'
  obtain ⟨d, d', hdcl, hd', hdt⟩ := exists_isDehnTwist_image D hD hpos
  have hpD : Sg.orientation.HomeomorphPreserves Sg'.orientation D.toHomeomorph :=
    Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun x _ => D.mdifferentiable (by simp) x) fun x _ => hD x
  set u : homeoGroup Sg'.orientation (∅ : Set S') := ⟨D.toHomeomorph.symm.trans h,
    mem_homeoGroup_empty ((hpD.symm_of_isInteriorPoint fun _ _ =>
      BoundarylessManifold.isInteriorPoint).trans_of_isInteriorPoint hh fun _ _ =>
        BoundarylessManifold.isInteriorPoint)⟩ with hu
  set F : homeoGroup Sg.orientation (∅ : Set S) := ⟨_, diffeoGroup_le_homeoGroup ∅ (d⁻¹).2⟩
  have hF : (QuotientGroup.mk f : HomeoMod Sg.orientation (∅ : Set S)) = QuotientGroup.mk F := by
    refine HomeoMod.mk_eq_mk_of_mod hf' (f' := d⁻¹) rfl ?_
    rw [QuotientGroup.mk_inv, hdcl, inv_inv]
  refine ⟨homeoGroupEquiv hh k * u, ⟨_, diffeoGroup_le_homeoGroup ∅ (d'⁻¹).2⟩, d'⁻¹, D '' c₀,
    rfl, ?_, ?_, ?_⟩
  · rwa [IsPositiveDehnTwist, QuotientGroup.mk_inv, inv_inv]
  · rw [← hkc, image_image, image_image]
    refine image_congr fun z _ => ?_
    show h ((k : S ≃ₜ S) (h.symm (h (D.symm (D z))))) = _
    rw [h.symm_apply_apply, D.symm_apply_apply]
  · have key : (QuotientGroup.mk (k * f * k⁻¹) : HomeoMod Sg.orientation (∅ : Set S)) =
        QuotientGroup.mk (k * F * k⁻¹) :=
      congrArg (fun y => (QuotientGroup.mk k : HomeoMod Sg.orientation (∅ : Set S)) * y *
        (QuotientGroup.mk k)⁻¹) hF
    rw [key, homeoModEquiv_mk]
    refine congrArg QuotientGroup.mk (Subtype.ext (Homeomorph.ext fun z => ?_))
    rw [homeoGroupEquiv_apply]
    show h ((k : S ≃ₜ S) (h.symm (h (D.symm ((d' : S' ≃ₜ S').symm
      (D (h.symm (h ((k : S ≃ₜ S).symm (h.symm z)))))))))) =
        h ((k : S ≃ₜ S) ((d : S ≃ₜ S).symm ((k : S ≃ₜ S).symm (h.symm z))))
    rw [hd', h.symm_apply_apply, h.symm_apply_apply, conjHomeo_symm_apply]
    simp

end FurtherProofs.DInvariant.Surface
