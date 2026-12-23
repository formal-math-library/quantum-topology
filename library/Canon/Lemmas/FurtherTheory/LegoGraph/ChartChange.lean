/-
The change between two charts of one pair of pants, without the files of proofs.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.GenusZero.Planar.PantsEmbedding
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.Manifold.HalfSpaceLocalInverse
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.Surface.PantsSurface
import Canon.Lemmas.Topology.ClosedLift

/-!
# The change of charts of a pair of pants

Two charts of one pair of pants differ by a homeomorphism of the closed model.  This is stated
here for the use of tests, which import no files of proofs.

## Main result

* `FurtherTheory.LegoGraph.exists_chartTransition`.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open Surface hiding holeCentre
open Surface.Planar BordismPresentation BordismPresentation.GenusZero BordismPresentation.Markings

noncomputable section

namespace FurtherTheory.LegoGraph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {D : Set (Set S)} {V : Set S} {φ ψ : ℂ → S}

/-- **The change of charts.**  Two charts of one pair of pants differ by a homeomorphism of the
closed standard pair of pants. -/
theorem exists_chartTransition (hφ : IsPieceChart X D V 2 pantsHoles φ)
    (hψ : IsPieceChart X D V 2 pantsHoles ψ)
    (he : φ '' openHoledDisc 2 pantsHoles = ψ '' openHoledDisc 2 pantsHoles) :
    ∃ g g' : ℂ → ℂ, ContinuousOn g (holedDisc 2 pantsHoles) ∧
      ContinuousOn g' (holedDisc 2 pantsHoles) ∧
      MapsTo g (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      MapsTo g' (holedDisc 2 pantsHoles) (holedDisc 2 pantsHoles) ∧
      LeftInvOn g' g (holedDisc 2 pantsHoles) ∧ RightInvOn g' g (holedDisc 2 pantsHoles) ∧
      EqOn (φ ∘ g) ψ (holedDisc 2 pantsHoles) ∧
      ∀ z ∈ holedDisc 2 pantsHoles,
        g z ∈ openHoledDisc 2 pantsHoles ↔ z ∈ openHoledDisc 2 pantsHoles := by
  have := X.t2Space
  have : CompactSpace PantsModel.Pants := PantsModel.eSurface.compactSpace
  set X₀ : Set PantsModel.Pants := Subtype.val ⁻¹' openHoledDisc 2 pantsHoles with hX₀
  have hmem : ∀ p : PantsModel.Pants, (p : ℂ) ∈ holedDisc 2 pantsHoles := fun p =>
    PantsModel.carrier_eq.subset p.2
  have key : ∀ {χ : ℂ → S}, IsPieceChart X D V 2 pantsHoles χ →
      Continuous (fun p : PantsModel.Pants => χ p) ∧
      IsClosedMap (fun p : PantsModel.Pants => χ p) ∧
      (∀ x, ((fun p : PantsModel.Pants => χ p) ⁻¹' {x}).Finite) ∧
      InjOn (fun p : PantsModel.Pants => χ p) X₀ ∧
      (fun p : PantsModel.Pants => χ p) ⁻¹' ((fun p : PantsModel.Pants => χ p) '' X₀) = X₀ ∧
      (fun p : PantsModel.Pants => χ p) '' X₀ = χ '' openHoledDisc 2 pantsHoles := by
    intro χ hχ
    have hc : Continuous fun p : PantsModel.Pants => χ p :=
      hχ.1.comp_continuous continuous_subtype_val hmem
    have himg : (fun p : PantsModel.Pants => χ p) '' X₀ = χ '' openHoledDisc 2 pantsHoles := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_image_of_mem χ hp
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨z, PantsModel.carrier_eq.symm.subset (openHoledDisc_subset 2 _ hz)⟩, hz, rfl⟩
    refine ⟨hc, hc.isClosedMap, fun x => ?_,
      fun a ha b hb h => Subtype.ext (hχ.2.1 ha hb h), ?_, himg⟩
    · refine Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
      have hfin : (insert (openHoledDisc 2 pantsHoles) (circles 2 pantsHoles)).Finite :=
        (((pantsHoles.finite_toSet).image _).insert _).insert _
      refine (hfin.biUnion (t := fun A => A ∩ χ ⁻¹' {x}) fun A hA => ?_).subset ?_
      · refine Set.Subsingleton.finite fun a ha b hb => ?_
        rcases hA with rfl | hA
        · exact hχ.2.1 ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
        · exact (hχ.2.2.2.2.1 A hA).1 ha.1 hb.1 (Eq.trans ha.2 hb.2.symm)
      · rintro _ ⟨p, hp, rfl⟩
        rcases mem_pants_iff.1 (hmem p) with h | ⟨C, hC, h⟩
        · exact mem_biUnion (mem_insert _ _) ⟨h, hp⟩
        · exact mem_biUnion (mem_insert_of_mem _ hC) ⟨h, hp⟩
    · refine Subset.antisymm (fun p hp => ?_) (subset_preimage_image _ _)
      rw [himg] at hp
      exact mem_open_of_apply_mem hχ (hmem p) hp
  obtain ⟨hπc, hπcl, hπfin, hπinj, hπsat, hπimg⟩ := key hφ
  obtain ⟨hψc, hψcl, hψfin, hψinj, hψsat, hψimg⟩ := key hψ
  have hX₀' : ((𝓡∂ 2).boundary PantsModel.Pants)ᶜ = X₀ := by
    rw [hX₀, PantsModel.pants.boundary_eq, ← PantsModel.inner_eq]
    ext p
    simp
  obtain ⟨G, hG⟩ := IsClosedMap.exists_homeomorph_lift hπcl hπc hπfin hψcl hψc hψfin
    (by
      rw [← hX₀', ModelWithCorners.compl_boundary]
      exact ModelWithCorners.dense_interior (I := 𝓡∂ 2) (M := PantsModel.Pants))
    hπinj hπsat hψinj hψsat (by rw [hπimg, hψimg, he]) (fun p N hN => by
      obtain ⟨B, hB, hpB, hBN, hpre⟩ :=
        Manifold.HalfSpace.exists_isOpen_isPreconnected_inter_interior (n := 2) p hN
      exact ⟨B, hB.mem_nhds hpB, hBN, by rwa [← hX₀', ModelWithCorners.compl_boundary]⟩)
  have hlift : ∀ z ∈ holedDisc 2 pantsHoles, ((PantsModel.lift z : PantsModel.Pants) : ℂ) = z :=
    fun z hz => PantsModel.val_lift (PantsModel.carrier_eq.symm.subset hz)
  have hcon : ∀ e : PantsModel.Pants ≃ₜ PantsModel.Pants,
      ContinuousOn (fun z => (e (PantsModel.lift z) : ℂ)) (holedDisc 2 pantsHoles) := fun e =>
    (continuous_subtype_val.comp e.continuous).comp_continuousOn
      (PantsModel.carrier_eq ▸ PantsModel.continuousOn_lift)
  refine ⟨fun z => (G (PantsModel.lift z) : ℂ), fun z => (G.symm (PantsModel.lift z) : ℂ),
    hcon G, hcon G.symm, fun z _ => hmem _, fun z _ => hmem _, fun z hz => ?_, fun z hz => ?_,
    fun z hz => ?_, fun z hz => ?_⟩
  · simp only [PantsModel.lift_val, Homeomorph.symm_apply_apply, hlift z hz]
  · simp only [PantsModel.lift_val, Homeomorph.apply_symm_apply, hlift z hz]
  · exact (hG _).trans (congrArg ψ (hlift z hz))
  · refine ⟨fun h => mem_open_of_apply_mem hψ hz ?_, fun h => mem_open_of_apply_mem hφ (hmem _) ?_⟩
    · rw [← congrArg ψ (hlift z hz), ← hG, ← he]
      exact mem_image_of_mem φ h
    · rw [hG, hlift z hz, he]
      exact mem_image_of_mem ψ h

end FurtherTheory.LegoGraph
