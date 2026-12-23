/-
Closed ribbon graphs in oriented three-manifolds are upright in some chart.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.Drawable
import Canon.Lemmas.Checks.TwistOrder.Region
import Canon.Lemmas.Manifold.SquareRootDouble.Orientation
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.OpenPiece

/-!
# Drawing ribbon graphs in open three-manifolds

A ribbon graph in an oriented three-manifold lies in a compact region with smooth boundary.  The
double of this region is a closed manifold, where a neighbourhood of the graph embeds in space.  So
a closed ribbon graph is upright in some chart, also when the manifold is not compact.

## Main results

* `Published2.Links.RibbonSkein.exists_spaceMap_image`: a neighbourhood embeds in space.
* `Published2.Links.RibbonSkein.exists_isUprightIn`: a closed graph is upright in some chart.
-/

universe v u

open CategoryTheory MonoidalCategory Function Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.RibbonSkein

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph PreservesOrientationAt
  TangleEnd standardOrientation)
open _root_.RibbonSkein.OtherBridge (IsUprightIn SpaceChart exists_upright_chart)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M]

/-- A ribbon graph in an oriented three-manifold has a neighbourhood that embeds in space, keeping
orientations. -/
theorem exists_spaceMap_image {κ : Type*}
    {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*} (o : Manifold.Orientation (𝓡 3) M)
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) :
    ∃ (N : Set M) (D : M → EuclideanSpace ℝ (Fin 3)), IsOpen N ∧ T.image ⊆ N ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ D N ∧ InjOn D N ∧
      ∀ x ∈ N, PreservesOrientationAt o.toOther (standardOrientation 3) D x := by
  classical
  obtain ⟨f, h, hc, h1, -⟩ := Checks.TwistOrder.exists_regularZero (n := 3) T.isCompact_image
    isOpen_univ (subset_univ _)
  have := h.compactSpace hc
  obtain ⟨R, hR, -⟩ := h.exists_orientation o
  obtain ⟨T', -, hT'⟩ := T.exists_map_val h.posRegion fun x hx =>
    (one_pos.trans_eq (h1.self_of_nhdsSet x hx).symm :)
  have hsd : MDifferentiable (𝓡 3) (𝓡 3) h.sheet := h.contMDiff_sheet.mdifferentiable (by simp)
  have hpd : MDifferentiable (𝓡 3) (𝓡 3) h.proj := h.contMDiff_proj.mdifferentiable (by simp)
  have hsheet : ∀ p, Injective (mfderiv (𝓡 3) (𝓡 3) h.sheet p) := fun p => by
    have hcomp : h.proj ∘ h.sheet = ((↑) : h.posRegion → M) := rfl
    have hinj := Canon.injective_mfderiv_opens_val_of_isManifold (I := 𝓡 3) h.posRegion p
    rw [← hcomp, mfderiv_comp p (hpd _) (hsd p)] at hinj
    exact Injective.of_comp hinj
  have hinjs : Injective h.sheet := fun p q e => Subtype.ext (congrArg h.proj e)
  obtain ⟨N, D, hN, hTN, hD, hinj, hpos⟩ := _root_.RibbonSkein.OtherBridge.exists_spaceMap_image
    R.toOther (T'.map h.contMDiff_sheet hinjs hsheet)
  set E : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    if hx : x ∈ h.posRegion then D (h.sheet ⟨x, hx⟩) else 0
  have hE : ∀ p : h.posRegion, E p = D (h.sheet p) := fun p => dif_pos p.2
  have hsm : ∀ p, h.sheet p ∈ N → ContMDiffAt (𝓡 3) (𝓡 3) ∞ E p := fun p hp => by
    refine (contMDiffAt_subtype_iff (x := p)).1 (ContMDiffAt.congr_of_eventuallyEq ?_
      (.of_forall hE))
    exact (hD.contMDiffAt (hN.mem_nhds hp)).comp p h.contMDiff_sheet.contMDiffAt
  refine ⟨Subtype.val '' (h.sheet ⁻¹' N), E, h.posRegion.2.isOpenMap_subtype_val _
    (hN.preimage h.contMDiff_sheet.continuous), ?_, ?_, ?_, ?_⟩
  · rw [← hT'.image_eq_image, EmbeddedRibbonGraph.image_map]
    refine image_mono fun p hp => hTN ?_
    rw [EmbeddedRibbonGraph.image_map]
    exact mem_image_of_mem _ hp
  · rintro _ ⟨p, hp, rfl⟩
    exact (hsm p hp).contMDiffWithinAt
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ e
    rw [hE, hE] at e
    exact congrArg _ (hinjs (hinj hp hq e))
  · rintro _ ⟨p, hp, rfl⟩
    have hy : 0 < h.height (h.sheet p) := Real.sqrt_pos.2 p.2
    refine PreservesOrientationAt.of_comp_right (f := h.proj) (x := h.sheet p) (o := R.toOther)
      ((R.preservesAt_iff_other o _ _).1 (hR _ hy)) ((hpos _ hp).congr ?_)
      ((hsm p hp).mdifferentiableAt (by simp)) (hpd _)
    filter_upwards [h.upperSheet.2.mem_nhds hy] with y hy
    exact (hE ⟨h.proj y, h.proj_mem_posRegion (ne_of_gt hy)⟩).trans (congrArg D (h.sheet_proj hy))

/-- **A closed ribbon graph in an oriented three-manifold is upright in some chart.** -/
theorem exists_isUprightIn {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [RightRigidCategory V] [Nonempty M] (o : Manifold.Orientation (𝓡 3) M)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    ∃ φ : SpaceChart o, IsUprightIn φ T := by
  obtain ⟨N, D, hN, hTN, hD, hinj, hpos⟩ := exists_spaceMap_image o T.1
  exact exists_upright_chart T hN hTN hD hinj hpos

end Published2.Links.RibbonSkein

end
