/-
The product of vectors of handlebodies, with links given by curves and by annuli.
-/
import Canon.Lemmas.Links2.Proofs.BHMV.StateSpace
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap
import Canon.Lemmas.Links2.Skein.HandlebodyPieces
import Canon.Published2.SkeinUnion

/-!
# The vector of a union of skeins in a row of handlebodies

For a row of handlebodies, the first one and the others, the product
`V(Σ₁) × V(Σ₂) → V(Σ₁ ⊔ Σ₂)` takes a skein of the first handlebody and a skein of the others to the
class of their union.  It is given twice: for framed links that are curves with a vector field, in
the open handlebodies, and for framed links that are embedded annuli, in the handlebodies with
boundary.  The two products have the same values.

## Main results

* `Published2.Links.BHMV.stateSpaceEquiv_splitMap`: the two products agree on all framed links, so
  on all skeins.
-/

open Set Function Canon Canon.BHMVPlanar
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BHMV

open Published2.Links.SkeinUnion

variable {R : Type*} [CommRing R] (A : Rˣ) {g : ℕ} {l : List ℕ}

/-- Let `L₁` be a framed link in the first open handlebody and `L₂` one in the others, both curves
with a vector field, let the annuli `V₁` and `V₂` be thickenings of them, and let `W₁` and `W₂` be
the same annuli as links of the handlebodies with boundary.  The isomorphism of the two state spaces
takes the product of the vectors of `L₁` and `L₂` to the vector of the union of `W₁` and `W₂`. -/
theorem stateSpaceEquiv_splitMap
    {L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {L₂ : FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    {V₁ : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    {V₂ : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion l)}
    (h₁ : IsThickening L₁ V₁) (h₂ : IsThickening L₂ V₂)
    {W₁ : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies [g])}
    {W₂ : Skein.FramedLink (𝓡 3) (Export.standardHandlebodies l)}
    (hW₁ : Subtype.val '' (W₁ : Set (Export.standardHandlebodies [g])) =
      Subtype.val '' (V₁ : Set (standardHandlebodyUnion [g])))
    (hW₂ : Subtype.val '' (W₂ : Set (Export.standardHandlebodies l)) =
      Subtype.val '' (V₂ : Set (standardHandlebodyUnion l))) :
    stateSpaceEquiv (g :: l) R A (splitMap g l R A
        (SkeinModule.mk (standardHandlebodyOrientation [g]) R A L₁)
        (SkeinModule.mk (standardHandlebodyOrientation l) R A L₂)) =
      Submodule.Quotient.mk (Published2.SkeinUnion.unionPairing R A (contMDiff_firstHandlebody g l)
        (firstHandlebody_injective g l) (preserves_firstHandlebody g l)
        (contMDiff_otherHandlebodies g l) (otherHandlebodies_injective g l)
        (preserves_otherHandlebodies g l)
        (fun x₁ x₂ h => absurd h (firstHandlebody_ne_otherHandlebodies g l x₁ x₂))
        (Skein.SkeinModule.mk (Export.standardHandlebodiesOrientation [g]) R A W₁)
        (Skein.SkeinModule.mk (Export.standardHandlebodiesOrientation l) R A W₂)) := by
  let oE := Manifold.Orientation.euclidean 3
  have hup : raiseTwo = moveUp := funext fun p => PiLp.ext fun i => by
    fin_cases i <;> simp [raiseTwo, moveUp]
  have hf : (oE.restrictOpens (standardHandlebodyUnion [g])).Preserves
      (oE.restrictOpens (standardHandlebodyUnion (g :: l))) (firstIncl g l) :=
    WRT.preserves_of_coe_eq (oE.restrictOpens_preserves _) (fun _ => rfl) contMDiff_subtype_val
      (oE.restrictOpens_preserves _)
  have hr : (oE.restrictOpens (standardHandlebodyUnion l)).Preserves
      (oE.restrictOpens (standardHandlebodyUnion (g :: l))) (restIncl g l) :=
    WRT.preserves_of_coe_eq (oE.restrictOpens_preserves _) (fun _ => congrFun hup _)
      (contMDiff_moveUp.comp contMDiff_subtype_val) fun x =>
        (preserves_moveUp _).comp (oE.restrictOpens_preserves _ x)
          (contMDiff_moveUp.mdifferentiableAt (by simp))
          (contMDiff_subtype_val (n := ∞).mdifferentiableAt (by simp))
  let P₁ : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l)) := V₁.map (firstIncl g l)
  let P₂ : Skein.FramedLink (𝓡 3) (standardHandlebodyUnion (g :: l)) := V₂.map (restIncl g l)
  have e₁ : (P₁ : Set (standardHandlebodyUnion (g :: l))) = firstIncl g l '' V₁ :=
    Skein.FramedLink.coe_map (contMDiff_firstIncl g l) (firstIncl_injective g l) hf V₁
  have e₂ : (P₂ : Set (standardHandlebodyUnion (g :: l))) = restIncl g l '' V₂ :=
    Skein.FramedLink.coe_map (contMDiff_restIncl g l) (restIncl_injective g l) hr V₂
  have hd : Disjoint (P₁ : Set (standardHandlebodyUnion (g :: l))) P₂ := by
    rw [e₁, e₂]
    exact (disjoint_range_firstIncl_restIncl g l).mono (image_subset_range _ _)
      (image_subset_range _ _)
  have hu := isInterior_union_and_linkClass_eq
    (h₁.map (contMDiff_firstIncl g l) (firstIncl_injective g l) hf
      (isOrientationPreserving_firstIncl g l).injective_mfderiv e₁)
    (h₂.map (contMDiff_restIncl g l) (restIncl_injective g l) hr
      (isOrientationPreserving_restIncl g l).injective_mfderiv e₂) hd
    (by
      rw [FramedLink.image_map, FramedLink.image_map]
      exact (disjoint_range_firstIncl_restIncl g l).mono (image_subset_range _ _)
        (image_subset_range _ _)) (Skein.FramedLink.coe_union hd)
  obtain ⟨W, hW⟩ := Export.exists_link_standardHandlebodies (P₁.union P₂)
  have hl : stateSpaceEquiv (g :: l) R A (splitMap g l R A
      (SkeinModule.mk (standardHandlebodyOrientation [g]) R A L₁)
      (SkeinModule.mk (standardHandlebodyOrientation l) R A L₂)) =
      Export.StandardStateSpace.ofLink R A W := by
    rw [splitMap, LinearMap.compr₂_apply, SkeinModule.union₂_mk]
    exact stateSpaceEquiv_vector_of_linkClass_eq R A hu.2 hW
  refine hl.trans (congrArg Submodule.Quotient.mk ?_)
  rw [Published2.SkeinUnion.unionPairing, Published2.SkeinUnion.lift₂_mk_mk]
  refine congrArg (Skein.SkeinModule.mk _ R A)
    (Skein.FramedLink.ext (Subtype.val_injective.image_injective ?_))
  rw [hW, Skein.FramedLink.coe_union hd, e₁, e₂]
  show _ = Subtype.val '' (_ ∪ _)
  rw [image_union, image_union, image_image, image_image, image_image, image_image]
  refine congrArg₂ (· ∪ ·) hW₁.symm ?_
  have h := congrArg (moveUp '' ·) hW₂
  simp only [image_image] at h
  exact (congrArg (fun f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) =>
    (fun x : standardHandlebodyUnion l => f x) '' (V₂ : Set (standardHandlebodyUnion l))) hup).trans
      h.symm

end Published2.Links.BHMV

end
