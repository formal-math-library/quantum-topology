import Canon.Bridge.Proofs.InfinityCat.BalancedRestriction.FullPart
import Canon.Lemmas.Links2.Proofs.KanExtension.LeftExtended

/-!
# Extensions from a full part and pointwise left Kan extensions

In the proofs a map out of an infinity-category is extended at an object from the full part on a
property of the objects if its value there is the colimit of its values on the slice of the part.
If this holds at all objects, the map is the official pointwise left Kan extension of its
restriction.  A map has the colimits along a functor that the proofs ask for exactly when it has an
official pointwise left Kan extension.

## Main results

* `Published2.Links.KanExtension.forall_isExtendedAt_iff`: extensions from a full part.
* `Published2.Links.KanExtension.hasColimitsAlong_iff`: existence of the colimits.
* `Published2.Links.KanExtension.sliceProj_ι`: the projection of the slice of the part.
-/

open CategoryTheory MonoidalCategory Limits Simplicial SSet
open CartesianMonoidalCategory (fst snd)
open InfinityCat InfinityCat.KanExtensions InfinityFoundations
open SSet.mapCollage (IsSource inclSource inclBase toBase proj)

universe u

namespace Published2.Links.KanExtension

variable {C D E : SSet.{u}}

/-- The projection of the part of the slice over `x` is the restriction of the official projection
of the slice. -/
theorem sliceProj_ι (P : D _⦋0⦌ → Prop) (x : D _⦋0⦌) :
    sliceProj P x ≫ (D.fullSubcomplex_o P).ι = (Canon.RelativeExtension.slice P x).ι ≫
      (Export.SliceOverVertexBridge.iso x).inv ≫ Export.sliceOverVertexForget x := by
  rw [sliceOverVertexForget_eq, Iso.inv_hom_id_assoc]
  rfl

variable [Quasicategory D] [Quasicategory E]

/-- A map from the collage of `f` is extended at the objects of the target exactly when it gives a
pointwise left Kan extension. -/
theorem forall_isExtendedAt_inclBase_iff (f : C ⟶ D) (K : mapCollage f ⟶ E) :
    (∀ d, IsExtendedAt (IsSource f) K ((inclBase f).app _ d)) ↔
      IsPointwiseLeftKanExtension f (inclSource f ≫ K) (inclBase f ≫ K)
        (inclSource f ▷ Δ[1] ≫ toBase f ≫ K) := by
  have h := isLeftExtended_iff (Y := Δ[0]) f (fst _ _ ≫ K)
  have e (y : (Δ[0] : SSet.{u}) _⦋0⦌) : fibreIncl y ≫ fst (mapCollage f) Δ[0] ≫ K = K := rfl
  simp only [IsLeftExtended, e] at h
  let y : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
  exact ⟨fun hK => h.1 (fun d _ => hK d) y, fun hK d => h.2 (fun _ => hK) d y⟩

/-- **Extensions from a full part.** A map is extended at every object from the full part on `P`
exactly when it is the pointwise left Kan extension of its restriction to this part. -/
theorem forall_isExtendedAt_iff (P : D _⦋0⦌ → Prop) (G : D ⟶ E) :
    (∀ x, IsExtendedAt P G x) ↔ IsPointwiseLeftKanExtension (D.fullSubcomplex_o P).ι
      ((D.fullSubcomplex_o P).ι ≫ G) G (fst _ _ ≫ (D.fullSubcomplex_o P).ι ≫ G) :=
  (forall_congr' fun x => (FullPart.isExtendedAt_collage_iff P G x).symm).trans
    (forall_isExtendedAt_inclBase_iff _ (proj _ ≫ G))

/-- **Colimits along a functor.** The diagrams of `F` on the slices of `f` have colimits exactly
when `F` has a pointwise left Kan extension along `f`. -/
theorem hasColimitsAlong_iff [Quasicategory C] (f : C ⟶ D) (F : C ⟶ E) :
    HasColimitsAlong f F ↔ ∃ (G : D ⟶ E) (η : C ⊗ Δ[1] ⟶ E), IsPointwiseLeftKanExtension f F G η := by
  constructor
  · intro h
    have := HomInitial.quasicategory_point.{u}
    obtain ⟨G, hG, hGe⟩ := exists_isLeftExtended (Y := Δ[0]) f (fst _ _ ≫ F) fun _ => h
    let y : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 _)
    have e : inclSource f ≫ fibreIncl y ≫ G = F :=
      congrArg (fibreIncl y ≫ ·) hG
    exact ⟨_, _, e ▸ (isLeftExtended_iff f G).1 hGe y⟩
  · rintro ⟨G, η, rfl, -, h⟩ d
    obtain ⟨σ, h₂, -, hσ⟩ := h d
    have hP : IsPullback (pullback.fst f (Export.sliceOverVertexForget d))
        (pullback.snd f _ ≫ (Export.SliceOverVertexBridge.iso d).hom) f (overVertex.forget d) :=
      (IsPullback.of_hasPullback f (Export.sliceOverVertexForget d)).of_iso
        (Iso.refl _) (Iso.refl _) (Export.SliceOverVertexBridge.iso d) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simp [sliceOverVertexForget_eq])
    let j := (baseChange.isPullback f (overVertex.forget d)).isoIsPullback _ _ hP
    refine ⟨j.hom ▷ Δ[1] ≫ _ ◁ stdSimplex.δ 1 ≫ σ, _, ?_,
      Canon.RelativeExtension.isColimitCylinder_precomp_of_isIso _
        (isColimitCocone_iff_isColimitCylinder.1 hσ)⟩
    rw [ι₀_comp_assoc, ι₀_δ_one, h₂, ι₀_comp_assoc, ← Category.assoc,
      IsPullback.isoIsPullback_hom_fst]
    rfl

end Published2.Links.KanExtension
