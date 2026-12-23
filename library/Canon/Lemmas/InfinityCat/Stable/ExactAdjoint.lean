import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.AdjunctionOp
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Finite
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.SquareExistence

/-!
# Right adjoints that are right exact

A right adjoint carries pullback squares to pullback squares and final objects to final objects,
its opposite being a left adjoint.  So between quasicategories with zero objects in which the
pullback squares are the pushout squares, as in stable ones, it preserves pushouts and initial
objects, hence all finite colimits (Lurie, *Higher algebra*, Proposition 1.1.4.1).

## Main results

* `InfinityCat.Adjunction.isPullbackSquare_comp`: pullback squares are preserved.
* `InfinityCat.Adjunction.isStronglyInitial_app_of_zero`: zero objects are preserved.
* `InfinityCat.Adjunction.isRightExact_of_pullback_iff_pushout`: right exactness.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {K K' X Y : SSet.{u}}

/-- Preservation of colimits does not depend on the shape up to isomorphism. -/
theorem preservesColimitsOfShape_of_iso_shape (e : K' ≅ K) {F : X ⟶ Y}
    (hF : PreservesColimitsOfShape K F) : PreservesColimitsOfShape K' F := by
  intro h x hh
  obtain ⟨h₁, -⟩ := id hh
  have he : e.hom ▷ Δ[1] ≫ e.inv ▷ Δ[1] ≫ h = h := by
    rw [← comp_whiskerRight_assoc, e.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]
  have hx : ι₁ ≫ e.inv ▷ Δ[1] ≫ h = const x := by rw [ι₁_comp_assoc, h₁, comp_const]
  have := hF _ x ((isColimitCocone_whiskerRight_iff e _ x hx).1 (he.symm ▸ hh))
  rw [← isColimitCocone_whiskerRight_iff e _ _ this.1] at this
  rwa [← Category.assoc, he] at this

/-- Colimits of a shape exist along an isomorphism of shapes. -/
theorem hasColimitsOfShape_of_iso_shape (e : K' ≅ K) (hX : HasColimitsOfShape K X) :
    HasColimitsOfShape K' X := by
  intro p
  obtain ⟨h, x, hp, hh⟩ := hX (e.inv ≫ p)
  refine ⟨e.hom ▷ Δ[1] ≫ h, x, ?_, (isColimitCocone_whiskerRight_iff e h x hh.1).2 hh⟩
  rw [ι₀_comp_assoc, hp, e.hom_inv_id_assoc]

/-- The span of the square is the glueing of two intervals at their sources. -/
noncomputable def squareSpanIsoPushout :
    pushout intervalZero.{u} intervalZero.{u} ≅ (squareSpan.{u} : SSet.{u}) :=
  (IsPushout.of_hasPushout intervalZero.{u} intervalZero.{u}).isoIsPushout _ _
    (by
      have h : intervalZero.{u} = SSet.stdSimplex.δ (1 : Fin 2) := by
        refine SSet.yonedaEquiv.injective ?_
        refine SSet.stdSimplex.ext _ _ fun l => ?_
        obtain rfl := Subsingleton.elim (α := Fin 1) l 0
        rfl
      rw [h]
      exact horn₂₀.isPushout) ≪≫ squareSpanIsoHorn.symm

/-- A map that carries pushout squares to pushout squares and some initial object to an initial
object preserves finite colimits, if its source has pushouts. -/
theorem isRightExact_of_map_pushoutSquares [Quasicategory X] [Quasicategory Y] (F : X ⟶ Y)
    {z : X _⦋0⦌} (hz : IsStronglyInitial z) (hFz : IsStronglyInitial (F.app _ z))
    (hspan : HasColimitsOfShape (squareSpan.{u} : SSet.{u}) X)
    (hF : ∀ w : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ X,
      IsPushoutSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) →
        IsPushoutSquare ((unitSquareTriangle 0 1).map (w ≫ F))
          ((unitSquareTriangle 1 0).map (w ≫ F))) :
    SSet.IsRightExact F := by
  refine isRightExact_of_pushouts hz hFz (hasColimitsOfShape_of_iso_shape squareSpanIsoPushout hspan)
    (preservesColimitsOfShape_of_iso_shape squareSpanIsoPushout ?_)
  rw [preservesColimitsOfShape_iff_postcomp]
  intro p c hc
  obtain ⟨h, x, hp, hx, rfl⟩ := altSlice.exists_eq_coconeVertexOf c
  obtain ⟨z, hz, -, hz'⟩ := exists_pushoutSquare
    ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x hp hx).2 hc)
  have hG := hF _ hz'
  rw [isPushoutSquare_iff_squareSpan] at hG hz'
  -- the cocone of the square is one colimit cocone on the diagram that is preserved
  have h₀ : ι₀ ≫ squareSpan.ι ▷ Δ[1] ≫ squareCollapse ≫ z = p := by
    rw [ι₀_comp_assoc, ← Category.assoc ι₀, ι₀_squareCollapse, Category.id_comp, hz, hp]
  have := altSlice.quasicategory (p ≫ F)
  refine ((isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ h₀ hz'.1).1 hz').app_of_app
    ?_ hc
  rw [altSlice.postcomp_app_coconeVertexOf, ← isColimitCocone_iff_isStronglyInitial_coconeVertexOf]
  simpa only [Category.assoc, NatTrans.comp_app_apply] using hG

namespace Adjunction

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- A right adjoint carries pullback squares to pullback squares. -/
theorem isPullbackSquare_comp (adj : InfinityCat.Adjunction F G)
    (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ D.obj)
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ G.hom))
      ((unitSquareTriangle 1 0).map (z ≫ G.hom)) := by
  have := D.property
  have := C.property
  have : Quasicategory C.obj.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory D.obj.op := SSet.JoyalHorn.quasicategory_op
  obtain ⟨adj'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨adj⟩
  rw [isPullbackSquare_iff_opSquare, isPushoutSquare_iff_isColimitCocone] at hz ⊢
  rw [← opSquare_comp, ← Category.assoc, NatTrans.comp_app_apply]
  exact adj'.isColimitCocone_comp hz

/-- A right adjoint carries strongly final vertices to strongly final vertices. -/
theorem isStronglyFinal_app (adj : InfinityCat.Adjunction F G) {t : D.obj _⦋0⦌}
    (ht : IsStronglyFinal t) : IsStronglyFinal (G.hom.app _ t) := by
  obtain ⟨adj'⟩ := nonempty_adjunction_qcatOpMap_iff.2 ⟨adj⟩
  rw [isStronglyFinal_iff_isStronglyInitial_op] at ht ⊢
  let K : SSet.{u} := (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex)
  have : IsEmpty (K _⦋0⦌) := ⟨fun b => by simpa [boundary_zero] using b.2⟩
  have : IsEmpty ((K ⊗ Δ[1]) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (K _⦋0⦌ × (Δ[1] : SSet.{u}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := K ⊗ Δ[1]) D.obj.op
  exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty (h ≫ opFunctor.map G.hom) _).1
    (adj'.isColimitCocone_comp
      ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h _).2 ht))

/-- Between quasicategories with zero objects a right adjoint preserves initial objects. -/
theorem isStronglyInitial_app_of_zero (adj : InfinityCat.Adjunction F G) {z : D.obj _⦋0⦌}
    (hz : IsZeroVertex D.obj z) {z' : C.obj _⦋0⦌} (hz' : IsZeroVertex C.obj z') :
    IsStronglyInitial (G.hom.app _ z) := by
  have := D.property
  have := C.property
  have hf := adj.isStronglyFinal_app ((isStronglyFinal_iff_isHomTerminal z).2 hz.2)
  obtain ⟨e⟩ := hf.nonempty_edge z'
  have he := ((isStronglyFinal_iff_isHomTerminal z').2 hz'.2).isInvertibleEdge hf e
  obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct he
  exact (isStronglyInitial_of_isHomInitial hz'.1).of_invStruct I

/-- Between quasicategories with zero objects in which pullback and pushout squares agree, a right
adjoint is right exact, if its source has pushouts. -/
theorem isRightExact_of_pullback_iff_pushout (adj : InfinityCat.Adjunction F G)
    {z : D.obj _⦋0⦌} (hz : IsZeroVertex D.obj z) {z' : C.obj _⦋0⦌} (hz' : IsZeroVertex C.obj z')
    (hC : ∀ z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ C.obj,
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hD : ∀ z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ D.obj,
      IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
        IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (hspan : HasColimitsOfShape (squareSpan.{u} : SSet.{u}) D.obj) : SSet.IsRightExact G.hom :=
  have := D.property
  have := C.property
  isRightExact_of_map_pushoutSquares G.hom (isStronglyInitial_of_isHomInitial hz.1)
    (adj.isStronglyInitial_app_of_zero hz hz') hspan
    fun w hw => (hC _).1 (adj.isPullbackSquare_comp w ((hD w).2 hw))

end Adjunction

end InfinityCat
