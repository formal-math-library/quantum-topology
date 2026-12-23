/-
2-cells over every 3-dimensional bordism, where closed 3-manifolds bound.
-/
import Canon.Lemmas.Bordism.SignatureQuadricModel
import Canon.Lemmas.Bordism.TwoHGlue
import Canon.Lemmas.Bordism.TwoVGlue
import Canon.Lemmas.BordismPresentation.Model.TimeReverse
import Canon.Lemmas.BordismPresentation.Signature.ShiftRealise
import Canon.Lemmas.FurtherTheory.SignatureCircle.ComponentwiseBounding

/-!
# 2-cells over every bordism

Where every closed oriented 3-manifold bounds, the closed-up 3-manifold of a bordism between the
surfaces of two 1-morphisms has a componentwise bounding 4-manifold, whose signatures can be
changed at will.  So every class of bordisms carries a 2-morphism of signature weight zero.

## Main results

* `FurtherTheory.SignatureCircle.exists_twoHom`: a representative over every bordism.
* `FurtherTheory.SignatureCircle.exists_hasZeroSignature`: weight zero over every class.
-/

open scoped Manifold ContDiff
open Set Function TopologicalSpace BordismB BordismB.CSig BordismPresentation.Signature
open BordismB.ClosedOrientedManifold (empty)

noncomputable section

namespace FurtherTheory.SignatureCircle

open SignatureQuadric (ClosedModel threeModel contMDiffOn_threeModel contMDiffOn_threeModel_symm
  contMDiffOn_modelProd contMDiff_modelFst contMDiff_modelSnd mem_source_threeModel) in
/-- Where closed 3-manifolds bound, a closed 3-manifold over the model of closed-up 3-manifolds has
a componentwise bounding 4-manifold. -/
theorem exists_componentwise_bounding_closedUp
    (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P] [ChartedSpace ClosedModel P]
    [IsManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) ∞ P]
    [BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P]
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P) :
    ∃ W : Bounding ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) P o,
      IsComponentwise fun x => W.collar (Manifold.halfLineMk 0, x) := by
  have hint : ∀ x : P, chartAt ClosedModel x x ∈ threeModel.symm.source := fun x => by
    have h := BoundarylessManifold.isInteriorPoint (I := (𝓡∂ 1).prod (𝓡∂ (1 + 1))) (x := x)
    rw [ModelWithCorners.IsInteriorPoint, ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace,
      interior_range_modelWithCornersEuclideanHalfSpace] at h
    exact ⟨⟨h.1, h.2⟩, trivial⟩
  have : IsManifold (𝓡 3) ∞ (Manifold.ModelChange threeModel.symm P hint) :=
    Manifold.ModelChange.isManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) _ contMDiffOn_threeModel_symm
      contMDiffOn_threeModel _ _
  obtain ⟨W, hW⟩ := exists_componentwise_bounding
    { carrier := Manifold.ModelChange threeModel.symm P hint
      orientation := Manifold.ModelChange.orientation
        (contMDiffOn_threeModel_symm.of_le (by simp)) (contMDiffOn_threeModel.of_le (by simp)) o }
    fun C _ _ _ _ _ => h₃ C
  exact exists_componentwise_of_diffeomorph
    (ψ := (OpenPartialHomeomorph.refl (EuclideanHalfSpace 1)).prod threeModel)
    (contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      (contMDiffOn_threeModel.comp contMDiff_modelSnd.contMDiffOn fun _ _ =>
        mem_source_threeModel _))
    (contMDiffOn_modelProd contMDiff_modelFst.contMDiffOn
      (contMDiffOn_threeModel_symm.comp contMDiff_modelSnd.contMDiffOn fun _ hx => hx.2))
    (fun _ => ⟨trivial, mem_source_threeModel _⟩)
    (Manifold.ModelChange.diffeomorph ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) (𝓡 3)
      contMDiffOn_threeModel_symm contMDiffOn_threeModel P hint)
    (Manifold.ModelChange.preserves_equiv _ _ o) W hW

variable {A B : Obj} {f g : Hom A B}

/-- **A representative of a 2-morphism over every bordism**, where closed 3-manifolds bound. -/
theorem exists_twoHom (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    (X : TwoBordism f.bordism g.bordism) : ∃ x : TwoHom f g, x.bordism = X := by
  -- the closed-up 3-manifold: the bordism between two cylinders, the source below it and the
  -- reversed target on top
  obtain ⟨G, a₁, a₂, c, hG, hc, hcI, hcS⟩ := f.isClosedUp
  obtain ⟨G', b₁, b₂, d, hG', hd, hdI, hdS⟩ := g.isClosedUp
  obtain ⟨P, j₁, j₂, hP⟩ :=
    TwoBordism.exists_isHorizontalGluing hG hG' (TwoBordism.cylinder A.bounding) X
  obtain ⟨Q, k₁, k₂, hQ⟩ :=
    TwoBordism.exists_isHorizontalGluing hc hd P (TwoBordism.cylinder B.bounding.reverse)
  obtain ⟨R, l₁, l₂, hR⟩ := TwoBordism.exists_isVerticalGluing f.bounding Q
  obtain ⟨C, n, iT, hC⟩ :=
    TwoBordism.exists_isVerticalGluing R (BordismPresentation.timeReverse g.bounding)
  -- its faces have no points
  have hE : IsEmpty (emptyBordism (empty 1) (empty 1)).carrier := inferInstanceAs (IsEmpty Empty)
  have hN : IsEmpty (BordismB.cylinder (empty 1)).carrier :=
    inferInstanceAs (IsEmpty (Icc (0 : ℝ) 1 × (empty 1).carrier))
  have : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) C.carrier :=
    ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right fun hx => by
      have hx' : x ∈ ((𝓡∂ 1).prod (𝓡∂ (1 + 1))).boundary C.carrier := hx
      rw [C.boundary_eq] at hx'
      rcases hx' with (⟨p, -, -⟩ | ⟨p, -, -⟩) | ⟨p, -, -⟩ | ⟨p, -, -⟩ <;> exact isEmptyElim p.2⟩
  obtain ⟨W, hW⟩ := exists_componentwise_bounding_closedUp h₃ C.orientation
  exact ⟨⟨X, C, n ∘ l₁, n ∘ l₂ ∘ k₁ ∘ j₁, n ∘ l₂ ∘ k₁ ∘ j₂, n ∘ l₂ ∘ k₂, iT,
    ⟨G, G', P, Q, R, a₁, a₂, b₁, b₂, c, d, j₁, j₂, k₁, k₂, l₁, l₂, n, hP, hQ,
      ⟨hcI.symm, hcS.symm, hdI.symm, hdS.symm⟩, hR, hC.1, rfl, rfl, rfl, rfl⟩, W, hW⟩, rfl⟩

/-- The signatures of a representative can be made zero without a change of its bordism class. -/
theorem exists_hasZeroSignature_of_twoHom (x : TwoHom f g) :
    ∃ c : TwoClass f g, c.bordismClass = TwoBordism.Class.mk x.bordism ∧ c.HasZeroSignature := by
  have part : ∀ D : Clopens x.bounding.carrier, ∃ n,
      Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens D.toOpens) n := fun D =>
    x.bounding.exists_isSignature_restrictOpens finrank_closedModel _ D.isClosed
  choose w hw using part
  obtain ⟨r, hr⟩ := exists_componentSum_eq w fun D D' hd =>
    x.bounding.isSignature_restrictOpens_unique _ (D ⊔ D').isClosed (hw _)
      (x.bounding.isSignature_add D.isClosed D'.isClosed hd rfl (hw D) (hw D'))
  have hc := continuous_boundaryIncl_inclBordism x
  obtain ⟨s, rfl⟩ := Finsupp.mapDomain_surjective (f := hc.connectedComponentsMap) (fun c => by
    obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨p, hp⟩ := x.exists_boundaryIncl_inclBordism_mem q
    exact ⟨p, ConnectedComponents.coe_eq_coe'.2 hp⟩) r
  obtain ⟨y, ψ, h⟩ := exists_shiftsBy_of x (-s)
  refine ⟨TwoClass.mk y, TwoBordism.Class.mk_eq_mk_iff.2 ⟨ψ.symm, h.1.symm⟩, y, rfl,
    fun V hV => ?_⟩
  obtain ⟨U, hU, hVU⟩ := exists_part_of_trace h.1.symm V hV
  have key := (h.2 U V hU hV (fun p => by rw [hVU (ψ p), ψ.symm_apply_apply]) _).1
    (hw ⟨U, hU, U.2⟩)
  rwa [componentSum_neg, show componentSum s (boundingTrace x U) = _ from
    (componentSum_pushComponents hc ⟨hU, U.2⟩ s).symm.trans (hr ⟨U, hU, U.2⟩), add_neg_cancel]
    at key

/-- **A 2-morphism of weight zero over every class of bordisms**, where closed 3-manifolds
bound. -/
theorem exists_hasZeroSignature (h₃ : ∀ M : ClosedOrientedManifold 3, BordismGroup.mk M = 0)
    (f g : Hom A B) (K : TwoBordism.Class f.bordism g.bordism) :
    ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature := by
  obtain ⟨X, rfl⟩ := Quotient.exists_rep K
  obtain ⟨x, rfl⟩ := exists_twoHom h₃ X
  exact exists_hasZeroSignature_of_twoHom x

end FurtherTheory.SignatureCircle

end
