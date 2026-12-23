import Canon.Lemmas.ComplementaryLemmas.CatEx.InitialSpectrum
import Canon.Lemmas.InfinityCat.InitialUnit
import Canon.Lemmas.InfinityCat.Operators.Evaluation

/-!
# The unit of the pointwise structure

The infinity-category underlying the pointwise structure on the functors from `K` to a symmetric
monoidal infinity-category `C` is that of functors to `C`.  If the unit of `C` is initial, then so
is the constant functor at it, the unit of the pointwise structure.

## Main results

* `InfinityCat.Operators.exists_underlying_pointwise_iso`
* `InfinityCat.Operators.hasInitialUnit_pointwise`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.Operators

open MonoidalClosed (curry uncurry)

variable (C : SymmetricMonoidalInfinityCategory.{u}) (K : SSet.{u})

/-- The infinity-category underlying the pointwise structure is that of functors. -/
theorem exists_underlying_pointwise_iso :
    ∃ i : (underlying (pointwise C K).proj : SSet.{u}) ≅
        (ihom K).obj (underlying C.proj : SSet.{u}),
      ∀ k : K _⦋0⦌, i.hom ≫ SSet.evalAt _ k ≫ (underlying C.proj).ι =
        (underlying (pointwise C K).proj).ι ≫ pointwiseEvalMap C K k := by
  let i₁ : (underlying (pointwise C K).proj : SSet.{u}) ≅
      (fibre ((ihom K).map C.proj) (constVertex K (NFin.pt 1)) : SSet.{u}) :=
    fibreIsoOfIsPullback (isPullback_pointwise C K) (NFin.pt 1)
  have h₁ : i₁.hom ≫ (fibre _ _).ι = (underlying (pointwise C K).proj).ι ≫ pointwiseFun C K :=
    fibreIsoOfIsPullback_hom_ι (isPullback_pointwise C K) _
  have h {X Y : SSet.{u}} (f : X ⟶ Y) (k : K _⦋0⦌) :
      SSet.evalAt X k ≫ f = (ihom K).map f ≫ SSet.evalAt Y k := by
    simp only [SSet.evalAt, Category.assoc, ← ihom.ev_naturality]
    rfl
  refine ⟨i₁ ≪≫ fibreIhomIso K C.proj (NFin.pt 1), fun k => ?_⟩
  rw [h, ← fibreIhomIso_inv_ι, Iso.trans_hom, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc, reassoc_of% h₁, SSet.evalAt, pointwiseEvalMap, comp_lift_assoc,
    comp_const, Category.comp_id]

/-- If the unit of a symmetric monoidal infinity-category is initial, then so is the unit of the
pointwise structure on functors to it. -/
theorem hasInitialUnit_pointwise (h : HasInitialUnit C.proj) :
    HasInitialUnit (pointwise C K).proj := by
  obtain ⟨e, x, he, hc, hx, hi⟩ := h
  have hv (k : K _⦋0⦌) : ∀ {i} (z : C.total.obj i),
      (pointwiseEvalMap C K k).app _ ((pointwiseConstMap C K).app _ z) = z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseConstMap_evalMap C K k) _) z
  have hp : ∀ {i} (z : C.total.obj i),
      (pointwise C K).proj.app _ ((pointwiseConstMap C K).app _ z) = C.proj.app _ z := fun z =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (pointwiseConstMap_proj C K) _) z
  let x' : (underlying (pointwise C K).proj : SSet.{u}) _⦋0⦌ :=
    ⟨(pointwiseConstMap C K).app _ x.1, (vertex_mem_fibre_iff _ _ _).2
      ((hp _).trans ((vertex_mem_fibre_iff _ _ _).1 x.2))⟩
  refine ⟨(pointwiseConstMap C K).app _ e, x', (hp e).trans he,
    isCoCartesianEdge_pointwise C K _ fun k => ?_, ?_, ?_⟩
  · rw [← pointwiseEvalMap_app_edge, hv]
    exact hc
  · rw [← δ_naturality_apply, hx]
  · obtain ⟨i, hk⟩ := exists_underlying_pointwise_iso C K
    have h : IsStronglyInitial (i.hom.app _ x') := by
      refine ComplementaryLemmas.isStronglyInitial_of_evalAt fun k => ?_
      have h : ((SSet.evalAt _ k).app _ (i.hom.app _ x')).1 = x.1 :=
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hk k) (op ⦋0⦌)) x' :).trans (hv k x.1)
      rwa [show (SSet.evalAt _ k).app _ (i.hom.app _ x') = x from Subtype.ext h]
    intro n σ hσ
    obtain ⟨τ, hτ⟩ := h n (σ ≫ i.hom) (congrArg (i.hom.app _) hσ)
    exact ⟨τ ≫ i.inv, by rw [reassoc_of% hτ, i.hom_inv_id, Category.comp_id]⟩

end InfinityCat.Operators
