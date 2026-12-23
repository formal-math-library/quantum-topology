import Canon.InfinityCat.PrL
import Canon.Lemmas.InfinityCat.AdjunctionTransportOver
import Canon.Lemmas.InfinityCat.CoCartesianTransformationUnique
import Canon.Lemmas.InfinityCat.CommutativeModules.TransformationsConservative
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.ModuleUnit.ModuleHomotopies
import Canon.Lemmas.InfinityCat.RelativeAdjoint.RightAdjunctionOver
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.IntegralTransform.BaseChange.Product

/-!
# Right adjoints of maps of modules over the algebra

By Segal's condition a map of modules over a symmetric monoidal infinity-category is, over
`{1, …, n}`, the product of its underlying functor with the identity of the families.  So a right
adjoint of the underlying functor gives right adjoints on all fibres whose counits are invertible
in the algebra, and hence a right adjoint over the marked sets and the algebra (Lurie, *Higher
algebra*, Proposition 7.3.2.6 and Example 7.3.2.8).

## Main results

* `InfinityCat.IsCommutativeModule.exists_fibre_rightAdjoint`: right adjoints on all fibres.
* `InfinityCat.IsCommutativeModule.exists_adjunction_isOver`: the right adjoint over the base.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat.MapEdge (component)

namespace InfinityCat

open TwoCells

attribute [local instance] TwoCells.homCategoryQCat

/-- An adjunction over a base is one over every further base. -/
theorem Adjunction.IsOver.comp {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    {adj : Adjunction F G} {B B' : SSet.{u}} {m : C.obj ⟶ B} {n : D.obj ⟶ B}
    (h : adj.IsOver m n) (c : B ⟶ B') : adj.IsOver (m ≫ c) (n ≫ c) := by
  obtain ⟨h₁, h₂, h₃, h₄, ⟨σ, hσ, hσ'⟩, τ, hτ, hτ'⟩ := h
  exact ⟨by rw [← Category.assoc, h₁], by rw [← Category.assoc, h₂],
    by rw [← Category.assoc, h₃, Category.assoc], by rw [← Category.assoc, h₄, Category.assoc],
    ⟨σ, by rw [← Category.assoc, hσ, Category.assoc], hσ'⟩,
    τ, by rw [← Category.assoc, hτ, Category.assoc], hτ'⟩

/-- An adjunction times a quasicategory has a counit that the projection to that quasicategory
makes invertible. -/
theorem Adjunction.exists_times {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}
    (adj : Adjunction F G) (E : SSet.QCat.{u}) :
    ∃ A : Adjunction (timesMap F E) (timesMap G E),
      IsInvertibleTransformation (A.counit ≫ snd D.obj E.obj) := by
  obtain ⟨σ, hσ⟩ := adj.left_triangle
  obtain ⟨τ, hτ⟩ := adj.right_triangle
  refine ⟨{
    unit := timesHomotopy adj.unit E.obj
    counit := timesHomotopy adj.counit E.obj
    ι₀_unit := unit_ι₀ adj.ι₀_unit E
    ι₁_unit := unit_ι₁ adj.ι₁_unit E
    ι₀_counit := counit_ι₀ adj.ι₀_counit E
    ι₁_counit := counit_ι₁ adj.ι₁_counit E
    left_triangle := left_prism σ hσ E
    right_triangle := right_prism τ hτ E }, fun k => ?_⟩
  refine isInvertibleEdge_of_edge_eq ?_
    (isInvertibleEdge_id ((snd D.obj E.obj).app _ k))
  change _ = SSet.yonedaEquiv (_ ≫ timesHomotopy adj.counit E.obj ≫ snd D.obj E.obj)
  rw [timesHomotopy, lift_snd]
  exact (component_fst_comp (snd D.obj E.obj) k).symm

namespace IsCommutativeModule

variable {V M N : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V}

/-- Segal's condition, as an equivalence with the product of the underlying infinity-category and
the fibre of the algebra pulled back to the marked sets. -/
theorem exists_segal_swap (h : IsCommutativeModule q s r) (n : ℕ) :
    ∃ T : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
      IsAssociatedFunctor s (NMarked.forgetEdge Unit n) T ∧
        IsEquivalence (lift T (fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt n))) := by
  obtain ⟨T, hT, hE⟩ := h.segal n
  refine ⟨T, hT, ?_⟩
  obtain ⟨iB, hiB⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (s := NMarked.pt n) rfl
  refine (congrArg IsEquivalence ?_).mp (hE.iso_comp_iso (Iso.refl _)
    (((tensorRight (fibre s (NMarked.pt 0) : SSet.{u})).mapIso iB.symm) ≪≫ β_ _ _))
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  refine (cancel_mono iB.hom).1 ((cancel_mono (fibre q _).ι).1 ?_)
  simp [fibreMapOver, fibreMap, hiB]
  exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm

variable (h : IsCommutativeModule q s r) (h' : IsCommutativeModule q s' r') {F : M ⟶ N}
  (hFr : F ≫ r' = r) (hFs : F ≫ s' = s)
  (hF : ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.app _ e))

include hFr hFs in
/-- A map of modules commutes with the maps to the pulled back algebra. -/
theorem comp_toAlgebraOver : F ≫ h'.toAlgebraOver = h.toAlgebraOver :=
  pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hFr])
    (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hFs])

include h h' hFr hFs hF in
/-- A right adjoint of the underlying functor gives right adjoints on all fibres, with counits
that are invertible in the algebra. -/
theorem exists_fibre_rightAdjoint
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u})]
    [Quasicategory (fibre s' (NMarked.pt 0) : SSet.{u})]
    {G₀ : (⟨(fibre s' (NMarked.pt 0) : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre s (NMarked.pt 0) : SSet.{u}), inferInstance⟩}
    (adj₀ : Adjunction (ObjectProperty.homMk (fibreMap F hFs (NMarked.pt 0))) G₀) (n : ℕ)
    [Quasicategory (fibre s (NMarked.pt n) : SSet.{u})]
    [Quasicategory (fibre s' (NMarked.pt n) : SSet.{u})]
    [Quasicategory (fibre (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
      (NMarked.pt n) : SSet.{u})] :
    ∃ (G : (⟨(fibre s' (NMarked.pt n) : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
        ⟨(fibre s (NMarked.pt n) : SSet.{u}), inferInstance⟩)
      (A : Adjunction (ObjectProperty.homMk (fibreMap F hFs (NMarked.pt n))) G),
      IsInvertibleTransformation
        (A.counit ≫ fibreMap h'.toAlgebraOver h'.toAlgebraOver_snd (NMarked.pt n)) := by
  let W : SSet.QCat.{u} := ⟨(fibre (pullback.snd q
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) (NMarked.pt n) : SSet.{u}), inferInstance⟩
  obtain ⟨T, hT, hE⟩ := h.exists_segal_swap n
  obtain ⟨T', hT', hE'⟩ := h'.exists_segal_swap n
  let pM := fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt.{u} (ι := Unit) n)
  let pN := fibreMap h'.toAlgebraOver h'.toAlgebraOver_snd (NMarked.pt.{u} (ι := Unit) n)
  let sN : N ⟶ nerve (MarkedFin.{u} Unit) := s'
  obtain ⟨t, t₀, t₁, ht⟩ := hT.areNaturallyEquivalent_fibreMap (q := sN)
    h'.isCoCartesianFibration F hFs hF hT'
  have hp : fibreMap F hFs (NMarked.pt n) ≫ pN = pM := by
    rw [← cancel_mono (fibre (pullback.snd q
      (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) (NMarked.pt n)).ι]
    simp only [pN, pM, fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      h.comp_toAlgebraOver h' hFr hFs]
  have e : AreNaturallyEquivalent (fibreMap F hFs (NMarked.pt n) ≫ lift T' pN)
      (lift T pM ≫ fibreMap F hFs (NMarked.pt 0) ▷ W.obj) := by
    refine ⟨lift t (fst _ _ ≫ pM), ?_, ?_, fun k => ?_⟩
    · exact (comp_lift _ _ _).trans
        ((congrArg₂ lift t₀ ((ι₀_fst_assoc _ _).trans hp.symm)).trans (comp_lift _ _ _).symm)
    · exact (comp_lift _ _ _).trans
        ((congrArg₂ lift t₁ (ι₁_fst_assoc _ _)).trans (lift_whiskerRight _ _ _).symm)
    · refine IsInvertibleEdge.of_prod ?_ ?_
      · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (ht k)
        change _ = (fst (fibre s' (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u}) W.obj).app _
          (yonedaEquiv _)
        exact (congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) (lift_fst t _).symm).trans
          (Category.assoc _ _ _).symm)).trans (SSet.yonedaEquiv_comp _ _)
      · refine isInvertibleEdge_of_edge_eq ?_ (isInvertibleEdge_id (pM.app _ k))
        change _ = (snd (fibre s' (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u}) W.obj).app _
          (yonedaEquiv _)
        exact ((component_fst_comp pM k).symm.trans (congrArg SSet.yonedaEquiv
          ((congrArg (_ ≫ ·) (lift_snd t _).symm).trans (Category.assoc _ _ _).symm))).trans
            (SSet.yonedaEquiv_comp _ _)
  obtain ⟨A, hA⟩ := adj₀.exists_times W
  let C : SSet.QCat.{u} := ⟨(fibre s (NMarked.pt n) : SSet.{u}), inferInstance⟩
  let D : SSet.QCat.{u} := ⟨(fibre s' (NMarked.pt n) : SSet.{u}), inferInstance⟩
  exact exists_rightAdjoint_of_equivalence_over (C := C) (D := D) (W := W)
    (ObjectProperty.homMk (fibreMap F hFs _)) A
    (ΦC := ObjectProperty.homMk (lift T pM)) (ΦD := ObjectProperty.homMk (lift T' pN)) hE hE' e
    (ObjectProperty.homMk pN) (ObjectProperty.homMk (snd _ _))
    ((congrArg (AreNaturallyEquivalent · pN) (lift_snd T' pN)).mpr
      (areNaturallyEquivalent_refl pN)) hA

end IsCommutativeModule

/-- **A right adjoint over the marked sets and the algebra.**  A map of modules that preserves
coCartesian edges and whose underlying functor has a right adjoint has a right adjoint over the
base. -/
theorem IsCommutativeModule.exists_adjunction_isOver {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {M N : SSet.QCat.{u}} {s : M.obj ⟶ NMarked.{u} Unit} {r : M.obj ⟶ V}
    {s' : N.obj ⟶ NMarked.{u} Unit} {r' : N.obj ⟶ V} (h : IsCommutativeModule q s r)
    (h' : IsCommutativeModule q s' r') (F : M ⟶ N) (hFr : F.hom ≫ r' = r)
    (hFs : F.hom ≫ s' = s)
    (hF : ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.hom.app _ e))
    [Quasicategory (fibre s (NMarked.pt 0) : SSet.{u})]
    [Quasicategory (fibre s' (NMarked.pt 0) : SSet.{u})]
    {G₀ : (⟨(fibre s' (NMarked.pt 0) : SSet.{u}), inferInstance⟩ : SSet.QCat.{u}) ⟶
      ⟨(fibre s (NMarked.pt 0) : SSet.{u}), inferInstance⟩}
    (adj₀ : Adjunction (ObjectProperty.homMk (fibreMap F.hom hFs (NMarked.pt 0))) G₀) :
    ∃ (G : N ⟶ M) (adj : Adjunction F G), adj.IsOver (lift s r) (lift s' r') := by
  have := h.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hB := h.isCoCartesianFibration_algebraOver Unit
  have := hB.1
  have : Quasicategory (algebraOverMarked q Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have := h'.isIsofibration.2.2.1
  have eF : F.hom ≫ h'.toAlgebraOver = h.toAlgebraOver := h.comp_toAlgebraOver h' hFr hFs
  obtain ⟨G, adj, hadj⟩ := exists_adjunction_isOver_of_fibres (r := h'.toAlgebraOver)
    (ρ := pullback.snd _ _) F h'.toAlgebraOver_snd hFs (eF.symm ▸ h.isIsofibration)
    h.isCoCartesianFibration h'.isCoCartesianFibration hF fun x => by
      obtain ⟨n, rfl⟩ := NMarked.exists_pt_eq x
      have := h.isCoCartesianFibration.1
      have := h'.isCoCartesianFibration.1
      have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) n)
      have := quasicategory_fibre s' (NMarked.pt.{u} (ι := Unit) n)
      have := quasicategory_fibre (pullback.snd q
        (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) (NMarked.pt n)
      obtain ⟨Gn, A, hA⟩ := h.exists_fibre_rightAdjoint h' hFr hFs hF adj₀ n
      refine ⟨inferInstance, inferInstance, Gn, A, fun y => ?_⟩
      refine isInvertibleEdge_of_edge_eq ?_ ((hA y).map (fibre _ (NMarked.pt n)).ι)
      change (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ A.counit ≫
        fibreMap h'.toAlgebraOver h'.toAlgebraOver_snd (NMarked.pt n))).1 = _
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
  refine ⟨G, adj, ?_⟩
  have hc := hadj.comp (lift (pullback.snd _ _) (pullback.fst q
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})))
  rw [eF] at hc
  simpa only [comp_lift, pullback.lift_fst, pullback.lift_snd] using hc

end InfinityCat
