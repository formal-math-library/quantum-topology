import Canon.Lemmas.DerivedGeometry.BaseChange.StrictPullback
import Canon.Lemmas.DerivedGeometry.QCohTensorColimits
import Canon.Lemmas.InfinityCat.DiscreteTargetEquivalence
import Canon.Lemmas.LanglandsSpectral.SL.EtaleDeRhamSquare

/-!
# Affine maps of de Rham prestacks

A map of functors of points whose fibres over reductions are corepresented by étale algebras is
affine on the dg points of de Rham prestacks.

## Main results

* `LanglandsTheory.isAffineMorphism_dgPointsMap_functorDeRham`
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack ReducedPoints CommDGAlgCat
open LanglandsSpectral (reduction elementsFibre isStronglyInitial_of_isPullback_elements
  toReduced_app_zero nerveMap_app_symm)

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {G H : CommAlgCat.{u} k ⥤ Type u}

/-- A point over the reduction of an algebra gives, under the algebra, the points over the
reductions. -/
def pointElements {a : CommAlgCat.{u} k} (ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    Under a ⥤ ((reducedAlgebras k).ι ⋙ G).Elements where
  obj X := ⟨reduction.obj X.right, G.map ((CommAlgCat.nilradicalReduction k).map X.hom) ξ⟩
  map {X Y} m := CategoryOfElements.homMk _ _ (reduction.map m.right) (by
    change G.map ((CommAlgCat.nilradicalReduction k).map m.right) _ = _
    rw [← Functor.map_comp_apply, ← Functor.map_comp, Under.w m])
  map_id _ := CategoryOfElements.ext _ _ _ (reduction.map_id _)
  map_comp _ _ := CategoryOfElements.ext _ _ _ (reduction.map_comp _ _)

/-- At the algebra itself it is the point. -/
theorem pointElements_obj_mk_id {a : CommAlgCat.{u} k}
    (ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj a)) :
    (pointElements ξ).obj (Under.mk (𝟙 a)) = ⟨reduction.obj a, ξ⟩ :=
  congrArg (Sigma.mk (reduction.obj a)) (by simp)

/-- A map out of the algebras over `A` to the points over reduced algebras, over the reduction of
`π₀`, is given by a point over the reduction of `π₀ A`. -/
theorem exists_pointElements_eq {A : (animatedAlgebras k) _⦋0⦌}
    (ψ : (Spec A).points ⟶ nerve ((reducedAlgebras k).ι ⋙ G).Elements)
    (hψ : ψ ≫ nerveMap (CategoryOfElements.π _) = (Spec A).proj ≫ toReduced k) :
    ∃ ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj
        ((animatedAlgebras.piZeroChain A).obj (0 : Fin 1))),
      ψ = animatedAlgebras.underPiZero A ≫ nerveMap (pointElements ξ) := by
  have := animatedAlgebras.quasicategory k
  let a := (animatedAlgebras.piZeroChain A).obj (0 : Fin 1)
  obtain ⟨c, hc⟩ : ∃ c, nerveEquiv (ψ.app _ (Spec.identityPoint A)) = c := ⟨_, rfl⟩
  have hc₁ : c.1 = reduction.obj a := by
    rw [← hc]
    exact (congrArg (fun x : ComposableArrows (RedAlg k) 0 => x.obj 0)
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ (op ⦋0⦌)) (Spec.identityPoint A)).trans
        (congrArg ((toReduced k).app _) (Spec.proj_identityPoint A)))).trans (toReduced_app_zero A)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj a),
      c = ⟨reduction.obj a, ξ⟩ := by
    obtain ⟨c₁, c₂⟩ := c
    subst hc₁
    exact ⟨c₂, rfl⟩
  refine ⟨ξ, (isDiscreteLeftFibration_elements_small _).hom_ext_of_isStronglyInitial
    (b := Spec.identityPoint A) (HomInitial.isStronglyInitial_identity A) (hψ.trans ?_) ?_⟩
  · refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (animatedAlgebras.underPiZero A ≫ ·)
      (rfl : nerveMap (Under.forget a) ≫ nerveMap reduction = nerveMap (pointElements ξ) ≫
        nerveMap (CategoryOfElements.π ((reducedAlgebras k).ι ⋙ G))))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact (congrArg ((Spec A).proj ≫ ·) (rfl : toReduced k = animatedAlgebras.piZero k ≫
      nerveMap reduction)).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ nerveMap reduction) (animatedAlgebras.nerveLift_comp_forget A).symm))
  · have h₁ : nerveEquiv.symm c = (nerveMap (pointElements ξ)).app (op ⦋0⦌)
        ((animatedAlgebras.underPiZero A).app (op ⦋0⦌) (Spec.identityPoint A)) := by
      rw [hξ, ← pointElements_obj_mk_id, ← nerveMap_app_symm]
      exact congrArg ((nerveMap (pointElements ξ)).app (op ⦋0⦌))
        (underPiZero_identityPoint A).symm
    exact ((nerveEquiv.symm_apply_eq.2 hc.symm).symm.trans h₁).trans
      (NatTrans.comp_app_apply _ _ _ _).symm

variable [Algebra ℚ k] (α : H ⟶ G)

/-- **Maps with étale universal lifts over reductions are affine** on dg points of de Rham
prestacks. -/
theorem isAffineMorphism_dgPointsMap_functorDeRham (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hlift : ∀ (a : CommAlgCat.{u} k) (ξ : G.obj ((CommAlgCat.nilradicalReduction k).obj a)),
      ∃ p : (elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α)
          (pointElements ξ)).Elements,
        Nonempty (IsInitial p) ∧ p.1.hom.hom.toRingHom.Etale) :
    IsAffineMorphism (dgPointsMap ((functorDeRham k).map α)) := by
  have := animatedAlgebras.quasicategory k
  let γ := (functorDeRham k).map α
  let Z := (functorDeRham k).obj G
  have hγ : SSet.leftFibrations (Hom.points γ) :=
    (isDiscreteLeftFibration_functorDeRham G).leftFibrations_of_comp
      (Hom.points_proj γ) ((functorDeRham k).obj H).property
  have := quasicategory_dgPoints Z
  have := pointSlice.quasicategory_base Z
  refine isAffineMorphism_iff_forall_underObjects.2 fun y => ?_
  let s := pointSlice.toBase Z y.1.1
  rw [← pointSlice.dgPointsMap_identityDGPoint Z y,
    ← exists_isStronglyInitial_pullback_iff (pointSlice.leftFibrations_dgPointsMap Z y.1.1)
      (pointSlice.isStronglyInitial_identityDGPoint Z y hT)]
  refine (exists_isStronglyInitial_iff_of_iso
    (strictPullback.isPullback_dgPointsMap s γ hγ).isoPullback).1
      ((exists_isStronglyInitial_iff_of_isEquivalence
        (isEquivalence_dgPoints_fst hT (strictPullback s γ hγ))).2
        ((exists_isStronglyInitial_pullback_iff (pointSlice.leftFibrations_points Z y.1.1)
          (HomInitial.isStronglyInitial_identity y.1.1) _).2 ?_))
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ y)
  let A := (toAnimated k).app _ (algebraVertex R)
  have hy : Z.proj.app _ y.1.1 = A := y.2.trans (congrArg ((toAnimated k).app _) hR.symm)
  obtain ⟨m, hm, hmy⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial Z.property
    (Spec A).proj (HomInitial.isStronglyInitial_identity A) y.1.1
    (hy.trans (Spec.proj_identityPoint A).symm)
  let t : Spec A ⟶ Z := ObjectProperty.homMk (Over.homMk m hm)
  have ht : SSet.leftFibrations (Hom.points t) :=
    (isDiscreteLeftFibration_functorDeRham G).leftFibrations_of_comp
      (Hom.points_proj t) (Spec A).property
  obtain ⟨ξ, hξ⟩ := exists_pointElements_eq (A := A) (Hom.points t ≫ functorDeRhamToReduced G)
    (by rw [Category.assoc, (isPullback_functorDeRhamToReduced G).w, ← Category.assoc]
        exact congrArg (· ≫ toReduced k) (Hom.points_proj t))
  obtain ⟨p, hp, hpe⟩ := hlift _ ξ
  obtain ⟨E, e, i, -, hec, hi⟩ := animatedAlgebras.exists_etale_algebraEdge hT R p.1.hom hpe
  have hs : IsInitialOver (animatedAlgebras.underPiZero A) (Spec.edgePoint e) :=
    animatedAlgebras.isInitialOver_underPiZero A
      ((congrArg (IsCoCartesianEdge _) (SSet.yonedaEquiv_symm_app_id e.edge)).mpr hec)
  let iso : Under.mk (nerve.homEquiv (e.map (animatedAlgebras.piZero k))) ≅ p.1 :=
    Under.isoMk i hi
  let F := elementsFibre (Functor.whiskerLeft (reducedAlgebras k).ι α) (pointElements ξ)
  let p' := Functor.elementsMk F _ (F.map iso.inv p.2)
  have hp' : Nonempty (IsInitial p') := ⟨hp.some.ofIso
    (CategoryOfElements.isoMk p p' iso.symm rfl)⟩
  have hel : IsPullback (functorDeRhamToReduced H) (Hom.points γ)
      (nerveMap (CategoryOfElements.map (Functor.whiskerLeft (reducedAlgebras k).ι α)))
      (functorDeRhamToReduced G) := by
    refine IsPullback.of_bot ?_ (points_functorDeRham α).symm (isPullback_functorDeRhamToReduced G)
    rw [Hom.points_proj]
    exact isPullback_functorDeRhamToReduced H
  have sq := hξ ▸ (IsPullback.of_hasPullback (Hom.points t) (Hom.points γ)).flip.paste_horiz hel
  obtain ⟨v, hv, -⟩ := isStronglyInitial_of_isPullback_elements sq hs hp'
    (underPiZero_edgePoint e)
  exact ((hmy.trans (pointSlice.toBase_identityPoint Z y.1.1).symm) ▸
    (exists_isStronglyInitial_pullback_iff ht
      (HomInitial.isStronglyInitial_identity A) (Hom.points γ)).1 ⟨v, hv⟩ :)

end LanglandsTheory

end
