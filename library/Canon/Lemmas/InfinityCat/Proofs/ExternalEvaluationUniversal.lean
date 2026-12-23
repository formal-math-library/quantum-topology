import Canon.InfinityCat.ExternalEvaluation
import Canon.Lemmas.InfinityCat.CounitUniversal
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.Proofs.PairAdjunction

/-!
# Exterior products of evaluations are evaluations

Let tensoring with `x` and with `y` have right adjoints that preserve small colimits, and let the
functors `a_U` and `P` be tensor products.  The two adjunctions extend along them to an adjunction
for tensoring with `P (x, y)` whose counit at `P (x', y')` is, up to an invertible edge, a
component of an interchange followed by the exterior product of the two counits.  So the exterior
product of two mapping objects is a mapping object.

See more: Gaitsgory–Rozenblyum, Chapter 1, Proposition 7.4.2.

## Main results

* `InfinityCat.IsMappingObject.exists_invertible`: mapping objects are values of a right adjoint.
* `InfinityCat.IsExternalEvaluation.IsComposite.isMappingObject`: they are evaluations.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

open TwoCells (timesQCat tensorMap app)
open LocalizationExistence (pairEdge)

/-- An evaluation of a mapping object is the image of an invertible edge followed by the counit of
any adjunction for tensoring. -/
theorem IsMappingObject.exists_invertible {U C : SSet.QCat.{u}} {a : U.obj ⊗ C.obj ⟶ C.obj}
    {x y : C.obj _⦋0⦌} {G : C ⟶ U}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (tensorWith a x) : U ⟶ C) G)
    {M : U.obj _⦋0⦌} {ev : Edge (a.app (op ⦋0⦌) (M, x)) y} (h : IsMappingObject a x ev) :
    ∃ m : Edge M (G.hom.app _ y), IsInvertibleEdge m ∧
      Nonempty (Edge.CompStruct (m.map (tensorWith a x))
        (TwoCells.componentEdge (f := G ≫ ObjectProperty.homMk (tensorWith a x)) (g := 𝟙 C)
          adj.counit adj.ι₀_counit adj.ι₁_counit y) (tensorWithEdge a x ev)) := by
  have : Quasicategory U.obj := U.property
  have : Quasicategory C.obj := C.property
  have : Quasicategory U.obj.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.obj.op := JoyalHorn.quasicategory_op
  let F : U ⟶ C := ObjectProperty.homMk (tensorWith a x)
  let b : Bicategory.Adjunction F G :=
    { unit := TwoCells.twoCell adj.unit adj.ι₀_unit adj.ι₁_unit
      counit := TwoCells.twoCell adj.counit adj.ι₀_counit adj.ι₁_counit
      left_triangle := (TwoCells.leftZigzag_twoCell_iff _ _ _ _ _ _).2 adj.left_triangle
      right_triangle := (TwoCells.rightZigzag_twoCell_iff _ _ _ _ _ _).2 adj.right_triangle }
  let e : Edge (F.hom.app _ (G.hom.app _ y)) y :=
    TwoCells.componentEdge (f := G ≫ F) (g := 𝟙 C) adj.counit adj.ι₀_counit adj.ι₁_counit y
  have he : IsUniversalArrow (d := opObjEquiv.symm (G.hom.app _ y)) (opFunctor.map F.hom)
      (opEdge e) := by
    refine TwoCells.isUniversalArrow_opEdge_of_counit b y (Edge.id _) (isInvertibleEdge_id _) e ?_
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·)
      ((congrArg (fun d => HomotopyCategory.homMk d) (congrArg Edge.toTruncated
        (Edge.map_id (G.hom.app _ y) F.hom))).trans (HomotopyCategory.homMk_id _)).symm
      (TwoCells.app_twoCell (f := G ≫ F) (g := 𝟙 C) adj.counit adj.ι₀_counit adj.ι₁_counit y).symm)
    exact (Category.id_comp _).symm
  obtain ⟨γ, hγ, hγe⟩ := he.exists_iso h
  let m : Edge M (G.hom.app _ y) := Edge.mk (opObjEquiv γ.edge)
    ((δ_opObjEquiv U.obj 1 γ.edge).trans (congrArg opObjEquiv γ.tgt_eq))
    ((δ_opObjEquiv U.obj 0 γ.edge).trans (congrArg opObjEquiv γ.src_eq))
  have hm : opEdge m = γ := Edge.ext rfl
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ _).2 hγe
  refine ⟨m, (isInvertibleEdge_opEdge_iff m).1 (hm ▸ (isInvertibleEdge_iff_isIso_class γ).2 hγ),
    ⟨Edge.CompStruct.mk (opObjEquiv t.simplex) ?_ ?_ ?_⟩⟩
  · exact (δ_opObjEquiv C.obj 2 t.simplex).trans (congrArg opObjEquiv t.d₀)
  · exact (δ_opObjEquiv C.obj 0 t.simplex).trans (congrArg opObjEquiv t.d₂)
  · exact (δ_opObjEquiv C.obj 1 t.simplex).trans (congrArg opObjEquiv t.d₁)

variable {U A B T : SSet.QCat.{u}} {S : U.obj _⦋0⦌} {aU : U.obj ⊗ U.obj ⟶ U.obj}
  {ηU : U.obj ⊗ Δ[1] ⟶ U.obj} {aA : U.obj ⊗ A.obj ⟶ A.obj} {ηA : A.obj ⊗ Δ[1] ⟶ A.obj}
  {aB : U.obj ⊗ B.obj ⟶ B.obj} {ηB : B.obj ⊗ Δ[1] ⟶ B.obj} {aT : U.obj ⊗ T.obj ⟶ T.obj}
  {ηT : T.obj ⊗ Δ[1] ⟶ T.obj} {P : A.obj ⊗ B.obj ⟶ T.obj} {M N : U.obj _⦋0⦌}
  {x x' : A.obj _⦋0⦌} {y y' : B.obj _⦋0⦌} {evA : Edge (aA.app (op ⦋0⦌) (M, x)) x'}
  {evB : Edge (aB.app (op ⦋0⦌) (N, y)) y'}

/-- **An exterior product of evaluations of mapping objects is one.** -/
theorem IsExternalEvaluation.IsComposite.isMappingObject {GA : A ⟶ U} {GB : B ⟶ U}
    (hj : IsStableTensorProduct.{w} aU) (hP : IsStableTensorProduct.{w} P)
    (hT : SSet.PreservesSmallColimits.{w} (tensorWith aT (P.app (op ⦋0⦌) (x, y))))
    (adjA : InfinityCat.Adjunction (ObjectProperty.homMk (tensorWith aA x) : U ⟶ A) GA)
    (hGA : SSet.PreservesSmallColimits.{w} GA.hom)
    (adjB : InfinityCat.Adjunction (ObjectProperty.homMk (tensorWith aB y) : U ⟶ B) GB)
    (hGB : SSet.PreservesSmallColimits.{w} GB.hom)
    (hA : IsMappingObject aA x evA) (hB : IsMappingObject aB y evB)
    {ε : Edge (aT.app (op ⦋0⦌) (aU.app (op ⦋0⦌) (M, N), P.app (op ⦋0⦌) (x, y)))
      (P.app (op ⦋0⦌) (x', y'))}
    (hε : IsExternalEvaluation.IsComposite S aU ηU aA ηA aB ηB aT ηT P evA evB ε) :
    IsMappingObject aT (P.app (op ⦋0⦌) (x, y)) ε := by
  obtain ⟨θ, ⟨hθ₀, hθ₁, hθ, -⟩, σ, hσ₂, hσ₀, hσ₁⟩ := hε
  have : Quasicategory T.obj := T.property
  have : Quasicategory U.obj := U.property
  let F : U ⟶ A := ObjectProperty.homMk (tensorWith aA x)
  let F' : U ⟶ B := ObjectProperty.homMk (tensorWith aB y)
  let f : U ⟶ T := ObjectProperty.homMk (tensorWith aT (P.app (op ⦋0⦌) (x, y)))
  let j : timesQCat U U ⟶ U := ObjectProperty.homMk aU
  let P' : timesQCat A B ⟶ T := ObjectProperty.homMk P
  let l : (timesQCat U U).obj ⟶ (U.obj ⊗ U.obj) ⊗ (A.obj ⊗ B.obj) :=
    lift (𝟙 _) (SSet.const ((x, y) : (A.obj ⊗ B.obj : SSet.{u}) _⦋0⦌))
  let h : (timesQCat U U).obj ⊗ Δ[1] ⟶ T.obj := (l ▷ Δ[1]) ≫ θ
  have h₀ : ι₀ ≫ h = (j ≫ f).hom := by
    ext k a
    refine (congrArg (fun φ => φ.app k (l.app k a)) hθ₀).trans ?_
    exact congrArg (fun t => aT.app k (aU.app k a, t))
      (NatTrans.naturality_apply P _ ((x, y) : (A.obj ⊗ B.obj : SSet.{u}) _⦋0⦌))
  have h₁ : ι₁ ≫ h = (tensorMap F F' ≫ P').hom := by
    ext k a
    exact congrArg (fun φ => φ.app k (l.app k a)) hθ₁
  have hl : ∀ v : (timesQCat U U).obj _⦋0⦌, (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h)) =
      componentSimplex θ (v, (x, y)) := fun v => by
    refine (HoCat.component_whiskerRight θ l v).trans ?_
    refine congrArg (componentSimplex θ) (Prod.ext rfl ?_)
    exact SSet.const_app_vertex (Y := A.obj ⊗ B.obj) (x, y) v
  have hiso : IsIso (TwoCells.twoCell (f := j ≫ f) (g := tensorMap F F' ≫ P') h h₀ h₁) :=
    TwoCells.isIso_twoCell h h₀ h₁ fun v =>
      isInvertibleEdge_of_edge_eq (f := Edge.mk' _) (hl v).symm (hθ (v, (x, y)))
  let α : j ≫ f ≅ tensorMap F F' ≫ P' :=
    @asIso _ _ _ _ (TwoCells.twoCell (f := j ≫ f) (g := tensorMap F F' ≫ P') h h₀ h₁) hiso
  obtain ⟨g, a, β, -, hc⟩ :=
    IsStableTensorProduct.exists_pairAdjunction hj hP adjA adjB hGA hGB (f := f) hT α
  obtain ⟨m, hm, ⟨sm⟩⟩ := hA.exists_invertible adjA
  obtain ⟨n, hn, ⟨sn⟩⟩ := hB.exists_invertible adjB
  let v : (timesQCat U U).obj _⦋0⦌ := (M, N)
  let v' : (timesQCat A B).obj _⦋0⦌ := (x', y')
  let mn := pairEdge m n
  let eA := TwoCells.componentEdge (f := GA ≫ F) (g := 𝟙 A) adjA.counit adjA.ι₀_counit
    adjA.ι₁_counit x'
  let eB := TwoCells.componentEdge (f := GB ≫ F') (g := 𝟙 B) adjB.counit adjB.ι₀_counit
    adjB.ι₁_counit y'
  let e₁ := TwoCells.componentEdge (f := j ≫ f) (g := tensorMap F F' ≫ P') h h₀ h₁ v
  let e₂ := (pairEdge (tensorWithEdge aA x evA) (tensorWithEdge aB y evB)).map P
  let ε' := tensorWithEdge aT (P.app (op ⦋0⦌) (x, y)) ε
  -- the edge is the component followed by the pair of evaluations
  have hsplit : HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated =
      HomotopyCategory.homMk ε'.toTruncated :=
    (TwoCells.nonempty_compStruct_iff e₁ e₂ ε').1
      ⟨Edge.CompStruct.mk σ (hσ₂.trans (hl v).symm) hσ₀ hσ₁⟩
  have hpair : HomotopyCategory.homMk ((mn.map (F.hom ⊗ₘ F'.hom)).map P).toTruncated ≫
      HomotopyCategory.homMk ((pairEdge eA eB).map P).toTruncated =
        HomotopyCategory.homMk e₂.toTruncated :=
    (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨Edge.CompStruct.map
      (Edge.CompStruct.mk (e₀₁ := mn.map (F.hom ⊗ₘ F'.hom)) (e₁₂ := pairEdge eA eB)
        (e₀₂ := pairEdge (tensorWithEdge aA x evA) (tensorWithEdge aB y evB))
        ((sm.simplex, sn.simplex) : (A.obj ⊗ B.obj : SSet.{u}) _⦋2⦌)
        (Prod.ext sm.d₂ sn.d₂) (Prod.ext sm.d₀ sn.d₀) (Prod.ext sm.d₁ sn.d₁)) P⟩
  have hmn := (isInvertibleEdge_iff_isIso_class (mn.map aU)).1
    ((Operators.isInvertibleEdge_of_fst_snd mn
      (isInvertibleEdge_of_edge_eq (f := m) rfl hm)
      (isInvertibleEdge_of_edge_eq (f := n) rfl hn)).map aU)
  have hβ : app β.inv v' ≫ app β.hom v' = 𝟙 _ :=
    (TwoCells.app_comp _ _ v').symm.trans
      ((congrArg (app · v') β.inv_hom_id).trans (TwoCells.app_id _ v'))
  have hβ' : IsIso (app β.inv v') := ⟨app β.hom v', hβ, (TwoCells.app_comp _ _ v').symm.trans
    ((congrArg (app · v') β.hom_inv_id).trans (TwoCells.app_id _ v'))⟩
  obtain ⟨μ, hμ⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (mn.map aU).toTruncated ≫ app β.inv v')
  refine TwoCells.isUniversalArrow_opEdge_of_counit a (P.app (op ⦋0⦌) (x', y')) μ
    ((isInvertibleEdge_iff_isIso_class μ).2
      (by rw [hμ]; exact @IsIso.comp_isIso _ _ _ _ _ _ _ hmn hβ')) ε' ?_
  have hμf : (HoCat.functor f).map (HomotopyCategory.homMk (mn.map aU).toTruncated) ≫
      (HoCat.functor f).map (app β.inv v') = HomotopyCategory.homMk (μ.map f.hom).toTruncated :=
    (((HoCat.functor f).map_comp (HomotopyCategory.homMk (mn.map aU).toTruncated)
      (app β.inv v')).symm.trans (congrArg (HoCat.functor f).map hμ.symm)).trans
        (Truncated.mapHomotopyCategory_homMk _ _)
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) hμf (hc x' y').symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg₂ (· ≫ ·) rfl (((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (((HoCat.functor f).map_comp _ _).symm.trans
      ((congrArg (HoCat.functor f).map hβ).trans ((HoCat.functor f).map_id _))))).trans
        (Category.id_comp _)).symm)
  have hnat := TwoCells.app_natural α.hom (HomotopyCategory.homMk mn.toTruncated)
  have k₁ : (HoCat.functor (j ≫ f)).map (HomotopyCategory.homMk mn.toTruncated) =
      (HoCat.functor f).map (HomotopyCategory.homMk (mn.map aU).toTruncated) :=
    (Truncated.mapHomotopyCategory_homMk _ _).trans (Truncated.mapHomotopyCategory_homMk _ _).symm
  have k₂ : app α.hom v = HomotopyCategory.homMk e₁.toTruncated :=
    TwoCells.app_twoCell (f := j ≫ f) (g := tensorMap F F' ≫ P') h h₀ h₁ v
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ _) (hnat.symm.trans (congrArg (· ≫ _) k₁)))
  refine hsplit.symm.trans ?_
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg₂ (· ≫ ·) k₂.symm (hpair.symm.trans ?_)
  exact congrArg₂ (· ≫ ·) (Truncated.mapHomotopyCategory_homMk _ _).symm
    (Truncated.mapHomotopyCategory_homMk _ _).symm

end InfinityCat
