/-
Inserting endomorphisms of a right adjoint at its unit.
-/
import Canon.HigherFusion.GappedBoundary.Proofs.CircleClause.AdjointComposite

/-!
# Inserting at the unit of an adjunction

For an adjunction `c ⊣ a` of 1-morphisms with composite `w`, sending an endomorphism `θ` of `a` to
the unit followed by the whiskering of `θ` by `c` is an equivalence from the endomorphisms of `a`
to the arrows from the identity to `w`.

* `FurtherTheory.IsUnitArrow`: units of adjunctions read in the homotopy bicategory.
* `FurtherTheory.insertion`: an endomorphism of `a` whiskered by `c` after an arrow.
* `FurtherTheory.exists_insertion`: the equivalence, at replacements of given adjoint arrows.
-/

universe v w₁ v₁ u₁

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
  BraidedDualizability.Reading BraidedDualizability.ThreeCells HigherFusion
open scoped Bicategory

noncomputable section

namespace FurtherTheory

/-- A unit whiskered by an arrow isomorphic to the identity, reassociated, is the unit followed by
that isomorphism. -/
theorem unit_whiskerRight_eq {K : Type u₁} [Bicategory.{w₁, v₁} K] {x y : K} {c : x ⟶ y}
    {g : y ⟶ x} {f r q : x ⟶ x} {a : y ⟶ x} (η : 𝟙 x ⟶ c ≫ g) (Q : q ≅ c ≫ g) (L : r ≅ q ≫ f)
    (R : r ≅ c ≫ a) (P : a ≅ g ≫ f)
    (h : L.hom ≫ Q.hom ▷ f ≫ (α_ c g f).hom = R.hom ≫ c ◁ P.hom) (φ : f ≅ 𝟙 x) :
    (η ≫ Q.inv) ▷ f ≫ L.inv =
      (λ_ f).hom ≫ φ.hom ≫ η ≫ c ◁ ((ρ_ g).inv ≫ g ◁ φ.inv ≫ P.inv) ≫ R.inv := by
  have h' : Q.inv ▷ f ≫ L.inv = (α_ c g f).hom ≫ c ◁ P.inv ≫ R.inv := by
    rw [← cancel_mono R.hom, ← cancel_mono (c ◁ P.hom)]
    simp [← h]
  have e : (λ_ f).hom ≫ φ.hom ≫ η ≫ c ◁ ((ρ_ g).inv ≫ g ◁ φ.inv) =
      η ▷ f ≫ (α_ c g f).hom := by
    have k : φ.hom ≫ η = (λ_ f).inv ≫ η ▷ f ≫ (c ≫ g) ◁ φ.hom ≫ (ρ_ (c ≫ g)).hom := by
      rw [← Bicategory.whisker_exchange_assoc]
      simp
    rw [reassoc_of% k, Iso.hom_inv_id_assoc]
    refine congrArg (η ▷ f ≫ ·) ?_
    rw [Bicategory.rightUnitor_comp]
    simp only [Category.assoc, ← Bicategory.whiskerLeft_comp]
    simp
  rw [Bicategory.comp_whiskerRight, Category.assoc, h', ← reassoc_of% e]
  simp

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)} (hX : IsCompleteNFoldSegal X)
  {u p : X.Obj}

/-- A witness of composition at arrows isomorphic to `c₀` and `a₀` has its composite isomorphic to
any arrow in the class of the composite of `c₀` and `a₀`. -/
theorem nonempty_iso_composite {c c₀ : (X.homSpace u p).Obj} {a a₀ : (X.homSpace p u).Obj}
    {w w₀ : (X.homSpace u u).Obj} (τ : (arrowSpan hX u p u).Point c a w)
    (ic : hoCat.mk c ≅ hoCat.mk c₀) (ia : hoCat.mk a ≅ hoCat.mk a₀)
    (e : hoCat.homMk c₀ ≫ hoCat.homMk a₀ = hoCat.homMk w₀) :
    Nonempty (hoCat.mk w ≅ hoCat.mk w₀) := by
  refine nonempty_iso_of_homMk_eq (n := n + 1) hX ?_
  rw [← e, ← homMk_eq_of_iso hX ic, ← homMk_eq_of_iso hX ia]
  obtain ⟨t, rfl, rfl, rfl⟩ := τ
  exact (hoCat.homMk_comp t).symm

/-- The 2-morphism `η` from the identity into the composite of `c` and `a` recorded by `τ` is a
unit: in the homotopy bicategory its class is, up to the comparisons with the identity and with
the composite, the unit of an adjunction `c ⊣ a`. -/
def IsUnitArrow {c : (X.homSpace u p).Obj} {a : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    (τ : (arrowSpan hX u p u).Point c a w)
    (η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)) : Prop :=
  ∃ (adj : Bicategory.Adjunction ((arrowHom hX u p).obj (hoCat.mk c))
      ((arrowHom hX p u).obj (hoCat.mk a)))
    (j : (arrowHom hX u u).obj (hoCat.mk (X.idHom u)) ≅ 𝟙 _),
    (arrowHom hX u u).map (hoCat.homMk η.as) =
      j.hom ≫ adj.unit ≫ ((arrowFrame hX u p u).iso τ).inv

/-- An endomorphism `θ` of `a` is sent to `η` followed by the whiskering of `θ` by `c`. -/
def insertion {c : (X.homSpace u p).Obj} {a : (X.homSpace p u).Obj} {w : (X.homSpace u u).Obj}
    (τ : (arrowSpan hX u p u).Point c a w)
    (η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)) :
    hoCat ((X.homSpace p u).homSpace a a) ⥤
      hoCat ((X.homSpace u u).homSpace (X.idHom u) w) :=
  (arrowSpan hX u p u).whiskerFst τ τ (hoCat.mk ((X.homSpace u p).idHom c)) ⋙
    compLeft (isCompleteNFoldSegal_homSpace hX u u) w η

set_option maxHeartbeats 1000000 in
-- elaboration unfolds the levels of the mapping objects
/-- **Insertion at the unit is an equivalence**: near adjoint arrows `c₀ ⊣ a₀` are arrows `c`, `a`
with a witness `τ` of their composite `w` such that, for some unit `η` of an adjunction `c ⊣ a`,
whiskering the endomorphisms of `a` by `c` and composing with `η` is an equivalence onto the arrows
from the identity to `w`. -/
theorem exists_insertion {c₀ : (X.homSpace u p).Obj} {a₀ : (X.homSpace p u).Obj}
    (A : Bicategory.Adjunction ((arrowHom hX u p).obj (hoCat.mk c₀))
      ((arrowHom hX p u).obj (hoCat.mk a₀))) :
    ∃ (c : (X.homSpace u p).Obj) (a : (X.homSpace p u).Obj) (w : (X.homSpace u u).Obj)
      (τ : (arrowSpan hX u p u).Point c a w)
      (η : hoCat ((X.homSpace u u).homSpace (X.idHom u) w)),
      Nonempty (hoCat.mk c ≅ hoCat.mk c₀) ∧ Nonempty (hoCat.mk a ≅ hoCat.mk a₀) ∧
      IsUnitArrow hX τ η ∧
      (insertion hX τ η).IsEquivalence := by
  have hU := isCompleteNFoldSegal_homSpace hX u u
  have hB := isCompleteNFoldSegal_homSpace hX p u
  let T := tripleAssoc hX u p u u
  have := (arrowSpan hX p u u).isPairSpan.isEquivalence
  have := T.isPairSpan.isEquivalence
  -- a composable triple near `c₀`, `a₀` and the identity
  let M := Functor.prod' (hoCat.map (arrowSpan hX p u u).first)
    (hoCat.map (arrowSpan hX p u u).second)
  let m := (M.objPreimage (hoCat.mk a₀, hoCat.mk (X.idHom u))).as
  let im : M.obj (hoCat.mk m) ≅ (hoCat.mk a₀, hoCat.mk (X.idHom u)) := M.objObjPreimageIso _
  let F := Functor.prod' (hoCat.map (T.face₃ ≫ (arrowSpan hX u p u).first)) (hoCat.map T.face₀)
  let t := (F.objPreimage (hoCat.mk c₀, hoCat.mk m)).as
  let it : F.obj (hoCat.mk t) ≅ (hoCat.mk c₀, hoCat.mk m) := F.objObjPreimageIso _
  let τ₃ : (arrowSpan hX u p u).Point (objMap (T.face₃ ≫ (arrowSpan hX u p u).first) t)
      (objMap (T.face₀ ≫ (arrowSpan hX p u u).first) t)
      (objMap (T.face₃ ≫ (arrowSpan hX u p u).third) t) :=
    ⟨objMap T.face₃ t, rfl, (congrArg (fun h => objMap h t) T.second_eq).symm, rfl⟩
  let τ₂ : (arrowSpan hX u p u).Point (objMap (T.face₃ ≫ (arrowSpan hX u p u).first) t)
      (objMap (T.face₀ ≫ (arrowSpan hX p u u).third) t)
      (objMap (T.face₁ ≫ (arrowSpan hX u u u).third) t) :=
    ⟨objMap T.face₂ t, (congrArg (fun h => objMap h t) T.first_eq).symm,
      (congrArg (fun h => objMap h t) T.right_eq).symm,
      (congrArg (fun h => objMap h t) T.total_eq).symm⟩
  let τ₁ : (arrowSpan hX u u u).Point (objMap (T.face₃ ≫ (arrowSpan hX u p u).third) t)
      (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t)
      (objMap (T.face₁ ≫ (arrowSpan hX u u u).third) t) :=
    ⟨objMap T.face₁ t, (congrArg (fun h => objMap h t) T.left_eq).symm,
      (congrArg (fun h => objMap h t) T.last_eq).symm, rfl⟩
  let τ₀ : (arrowSpan hX p u u).Point (objMap (T.face₀ ≫ (arrowSpan hX p u u).first) t)
      (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t)
      (objMap (T.face₀ ≫ (arrowSpan hX p u u).third) t) := ⟨objMap T.face₀ t, rfl, rfl, rfl⟩
  let ic : hoCat.mk (objMap (T.face₃ ≫ (arrowSpan hX u p u).first) t) ≅ hoCat.mk c₀ :=
    (CategoryTheory.Prod.fst _ _).mapIso it
  let ig : hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX p u u).first) t) ≅ hoCat.mk a₀ :=
    (hoCat.map (arrowSpan hX p u u).first).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.fst _ _).mapIso im
  let iy : hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t) ≅
      hoCat.mk (X.idHom u) :=
    (hoCat.map (arrowSpan hX p u u).second).mapIso ((CategoryTheory.Prod.snd _ _).mapIso it) ≪≫
      (CategoryTheory.Prod.snd _ _).mapIso im
  let adj' := Canon.BicatAdjunction.ofIsoRight
    (Canon.BicatAdjunction.ofIsoLeft A ((arrowHom hX u p).mapIso ic).symm)
    ((arrowHom hX p u).mapIso ig).symm
  obtain ⟨j₀⟩ := nonempty_iso_id_markedHom_idHom (n := n + 1) hX u
  let φ : (arrowHom hX u u).obj
      (hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t)) ≅ 𝟙 _ :=
    (arrowHom hX u u).mapIso iy ≪≫ j₀
  let rg := (ρ_ ((arrowHom hX p u).obj
      (hoCat.mk (objMap (T.face₀ ≫ (arrowSpan hX p u u).first) t)))).symm ≪≫
    Bicategory.whiskerLeftIso _ φ.symm ≪≫ ((arrowFrame hX p u u).iso τ₀).symm
  -- the transposition at the triple
  obtain ⟨i⟩ := nonempty_pathArrow_iso_id hX u
    (objMap (startPath X u u) (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t))
  obtain ⟨η, hη⟩ := exists_map_homMk_eq (arrowHom hX u u) hU.1
    (i.hom ≫ adj'.unit ≫ ((arrowFrame hX u p u).iso τ₃).inv)
  let cid : hoCat ((X.homSpace u p).homSpace
      (objMap (T.face₃ ≫ (arrowSpan hX u p u).first) t)
      (objMap (T.face₃ ≫ (arrowSpan hX u p u).first) t)) :=
    hoCat.mk ((X.homSpace u p).idHom _)
  have : IsIso (hoCat.homMk cid.as) := by
    change IsIso (hoCat.homMk ((X.homSpace u p).idHom _))
    rw [hoCat.homMk_idHom]
    infer_instance
  have hEq := isEquivalence_transposeArrow_of_frames hU hB (arrowFrame hX u p u)
    (arrowFrame hX p u u) (arrowFrame hX p u p) (arrowFrame hX u u u) (arrowFrame hX u p u)
    (arrowFrame hX p p u) T (isFramed_tripleAssoc hX u p u u)
    (tripleAssoc hX p u p u) (isFramed_tripleAssoc hX p u p u)
    (leftUnitPoint hX u u) (exists_whiskerFst_leftUnitPoint hX u u)
    (leftUnitPoint hX p u) (exists_whiskerFst_leftUnitPoint hX p u)
    (fun x => nonempty_pathArrow_iso_id hX p _) t τ₃ τ₂ τ₁ τ₀ rfl rfl rfl rfl τ₂ adj' η i hη cid
  obtain ⟨k, hk⟩ := hoCat.exists_homMk_eq hU.1.isSegalSpace_zeroSlice iy.inv
  have hkI : IsIso (hoCat.homMk k) := hk ▸ inferInstance
  let L := ((arrowSpan hX u u u).comp (leftUnitPoint hX u u _) τ₁).obj
    (η, hoCat.mk ((X.homSpace u u).idHom _))
  obtain ⟨e⟩ := nonempty_compLeft_comp hU
    (d := objMap (T.face₁ ≫ (arrowSpan hX u u u).third) t) (hoCat.mk k) L
  let η' := (compFunctor hU _ _ _).obj (hoCat.mk k, L)
  let j := ((arrowHom hX u u).mapIso iy).symm ≪≫
    (arrowFrame hX u u u).iso (leftUnitPoint hX u u _) ≪≫
    Bicategory.whiskerRightIso i _ ≪≫ (λ_ _) ≪≫ φ
  refine ⟨_, _, _, τ₂, η', ⟨ic⟩, ?_, ⟨Canon.BicatAdjunction.ofIsoRight adj' rg, j, ?_⟩, ?_⟩
  · refine ⟨(arrowHom hX p u).preimageIso ?_⟩
    exact rg.symm ≪≫ (arrowHom hX p u).mapIso ig
  · have hid : (arrowHom hX u u).map (hoCat.homMk (hoCat.mk ((X.homSpace u u).idHom
        (objMap (T.face₀ ≫ (arrowSpan hX p u u).second) t))).as) = 𝟙 _ :=
      (congrArg (arrowHom hX u u).map (hoCat.homMk_idHom _)).trans
        ((arrowHom hX u u).map_id _)
    have hu := unit_whiskerRight_eq adj'.unit ((arrowFrame hX u p u).iso τ₃)
      ((arrowFrame hX u u u).iso τ₁) ((arrowFrame hX u p u).iso τ₂)
      ((arrowFrame hX p u u).iso τ₀)
      (isFramed_tripleAssoc hX u p u u t τ₃ τ₂ τ₁ τ₀ rfl rfl rfl rfl) φ
    simp only [η', L, homMk_compFunctor_obj, Functor.map_comp, (arrowFrame hX u u u).map_comp,
      hid, Bicategory.whiskerLeft_id, Category.comp_id]
    rw [hη, Bicategory.comp_whiskerRight, Category.assoc, hu,
      show hoCat.homMk (hoCat.mk k).as = iy.inv from hk]
    simp only [j, rg, Canon.BicatAdjunction.ofIsoRight, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_inv, Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Category.assoc]
  · exact @Functor.isEquivalence_of_iso _ _ _ _ _ _
      (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ e)
      (@Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hEq (isEquivalence_compLeft hU k))

end FurtherTheory

end
