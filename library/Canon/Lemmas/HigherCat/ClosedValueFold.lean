/-
The values at the images of one closed cell under the maps of `Γ`.
-/
import Canon.Lemmas.HigherCat.ClosedValueUnit

/-!
# The values at the images of a closed cell over `⟨m⟩`

Let `c` be a cell of `F⟨m⟩` with the faces of the image of a cell of the unit part. A
homotopy coherent map `Z` from `F` to `A` has one loop `t` of `A⟨m⟩` at the unit whose images
under the maps to `⟨1⟩` are the values of `Z` at the images of `c`: for the fold map and the
Segal morphisms, the value at the product of closed cells and the values at the factors come
from one loop of `A⟨2⟩`.

## Main statements

* `HigherCat.NUpleSimplicialSpace.iteratedLoopingMap_comp_loopToRel`: naturality of the map
  from loops to closed cells in the ambient space.
* `HigherCat.symmMonoidalFun.exists_forall_isLoopValue_map`: the loop of `A⟨m⟩`.
* `HigherCat.symmMonoidalFun.exists_forall_π₀_mk_map_eq`: the change of the unit object.
* `HigherCat.symmMonoidalFun.π₀_mk_ofLoop_eq_of_fold`: products at two units have equal closed
  cells.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

namespace NUpleSimplicialSpace

/-- The map from the loopings at the image of an object of `U` to the closed cells relative to
`U ⟶ X` is natural in `X`. -/
theorem iteratedLoopingMap_comp_loopToRel :
    ∀ (k : ℕ) {n : ℕ} {U X X' : NUpleSimplicialSpace.{u} (n + k)} (u : U ⟶ X) (u' : U ⟶ X')
      (b : X ⟶ X') (w : u ≫ b = 𝟙 U ≫ u') (e : U.Obj)
      (h : objMap b (objMap u e) = objMap u' e),
      iteratedLoopingMap k b h ≫ loopToRel k u' e = loopToRel k u e ≫ relLoopingMap k (𝟙 U) b w
  | 0, _, _, _, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | k + 1, _, U, X, X', u, u', b, w, e, h => by
      have hid : (curryMap (𝟙 U)).app (op ⦋1⦌) = 𝟙 (U.curry _⦋1⦌) := by
        rw [curryMap_id]
        rfl
      have w' : relUnit u ≫ relHomMap (𝟙 U) b w = 𝟙 _ ≫ relUnit u' := by
        rw [relUnit_comp_relHomMap, hid]
      have hsq : homSpaceMapOfEq b h h ≫ homSpaceToRelHom u' e e =
          homSpaceToRelHom u e e ≫ relHomMap (𝟙 U) b w := by
        refine hoPullbackFunctor.map_comp_eq _ _ _ _ _ _ _ _ ?_ ?_ ?_
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
        · rw [curryMap_id]
          exact (Category.id_comp _).trans
            (((congrArg (lift (U.objPoint e) (U.objPoint e) ≫ ·)
              (id_tensorHom_id _ _)).trans (Category.comp_id _))).symm
        · exact (Category.comp_id _).trans (Category.id_comp _).symm
      have h₁ : objMap (homSpaceMapOfEq b h h ≫ homSpaceToRelHom u' e e) (X.idHom (objMap u e)) =
          objMap (relUnit u') (U.idArrow e) :=
        (congrArg (objMap (homSpaceToRelHom u' e e)) (objMap_homSpaceMapOfEq_idHom b h)).trans
          (objMap_homSpaceToRelHom_idHom u' e)
      have h₂ : objMap (relHomMap (𝟙 U) b w) (objMap (relUnit u) (U.idArrow e)) =
          objMap (relUnit u') (U.idArrow e) := congrArg (fun s => objMap s (U.idArrow e)) w'
      have h₃ : objMap (homSpaceToRelHom u e e ≫ relHomMap (𝟙 U) b w) (X.idHom (objMap u e)) =
          objMap (relUnit u') (U.idArrow e) :=
        (congrArg (objMap (relHomMap (𝟙 U) b w)) (objMap_homSpaceToRelHom_idHom u e)).trans h₂
      have hi : relLoopingMap (k + 1) (𝟙 U) b w =
          relLoopingMap k (𝟙 _) (relHomMap (𝟙 U) b w) w' :=
        relLoopingMap_congr k (relUnit_comp_relHomMap (𝟙 U) b w) hid rfl
      have hc := (iteratedLoopingMap_comp k (homSpaceMapOfEq b h h) (homSpaceToRelHom u' e e)
          (objMap_homSpaceMapOfEq_idHom b h) (objMap_homSpaceToRelHom_idHom u' e) h₁).symm.trans
        ((iteratedLoopingMap_congr k hsq h₁ h₃).trans
          (iteratedLoopingMap_comp k (homSpaceToRelHom u e e) (relHomMap (𝟙 U) b w)
            (objMap_homSpaceToRelHom_idHom u e) h₂ h₃))
      have ih := iteratedLoopingMap_comp_loopToRel k (relUnit u) (relUnit u')
        (relHomMap (𝟙 U) b w) w' (U.idArrow e) h₂
      rw [hi]
      calc _ = iteratedLoopingMap k (homSpaceMapOfEq b h h) (objMap_homSpaceMapOfEq_idHom b h) ≫
            iteratedLoopingMap k (homSpaceToRelHom u' e e)
              (objMap_homSpaceToRelHom_idHom u' e) ≫ loopToRel k (relUnit u') (U.idArrow e) := rfl
        _ = _ := by
          rw [← Category.assoc, hc, Category.assoc, ih, ← Category.assoc]
          rfl

end NUpleSimplicialSpace

open NUpleSimplicialSpace

namespace symmMonoidalFun

variable {k : ℕ} {F A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)}

/-- The morphism `⟨0⟩ ⟶ ⟨m⟩ ⟶ ⟨m'⟩` is the morphism `⟨0⟩ ⟶ ⟨m'⟩`, for a functor out of `Γ`
with the identity of its value at `⟨0⟩`. -/
theorem map_unitHom_comp_map (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k))
    {m m' : SegalGamma} (f : m ⟶ m') :
    A.map (SegalGamma.unitHom m) ≫ A.map f = 𝟙 _ ≫ A.map (SegalGamma.unitHom m') := by
  rw [Category.id_comp, ← A.map_comp, SegalGamma.hom_zero_ext (SegalGamma.unitHom m ≫ f)]

/-- Let the levels of `A` be Kan complexes and those of `A⟨0⟩` weakly contractible, and let the
cell `c` of `F⟨m⟩` have the faces of the image of a cell `d` of `F⟨0⟩`. Then one loop `t` of
`A⟨m⟩` at the image of `e` has, for every morphism `f : ⟨m⟩ ⟶ ⟨1⟩`, as image under `f` the
value of `Z` at the image of `c` under `f`. -/
theorem exists_forall_isLoopValue_map (Z : (symmMonoidalFun F A).Obj)
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M))) (e : (A.obj (0 : ℕ)).Obj)
    {m : SegalGamma} (c : ((F.obj m).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
    (d : ((F.obj (0 : ℕ)).obj (op (loopIndex k (zeroIndex 0)))) _⦋0⦌)
    (hc : HaveSameFaces k (F.obj m) (zeroIndex 0) c
      (((F.map (SegalGamma.unitHom m)).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) d)) :
    ∃ t : (iteratedLooping k (A.obj m) (gammaBase A e m)).Obj,
      ∀ f : m ⟶ (1 : ℕ), IsLoopValue k Z
        (((F.map f).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) c) e
        (objMap (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e f)) t) := by
  let R := resolution A
  let η := resolutionUnit A
  let S := strictify Z
  let uA := A.map (SegalGamma.unitHom m)
  have hbA := (isWeakEquivalence_loopToRel_app k uA e (kA _) (kA _) cA
    (op (zeroIndex 0))).bijective_mapπ₀
  have hbη := (isWeakEquivalence_relLoopingMap_app k (η.app (0 : ℕ)) (η.app m)
    (η.naturality (SegalGamma.unitHom m)) (kA _) (kA _)
    (kanComplex_resolution_obj_obj A _) (kanComplex_resolution_obj_obj A _)
    (isWeakEquivalence_resolutionUnit_app_app A _) (isWeakEquivalence_resolutionUnit_app_app A _)
    (op (zeroIndex 0))).bijective_mapπ₀
  let C := relLooping.ofParallel k (F.map (SegalGamma.unitHom m)) (zeroIndex 0) c d hc
  let x := objMap (relLoopingMap k (S.app (0 : ℕ)) (S.app m)
    (S.naturality (SegalGamma.unitHom m))) C
  obtain ⟨s, hs⟩ := (hbη.comp hbA).2 (SSet.π₀.mk x)
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective s
  rw [Function.comp_apply, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hs
  refine ⟨t, fun f => ?_⟩
  let fF := relLoopingMap k (𝟙 (F.obj (0 : ℕ))) (F.map f) (map_unitHom_comp_map F f)
  let fA := relLoopingMap k (𝟙 (A.obj (0 : ℕ))) (A.map f) (map_unitHom_comp_map A f)
  let fR := relLoopingMap k (𝟙 (R.obj (0 : ℕ))) (R.map f) (map_unitHom_comp_map R f)
  have hf : HaveSameFaces k (F.obj (1 : ℕ)) (zeroIndex 0)
      (((F.map f).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) c)
      (((F.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌)
        d) := by
    have e₁ := congrArg (fun s => (s.app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) d)
      (map_unitHom_comp_map F f)
    exact e₁ ▸ hc.map (F.map f)
  have hC : objMap fF C = closedCells.ofCell k F (zeroIndex 0)
      (((F.map f).app (op (loopIndex k (zeroIndex 0)))).app (op ⦋0⦌) c)
      (closedCells.hasUnitFaces_of_haveSameFaces k F _ _ d hf) :=
    (relLoopingMap_app_ofParallel k _ _ (map_unitHom_comp_map F f) _ c d hc hf).trans
      (closedCells.ofParallel_eq_ofCell k F _ _ d hf)
  have square : ∀ {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + k)} (α : B ⟶ R),
      relLoopingMap k (α.app (0 : ℕ)) (α.app m) (α.naturality (SegalGamma.unitHom m)) ≫ fR =
        relLoopingMap k (𝟙 (B.obj (0 : ℕ))) (B.map f) (map_unitHom_comp_map B f) ≫
          closedCellsMap k α := by
    intro B α
    refine (relLoopingMap_comp k _ _ _ _ _ _ ?_).symm.trans
      ((relLoopingMap_congr k ?_ ?_ (α.naturality f).symm).trans
        (relLoopingMap_comp k _ _ _ _ _ (α.naturality _) _))
    · rw [Category.comp_id, ← α.naturality f, ← Category.assoc, map_unitHom_comp_map B f,
        Category.id_comp]
      exact α.naturality _
    · rw [Category.comp_id, ← α.naturality f, ← Category.assoc, map_unitHom_comp_map B f,
        Category.id_comp]
      exact α.naturality _
    · rw [Category.comp_id, Category.id_comp]
  have hloop : objMap fA (objMap (loopToRel k uA e) t) = objMap (closedCells.ofLoop k A e)
      (objMap (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e f)) t) :=
    congrArg (fun s => objMap s t)
      (iteratedLoopingMap_comp_loopToRel k uA _ (A.map f) (map_unitHom_comp_map A f) e
        (objMap_map_gammaBase A e f)).symm
  refine ⟨closedCells.hasUnitFaces_of_haveSameFaces k F _ _ d hf,
    (isClosedValue_iff Z _ _).2 ?_⟩
  rw [← hC, ← hloop]
  refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (fR.app (op (zeroIndex 0)))) hs.symm).trans ?_)
  · rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk (congrArg (fun s => objMap s C) (square S)).symm
  · rw [SSet.mapπ₀_mk]
    exact congrArg SSet.π₀.mk
      (congrArg (fun s => objMap s (objMap (loopToRel k uA e) t)) (square η))

/-- A loop `t` of `A⟨m⟩` at the image of `e` has one loop `t'` at the image of `e'` with the same
closed cells: where the image of `t` under a map to `⟨1⟩` is `a` up to paths and `a'` has the
closed cell of `a`, the image of `t'` is `a'` up to paths. -/
theorem exists_forall_π₀_mk_map_eq
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M))) (e e' : (A.obj (0 : ℕ)).Obj)
    {m : SegalGamma} (t : (iteratedLooping k (A.obj m) (gammaBase A e m)).Obj) :
    ∃ t' : (iteratedLooping k (A.obj m) (gammaBase A e' m)).Obj,
      ∀ (f : m ⟶ (1 : ℕ)) (a : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
        (a' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj),
        SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e f)) t) =
            SSet.π₀.mk a →
        SSet.π₀.mk (objMap (closedCells.ofLoop k A e') a') =
            SSet.π₀.mk (objMap (closedCells.ofLoop k A e) a) →
        SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A e' f)) t') =
            SSet.π₀.mk a' := by
  let u := A.map (SegalGamma.unitHom m)
  obtain ⟨s, hs⟩ := (isWeakEquivalence_loopToRel_app k u e' (kA _) (kA _) cA
    (op (zeroIndex 0))).bijective_mapπ₀.2 (SSet.π₀.mk (objMap (loopToRel k u e) t))
  obtain ⟨t', rfl⟩ := SSet.π₀.mk_surjective s
  rw [SSet.mapπ₀_mk] at hs
  refine ⟨t', fun f a a' ha hc => ?_⟩
  let ψ := (relLoopingMap k (𝟙 (A.obj (0 : ℕ))) (A.map f)
    (map_unitHom_comp_map A f)).app (op (zeroIndex 0))
  have nat : ∀ (x : (A.obj (0 : ℕ)).Obj) (r : (iteratedLooping k (A.obj m) (gammaBase A x m)).Obj),
      objMap (closedCells.ofLoop k A x)
          (objMap (iteratedLoopingMap k (A.map f) (objMap_map_gammaBase A x f)) r) =
        ψ.app (op ⦋0⦌) (objMap (loopToRel k u x) r) := fun x r =>
    congrArg (fun q => objMap q r) (iteratedLoopingMap_comp_loopToRel k u _ (A.map f)
      (map_unitHom_comp_map A f) x (objMap_map_gammaBase A x f))
  have hs' := congrArg (SSet.mapπ₀ ψ) hs
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at hs'
  have ha' := congrArg (SSet.mapπ₀ ((closedCells.ofLoop k A e).app (op (zeroIndex 0)))) ha
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at ha'
  refine (closedCells.bijective_mapπ₀_ofLoop k A e' kA cA (op (zeroIndex 0))).1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact (congrArg SSet.π₀.mk (nat e' t')).trans (hs'.trans
    ((congrArg SSet.π₀.mk (nat e t)).symm.trans (ha'.trans hc.symm)))

/-- If the loops of `A⟨2⟩` with factors `a`, `b` at the image of `e` have product `c`, those with
factors `a'`, `b'` at the image of `e'` have product `c'`, and `a'`, `b'` have the closed cells of
`a`, `b`, then `c'` has the closed cell of `c`, all up to paths, if some loop has factors `a`,
`b`. -/
theorem π₀_mk_ofLoop_eq_of_fold
    (kA : ∀ (m : SegalGamma) M, SSet.KanComplex ((A.obj m).obj M))
    (cA : ∀ M, IsWeakEquivalence (toUnit ((A.obj (0 : ℕ)).obj M))) {e e' : (A.obj (0 : ℕ)).Obj}
    {a b c : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj}
    {a' b' c' : (iteratedLooping k (A.obj (1 : ℕ)) (gammaBase A e' (1 : ℕ))).Obj}
    {t : (iteratedLooping k (A.obj (2 : ℕ)) (gammaBase A e (2 : ℕ))).Obj}
    (ht₀ : SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map (SegalGamma.segalMorphism 2 0))
      (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk a)
    (ht₁ : SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map (SegalGamma.segalMorphism 2 1))
      (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk b)
    (hc : SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map SegalGamma.fold)
      (objMap_map_gammaBase A e _)) t) = SSet.π₀.mk c)
    (hc' : ∀ t' : (iteratedLooping k (A.obj (2 : ℕ)) (gammaBase A e' (2 : ℕ))).Obj,
      SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map (SegalGamma.segalMorphism 2 0))
        (objMap_map_gammaBase A e' _)) t') = SSet.π₀.mk a' →
      SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map (SegalGamma.segalMorphism 2 1))
        (objMap_map_gammaBase A e' _)) t') = SSet.π₀.mk b' →
      SSet.π₀.mk (objMap (iteratedLoopingMap k (A.map SegalGamma.fold)
        (objMap_map_gammaBase A e' _)) t') = SSet.π₀.mk c')
    (ha : SSet.π₀.mk (objMap (closedCells.ofLoop k A e') a') =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e) a))
    (hb : SSet.π₀.mk (objMap (closedCells.ofLoop k A e') b') =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e) b)) :
    SSet.π₀.mk (objMap (closedCells.ofLoop k A e') c') =
      SSet.π₀.mk (objMap (closedCells.ofLoop k A e) c) := by
  obtain ⟨t', hs⟩ := exists_forall_π₀_mk_map_eq kA cA e e' t
  obtain ⟨w, hw⟩ := (closedCells.bijective_mapπ₀_ofLoop k A e' kA cA (op (zeroIndex 0))).2
    (SSet.π₀.mk (objMap (closedCells.ofLoop k A e) c))
  obtain ⟨c'', rfl⟩ := SSet.π₀.mk_surjective w
  rw [SSet.mapπ₀_mk] at hw
  have e₃ := congrArg (SSet.mapπ₀ ((closedCells.ofLoop k A e').app (op (zeroIndex 0))))
    ((hc' t' (hs _ _ _ ht₀ ha) (hs _ _ _ ht₁ hb)).symm.trans (hs _ _ _ hc hw))
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at e₃
  exact e₃.trans hw

end symmMonoidalFun

end HigherCat
