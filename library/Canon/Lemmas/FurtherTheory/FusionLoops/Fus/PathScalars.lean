import Canon.Lemmas.FurtherTheory.FusionLoops.Families.HomSpace
import Canon.Lemmas.FurtherTheory.FusionLoops.Scalars.MultiplesTransport

/-!
# The two ends of a path of maps

* `pathArrows`: a path of arrows as an arrow between constant paths.
* `isUnitMultiple_pathEnd`: Products at the end of a path are products at its start.
* `pullbackPath`: the path of a levelwise homotopy fibre product.
-/

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite _root_.HigherCat HigherCat HigherCat.NUpleSimplicialSpace

open _root_.FurtherTheory.FusionLoops.CobordismLow.DimensionOne (evalPower)

open _root_.FurtherTheory.FusionLoops.FusionFieldTheory (constObj powerHomSpace)

noncomputable section

namespace HigherFusion

/-- A map that is faithful on 3-morphisms reflects products with an endomorphism of the unit. -/
theorem IsUnitMultiple.of_map_faithful {C D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (hD : IsSymmetricMonoidalComplete D) (Z : C ⟶ D)
    {x y : (C.obj (1 : ℕ)).Obj} {f f' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    {x' y' : (D.obj (1 : ℕ)).Obj} {hx : objMap (Z.app (1 : ℕ)) x = x'}
    {hy : objMap (Z.app (1 : ℕ)) y = y'} {k k' : ((D.obj (1 : ℕ)).homSpace x' y').Obj}
    {hk : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f = k}
    {hk' : objMap (homSpaceMapOfEq (Z.app (1 : ℕ)) hx hy) f' = k'}
    (hZ : (hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).Faithful)
    {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))} {ψ : a ⟶ a}
    {c : hoCat (closedTwoZero (C.obj (0 : ℕ)))}
    (i : (hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).obj c ≅ a)
    {g h : hoCat (((C.obj (1 : ℕ)).homSpace x y).homSpace f f')} {η θ : g ⟶ h}
    (H : IsUnitMultiple
      ((hoCat.map (closedTwoMap (Z.app (0 : ℕ)) (Z.app (1 : ℕ)) (Z.naturality _))).map ψ)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).map η)
      ((hoCat.map (HigherFusion.twoHomMap (Z.app (1 : ℕ)) hx hy hk hk')).map θ)) :
    IsUnitMultiple ψ η θ := by
  obtain ⟨θ₀, h₀⟩ := exists_isUnitMultiple hC ψ η
    ((hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ))))).mapIso
      (nonempty_iso_closedTwoZero (hC.2 (0 : ℕ)).1 hC.1.isWeakEquivalence_toUnit_obj_zero _
        c).some ≪≫ i)
  obtain rfl : θ₀ = θ :=
    hZ.map_injective ((h₀.twoHomMap Z hx hy hk hk').unique hD H)
  exact h₀

/-- Classes of arrows along a composite. -/
theorem map_homSpaceMapOfEq_factor {n : ℕ} {W Q R : NUpleSimplicialSpace.{0} (n + 2)} (P : W ⟶ Q)
    (E : Q ⟶ R) {m : W ⟶ R} (e : P ≫ E = m) {w w' : W.Obj} {l l' : R.Obj} (hl : objMap m w = l)
    (hl' : objMap m w' = l') (h : objMap E (objMap P w) = l) (h' : objMap E (objMap P w') = l') :
    hoCat.map (homSpaceMapOfEq m hl hl') =
      hoCat.map (homSpaceMap P w w') ⋙ hoCat.map (homSpaceMapOfEq E h h') := by
  subst e
  rw [← hoCat.map_comp, ← homSpaceMapOfEq_rfl, ← homSpaceMapOfEq_comp P E rfl rfl h h' hl hl']

variable {n : ℕ} {X : NUpleSimplicialSpace.{0} (n + 1)}

/-- A path of arrows as an arrow between constant paths. -/
def pathArrows (x y : X.Obj) : pathUple (X.homSpace x y) ⟶
    (pathUple X).homSpace (constObj (Δ[1] : SSet.{0}) x) (constObj (Δ[1] : SSet.{0}) y) :=
  powerHomSpace (Δ[1] : SSet.{0}) X x y

/-- A constant path has its object at both ends. -/
theorem objMap_ev_constObj (i : Fin 2) (x : X.Obj) :
    objMap (pathUple.ev X i) (constObj (Δ[1] : SSet.{0}) x) = x :=
  FusionFieldTheory.objMap_evalPower_constObj (SSet.stdSimplex.obj₀Equiv.symm i) x

/-- The ends of a path of arrows. -/
theorem pathArrows_ev (i : Fin 2) (x y : X.Obj) :
    pathArrows x y ≫ homSpaceMapOfEq (pathUple.ev X i) (objMap_ev_constObj i x)
        (objMap_ev_constObj i y) = pathUple.ev (X.homSpace x y) i :=
  FusionFieldTheory.powerHomSpace_evalPower (Δ[1] : SSet.{0}) X
    (SSet.stdSimplex.obj₀Equiv.symm i) x y _ _

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (hC : IsSymmetricMonoidalComplete C)
  {x y : (C.obj (1 : ℕ)).Obj} {W : NUpleSimplicialSpace.{0} 2}
  (H : W ⟶ pathUple ((C.obj (1 : ℕ)).homSpace x y)) {w w' : W.Obj}
  {f f' k k' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
  {m₀ m₁ : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
  (e₀ : H ≫ pathUple.ev _ 0 = m₀) (e₁ : H ≫ pathUple.ev _ 1 = m₁)
  (hf : objMap m₀ w = f) (hf' : objMap m₀ w' = f') (hk : objMap m₁ w = k)
  (hk' : objMap m₁ w' = k')

omit hC in
/-- The image of an object at an end. -/
theorem objMap_pathEnd (i : Fin 2) {m : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
    (e : H ≫ pathUple.ev _ i = m) {v : W.Obj} {l : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hl : objMap m v = l) :
    objMap (homSpaceMapOfEq ((pathGamma.ev C i).app (1 : ℕ)) (objMap_ev_constObj i x)
      (objMap_ev_constObj i y)) (objMap (H ≫ pathArrows x y) v) = l := by
  subst e hl
  exact congrArg (fun t => objMap t v)
    ((Category.assoc _ _ _).trans (congrArg (H ≫ ·) (pathArrows_ev i x y)))

/-- The evaluation of paths of 2-morphisms at an end. -/
abbrev pathEndMap (i : Fin 2) {m : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
    (e : H ≫ pathUple.ev _ i = m) {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hl : objMap m w = l) (hl' : objMap m w' = l') :=
  HigherFusion.twoHomMap ((pathGamma.ev C i).app (1 : ℕ)) (objMap_ev_constObj i x)
    (objMap_ev_constObj i y) (objMap_pathEnd H i e hl) (objMap_pathEnd H i e hl')

omit hC in
/-- A map at an end factors through the paths of 2-morphisms. -/
theorem map_pathEnd_eq (i : Fin 2) {m : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
    (e : H ≫ pathUple.ev _ i = m) {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hl : objMap m w = l) (hl' : objMap m w' = l') :
    hoCat.map (homSpaceMapOfEq m hl hl') =
      hoCat.map (homSpaceMap (H ≫ pathArrows x y) w w') ⋙
        hoCat.map (pathEndMap H i e hl hl') :=
  map_homSpaceMapOfEq_factor (H ≫ pathArrows x y)
    (homSpaceMapOfEq ((pathGamma.ev C i).app (1 : ℕ)) (objMap_ev_constObj i x)
      (objMap_ev_constObj i y))
    ((Category.assoc _ _ _).trans ((congrArg (H ≫ ·) (pathArrows_ev i x y)).trans e)) hl hl' _ _

include hC

/-- Evaluation at an end is an equivalence on paths of 2-morphisms. -/
theorem isEquivalence_pathEndMap (i : Fin 2) {m : W ⟶ (C.obj (1 : ℕ)).homSpace x y}
    (e : H ≫ pathUple.ev _ i = m) {l l' : ((C.obj (1 : ℕ)).homSpace x y).Obj}
    (hl : objMap m w = l) (hl' : objMap m w' = l') :
    (hoCat.map (pathEndMap H i e hl hl')).IsEquivalence :=
  FusionFieldTheory.Core.isEquivalence_map_homSpaceMapOfEq
    (isCompleteNFoldSegal_homSpace ((isSymmetricMonoidalComplete_pathGamma hC).2 (1 : ℕ)) _ _)
    (isCompleteNFoldSegal_homSpace (hC.2 (1 : ℕ)) _ _)
    (FusionFieldTheory.Core.isWeakEquivalence_homSpaceMapOfEq_ev (hC.2 (1 : ℕ)) i _ _) _ _

include e₀ e₁

/-- **Products at the end of a path are products at its start.** -/
theorem isUnitMultiple_pathEnd {a : hoCat (closedTwo (C.map (SegalGamma.unitHom (1 : ℕ))))}
    {φ : a ⟶ a} {p q : hoCat (W.homSpace w w')} {u u' : p ⟶ q}
    (h : IsUnitMultiple φ ((hoCat.map (homSpaceMapOfEq m₁ hk hk')).map u)
      ((hoCat.map (homSpaceMapOfEq m₁ hk hk')).map u')) :
    IsUnitMultiple φ ((hoCat.map (homSpaceMapOfEq m₀ hf hf')).map u)
      ((hoCat.map (homSpaceMapOfEq m₀ hf hf')).map u') := by
  obtain ⟨-, -, -, -, i, -⟩ := id h
  obtain ⟨c₀, d₀⟩ := exists_conj_pathGammaConst (C := C) 0 φ
  obtain ⟨c₁, d₁⟩ := exists_conj_pathGammaConst (C := C) 1 φ
  let κ := hoCat.map (closedTwoMap ((pathGammaConst C).app (0 : ℕ))
    ((pathGammaConst C).app (1 : ℕ))
    ((pathGammaConst C).naturality (SegalGamma.unitHom (1 : ℕ))))
  have e : hoCat.map (closedTwoUnit (C.map (SegalGamma.unitHom (1 : ℕ)))) ⋙ κ =
      hoCat.map (closedTwoZeroMap ((pathGammaConst C).app (0 : ℕ))) ⋙
        hoCat.map (closedTwoUnit ((pathGamma C).map (SegalGamma.unitHom (1 : ℕ)))) :=
    (hoCat.map_comp _ _).symm.trans ((congrArg hoCat.map
      (closedTwoUnit_comp_closedTwoMap _ _ _)).trans (hoCat.map_comp _ _))
  have h₁ := h.conj c₁
  rw [d₁] at h₁
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc] at h₁
  let P := hoCat.map (homSpaceMap (H ≫ pathArrows x y) w w')
  have s₁ := map_pathEnd_eq H 1 e₁ hk hk'
  have s₀ := map_pathEnd_eq H 0 e₀ hf hf'
  have h₂ := h₁.comp hC (eqToHom (Functor.congr_obj s₁ p).symm) (eqToHom (Functor.congr_obj s₁ q))
  rw [Functor.congr_hom s₁ u, Functor.congr_hom s₁ u'] at h₂
  simp only [Functor.comp_map, Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.comp_id, Category.id_comp] at h₂
  have := isEquivalence_pathEndMap hC H 1 e₁ hk hk'
  have h₃ : IsUnitMultiple (κ.map φ) (P.map u) (P.map u') :=
    IsUnitMultiple.of_map_faithful (isSymmetricMonoidalComplete_pathGamma hC) hC (pathGamma.ev C 1)
      (isEquivalence_pathEndMap hC H 1 e₁ hk hk').faithful
      (eqToIso (Functor.congr_obj e _).symm ≪≫ κ.mapIso i) h₂
  have h₄ := ((h₃.twoHomMap (pathGamma.ev C 0) (objMap_ev_constObj 0 x) (objMap_ev_constObj 0 y)
    (objMap_pathEnd H 0 e₀ hf) (objMap_pathEnd H 0 e₀ hf')).conj c₀.symm).comp hC
      (eqToHom (Functor.congr_obj s₀ p)) (eqToHom (Functor.congr_obj s₀ q).symm)
  rw [Iso.symm_hom, Iso.symm_inv, ← d₀] at h₄
  rw [Functor.congr_hom s₀ u, Functor.congr_hom s₀ u']
  exact h₄

end HigherFusion

end

end FurtherTheory.FusionLoops

namespace FurtherTheory.FusionLoops

open FurtherTheory.FusionLoops
open _root_.HigherFusion

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory _root_.HigherCat
  HigherCat HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading

open _root_.CobordismLow (IsDualizable)

noncomputable section

namespace HigherFusion

/-- The path of a levelwise homotopy fibre product. -/
def pullbackPath {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H) (g : B ⟶ H) :
    hoPullbackFunctor f g ⟶ pathUple H where
  app M := hoPullback.path (f.app M) (g.app M)
  naturality _ _ φ := hoPullback.map_path _ _ _ (f.naturality φ).symm (g.naturality φ).symm

/-- The path starts at the image of the first point. -/
theorem pullbackPath_ev_zero {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H)
    (g : B ⟶ H) :
    pullbackPath f g ≫ pathUple.ev H 0 = hoPullbackFunctor.fst f g ≫ f :=
  NatTrans.ext (funext fun M => (hoPullback.condition₀ (f.app M) (g.app M)).symm)

/-- The path ends at the image of the second point. -/
theorem pullbackPath_ev_one {m : ℕ} {A B H : NUpleSimplicialSpace.{0} m} (f : A ⟶ H)
    (g : B ⟶ H) :
    pullbackPath f g ≫ pathUple.ev H 1 = hoPullbackFunctor.snd f g ≫ g :=
  NatTrans.ext (funext fun M => (hoPullback.condition₁ (f.app M) (g.app M)).symm)

end HigherFusion

end

end FurtherTheory.FusionLoops
