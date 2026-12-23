import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.AlgebraicClosure
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.SystemStalks

/-!
# Germs of maps at the points of lisse-étale sites

Natural transformations from the fibres at a point are given by their values on the neighbourhoods.
The fibres at the image of a point under an endofunctor of the site are functorial.

## Main definitions

* `WebsterWilliamson.GrothendieckTopology.Point.mapElement`: the image of a germ.

## Main results

* `WebsterWilliamson.GrothendieckTopology.Point.exists_map_fiber_map`: the images of points under
  functors that commute.
* `WebsterWilliamson.QuotientStack.GeometricPoint.exists_hom_of_mapGerm`: the germ of a map of
  schemes that takes one geometric point to another gives a map of the points.
-/

open CategoryTheory Limits Functor Opposite
open CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

noncomputable section

namespace WebsterWilliamson

namespace GrothendieckTopology.Point

section

variable {C N : Type*} [Category* C] [Category* N] [LocallySmall.{0} C] [InitiallySmall.{0} N]
  {p : N ⥤ C}

/-- A natural transformation from the fibres of a point is given by its values on the
neighbourhoods. -/
theorem fiber_hom_ext {G : C ⥤ Type} {φ ψ : fiber.{0} p ⟶ G}
    (h : ∀ U : N, φ.app _ (fiberMk (𝟙 (p.obj U))) = ψ.app _ (fiberMk (𝟙 _))) : φ = ψ := by
  refine NatTrans.ext (funext fun X ↦ ?_)
  ext x
  obtain ⟨U, f, rfl⟩ := fiberMk_jointly_surjective x
  have hf : (fiber.{0} p).map f (fiberMk (𝟙 _)) = fiberMk f := by simp
  have h' (χ : fiber.{0} p ⟶ G) : χ.app X (fiberMk f) = G.map f (χ.app _ (fiberMk (𝟙 _))) := by
    rw [← hf, NatTrans.naturality_apply]
  exact (h' φ).trans ((congrArg _ (h U)).trans (h' ψ).symm)

end

section

open _root_.CategoryTheory.GrothendieckTopology _root_.CategoryTheory.GrothendieckTopology.Point

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {J : GrothendieckTopology C}
  {K : GrothendieckTopology D}

/-- Squares of maps between the fibres of points can be composed. -/
theorem square_trans {Φ Φ' Φ'' : Point.{0} J} {Ψ Ψ' Ψ'' : Point.{0} K} {ε : Φ.fiber ⟶ F ⋙ Ψ.fiber}
    {ε' : Φ'.fiber ⟶ F ⋙ Ψ'.fiber} {ε'' : Φ''.fiber ⟶ F ⋙ Ψ''.fiber} {f : Φ ≅ Φ'} {g : Ψ ≅ Ψ'}
    (h : f.hom.hom ≫ ε = ε' ≫ whiskerLeft F g.hom.hom) {f' : Φ' ≅ Φ''} {g' : Ψ' ≅ Ψ''}
    (h' : f'.hom.hom ≫ ε' = ε'' ≫ whiskerLeft F g'.hom.hom) :
    (f ≪≫ f').hom.hom ≫ ε = ε'' ≫ whiskerLeft F (g ≪≫ g').hom.hom := by
  refine (Category.assoc f'.hom.hom f.hom.hom ε).trans ((congrArg (_ ≫ ·) h).trans ?_)
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h').trans (Category.assoc ..))

/-- Squares of maps between the fibres of points can be inverted. -/
theorem square_symm {Φ Φ' : Point.{0} J} {Ψ Ψ' : Point.{0} K} {ε : Φ.fiber ⟶ F ⋙ Ψ.fiber}
    {ε' : Φ'.fiber ⟶ F ⋙ Ψ'.fiber} {f : Φ ≅ Φ'} {g : Ψ ≅ Ψ'}
    (h : f.hom.hom ≫ ε = ε' ≫ whiskerLeft F g.hom.hom) :
    f.inv.hom ≫ ε' = ε ≫ whiskerLeft F g.inv.hom := by
  have h₁ : f.inv.hom ≫ f.hom.hom = 𝟙 _ := congr(($f.hom_inv_id).hom)
  have h₂ : whiskerLeft F g.hom.hom ≫ whiskerLeft F g.inv.hom = 𝟙 _ :=
    congr(whiskerLeft F ($g.inv_hom_id).hom)
  calc
    f.inv.hom ≫ ε' = (f.inv.hom ≫ ε' ≫ whiskerLeft F g.hom.hom) ≫ whiskerLeft F g.inv.hom := by
      rw [Category.assoc, Category.assoc, h₂, Category.comp_id]
    _ = ε ≫ whiskerLeft F g.inv.hom := by rw [← h, ← Category.assoc, h₁, Category.id_comp]

variable {Φ : Point.{0} J} {Ψ : Point.{0} K} [LocallySmall.{0} C] [LocallySmall.{0} D] {F₁ : C ⥤ C}
  {F₂ : D ⥤ D} [F₁.IsCocontinuous J J] [F₂.IsCocontinuous K K]

variable (Φ F₁) in
/-- The image of a germ of a map at a point, as a germ at the image of the point. -/
def mapElement {X : C} (x : Φ.fiber.obj X) : (Φ.map F₁ J).fiber.obj (F₁.obj X) :=
  fiberMk (p := CategoryOfElements.π Φ.fiber ⋙ F₁) (U := Φ.fiber.elementsMk X x) (𝟙 (F₁.obj X))

theorem map_mapElement {X Y : C} (f : X ⟶ Y) (x : Φ.fiber.obj X) :
    (Φ.map F₁ J).fiber.map (F₁.map f) (mapElement Φ F₁ x) = mapElement Φ F₁ (Φ.fiber.map f x) :=
  (fiber_map_fiberMk (CategoryOfElements.π Φ.fiber ⋙ F₁) (U := Φ.fiber.elementsMk X x) _ _).trans
    ((congrArg _ (Category.id_comp _)).trans (fiberMk_map (p := CategoryOfElements.π Φ.fiber ⋙ F₁)
      (U := Φ.fiber.elementsMk Y (Φ.fiber.map f x)) (V := Φ.fiber.elementsMk X x) ⟨f, rfl⟩))

/-- A natural transformation from the fibres of the image of a point is given by its values on the
images of the germs. -/
theorem map_fiber_hom_ext {G : C ⥤ Type} {φ ψ : (Φ.map F₁ J).fiber ⟶ G}
    (h : ∀ {X : C} (x : Φ.fiber.obj X),
      φ.app _ (mapElement Φ F₁ x) = ψ.app _ (mapElement Φ F₁ x)) : φ = ψ :=
  fiber_hom_ext (p := CategoryOfElements.π Φ.fiber ⋙ F₁) fun U ↦ h U.2

variable (A : Type*) [Category* A] [HasColimitsOfSize.{0, 0} A]

/-- The images of the points under functors that commute with `F`. -/
theorem exists_map_fiber_map (ε : Φ.fiber ⟶ F ⋙ Ψ.fiber) (e : F ⋙ F₂ ≅ F₁ ⋙ F) :
    ∃ ε' : (Φ.map F₁ J).fiber ⟶ F ⋙ (Ψ.map F₂ K).fiber,
      (∀ {X : C} (x : Φ.fiber.obj X), ε'.app _ (mapElement Φ F₁ x) =
        (Ψ.map F₂ K).fiber.map (e.hom.app X) (mapElement Ψ F₂ (ε.app X x))) ∧
      ∀ {P : Dᵒᵖ ⥤ A} (s : F₂.op ⋙ P ⟶ P) (t : F₁.op ⋙ F.op ⋙ P ⟶ F.op ⋙ P),
        (∀ X, t.app (op X) = P.map (e.hom.app X).op ≫ s.app (op (F.obj X))) →
          fiberMap ε' P ≫ (Ψ.presheafFiberMapObjIso F₂ K P).hom ≫ Ψ.presheafFiber.map s =
            (Φ.presheafFiberMapObjIso F₁ J (F.op ⋙ P)).hom ≫ Φ.presheafFiber.map t ≫
              fiberMap ε P := by
  obtain ⟨ε', h⟩ := exists_fiber_hom (p := CategoryOfElements.π Φ.fiber ⋙ F₁)
    (G := F ⋙ (Ψ.map F₂ K).fiber) (fun U ↦ (Ψ.map F₂ K).fiber.map (e.hom.app U.1)
      (mapElement Ψ F₂ (ε.app U.1 U.2))) fun {U V} f ↦ by
        have h₁ := congr((Ψ.map F₂ K).fiber.map $(e.hom.naturality f.1)
          (mapElement Ψ F₂ (ε.app U.1 U.2)))
        have h₂ : Ψ.fiber.map (F.map f.1) (ε.app U.1 U.2) = ε.app V.1 V.2 :=
          (NatTrans.naturality_apply ε f.1 U.2).symm.trans (congrArg (ε.app V.1) f.2)
        rw [Functor.map_comp, Functor.map_comp] at h₁
        exact h₁.symm.trans (congrArg ((Ψ.map F₂ K).fiber.map (e.hom.app V.1))
          ((map_mapElement (F.map f.1) _).trans (congrArg _ h₂)))
  replace h {X : C} (x : Φ.fiber.obj X) : ε'.app _ (mapElement Φ F₁ x) =
    (Ψ.map F₂ K).fiber.map (e.hom.app X) (mapElement Ψ F₂ (ε.app X x)) := h (Φ.fiber.elementsMk X x)
  refine ⟨ε', h, fun {P} s t hs ↦ Φ.presheafFiberMap_hom_ext _ _ fun X x ↦ ?_⟩
  have h₁ : Φ.toPresheafFiberMap F₁ J (F.op ⋙ P) X x ≫
      fiberMap (Φ := Φ.map F₁ J) (Ψ := Ψ.map F₂ K) ε' P =
        P.map (e.hom.app X).op ≫ Ψ.toPresheafFiberMap F₂ K P (F.obj X) (ε.app X x) :=
    (toPresheafFiber_fiberMap (Φ := Φ.map F₁ J) (Ψ := Ψ.map F₂ K) ε' P _).trans
      ((congrArg ((Ψ.map F₂ K).toPresheafFiber _ · P) (h x)).trans
        ((Ψ.map F₂ K).toPresheafFiber_w (e.hom.app X) _ P).symm)
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc ..).trans ?_))
  rw [toPresheafFiberMap_presheafFiberMapObjIso_hom_assoc,
    toPresheafFiberMap_presheafFiberMapObjIso_hom_assoc, toPresheafFiber_naturality_assoc,
    toPresheafFiber_naturality, hs, toPresheafFiber_fiberMap, Category.assoc]

end

end GrothendieckTopology.Point

open QuotientStack GrothendieckTopology.Point

namespace QuotientStack.GeometricPoint

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {P Q : GeometricPoint S F}

/-- Natural transformations from the fibres at a geometric point agree, if they agree on its étale
neighbourhoods. -/
theorem fiber_hom_ext {G : LisseEtale S F ⥤ Type} {φ ψ : P.toPoint.fiber ⟶ G}
    (h : ∀ W : Over P, φ.app _ (mapGerm W (𝟙 W.left.scheme)) = ψ.app _ (mapGerm W (𝟙 _))) :
    φ = ψ :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  GrothendieckTopology.Point.fiber_hom_ext (p := Over.forget P ⋙ forget) h

/-- The étale neighbourhoods of a geometric point give natural transformations from its fibres. -/
theorem exists_fiber_hom {G : LisseEtale S F ⥤ Type} (g : ∀ W : Over P, G.obj W.left.scheme)
    (hg : ∀ {V W : Over P} (f : V ⟶ W), G.map f.left.1 (g V) = g W) :
    ∃ φ : P.toPoint.fiber ⟶ G, ∀ W : Over P, φ.app _ (mapGerm W (𝟙 _)) = g W :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  GrothendieckTopology.Point.exists_fiber_hom (p := Over.forget P ⋙ forget) g hg

/-- A map from a geometric point is given by the image of the point. -/
theorem toPoint_hom_ext {π π' : P.toPoint ⟶ Q.toPoint}
    (h : π.hom.app Q.scheme (mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme)) =
      π'.hom.app Q.scheme (mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme))) : π = π' := by
  refine GrothendieckTopology.Point.hom_ext (fiber_hom_ext fun W ↦ ?_)
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm W (𝟙 _)))
  refine hg.symm.trans (hom_app_mapGerm_eq π' (value_comp_eq_of_hom π hg.symm) ?_).symm
  rw [← h, ← map_mapGerm, hg, ← NatTrans.naturality_apply, map_mapGerm, Category.id_comp,
    ← mapGerm_hom_comp W]
  exact congr(π.hom.app Q.scheme (mapGerm W $(Category.comp_id W.hom.1))).symm

/-- The germ of a map of schemes that takes one geometric point to another gives a map of the
points. -/
theorem exists_hom_of_mapGerm (V : Over P) (f : V.left.scheme ⟶ Q.scheme)
    (hf : V.left.value.comp f.algHom = Q.value) : ∃ π : P.toPoint ⟶ Q.toPoint,
      π.hom.app Q.scheme (mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme)) = mapGerm V f := by
  obtain ⟨π, hπ⟩ := exists_hom f hf
  obtain ⟨φ, hφ⟩ := exists_fiber_hom (P := V.left) (G := P.toPoint.fiber)
    (fun W ↦ mapGerm ((Over.map V.hom).obj W) (𝟙 W.left.scheme)) fun {W W'} a ↦
      (map_mapGerm ..).trans ((congrArg _ ((Category.id_comp _).trans
        (Category.comp_id a.left.1).symm)).trans
          (mapGerm_comp ((Over.map V.hom).map a) (𝟙 W'.left.scheme)))
  let ρ : P.toPoint ⟶ V.left.toPoint := ⟨φ⟩
  refine ⟨ρ ≫ π, ?_⟩
  obtain ⟨W, g, h, h'⟩ := hπ (Over.mk (𝟙 Q))
  have h₁ : φ.app Q.scheme (mapGerm W g) = mapGerm ((Over.map V.hom).obj W) g := by
    have e : V.left.toPoint.fiber.map g (mapGerm W (𝟙 _)) = mapGerm W g := by
      rw [map_mapGerm, Category.id_comp]
    rw [← e, NatTrans.naturality_apply, hφ, map_mapGerm]
    exact congrArg _ (Category.id_comp g)
  refine (congrArg (φ.app Q.scheme) h').trans (h₁.trans ?_)
  have h₂ : g = W.hom.1 ≫ f := ((h.trans (Category.comp_id g)).symm :)
  rw [h₂]
  exact mapGerm_comp (V := (Over.map V.hom).obj W) (Over.homMk W.hom) f

/-- A map of geometric points takes étale neighbourhoods to étale neighbourhoods. -/
theorem exists_toPoint_hom (f : P ⟶ Q) : ∃ a : Q.toPoint ⟶ P.toPoint, ∀ W : Over P,
    a.hom.app W.left.scheme (mapGerm W (𝟙 W.left.scheme)) =
      mapGerm ((Over.map f).obj W) (𝟙 W.left.scheme) := by
  obtain ⟨φ, hφ⟩ := exists_fiber_hom (P := P) (G := Q.toPoint.fiber)
    (fun W ↦ mapGerm ((Over.map f).obj W) (𝟙 W.left.scheme)) fun {W W'} a ↦
      (map_mapGerm ((Over.map f).obj W) (𝟙 W.left.scheme) a.left.1).trans ((congrArg
        (mapGerm ((Over.map f).obj W)) ((Category.id_comp _).trans
          (Category.comp_id a.left.1).symm)).trans
            (mapGerm_comp ((Over.map f).map a) (𝟙 W'.left.scheme)))
  exact ⟨⟨φ⟩, hφ⟩

theorem hom_comp_eq_id {f : P ⟶ Q} {g : Q ⟶ P} (h : f ≫ g = 𝟙 P) {a : Q.toPoint ⟶ P.toPoint}
    (ha : ∀ W : Over P, a.hom.app W.left.scheme (mapGerm W (𝟙 W.left.scheme)) =
      mapGerm ((Over.map f).obj W) (𝟙 W.left.scheme)) {b : P.toPoint ⟶ Q.toPoint}
    (hb : ∀ W : Over Q, b.hom.app W.left.scheme (mapGerm W (𝟙 W.left.scheme)) =
      mapGerm ((Over.map g).obj W) (𝟙 W.left.scheme)) : b ≫ a = 𝟙 P.toPoint := by
  refine GrothendieckTopology.Point.hom_ext (fiber_hom_ext fun W ↦ ?_)
  refine (congrArg (b.hom.app W.left.scheme) (ha W)).trans ((hb ((Over.map f).obj W)).trans ?_)
  let V := (Over.map g).obj ((Over.map f).obj W)
  let c : V ⟶ W := Over.homMk (𝟙 W.left) (by simp [V, h])
  exact (congrArg (mapGerm V) (Category.comp_id (𝟙 W.left.scheme)).symm).trans
    (mapGerm_comp c (𝟙 W.left.scheme))

/-- An isomorphism of geometric points takes étale neighbourhoods to étale neighbourhoods. -/
theorem exists_toPoint_iso (θ : P ≅ Q) : ∃ j : Q.toPoint ≅ P.toPoint, ∀ W : Over P,
    j.hom.hom.app W.left.scheme (mapGerm W (𝟙 W.left.scheme)) =
      mapGerm ((Over.map θ.hom).obj W) (𝟙 W.left.scheme) := by
  obtain ⟨a, ha⟩ := exists_toPoint_hom θ.hom
  obtain ⟨b, hb⟩ := exists_toPoint_hom θ.inv
  exact ⟨⟨a, b, hom_comp_eq_id θ.inv_hom_id hb ha, hom_comp_eq_id θ.hom_inv_id ha hb⟩, ha⟩

end QuotientStack.GeometricPoint

end WebsterWilliamson
