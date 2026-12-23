import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SiteGerms

/-!
# The images of geometric points under functors of lisse-étale sites

Let a functor `u` between lisse-étale sites preserve étale maps, and let it be compatible with a map
of geometric points. Then the stalks of `u_* V` at a geometric point map to those of `V` at its
image. If `u` commutes with the Frobenius map, then every Frobenius automorphism of the former comes
from one of the latter.

## Main definitions

* `WebsterWilliamson.PointFunctor S T F`: the functors with compatible maps of geometric points.

## Main results

* `WebsterWilliamson.PointFunctor.IsImageUpToIso.exists_systemStalk_hom`
-/

open CategoryTheory Limits Functor Opposite

noncomputable section

namespace WebsterWilliamson

open QuotientStack GrothendieckTopology.Point

/-- A functor between lisse-étale sites that preserves étale maps, with a compatible map of
geometric points. -/
structure PointFunctor {k : Type} [Field k] (S T : QuotientStack k) (F : Type) [Field F]
    [Algebra k F] [Algebra.IsSeparable k F] where
  /-- The functor. -/
  functor : LisseEtale S F ⥤ LisseEtale T F
  isEtale_map {p q : LisseEtale S F} {f : p ⟶ q} (hf : LisseEtale.IsEtale f) :
    LisseEtale.IsEtale (functor.map f)
  /-- The values at the image of a geometric point. -/
  value (P : GeometricPoint S F) : (functor.obj P.scheme).ring →ₐ[k] F
  value_comp_structureMap (P : GeometricPoint S F) :
    (value P).comp (functor.obj P.scheme).structureMap = AlgHom.id k F
  value_comp {P Q : GeometricPoint S F} {f : P.scheme ⟶ Q.scheme}
    (hf : P.value.comp f.algHom = Q.value) : (value P).comp (functor.map f).algHom = value Q

namespace PointFunctor

open GeometricPoint

section

variable {k : Type} [Field k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] (U : PointFunctor S T F)

/-- The map of geometric points. -/
def point : GeometricPoint S F ⥤ GeometricPoint T F where
  obj P := ⟨U.functor.obj P.scheme, U.value P, U.value_comp_structureMap P⟩
  map f := ⟨U.functor.map f.1, U.isEtale_map f.2.1, U.value_comp f.2.2⟩
  map_id P := Subtype.ext (U.functor.map_id P.scheme)
  map_comp f g := Subtype.ext (U.functor.map_comp f.1 g.1)

variable [IsAlgClosure k F]

/-- A natural transformation takes the étale neighbourhoods of a geometric point to those of its
image. -/
def IsImage {P : GeometricPoint S F}
    (ε : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber) : Prop :=
  ∀ W : Over P, ε.app _ (mapGerm W (𝟙 W.left.scheme)) =
    mapGerm ((Over.post U.point).obj W) (𝟙 (U.functor.obj W.left.scheme))

theorem exists_isImage (P : GeometricPoint S F) :
    ∃ ε : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber, U.IsImage ε :=
  exists_fiber_hom (G := U.functor ⋙ (U.point.obj P).toPoint.fiber)
    (fun W ↦ mapGerm ((Over.post U.point).obj W) (𝟙 (U.functor.obj W.left.scheme))) fun {V W} f ↦
      (map_mapGerm ((Over.post U.point).obj V) (𝟙 (U.functor.obj V.left.scheme))
        (U.functor.map f.left.1)).trans ((congrArg _ ((Category.id_comp _).trans
          (Category.comp_id (U.functor.map f.left.1)).symm)).trans
            (mapGerm_comp ((Over.post U.point).map f) (𝟙 (U.functor.obj W.left.scheme))))

variable {U} {P Q : GeometricPoint S F}
  {ε : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber}
  {ε' : Q.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj Q).toPoint.fiber}

theorem IsImage.app_mapGerm (hε : U.IsImage ε) {W : Over P} {X : LisseEtale S F}
    (g : W.left.scheme ⟶ X) :
    ε.app X (mapGerm W g) = mapGerm ((Over.post U.point).obj W) (U.functor.map g) := by
  have h : P.toPoint.fiber.map g (mapGerm W (𝟙 _)) = mapGerm W g := by
    rw [map_mapGerm, Category.id_comp]
  rw [← h, NatTrans.naturality_apply, hε W]
  refine (map_mapGerm ((Over.post U.point).obj W) _ (U.functor.map g)).trans ?_
  exact congrArg _ (Category.id_comp (U.functor.map g))

/-- A map of geometric points gives a map of their images. -/
theorem IsImage.exists_hom (hε : U.IsImage ε) (hε' : U.IsImage ε') (π : P.toPoint ⟶ Q.toPoint) :
    ∃ π' : (U.point.obj P).toPoint ⟶ (U.point.obj Q).toPoint,
      π.hom ≫ ε = ε' ≫ whiskerLeft U.functor π'.hom := by
  obtain ⟨V, g, hg⟩ := exists_mapGerm_eq (π.hom.app Q.scheme (mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme)))
  have h := value_comp_eq_of_hom (W := Over.mk (𝟙 Q)) π hg.symm
  obtain ⟨π', h'⟩ := exists_hom_of_mapGerm (P := U.point.obj P) (Q := U.point.obj Q)
    ((Over.post U.point).obj V) (U.functor.map g) (U.value_comp h)
  refine ⟨π', GeometricPoint.fiber_hom_ext fun W ↦ ?_⟩
  obtain ⟨V₁, g₁, h₁⟩ := exists_mapGerm_eq (π.hom.app W.left.scheme (mapGerm W (𝟙 W.left.scheme)))
  have h₂ : mapGerm V₁ (g₁ ≫ W.hom.1) = mapGerm V g := by
    rw [hg, ← map_mapGerm, h₁, ← NatTrans.naturality_apply, map_mapGerm, Category.id_comp,
      ← mapGerm_hom_comp W]
    exact congr(π.hom.app Q.scheme (mapGerm W $(Category.comp_id W.hom.1))).symm
  have h₃ : mapGerm ((Over.post U.point).obj V₁) (U.functor.map g₁ ≫ U.functor.map W.hom.1) =
      mapGerm ((Over.post U.point).obj V) (U.functor.map g) :=
    (congrArg (mapGerm ((Over.post U.point).obj V₁)) (U.functor.map_comp g₁ W.hom.1).symm).trans
      ((hε.app_mapGerm _).symm.trans ((congrArg (ε.app Q.scheme) h₂).trans (hε.app_mapGerm g)))
  refine (congrArg (ε.app _) h₁.symm).trans ((hε.app_mapGerm g₁).trans (Eq.trans ?_
    (congrArg (π'.hom.app (U.functor.obj W.left.scheme)) (hε' W)).symm))
  exact (hom_app_mapGerm_eq π' (W := (Over.post U.point).obj W) (V := (Over.post U.point).obj V₁)
    (U.value_comp (value_comp_eq_of_hom π h₁.symm)) (h₃.trans h'.symm)).symm

theorem IsImage.app_id (hε : U.IsImage ε) :
    ε.app P.scheme (mapGerm (Over.mk (𝟙 P)) (𝟙 P.scheme)) =
      mapGerm (Over.mk (𝟙 (U.point.obj P))) (𝟙 (U.functor.obj P.scheme)) := by
  refine (hε (Over.mk (𝟙 P))).trans (Eq.trans ?_ (mapGerm_hom_comp
    ((Over.post U.point).obj (Over.mk (𝟙 P))) (𝟙 (U.functor.obj P.scheme))))
  exact congrArg (mapGerm _) (((Category.comp_id _).trans (U.functor.map_id P.scheme)).symm)

/-- An isomorphism of geometric points gives one of their images. -/
theorem IsImage.exists_iso (hε : U.IsImage ε) (hε' : U.IsImage ε') (π : P.toPoint ≅ Q.toPoint) :
    ∃ π' : (U.point.obj P).toPoint ≅ (U.point.obj Q).toPoint,
      π.hom.hom ≫ ε = ε' ≫ whiskerLeft U.functor π'.hom.hom := by
  have key {P Q : GeometricPoint S F}
      {ε : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber}
      {ε' : Q.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj Q).toPoint.fiber} (hε : U.IsImage ε)
      {π : P.toPoint ≅ Q.toPoint} {a : (U.point.obj P).toPoint ⟶ (U.point.obj Q).toPoint}
      (ha : π.hom.hom ≫ ε = ε' ≫ whiskerLeft U.functor a.hom)
      {b : (U.point.obj Q).toPoint ⟶ (U.point.obj P).toPoint}
      (hb : π.inv.hom ≫ ε' = ε ≫ whiskerLeft U.functor b.hom) : a ≫ b = 𝟙 _ := by
    have h : ε ≫ whiskerLeft U.functor (a ≫ b).hom = ε := by
      refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) hb.symm).trans
        ((Category.assoc ..).trans ((congrArg (_ ≫ ·) ha.symm).trans
          ((Category.assoc ..).symm.trans ?_))))
      exact (congrArg (· ≫ ε) congr(($π.hom_inv_id).hom)).trans (Category.id_comp ε)
    refine GeometricPoint.toPoint_hom_ext (P := U.point.obj P) (Q := U.point.obj P) ?_
    exact (congrArg ((a ≫ b).hom.app (U.functor.obj P.scheme)) hε.app_id).symm.trans
      (congr(($h).app P.scheme (mapGerm (Over.mk (𝟙 P)) (𝟙 P.scheme))).trans hε.app_id)
  obtain ⟨a, ha⟩ := hε.exists_hom hε' π.hom
  obtain ⟨b, hb⟩ := hε'.exists_hom hε π.inv
  exact ⟨⟨a, b, key hε ha hb, key (π := π.symm) hε' hb ha⟩, ha⟩

variable {A : PointFunctor S S F} {B : PointFunctor T T F}
  (i : U.functor ⋙ B.functor ≅ A.functor ⋙ U.functor)
  (hi : ∀ P : GeometricPoint S F, (B.value (U.point.obj P)).comp (i.hom.app P.scheme).algHom =
    U.value (A.point.obj P))

include hi in
/-- The images under two functors that commute up to isomorphism. -/
theorem IsImage.exists_iso_comp (hε : U.IsImage ε)
    {ε' : (A.point.obj P).toPoint.fiber ⟶
      U.functor ⋙ (U.point.obj (A.point.obj P)).toPoint.fiber} (hε' : U.IsImage ε')
    {κ : P.toPoint.fiber ⟶ A.functor ⋙ (A.point.obj P).toPoint.fiber} (hκ : A.IsImage κ)
    {κ' : (U.point.obj P).toPoint.fiber ⟶
      B.functor ⋙ (B.point.obj (U.point.obj P)).toPoint.fiber} (hκ' : B.IsImage κ') :
    ∃ j : (U.point.obj (A.point.obj P)).toPoint ≅ (B.point.obj (U.point.obj P)).toPoint,
      ∀ {X} (y : P.toPoint.fiber.obj X),
        (U.point.obj (A.point.obj P)).toPoint.fiber.map (i.hom.app X) (j.hom.hom.app _
          (κ'.app _ (ε.app X y))) = ε'.app _ (κ.app X y) := by
  let θ (P : GeometricPoint S F) : B.point.obj (U.point.obj P) ≅ U.point.obj (A.point.obj P) :=
    isoMk (i.app P.scheme) (hi P)
  obtain ⟨j, hj⟩ := exists_toPoint_iso (θ P)
  refine ⟨j, fun {X} y ↦ ?_⟩
  have h : ε ≫ whiskerLeft U.functor (κ' ≫ whiskerLeft B.functor j.hom.hom) ≫ whiskerRight i.hom
      (U.point.obj (A.point.obj P)).toPoint.fiber = κ ≫ whiskerLeft A.functor ε' := by
    refine GeometricPoint.fiber_hom_ext fun W ↦ ?_
    let W' := (Over.post U.point).obj W
    let V := (Over.map (θ P).hom).obj ((Over.post B.point).obj W')
    let a : V ⟶ (Over.post U.point).obj ((Over.post A.point).obj W) :=
      Over.homMk (θ W.left).hom (Subtype.ext (i.hom.naturality W.hom.1).symm)
    have h₁ : j.hom.hom.app _ (κ'.app _ (ε.app _ (mapGerm W (𝟙 W.left.scheme)))) =
        mapGerm V (𝟙 (B.functor.obj (U.functor.obj W.left.scheme))) :=
      (congrArg (fun x ↦ j.hom.hom.app _ (κ'.app _ x)) (hε W)).trans
        ((congrArg (j.hom.hom.app _) (hκ' W')).trans (hj ((Over.post B.point).obj W')))
    have h₂ : ε'.app _ (κ.app _ (mapGerm W (𝟙 W.left.scheme))) = mapGerm ((Over.post U.point).obj
        ((Over.post A.point).obj W)) (𝟙 (U.functor.obj (A.functor.obj W.left.scheme))) :=
      (congrArg (ε'.app _) (hκ W)).trans (hε' ((Over.post A.point).obj W))
    refine (congrArg ((U.point.obj (A.point.obj P)).toPoint.fiber.map (i.hom.app W.left.scheme))
      h₁).trans ((map_mapGerm V _ _).trans (.trans ?_ h₂.symm))
    exact (congrArg (mapGerm V) ((Category.id_comp _).trans (Category.comp_id _).symm)).trans
      (mapGerm_comp a _)
  exact congr(($h).app X y)

variable (U) in
/-- The map from the fibres of a point to those of another is isomorphic to the map that belongs to
a geometric point and its image. -/
def IsImageUpToIso {Φ : (lisseEtaleTopology S F).Point} {Ψ : (lisseEtaleTopology T F).Point}
    (ε : Φ.fiber ⟶ U.functor ⋙ Ψ.fiber) : Prop :=
  ∃ (P : GeometricPoint S F) (δ : P.toPoint.fiber ⟶ U.functor ⋙ (U.point.obj P).toPoint.fiber)
    (i : Φ ≅ P.toPoint) (j : Ψ ≅ (U.point.obj P).toPoint), U.IsImage δ ∧
      i.hom.hom ≫ ε = δ ≫ whiskerLeft U.functor j.hom.hom

theorem IsImageUpToIso.exists_iso {Φ Φ' : (lisseEtaleTopology S F).Point}
    {Ψ Ψ' : (lisseEtaleTopology T F).Point} {ε : Φ.fiber ⟶ U.functor ⋙ Ψ.fiber}
    {ε' : Φ'.fiber ⟶ U.functor ⋙ Ψ'.fiber} (hε : U.IsImageUpToIso ε) (hε' : U.IsImageUpToIso ε')
    (f : Φ ≅ Φ') : ∃ g : Ψ ≅ Ψ', f.hom.hom ≫ ε = ε' ≫ whiskerLeft U.functor g.hom.hom := by
  obtain ⟨P, δ, i, j, hδ, h⟩ := hε
  obtain ⟨P', δ', i', j', hδ', h'⟩ := hε'
  obtain ⟨π, hπ⟩ := hδ.exists_iso hδ' (i.symm ≪≫ f ≪≫ i')
  refine ⟨j ≪≫ π ≪≫ j'.symm, ?_⟩
  have e := square_trans h (square_trans hπ (f' := i'.symm) (g' := j'.symm) (square_symm h'))
  rwa [Iso.trans_assoc, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl,
    Iso.self_symm_id_assoc] at e

end

section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] (σ : F ≃ₐ[k] F)

theorem algHom_conj_map {p q : LisseEtale S F} (f : p ⟶ q) :
    ((LisseEtale.conj σ).map f).algHom = f.algHom :=
  rfl

variable (S) in
/-- The functor of the lisse-étale site that belongs to an automorphism of the field, with the
conjugates of the geometric points. -/
def conj : PointFunctor S S F where
  functor := LisseEtale.conj σ.symm
  isEtale_map {p q f} hf := by
    rw [LisseEtale.IsEtale, algHom_conj_map]
    exact hf
  value P := σ.toAlgHom.comp P.value
  value_comp_structureMap P := ((GeometricPoint.conj σ).obj P).value_comp_structureMap
  value_comp {P Q f} hf := by
    rw [algHom_conj_map]
    exact congrArg σ.toAlgHom.comp hf

/-- The étale neighbourhoods of a conjugate of a geometric point. -/
theorem exists_conj_isImage [IsAlgClosure k F] (P : GeometricPoint S F) :
    ∃ κ : P.toPoint.fiber ⟶ (conj S σ).functor ⋙ ((conj S σ).point.obj P).toPoint.fiber,
      (mapElements κ).Initial ∧ (conj S σ).IsImage κ := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have : (Over.post (X := P) (conj S σ).point).Initial :=
    inferInstanceAs (Over.post (GeometricPoint.conj σ)).Initial
  exact exists_fiber_hom_of_initial (F := (conj S σ).functor)
    (p := Over.forget P ⋙ GeometricPoint.forget)
    (q := Over.forget ((conj S σ).point.obj P) ⋙ GeometricPoint.forget)
    (t := Over.post (X := P) (conj S σ).point) (Iso.refl _)

end

section

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

/-- The image of a point under the Frobenius map. -/
theorem exists_frobeniusPoint_iso {P Q : GeometricPoint S F}
    {κ : P.toPoint.fiber ⟶ frobeniusConj S F ⋙ Q.toPoint.fiber}
    (hκ : (mapElements κ).Initial) {Φ : (lisseEtaleTopology S F).Point} (i : Φ ≅ P.toPoint) :
    ∃ i' : frobeniusPoint Φ ≅ Q.toPoint,
      ∀ {X} (x : Φ.fiber.obj X), i'.inv.hom.app _ (mapElement Φ (frobeniusConj S F) x) =
        κ.app X (i.inv.hom.app X x) := by
  obtain ⟨i', h⟩ := exists_fiber_iso (F := frobeniusConj S F) (ε := i.inv.hom ≫ κ)
    (initial_equivalence_comp (CategoryOfElements.map i.symm.hom.hom) (mapElements κ))
  exact ⟨isoOfFiberIso i'.symm, fun {X} x ↦ h (Φ.fiber.elementsMk X x)⟩

variable {U : PointFunctor S T F}
  [U.functor.IsContinuous (lisseEtaleTopology S F) (lisseEtaleTopology T F)] {R : Type}
  [CommRing R]
  {α : U.functor.sheafPushforwardContinuous (ModuleCat.{0} R) (lisseEtaleTopology S F)
      (lisseEtaleTopology T F) ⋙ (frobeniusConj S F).sheafPushforwardContinuous _
        (lisseEtaleTopology S F) (lisseEtaleTopology S F) ≅
    (frobeniusConj T F).sheafPushforwardContinuous _ (lisseEtaleTopology T F)
      (lisseEtaleTopology T F) ⋙ U.functor.sheafPushforwardContinuous _ _ _}
  (i : U.functor ⋙ frobeniusConj T F ≅ frobeniusConj S F ⋙ U.functor)
  (hi : ∀ P : GeometricPoint S F,
    ((conj T (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).value (U.point.obj P)).comp
      (i.hom.app P.scheme).algHom =
        U.value ((conj S (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).point.obj P))
  (hα : ∀ K X, (α.hom.app K).hom.app (op X) = K.obj.map (i.hom.app X).op)

include hi hα

/-- The stalks at the images under the Frobenius map. -/
theorem IsImageUpToIso.exists_frobeniusPoint {Φ : (lisseEtaleTopology S F).Point}
    {Ψ : (lisseEtaleTopology T F).Point} {ε : Φ.fiber ⟶ U.functor ⋙ Ψ.fiber}
    (hε : U.IsImageUpToIso ε) :
    ∃ ε' : (frobeniusPoint Φ).fiber ⟶ U.functor ⋙ (frobeniusPoint Ψ).fiber,
      U.IsImageUpToIso ε' ∧ ∀ V : WeilSystem T F R,
        systemStalkMap ε' α V ≫ stalkFrobenius V Ψ =
          stalkFrobenius ((Weil.mapSystem _ α).obj V) Φ ≫ systemStalkMap ε α V := by
  obtain ⟨ε', h₁, h₂⟩ := exists_map_fiber_map (ModuleCat.{0} R) ε i
  refine ⟨ε', ?_, fun V ↦ NatTrans.ext (funext fun m ↦ ?_)⟩
  · obtain ⟨P, δ, a, b, hδ, h⟩ := hε
    obtain ⟨κ, hκ, hκ'⟩ := exists_conj_isImage (FiniteField.frobeniusAlgEquivOfAlgebraic k F) P
    obtain ⟨κ₁, hκ₁, hκ₁'⟩ :=
      exists_conj_isImage (FiniteField.frobeniusAlgEquivOfAlgebraic k F) (U.point.obj P)
    obtain ⟨δ', hδ'⟩ := U.exists_isImage
      ((conj S (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).point.obj P)
    obtain ⟨j, hj⟩ := hδ.exists_iso_comp i hi hδ' hκ' hκ₁'
    obtain ⟨a', ha'⟩ := exists_frobeniusPoint_iso hκ a
    obtain ⟨b', hb'⟩ := exists_frobeniusPoint_iso hκ₁ b
    refine ⟨_, δ', a', b' ≪≫ j.symm, hδ', square_symm (f := a'.symm) (g := (b' ≪≫ j.symm).symm)
      (map_fiber_hom_ext fun {X} x ↦ ?_)⟩
    have e₁ : b.inv.hom.app _ (ε.app X x) = δ.app X (a.inv.hom.app X x) :=
      congr(($(square_symm h)).app X x).symm
    have e₂ : b'.inv.hom.app _ (ε'.app _ (mapElement Φ (frobeniusConj S F) x)) =
        (((conj T (FiniteField.frobeniusAlgEquivOfAlgebraic k F)).point.obj
          (U.point.obj P)).toPoint.fiber.map (i.hom.app X)
            (κ₁.app _ (δ.app X (a.inv.hom.app X x)))) :=
      (congrArg (b'.inv.hom.app _) (h₁ x)).trans
        ((NatTrans.naturality_apply b'.inv.hom (i.hom.app X) _).trans
          (congrArg _ ((hb' _).trans (congrArg (κ₁.app _) e₁))))
    refine (congrArg (δ'.app _) (ha' x)).trans ((hj (a.inv.hom.app X x)).symm.trans ?_)
    exact (NatTrans.naturality_apply j.hom.hom (i.hom.app X) _).symm.trans
      (congrArg (j.hom.hom.app _) e₂.symm)
  · let W := (Weil.mapSystem _ α).obj V
    have h₃ := h₂ (P := (V.obj.a.obj m).obj) (V.obj.str.app m).hom (W.obj.str.app m).hom fun X ↦
      congrArg (· ≫ _) (hα _ X)
    rw [← sheafFiberMapIso_hom_app] at h₃
    exact h₃.trans ((congrArg (· ≫ _) (sheafFiberMapIso_hom_app (Φ := Φ) _ _
      (W.obj.a.obj m)).symm).trans (Category.assoc ..).symm)

/-- The stalks at the images under a power of the Frobenius map. -/
theorem IsImageUpToIso.exists_iterate_frobeniusPoint (n : ℕ) {Φ : (lisseEtaleTopology S F).Point}
    {Ψ : (lisseEtaleTopology T F).Point} {ε : Φ.fiber ⟶ U.functor ⋙ Ψ.fiber}
    (hε : U.IsImageUpToIso ε) :
    ∃ ε' : (frobeniusPoint^[n] Φ).fiber ⟶ U.functor ⋙ (frobeniusPoint^[n] Ψ).fiber,
      U.IsImageUpToIso ε' ∧ ∀ V : WeilSystem T F R,
        systemStalkMap ε' α V ≫ stalkFrobeniusPow V n Ψ =
          stalkFrobeniusPow ((Weil.mapSystem _ α).obj V) n Φ ≫ systemStalkMap ε α V := by
  induction n generalizing Φ Ψ with
  | zero => exact ⟨ε, hε, fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n h =>
    obtain ⟨ε₁, h₁, h₂⟩ := hε.exists_frobeniusPoint i hi hα
    obtain ⟨ε', h', h₃⟩ := h h₁
    exact ⟨ε', h', fun V ↦ (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h₃ V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h₂ V)).trans (Category.assoc ..).symm)))⟩

/-- Every Frobenius automorphism of the stalks at a point acts on the stalks at its image. -/
theorem IsImageUpToIso.exists_systemStalk_hom {n : ℕ} {Φ : (lisseEtaleTopology S F).Point}
    {Ψ : (lisseEtaleTopology T F).Point} {ε : Φ.fiber ⟶ U.functor ⋙ Ψ.fiber}
    (hε : U.IsImageUpToIso ε) (f : frobeniusPoint^[n] Φ ≅ Φ) :
    ∃ g : frobeniusPoint^[n] Ψ ≅ Ψ, ∀ V : WeilSystem T F R,
      ∃ φ : (systemStalk f).obj ((Weil.mapSystem _ α).obj V) ⟶ (systemStalk g).obj V,
        φ.f = systemStalkMap ε α V := by
  obtain ⟨ε', hε', h⟩ := hε.exists_iterate_frobeniusPoint i hi hα n
  obtain ⟨g, hg⟩ := hε'.exists_iso hε f
  refine ⟨g, fun V ↦ ⟨⟨systemStalkMap ε α V, ?_⟩, rfl⟩⟩
  have h' : systemStalkMap ε α V ≫ whiskerLeft V.obj.a g.hom.sheafFiber =
      whiskerLeft ((Weil.mapSystem _ α).obj V).obj.a f.hom.sheafFiber ≫ systemStalkMap ε' α V :=
    NatTrans.ext (funext fun m ↦ fiberMap_comp_presheafFiber hg (V.obj.a.obj m).obj)
  exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) h').trans
    ((Category.assoc ..).trans ((congrArg (_ ≫ ·) (h V)).trans (Category.assoc ..).symm)))

end

end PointFunctor

end WebsterWilliamson
