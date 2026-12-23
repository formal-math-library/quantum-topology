import Canon.LanglandsStatement.RestrictionFamily
import Canon.Lemmas.InfinityCat.GammaDiagonal
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Sections of a family of restrictions as maps out of a mapping simplex

Let `D` be a diagram on `C`, let `P` be a diagram on `Cᵒᵖ` and let `ev J : P J ⊗ D J ⟶ M` be
natural.  A map into the family of restrictions of `D` over the base gives each simplex of the base
a simplex of the value at its first object, hence gives a map out of the covariant mapping simplex
of `P`.  When each `D J` represents the maps out of `P J`, this is a bijection: sections of the
family are the sections over the mapping simplex (Lurie, *Higher topos theory*, Proposition
3.3.3.1).

## Main definitions and results

* `LanglandsSpectral.cellEquiv`: the simplices of the mapping simplex, over the base of the family.
* `LanglandsSpectral.readingHom`: the map out of the mapping simplex of a map into the family.
* `LanglandsSpectral.readingHom_injective`, `LanglandsSpectral.exists_readingHom_eq`: bijectivity.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.Monadicity LanglandsStatement SSet

noncomputable section

namespace LanglandsSpectral

variable {C : Type u} [SmallCategory C]

/-- The map of the opposite of a simplicial set over the base, to the nerve. -/
abbrev chainMap (T : SSet.{u}) : ((nerve C).op ⊗ T).op ⟶ nerve C :=
  opFunctor.map (fst _ _) ≫ opFunctorCompOpFunctorIso.hom.app (nerve C)

/-- The chain of a simplex of the base. -/
abbrev chainOf {k : SimplexCategory} (e : (nerve C).op.obj (op k)) : ComposableArrows C k.len :=
  opObjEquiv e

/-- The first object of a simplex of the base, the last object of its chain. -/
abbrev lastOf {k : SimplexCategory} (e : (nerve C).op.obj (op k)) : C :=
  (chainOf e).obj (Fin.last k.len)

/-- Two images of comparable pairs of equal elements are equal morphisms. -/
theorem map_homOfLE_congr {A : Type*} [Preorder A] {B : Type*} [Category* B] (G : A ⥤ B)
    {i i' j : A} (h : i = i') (f : i ⟶ j) (f' : i' ⟶ j) :
    G.map f = eqToHom (congrArg G.obj h) ≫ G.map f' := by
  subst h
  rw [Subsingleton.elim f f', eqToHom_refl, Category.id_comp]

variable {P : Cᵒᵖ ⥤ SSet.{u}}

/-- Simplices of a mapping simplex over equal chains agree when their values do. -/
theorem cell_ext {k : SimplexCategoryᵒᵖ} {c c' : ComposableArrows Cᵒᵖ k.unop.len} (h : c = c')
    {J : Cᵒᵖ} (f : J ⟶ c.obj 0) (f' : J ⟶ c'.obj 0)
    (w : f ≫ eqToHom (congrArg (fun s : ComposableArrows Cᵒᵖ k.unop.len => s.obj 0) h) = f')
    (y : (P.obj J).obj k) :
    (⟨c, (P.map f).app k y⟩ : FirstVertexCell P k) = ⟨c', (P.map f').app k y⟩ := by
  subst h
  rw [eqToHom_refl, Category.comp_id] at w
  rw [w]

variable (P)

/-- The simplices of the mapping simplex, over the simplices of the base. -/
def cellEquiv (k : SimplexCategory) :
    (Σ e : (nerve C).op.obj (op k), (P.obj (op (lastOf e))).obj (op k)) ≃
      (firstVertexSimplex P).obj (op k) :=
  Equiv.sigmaCongrLeft (β := fun c : ComposableArrows Cᵒᵖ k.len => (P.obj (c.obj 0)).obj (op k))
    ((SSet.nerveOppositeIso C).app (op k)).symm.toEquiv

variable {P}

/-- The morphism between first objects of a simplex of the base and of an operator applied to
it. -/
abbrev baseTransition {k l : SimplexCategory} (ψ : l ⟶ k) {T : SSet.{u}}
    (a : ((nerve C).op ⊗ T).op.obj (op k)) :
    lastObj (chainMap T) ((((nerve C).op ⊗ T).op).map ψ.op a) ⟶ lastObj (chainMap T) a :=
  lastTransition (chainMap T) ψ a

/-- The morphism from the first object of a chain to an object of it. -/
abbrev chainArrow {k : SimplexCategory} (e : (nerve C).op.obj (op k)) (i : Fin (k.len + 1)) :
    op (lastOf e) ⟶ ((SSet.nerveOppositeIso C).inv.app (op k) e).obj i :=
  ((SSet.nerveOppositeIso C).inv.app (op k) e).map (homOfLE (Fin.zero_le i))

/-- The maps of the mapping simplex that a simplex of the base gives. -/
def cellInclusion {k : SimplexCategory} (e : (nerve C).op.obj (op k)) :
    P.obj (op (lastOf e)) ⊗ SSet.stdSimplex.obj k ⟶ firstVertexSimplex P where
  app m := ↾fun z => ⟨(nerve Cᵒᵖ).map (stdSimplex.objEquiv z.2).op
      ((SSet.nerveOppositeIso C).inv.app (op k) e),
    (P.map (chainArrow e ((stdSimplex.objEquiv z.2).toOrderHom 0))).app m z.1⟩
  naturality m m' θ := by
    refine ConcreteCategory.hom_ext _ _ fun ⟨y, f⟩ => ?_
    exact Sigma.ext rfl (heq_of_eq (push_map_push P _ _ _
      (((((SSet.nerveOppositeIso C).inv.app (op k) e) : ComposableArrows Cᵒᵖ k.len).map_comp
        (homOfLE (Fin.zero_le ((stdSimplex.objEquiv f).toOrderHom 0)))
        (homOfLE ((stdSimplex.objEquiv f).toOrderHom.monotone (Fin.zero_le _)))).symm.trans
          (congrArg _ (Subsingleton.elim _ _))) θ y).symm)

/-- The maps of the mapping simplex of a simplex of the base, at an operator. -/
theorem cellInclusion_app_rev {k l : SimplexCategory} (ψ : l ⟶ k) {T : SSet.{u}}
    (a : ((nerve C).op ⊗ T).obj (op k)) (y : (P.obj (op (lastOf a.1))).obj (op l)) :
    (cellInclusion a.1).app (op l) (y, stdSimplex.objEquiv.symm (SimplexCategory.rev.map ψ)) =
      cellEquiv P l ⟨(nerve C).op.map (SimplexCategory.rev.map ψ).op a.1,
        (P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _ y⟩ := by
  refine cell_ext (ConcreteCategory.congr_hom
    ((SSet.nerveOppositeIso C).inv.naturality (SimplexCategory.rev.map ψ).op) a.1).symm _ _ ?_ _
  refine Quiver.Hom.unop_inj (unop_comp.trans ?_)
  refine (congrArg (· ≫ _) (eqToHom_unop _)).trans ?_
  have hi : (((SimplexCategory.rev.map ψ).toOrderHom 0).rev : Fin (k.len + 1)) =
      ψ.toOrderHom (Fin.last l.len) := by
    rw [SimplexCategory.rev_map_apply, Fin.rev_rev, Fin.rev_zero]
    rfl
  refine Eq.trans (congrArg (eqToHom _ ≫ ·)
    (map_homOfLE_congr (chainOf a.1) hi _ (homOfLE (Fin.le_last _)))) ?_
  exact eqToHom_trans_assoc _ _ _

/-- The maps of the mapping simplex of an operator applied to a simplex of the base. -/
theorem cellInclusion_map {k l m : SimplexCategory} (ψ : l ⟶ k) {T : SSet.{u}}
    (a : ((nerve C).op ⊗ T).obj (op k)) (y : (P.obj (op (lastOf a.1))).obj (op m)) (f : m ⟶ l) :
    (cellInclusion ((nerve C).op.map (SimplexCategory.rev.map ψ).op a.1)).app (op m)
        ((P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _ y, stdSimplex.objEquiv.symm f) =
      (cellInclusion a.1).app (op m)
        (y, stdSimplex.objEquiv.symm (f ≫ SimplexCategory.rev.map ψ)) := by
  let e' : (nerve C).op.obj (op l) := (nerve C).op.map (SimplexCategory.rev.map ψ).op a.1
  change (⟨(nerve Cᵒᵖ).map f.op ((SSet.nerveOppositeIso C).inv.app (op l) e'),
      (P.map (chainArrow e' (f.toOrderHom 0))).app (op m)
        ((P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _ y)⟩ :
          FirstVertexCell P (op m)) =
    ⟨(nerve Cᵒᵖ).map (f ≫ SimplexCategory.rev.map ψ).op
        ((SSet.nerveOppositeIso C).inv.app (op k) a.1),
      (P.map (chainArrow a.1 ((f ≫ SimplexCategory.rev.map ψ).toOrderHom 0))).app (op m) y⟩
  refine (congrArg (fun z => (⟨(nerve Cᵒᵖ).map f.op
      ((SSet.nerveOppositeIso C).inv.app (op l) e'), z⟩ : FirstVertexCell P (op m)))
    (map_map_apply P _ (chainArrow e' (f.toOrderHom 0)) y)).trans ?_
  refine cell_ext ?_ _ _ ?_ y
  · refine (congrArg ((nerve Cᵒᵖ).map f.op) (ConcreteCategory.congr_hom
      ((SSet.nerveOppositeIso C).inv.naturality (SimplexCategory.rev.map ψ).op) a.1)).trans ?_
    exact (Functor.map_comp_apply (nerve Cᵒᵖ) (SimplexCategory.rev.map ψ).op f.op _).symm
  refine Quiver.Hom.unop_inj (unop_comp.trans ?_)
  refine (congrArg (· ≫ _) (eqToHom_unop _)).trans ?_
  let g := chainOf a.1
  let ψ' : l ⟶ k := SimplexCategory.rev.map (SimplexCategory.rev.map ψ)
  have hψ : ψ'.toOrderHom (Fin.last l.len) = ψ.toOrderHom (Fin.last l.len) :=
    congrArg (fun θ : l ⟶ k => θ.toOrderHom (Fin.last l.len))
      (SimplexCategory.rev_map_rev_map ψ)
  have hi : (((f ≫ SimplexCategory.rev.map ψ).toOrderHom 0).rev : Fin (k.len + 1)) =
      ψ'.toOrderHom (f.toOrderHom 0).rev := by
    change ((SimplexCategory.rev.map ψ).toOrderHom (f.toOrderHom 0)).rev =
      ψ'.toOrderHom (f.toOrderHom 0).rev
    rw [SimplexCategory.rev_map_apply (SimplexCategory.rev.map ψ), Fin.rev_rev]
  have htr : g.map (homOfLE (Fin.le_last (ψ'.toOrderHom (Fin.last l.len)))) =
      baseTransition ψ (opObjEquiv.symm a) :=
    map_homOfLE_congr g hψ _ _
  refine (map_homOfLE_congr g hi _ (homOfLE (Fin.le_last _))).trans
    (congrArg (eqToHom _ ≫ ·) ?_) |>.symm
  refine ((congrArg g.map (Subsingleton.elim _ _)).trans (g.map_comp
    (homOfLE (ψ'.toOrderHom.monotone (Fin.le_last (f.toOrderHom 0).rev)))
    (homOfLE (Fin.le_last _)))).trans ?_
  exact congrArg (g.map _ ≫ ·) htr

/-- An operator applied to a simplex of the mapping simplex. -/
theorem map_cellEquiv {k l : SimplexCategory} (ψ : l ⟶ k) {T : SSet.{u}}
    (a : ((nerve C).op ⊗ T).obj (op k)) (x : (P.obj (op (lastOf a.1))).obj (op k)) :
    (firstVertexSimplex P).map (SimplexCategory.rev.map ψ).op (cellEquiv P k ⟨a.1, x⟩) =
      cellEquiv P l ⟨(nerve C).op.map (SimplexCategory.rev.map ψ).op a.1,
        (P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _
          ((P.obj (op (lastOf a.1))).map (SimplexCategory.rev.map ψ).op x)⟩ :=
  cellInclusion_app_rev ψ a _

variable {D : C ⥤ SSet.{u}} {M T : SSet.{u}} {ev : ∀ J : C, P.obj (op J) ⊗ D.obj J ⟶ M}
  (hev : ∀ {I J : C} (f : I ⟶ J), P.map f.op ▷ D.obj I ≫ ev I = P.obj (op J) ◁ D.map f ≫ ev J)

/-- The value of a family at a simplex of the base and one of the parameters. -/
abbrev familyValue (φ : Family (chainMap T) (D ⋙ opFunctor)) {k : SimplexCategory}
    (a : ((nerve C).op ⊗ T).obj (op k)) : (D.obj (lastOf a.1)).obj (op k) :=
  opObjEquiv (φ.val k (opObjEquiv.symm a))

/-- The values of a family are compatible with operators. -/
theorem map_familyValue (φ : Family (chainMap T) (D ⋙ opFunctor)) {k l : SimplexCategory}
    (ψ : l ⟶ k) (a : ((nerve C).op ⊗ T).obj (op k)) :
    (D.map (baseTransition ψ (opObjEquiv.symm a))).app (op l)
        (familyValue φ (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a)) =
      (D.obj (lastOf a.1)).map (SimplexCategory.rev.map ψ).op (familyValue φ a) :=
  congrArg opObjEquiv (φ.compat ψ (opObjEquiv.symm a))

/-- Every operator is the opposite of one. -/
theorem exists_rev_op {k l : SimplexCategory} (θ : op k ⟶ op l) :
    ∃ ψ : l ⟶ k, θ = (SimplexCategory.rev.map ψ).op :=
  ⟨SimplexCategory.rev.map θ.unop, congrArg Quiver.Hom.op
    (SimplexCategory.rev_map_rev_map θ.unop).symm⟩

include hev in
/-- The value of `ev` at a transported point and a value of a family. -/
theorem ev_map_familyValue (φ : Family (chainMap T) (D ⋙ opFunctor)) {k l : SimplexCategory}
    (ψ : l ⟶ k) (a : ((nerve C).op ⊗ T).obj (op k))
    (x : (P.obj (op (lastOf a.1))).obj (op l)) :
    (ev _).app (op l) ((P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _ x,
        familyValue φ (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a)) =
      (ev (lastOf a.1)).app (op l)
        (x, (D.obj (lastOf a.1)).map (SimplexCategory.rev.map ψ).op (familyValue φ a)) := by
  rw [← map_familyValue φ ψ a]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (hev (baseTransition ψ (opObjEquiv.symm a))) (op l))
      ((x, familyValue φ (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a)) :
        (P.obj (op (lastOf a.1))).obj (op l) ×
          (D.obj (lastOf (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a).1)).obj (op l))

include hev in
/-- The values of `ev` at a simplex over the base and at an operator applied to it. -/
private theorem ev_naturality (φ : Family (chainMap T) (D ⋙ opFunctor)) {k l : SimplexCategory}
    (ψ : l ⟶ k) (a : ((nerve C).op ⊗ T).obj (op k)) (x : (P.obj (op (lastOf a.1))).obj (op k))
    {p : Σ e : (nerve C).op.obj (op k), (P.obj (op (lastOf e))).obj (op k)} (hp : p = ⟨a.1, x⟩)
    {q : Σ e : (nerve C).op.obj (op l), (P.obj (op (lastOf e))).obj (op l)}
    (hq : q = ⟨(nerve C).op.map (SimplexCategory.rev.map ψ).op a.1,
      (P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _
        ((P.obj (op (lastOf a.1))).map (SimplexCategory.rev.map ψ).op x)⟩) :
    (ev (lastOf q.1)).app (op l)
        (q.2, familyValue φ (k := l) (q.1, T.map (SimplexCategory.rev.map ψ).op a.2)) =
      M.map (SimplexCategory.rev.map ψ).op
        ((ev (lastOf p.1)).app (op k) (p.2, familyValue φ (k := k) (p.1, a.2))) := by
  subst hp hq
  exact (ev_map_familyValue hev φ ψ a _).trans (NatTrans.naturality_apply (ev (lastOf a.1))
    (SimplexCategory.rev.map ψ).op
    ((x, familyValue φ a) : (P.obj (op (lastOf a.1)) ⊗ D.obj (lastOf a.1)).obj (op k)))

/-- The map out of the mapping simplex of a compatible family over the base. -/
def readingHom (φ : Family (chainMap T) (D ⋙ opFunctor)) : firstVertexSimplex P ⊗ T ⟶ M where
  app n := ↾fun z =>
    let p := (cellEquiv P n.unop).symm z.1
    (ev (lastOf p.1)).app n (p.2, familyValue φ (k := n.unop) (p.1, z.2))
  naturality := by
    rintro ⟨k⟩ ⟨l⟩ θ
    obtain ⟨ψ, rfl⟩ := exists_rev_op θ
    refine ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
    obtain ⟨⟨e, x⟩, rfl⟩ := (cellEquiv P k).surjective z
    let a : ((nerve C).op ⊗ T).obj (op k) := (e, t)
    have ha : (⟨e, x⟩ : Σ e : (nerve C).op.obj (op k), (P.obj (op (lastOf e))).obj (op k)) =
      ⟨a.1, x⟩ := rfl
    exact ev_naturality hev φ ψ a x (((cellEquiv P k).symm_apply_apply _).trans ha)
      ((cellEquiv P l).symm_apply_eq.2 ((congrArg (fun p => (firstVertexSimplex P).map _
        (cellEquiv P k p)) ha).trans (map_cellEquiv ψ a x)))

/-- The value of the map out of the mapping simplex at a simplex over the base. -/
theorem readingHom_app (φ : Family (chainMap T) (D ⋙ opFunctor)) {k : SimplexCategory}
    (e : (nerve C).op.obj (op k)) (x : (P.obj (op (lastOf e))).obj (op k)) (t : T.obj (op k)) :
    (readingHom hev φ).app (op k) (cellEquiv P k ⟨e, x⟩, t) =
      (ev (lastOf e)).app (op k) (x, familyValue φ (k := k) (e, t)) :=
  congrArg (fun p : Σ e : (nerve C).op.obj (op k), (P.obj (op (lastOf e))).obj (op k) =>
    (ev (lastOf p.1)).app (op k) (p.2, familyValue φ (k := k) (p.1, t)))
    ((cellEquiv P k).symm_apply_apply ⟨e, x⟩)

/-- The map out of the mapping simplex along the inclusion of a simplex of the base is `ev` at
the restricted value. -/
theorem lift_cellInclusion_readingHom (φ : Family (chainMap T) (D ⋙ opFunctor))
    {k : SimplexCategory} (a : ((nerve C).op ⊗ T).obj (op k)) :
    lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫ readingHom hev φ =
      P.obj (op (lastOf a.1)) ◁ SSet.yonedaEquiv.symm (familyValue φ a) ≫ ev (lastOf a.1) := by
  refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨y, f⟩ => ?_
  obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective f
  obtain ⟨m⟩ := m
  obtain ⟨ψ, rfl⟩ : ∃ ψ : m ⟶ k, g = SimplexCategory.rev.map ψ :=
    ⟨SimplexCategory.rev.map g, (SimplexCategory.rev_map_rev_map g).symm⟩
  change (readingHom hev φ).app (op m)
      ((cellInclusion a.1).app (op m) (y, stdSimplex.objEquiv.symm (SimplexCategory.rev.map ψ)),
        T.map (SimplexCategory.rev.map ψ).op a.2) =
    (ev (lastOf a.1)).app (op m)
      (y, (D.obj (lastOf a.1)).map (SimplexCategory.rev.map ψ).op (familyValue φ a))
  rw [cellInclusion_app_rev]
  exact (readingHom_app hev φ _ _ _).trans (ev_map_familyValue hev φ ψ a y)

/-- **Families are determined by their maps out of the mapping simplex**, when simplices of the
values are determined by their `ev`. -/
theorem readingHom_injective
    (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y) :
    Function.Injective (readingHom hev : Family (chainMap T) (D ⋙ opFunctor) → _) := by
  intro φ φ' h
  refine Family.ext (funext fun k => funext fun a => ?_)
  refine opObjEquiv.injective (hinj _ k (familyValue φ (opObjEquiv a))
    (familyValue φ' (opObjEquiv a)) ?_)
  rw [← lift_cellInclusion_readingHom hev φ, ← lift_cellInclusion_readingHom hev φ', h]

/-- A simplex of the base with a point over it, as a point of the maps that it gives. -/
theorem cellInclusion_app_id {k : SimplexCategory} (e : (nerve C).op.obj (op k))
    (y : (P.obj (op (lastOf e))).obj (op k)) :
    (cellInclusion e).app (op k) (y, stdSimplex.objEquiv.symm (𝟙 k)) =
      cellEquiv P k ⟨e, y⟩ := by
  let c : ComposableArrows Cᵒᵖ k.len := (SSet.nerveOppositeIso C).inv.app (op k) e
  refine (cell_ext (k := op k) (c := (nerve Cᵒᵖ).map (𝟙 k).op c) (c' := c)
    (Functor.map_id_apply _ _ _) (chainArrow e 0) (𝟙 (op (lastOf e))) ?_ y).trans
    (Sigma.ext rfl (heq_of_eq ?_))
  · exact (congrArg (· ≫ _) (c.map_id 0)).trans (Category.id_comp _)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (P.map_id _) (op k)) y

section Existence

variable (g : firstVertexSimplex P ⊗ T ⟶ M)
  (v : ∀ (k : SimplexCategory) (a : ((nerve C).op ⊗ T).obj (op k)),
    (D.obj (lastOf a.1)).obj (op k))
  (hv : ∀ (k : SimplexCategory) (a : ((nerve C).op ⊗ T).obj (op k)) (m : SimplexCategory)
    (y : (P.obj (op (lastOf a.1))).obj (op m)) (f : m ⟶ k),
    g.app (op m) ((cellInclusion a.1).app (op m) (y, stdSimplex.objEquiv.symm f),
        T.map f.op a.2) =
      (ev (lastOf a.1)).app (op m) (y, (D.obj (lastOf a.1)).map f.op (v k a)))

include hev hv in
/-- Values with the `ev` of a map out of the mapping simplex are compatible with operators. -/
theorem ev_map_eq_of_hom {k l m : SimplexCategory} (ψ : l ⟶ k)
    (a : ((nerve C).op ⊗ T).obj (op k)) (y : (P.obj (op (lastOf a.1))).obj (op m)) (f : m ⟶ l) :
    (ev (lastOf a.1)).app (op m) (y, (D.map (baseTransition ψ (opObjEquiv.symm a))).app (op m)
        ((D.obj _).map f.op (v l (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a)))) =
      (ev (lastOf a.1)).app (op m)
        (y, (D.obj (lastOf a.1)).map (f ≫ SimplexCategory.rev.map ψ).op (v k a)) := by
  refine Eq.trans ?_ (hv k a m y (f ≫ SimplexCategory.rev.map ψ))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (hev (baseTransition ψ (opObjEquiv.symm a))) (op m))
    ((y, (D.obj _).map f.op (v l (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a))) :
      (P.obj (op (lastOf a.1))).obj (op m) × (D.obj
        (lastOf (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a).1)).obj
          (op m))).symm.trans ?_
  refine (hv l (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a) m
    ((P.map (baseTransition ψ (opObjEquiv.symm a)).op).app _ y) f).symm.trans ?_
  exact congrArg (g.app (op m)) (Prod.ext (cellInclusion_map ψ a y f)
    (Functor.map_comp_apply T (SimplexCategory.rev.map ψ).op f.op a.2).symm)

include hev hv in
/-- Values with the `ev` of a map out of the mapping simplex form a family, when simplices of the
values are determined by their `ev`. -/
theorem exists_readingHom_of_values
    (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y) :
    ∃ φ, readingHom hev φ = g := by
  refine ⟨{ val := fun k a => opObjEquiv.symm (v k (opObjEquiv a)), compat := ?_ }, ?_⟩
  · intro k l ψ a
    obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
    refine opObjEquiv.injective (hinj _ l _ _ ?_)
    refine SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun ⟨y, f⟩ => ?_
    obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective f
    obtain ⟨m⟩ := m
    change (ev (lastOf a.1)).app (op m) (y, (D.obj (lastOf a.1)).map f.op
        ((D.map (baseTransition ψ (opObjEquiv.symm a))).app (op l)
          (v l (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a)))) =
      (ev (lastOf a.1)).app (op m) (y, (D.obj (lastOf a.1)).map f.op
        ((D.obj (lastOf a.1)).map (SimplexCategory.rev.map ψ).op (v k a)))
    exact ((congrArg (fun z => (ev (lastOf a.1)).app (op m) (y, z))
      (NatTrans.naturality_apply (D.map (baseTransition ψ (opObjEquiv.symm a))) f.op
        (v l (((nerve C).op ⊗ T).map (SimplexCategory.rev.map ψ).op a))).symm).trans
      (ev_map_eq_of_hom hev g v hv ψ a y f)).trans
      (congrArg (fun z => (ev (lastOf a.1)).app (op m) (y, z))
        (Functor.map_comp_apply (D.obj (lastOf a.1)) (SimplexCategory.rev.map ψ).op f.op
          (v k a)))
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
    obtain ⟨k⟩ := n
    obtain ⟨⟨e, y⟩, rfl⟩ := (cellEquiv P k).surjective z
    refine (readingHom_app hev _ e y t).trans ?_
    have h := hv k ((e, t) : ((nerve C).op ⊗ T).obj (op k)) k y (𝟙 k)
    rw [op_id, Functor.map_id_apply, Functor.map_id_apply, cellInclusion_app_id] at h
    exact h.symm

end Existence

include hev in
/-- **Maps out of the mapping simplex come from families**, when their restrictions to the
simplices of the base are `ev` of simplices of the values, which `ev` determines. -/
theorem exists_readingHom_eq
    (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y)
    (g : firstVertexSimplex P ⊗ T ⟶ M)
    (hg : ∀ (k : SimplexCategory) (a : ((nerve C).op ⊗ T).obj (op k)),
      ∃ x : (D.obj (lastOf a.1)).obj (op k),
        lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫ g =
          P.obj (op (lastOf a.1)) ◁ SSet.yonedaEquiv.symm x ≫ ev (lastOf a.1)) :
    ∃ φ, readingHom hev φ = g := by
  choose v hv using hg
  refine exists_readingHom_of_values hev g v (fun k a m y f => ?_) hinj
  have h := congrArg (fun φ : P.obj (op (lastOf a.1)) ⊗ SSet.stdSimplex.obj k ⟶ M =>
    φ.app (op m) ((y, stdSimplex.objEquiv.symm f) :
      (P.obj (op (lastOf a.1))).obj (op m) × (SSet.stdSimplex.obj k).obj (op m))) (hv k a)
  exact h

section Families

/-- The compatible family of a map into the family of restrictions over the base. -/
def familyOfHom (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _) : Family (chainMap T) (D ⋙ opFunctor) :=
  Family.ofHom (opFunctor.map g ≫ opFunctorCompOpFunctorIso.hom.app _) (SSet.hom_ext fun n =>
      ConcreteCategory.hom_ext _ _ fun x => congrArg opObjEquiv (ConcreteCategory.congr_hom
        (NatTrans.congr_app hg n) (opObjEquiv x)))

/-- A map over the base is determined by its family. -/
theorem familyOfHom_injective {g g' : (nerve C).op ⊗ T ⟶ restrictionFamily D}
    (hg : g ≫ restrictionFamily.proj D = fst _ _) (hg' : g' ≫ restrictionFamily.proj D = fst _ _)
    (h : familyOfHom g hg = familyOfHom g' hg') : g = g' := by
  refine opEquivalence.fullyFaithfulFunctor.map_injective
    ((cancel_mono (opFunctorCompOpFunctorIso.hom.app
      (Export.relativeNerve (D ⋙ opFunctor)))).1 ?_)
  exact (Family.toHom_ofHom _ _).symm.trans ((congrArg Family.toHom h).trans
    (Family.toHom_ofHom _ _))

/-- Every compatible family comes from a map over the base. -/
theorem exists_familyOfHom_eq (φ : Family (chainMap T) (D ⋙ opFunctor)) :
    ∃ (g : (nerve C).op ⊗ T ⟶ restrictionFamily D) (hg : g ≫ restrictionFamily.proj D = fst _ _),
      familyOfHom g hg = φ := by
  refine ⟨opFunctorCompOpFunctorIso.inv.app ((nerve C).op ⊗ T) ≫ opFunctor.map φ.toHom, ?_, ?_⟩
  · rfl
  · exact φ.ofHom_toHom

include hev in
/-- The map out of the mapping simplex of a map into the family over the base. -/
def reading (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _) : firstVertexSimplex P ⊗ T ⟶ M :=
  readingHom hev (familyOfHom g hg)

/-- A map over the base is determined by its reading. -/
theorem reading_injective
    (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y)
    {g g' : (nerve C).op ⊗ T ⟶ restrictionFamily D}
    (hg : g ≫ restrictionFamily.proj D = fst _ _) (hg' : g' ≫ restrictionFamily.proj D = fst _ _)
    (h : reading hev g hg = reading hev g' hg') : g = g' :=
  familyOfHom_injective hg hg' (readingHom_injective hev hinj h)

/-- Maps out of the mapping simplex that are `ev` of values on the simplices of the base are
readings. -/
theorem exists_reading_eq
    (hinj : ∀ (J : C) (k : SimplexCategory) (x y : (D.obj J).obj (op k)),
      P.obj (op J) ◁ SSet.yonedaEquiv.symm x ≫ ev J =
        P.obj (op J) ◁ SSet.yonedaEquiv.symm y ≫ ev J → x = y)
    (ψ : firstVertexSimplex P ⊗ T ⟶ M)
    (hψ : ∀ (k : SimplexCategory) (a : ((nerve C).op ⊗ T).obj (op k)),
      ∃ x : (D.obj (lastOf a.1)).obj (op k),
        lift (cellInclusion a.1) (snd _ _ ≫ SSet.yonedaEquiv.symm a.2) ≫ ψ =
          P.obj (op (lastOf a.1)) ◁ SSet.yonedaEquiv.symm x ≫ ev (lastOf a.1)) :
    ∃ (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
      (hg : g ≫ restrictionFamily.proj D = fst _ _), reading hev g hg = ψ := by
  obtain ⟨φ, hφ⟩ := exists_readingHom_eq hev hinj ψ hψ
  obtain ⟨g, hg, rfl⟩ := exists_familyOfHom_eq φ
  exact ⟨g, hg, hφ⟩

/-- Readings commute with maps of parameters. -/
theorem reading_comp {T' : SSet.{u}} (u' : T' ⟶ T) (g : (nerve C).op ⊗ T ⟶ restrictionFamily D)
    (hg : g ≫ restrictionFamily.proj D = fst _ _)
    (hg' : ((nerve C).op ◁ u' ≫ g) ≫ restrictionFamily.proj D = fst _ _) :
    reading hev ((nerve C).op ◁ u' ≫ g) hg' = firstVertexSimplex P ◁ u' ≫ reading hev g hg :=
  rfl

/-- The value of a cone at a simplex of the parameters is the component at the first object. -/
theorem familyValue_cone {Q : SSet.{u}} (α : (Functor.const C).obj Q ⟶ D) (τ : T ⟶ Q)
    (hg : (lift (snd _ _ ≫ τ) (fst _ _) ≫ restrictionFamilyCone α) ≫ restrictionFamily.proj D =
      fst _ _) {k : SimplexCategory} (a : ((nerve C).op ⊗ T).obj (op k)) :
    familyValue (familyOfHom (lift (snd _ _ ≫ τ) (fst _ _) ≫ restrictionFamilyCone α) hg) a =
      (α.app (lastOf a.1)).app (op k) (τ.app (op k) a.2) := by
  refine (congrArg opObjEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app ((D ⋙ opFunctor).map_id _) (op k)) _)).trans ?_
  exact congrArg ((α.app (lastOf a.1)).app (op k))
    (Functor.map_id_apply (SSet.op Q) (op k) (opObjEquiv.symm (τ.app (op k) a.2)))

/-- **The reading of a cone** is the cone point along the map of the mapping simplex. -/
theorem reading_cone {Q Y : SSet.{u}} (α : (Functor.const C).obj Q ⟶ D) (τ : T ⟶ Q)
    (hg : (lift (snd _ _ ≫ τ) (fst _ _) ≫ restrictionFamilyCone α) ≫ restrictionFamily.proj D =
      fst _ _) (leg : ∀ J : C, P.obj (op J) ⟶ Y) (γ : Y ⊗ Q ⟶ M)
    (hγ : ∀ J, P.obj (op J) ◁ α.app J ≫ ev J = leg J ▷ Q ≫ γ)
    (h : firstVertexSimplex P ⟶ Y)
    (hh : ∀ (k : SimplexCategory) (e : (nerve C).op.obj (op k))
      (x : (P.obj (op (lastOf e))).obj (op k)),
      h.app (op k) (cellEquiv P k ⟨e, x⟩) = (leg (lastOf e)).app (op k) x) :
    reading hev (lift (snd _ _ ≫ τ) (fst _ _) ≫ restrictionFamilyCone α) hg =
      (h ⊗ₘ τ) ≫ γ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨z, t⟩ => ?_
  obtain ⟨k⟩ := n
  obtain ⟨⟨e, x⟩, rfl⟩ := (cellEquiv P k).surjective z
  refine (readingHom_app hev _ e x t).trans ?_
  refine (congrArg (fun v => (ev (lastOf e)).app (op k) (x, v))
    (familyValue_cone α τ hg ((e, t) : ((nerve C).op ⊗ T).obj (op k)))).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (hγ (lastOf e)) (op k))
    ((x, τ.app (op k) t) : (P.obj (op (lastOf e))).obj (op k) × Q.obj (op k))).trans ?_
  exact congrArg (fun y => γ.app (op k) (y, τ.app (op k) t)) (hh k e x).symm

end Families

end LanglandsSpectral

end
