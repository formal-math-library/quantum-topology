import Canon.LanglandsStatement.StackLine.Operations

/-!
# Identity and composition of maps of gerbes of square roots

* `LanglandsStatement.exists_squareRootGerbeMap_id_iso`: the map of the identity is the identity.
* `LanglandsStatement.exists_squareRootGerbeMap_comp_iso`: the map of a composite is the composite
  of the maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k} {L : StackLine X}
  {L' : StackLine Y} {L'' : StackLine Z} (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
  (G : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) (e : StackLine.Iso L' (L.pullback F))
  (e' : StackLine.Iso L'' (L'.pullback G))

/-- A morphism of roots over an isomorphism of algebras is an isomorphism. -/
theorem SquareRootPoint.isIso_of_isIso_map {P Q : SquareRootPoint L} (m : P ⟶ Q)
    [IsIso (X.p.map m.point)] : IsIso m :=
  have := SquareRootPoint.isStronglyCocartesian m
  have : IsIso ((SquareRootPoint.base L).map m) := ‹IsIso (X.p.map m.point)›
  Functor.IsStronglyCocartesian.isIso_of_base_isIso (SquareRootPoint.base L)
    ((SquareRootPoint.base L).map m) m

theorem eqToHom_hom_eqToHom_hom {R S T : CommAlgCat.{u} k} (h : R = S) (h' : S = T) (r : R) :
    (eqToHom h').hom ((eqToHom h).hom r) = (eqToHom (h.trans h')).hom r := by
  subst h h'
  rfl

/-- The isomorphism with the inverse image along a composite. -/
def StackLine.Iso.comp : StackLine.Iso L'' (L.pullback (G.comp F)) where
  app a :=
    { toFun := fun x => e.app (G.obj a) (e'.app a x)
      invFun := fun y => (e'.app a).symm ((e.app (G.obj a)).symm y)
      map_add' := fun x y => (congrArg (e.app (G.obj a)) (map_add (e'.app a) x y)).trans
        (map_add (e.app (G.obj a)) _ _)
      map_smul' := fun r x => by
        refine (congrArg (e.app (G.obj a)) ((e'.app a).map_smul r x)).trans
          (((e.app (G.obj a)).map_smul _ _).trans ?_)
        exact congrArg (· • (show L.module (F.obj (G.obj a)) from e.app (G.obj a) (e'.app a x)))
          (eqToHom_hom_eqToHom_hom (G.w_obj a).symm (F.w_obj (G.obj a)).symm r)
      left_inv := fun x => (congrArg (e'.app a).symm ((e.app (G.obj a)).symm_apply_apply _)).trans
        ((e'.app a).symm_apply_apply x)
      right_inv := fun y => (congrArg (e.app (G.obj a)) ((e'.app a).apply_symm_apply _)).trans
        ((e.app (G.obj a)).apply_symm_apply y) }
  naturality φ x := (congrArg (e.app _) (e'.naturality φ x)).trans (e.naturality (G.map φ) _)

/-- The root of a composite, from the root in two steps. -/
def SquareRootPoint.compImage (P : SquareRootPoint L'') :
    (P.image G e').image F e ⟶ P.image (G.comp F) (e.comp F G e') where
  point := 𝟙 _
  root := AddMonoidHom.id P.root
  root_smul r x := by
    refine (congrArg (· • (show P.root from x)) ((eqToHom_hom_eqToHom_hom (F.w_obj (G.obj P.point))
      (G.w_obj P.point) r).trans (congrArg (eqToHom ((G.comp F).w_obj P.point)).hom ?_)))
    exact (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (X.p.map_id _)) r).symm
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square _ _ := L.map_id _ _

/-- A morphism of roots over the identity of a point is an isomorphism. -/
def SquareRootPoint.isoOfMap {P Q : SquareRootPoint L} (m : P ⟶ Q) (h : IsIso (X.p.map m.point)) :
    P ≅ Q :=
  have := SquareRootPoint.isIso_of_isIso_map m
  asIso m

/-- **The map of gerbes of a composite** is the composite of the maps, by the identity of the
roots. -/
theorem exists_squareRootGerbeMap_comp_iso :
    ∃ i : (squareRootGerbeMap G e').toFunctor ⋙ (squareRootGerbeMap F e).toFunctor ≅
        (squareRootGerbeMap (G.comp F) (e.comp F G e')).toFunctor,
      ∀ (P : SquareRootPoint L'') (x : P.root), (i.hom.app P).root x = x :=
  ⟨NatIso.ofComponents (fun P => SquareRootPoint.isoOfMap (SquareRootPoint.compImage F G e e' P)
      (inferInstanceAs (IsIso (X.p.map (𝟙 _))))) fun _ =>
        SquareRootPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl,
    fun _ _ => rfl⟩

variable (L) in
/-- A line is its inverse image along the identity. -/
def StackLine.Iso.ofId : StackLine.Iso L (L.pullback (BasedFunctor.id X.toBasedCategory)) where
  app a :=
    { toFun := fun x => x
      invFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => (transportModule_smul_self (L.module a) r x).symm }
  naturality _ _ := rfl

/-- A root, from its image along the identity. -/
def SquareRootPoint.idImage (P : SquareRootPoint L) :
    P.image (BasedFunctor.id X.toBasedCategory) (.ofId L) ⟶ P where
  point := 𝟙 _
  root := AddMonoidHom.id P.root
  root_smul r x := (transportModule_smul_self P.root r x).trans
    (congrArg (· • (show P.root from x))
      (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (X.p.map_id P.point)) r).symm)
  span_range_root := top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩
  map_square _ _ := L.map_id _ _

variable (L) in
/-- **The map of gerbes of the identity** is the identity, by the identity of the roots. -/
theorem exists_squareRootGerbeMap_id_iso :
    ∃ i : (squareRootGerbeMap (BasedFunctor.id X.toBasedCategory) (.ofId L)).toFunctor ≅
        𝟭 (SquareRootPoint L),
      ∀ (P : SquareRootPoint L) (x : P.root), (i.hom.app P).root x = x :=
  ⟨NatIso.ofComponents (fun P => SquareRootPoint.isoOfMap (SquareRootPoint.idImage P)
      (inferInstanceAs (IsIso (X.p.map (𝟙 _))))) fun _ =>
        SquareRootPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm) rfl,
    fun _ _ => rfl⟩

end LanglandsStatement

end
