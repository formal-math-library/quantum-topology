/-
Spaces of maps from the spectra may be computed on a free model.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Equivalent
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.TheoremA
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MapSpace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Numbering
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Restriction

/-!
# The spectra may be replaced by a free model

For a dominant braided functor `E ⥤ F` a free model of `Spec E` with the numbered points of `Spec F`
over it is weakly equivalent to the map `Spec F ⟶ Spec E`. The square of the two commutes only up to
the structure isomorphisms of the points, so both are compared with the projection to `Spec E` of
the groupoid of points of `Spec F` and of `Spec E` with an identification.

## Main results

* `FurtherProofs.MultifusionClassification.areEquivalent_hoPullback_mapSpace`: for a map `Br` of
  Kan complexes, the homotopy fibre product of the spaces of maps depends only on the weak homotopy
  type of the source.
* `FurtherProofs.MultifusionClassification.areEquivalent_hoPullback_model`: **the spectra may be
  replaced by a model.**
-/

universe u

open CategoryTheory MonoidalCategory HigherFusion TensorCat Simplicial Opposite HigherCat

namespace FurtherProofs.MultifusionClassification

/-- The maps from `X` to `B` with an extension to `X'` of the map to `W` depend only on the weak
homotopy type of `X ⟶ X'`. -/
theorem areEquivalent_hoPullback_mapSpace {X X' Y Y' B W : Superspace.{u}} [SSet.KanComplex B.X]
    [SSet.KanComplex W.X] {f : X ⟶ X'} {f' : Y ⟶ Y'} (g : X ⟶ Y) (g' : X' ⟶ Y')
    (hg : IsEquivariantWeakEquivalence g) (hg' : IsEquivariantWeakEquivalence g')
    (h : f ≫ g' = g ≫ f') (Br : B ⟶ W) :
    AreEquivalent (hoPullback (Superspace.mapSpacePost Y Br) (Superspace.mapSpacePre f' W))
      (hoPullback (Superspace.mapSpacePost X Br) (Superspace.mapSpacePre f W)) := by
  have := kanComplex_mapSpace X (Y := B)
  have := kanComplex_mapSpace X (Y := W)
  have := kanComplex_mapSpace X' (Y := W)
  have := kanComplex_mapSpace Y (Y := B)
  have := kanComplex_mapSpace Y (Y := W)
  have := kanComplex_mapSpace Y' (Y := W)
  have e : Superspace.mapSpacePre f' W ≫ Superspace.mapSpacePre g W =
      Superspace.mapSpacePre g' W ≫ Superspace.mapSpacePre f W := by
    have h' (c : SimplexCategoryᵒᵖ) (x : X.X.obj c) :
        g'.hom.app c (f.hom.app c x) = f'.hom.app c (g.hom.app c x) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg Mod.Hom.hom h) c) x
    ext n a
    refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
    ext p
    exact congrArg (fun q => a.1.app c b (p.1, q)) (h' c p.2).symm
  exact .of_map (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_mapSpacePre g hg B) (isWeakEquivalence_mapSpacePre g' hg' W)
    (isWeakEquivalence_mapSpacePre g hg W) rfl e)

/-! ### The mapping path groupoid -/

section Comma

variable {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] {L : A ⥤ B}

/-- Two lifts that map to a third one compatibly are isomorphic. -/
theorem exists_map_comp_eq {a a' a'' c : A} {b b' t : B} {p : L.obj a ⟶ b} {p' : L.obj a' ⟶ b'}
    {p'' : L.obj a'' ⟶ b'} {g : a ⟶ a'} {φ : b ⟶ b'} {x : a ⟶ c} {y : a'' ⟶ c} {s : L.obj c ⟶ t}
    {x' : b ⟶ t} {y' : b' ⟶ t} (hg : L.map g ≫ p' = p ≫ φ) (hx : L.map x ≫ s = p ≫ x')
    (hy : L.map y ≫ s = p'' ≫ y') (hφ : φ ≫ y' = x') : ∃ z : a' ⟶ a'', L.map z ≫ p'' = p' := by
  refine ⟨inv g ≫ x ≫ inv y, ?_⟩
  rw [← cancel_epi (L.map g), ← cancel_mono y', Category.assoc, Category.assoc, ← hy,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, Category.assoc,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, IsIso.hom_inv_id_assoc, hx, hg,
    Category.assoc, hφ]

/-- A lift of an object is a lift of every object to which that one maps. -/
theorem map_inv_comp {a c : A} {b t : B} {g : c ⟶ a} {p : L.obj a ⟶ b} {s : L.obj c ⟶ t}
    {y : b ⟶ t} (hg : L.map g ≫ p = s ≫ inv y) : L.map (Groupoid.inv g) ≫ s = p ≫ y := by
  rw [Groupoid.inv_eq_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, hg,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable (L) in
/-- The mapping path category of a functor of groupoids is a groupoid. -/
theorem isGroupoid_comma : IsGroupoid (Comma L (𝟭 B)) :=
  ⟨fun f => (Comma.isoMk (asIso f.left) (asIso f.right) f.w).isIso_hom⟩

/-- A morphism of the mapping path category of a faithful functor is determined by its right
component. -/
theorem comma_hom_ext [L.Faithful] {X Y : Comma L (𝟭 B)} {f g : X ⟶ Y} (h : f.right = g.right) :
    f = g := by
  refine Comma.hom_ext _ _ (L.map_injective ((cancel_mono Y.hom).1 ?_)) h
  rw [f.w, g.w, h]

variable (L) in
/-- The source of a functor in its mapping path category. -/
def toComma : A ⥤ Comma L (𝟭 B) where
  obj a := { left := a, right := L.obj a, hom := 𝟙 (L.obj a) }
  map f := { left := f, right := L.map f }

variable (L) in
/-- The mapping path category is weakly equivalent to the source. -/
theorem isWeakEquivalence_nerveMap_toComma : IsWeakEquivalence (nerveMap (toComma L)) := by
  refine isWeakEquivalence_of_homotopyInverse _ (nerveMap (Comma.fst L (𝟭 B))) rfl ?_
  refine homotopyClass_nerveMap_eq (F := Comma.fst L (𝟭 B) ⋙ toComma L) (G := 𝟭 _) ?_
  exact
    { app := fun X =>
        { left := 𝟙 _
          right := X.hom
          w := congrArg (· ≫ X.hom) (L.map_id X.left) }
      naturality := fun X Y f => Comma.hom_ext _ _
        ((Category.comp_id f.left).trans (Category.id_comp f.left).symm) f.w }

end Comma

/-! ### The points over a model -/

variable {k : Type u} [Field k] {E F : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] [Category.{u} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [SymmetricCategory F]

/-- A free model as a superspace over `Spec E`. -/
noncomputable def FreeModel.toSpec (P : FreeModel k E) :
    (liftedInvolution P.parity).superspace ⟶ spec k E :=
  superspaceMap.{u + 1, max 1 u} (lowered P.Obj ⋙ P.fiber) fun p => P.fiber_parity p.down

/-- A free model is weakly equivalent to `Spec E`. -/
theorem FreeModel.isEquivariantWeakEquivalence_toSpec (P : FreeModel k E) :
    IsEquivariantWeakEquivalence P.toSpec :=
  isEquivariantWeakEquivalence_superspaceMap.{u + 1, max 1 u} _ _ fun t => by
    have : (lowered P.Obj).Full := ⟨fun f => ⟨⟨f⟩, rfl⟩⟩
    have : (lowered P.Obj).Faithful := ⟨fun h => ULift.ext _ _ h⟩
    have : (lowered P.Obj).EssSurj := ⟨fun p => ⟨⟨p⟩, ⟨Iso.refl p⟩⟩⟩
    have : (lowered P.Obj).IsEquivalence := { }
    exact (P.contracts t).of_equivalence
      (CostructuredArrow.pre (lowered P.Obj) P.fiber t).asEquivalence.symm

variable {π : E ⥤ F} [π.Braided] [π.Additive] [π.Linear k]

variable (k π) in
/-- The parity of the points of `Spec F` and `Spec E` with an identification. -/
noncomputable def pathInvolution :
    IdInvolution (Comma (SuperFiberFunctor.restrict (k := k) π) (𝟭 (SuperFiberFunctor k E))) where
  app X :=
    { left := SuperFiberFunctor.parityAction.app X.left
      right := SuperFiberFunctor.parityAction.app X.right
      w := by
        rw [SuperFiberFunctor.restrict_parityAction]
        exact (SuperFiberFunctor.parityAction.naturality X.hom).symm }
  naturality f := Comma.hom_ext _ _ (SuperFiberFunctor.parityAction.naturality f.left)
    (SuperFiberFunctor.parityAction.naturality f.right)
  square X := Comma.hom_ext _ _ (SuperFiberFunctor.parityAction.square X.left)
    (SuperFiberFunctor.parityAction.square X.right)

variable (k π) in
/-- The projection of the identified points to `Spec E`. -/
noncomputable def pathSpecMap : (pathInvolution k π).superspace ⟶ spec k E :=
  IdInvolution.superspaceMap (Comma.snd _ _) fun _ => rfl

variable {P : FreeModel k E} (N : Numbering π P)

/-- A morphism of points has a component over `Spec F`. -/
theorem Numbering.exists_left {p q : P.Obj} (f : p ⟶ q) {i : Fin ((N.sheets.obj p).last + 1)}
    {j : Fin ((N.sheets.obj q).last + 1)} (h : Equiv.toFun (N.sheets.map f) i = j) :
    ∃ a : (N.point i).left ⟶ (N.point j).left,
      (SuperFiberFunctor.restrict π).map a ≫ (N.point j).hom =
        (N.point i).hom ≫ P.fiber.map f := by
  subst h
  obtain ⟨g⟩ := N.nonempty_map f i
  exact ⟨g.left, CostructuredArrow.w g⟩

variable [(SuperFiberFunctor.restrict (k := k) π).Faithful]

/-- The points over a model, as points of `Spec F` and of `Spec E` with an identification. -/
noncomputable def Numbering.points :
    ((lowered P.Obj ⋙ N.sheets) ⋙ Numbers.elements).Elements ⥤
      Comma (SuperFiberFunctor.restrict (k := k) π) (𝟭 (SuperFiberFunctor k E)) where
  obj x := { left := (N.point x.2).left, right := P.fiber.obj x.1.down, hom := (N.point x.2).hom }
  map f :=
    { left := (N.exists_left f.1.down f.2).choose
      right := P.fiber.map f.1.down
      w := (N.exists_left f.1.down f.2).choose_spec }
  map_id x := comma_hom_ext (P.fiber.map_id x.1.down)
  map_comp f g := comma_hom_ext (P.fiber.map_comp f.1.down g.1.down)

/-- The slices of the points are those of the model. -/
theorem Numbering.contracts_points
    (m : Comma (SuperFiberFunctor.restrict (k := k) π) (𝟭 (SuperFiberFunctor k E))) :
    Contracts (CostructuredArrow N.points m) := by
  let S : CostructuredArrow N.points m ⥤ CostructuredArrow P.fiber m.right :=
    { obj := fun X => CostructuredArrow.mk (Y := X.left.1.down) X.hom.right
      map := fun f => CostructuredArrow.homMk f.left.1.down (congrArg CommaMorphism.right
        (CostructuredArrow.w f)) }
  have : S.Faithful :=
    ⟨fun {X Y f g} h => CostructuredArrow.hom_ext _ _ (Subtype.ext (ULift.ext _ _
      (congrArg CommaMorphism.left h)))⟩
  have : S.Full := ⟨fun {X Y} f => by
    have h : Equiv.toFun (N.sheets.map f.left) X.left.2 = Y.left.2 := by
      obtain ⟨g, hg⟩ := N.exists_left f.left (i := X.left.2) rfl
      obtain ⟨z, hz⟩ := exists_map_comp_eq hg X.hom.w Y.hom.w (CostructuredArrow.w f)
      exact N.eq_of_hom (CostructuredArrow.homMk z hz)
    exact ⟨CostructuredArrow.homMk ⟨⟨f.left⟩, h⟩ (comma_hom_ext (CostructuredArrow.w f)), rfl⟩⟩
  have : S.EssSurj := ⟨fun Y => by
    obtain ⟨i, ⟨g⟩⟩ := N.exists_hom (CostructuredArrow.mk (m.hom ≫ inv Y.hom))
    let x : ((lowered P.Obj ⋙ N.sheets) ⋙ Numbers.elements).Elements := ⟨⟨Y.left⟩, i⟩
    let h : N.points.obj x ⟶ m :=
      { left := Groupoid.inv g.left
        right := Y.hom
        w := map_inv_comp (CostructuredArrow.w g) }
    exact ⟨CostructuredArrow.mk h, ⟨CostructuredArrow.isoMk (Iso.refl Y.left)
      ((congrArg (· ≫ Y.hom) (P.fiber.map_id Y.left)).trans (Category.id_comp Y.hom))⟩⟩⟩
  have : S.IsEquivalence := { }
  exact (P.contracts m.right).of_equivalence S.asEquivalence.symm

omit [(SuperFiberFunctor.restrict (k := k) π).Faithful] in
/-- **The spectra may be replaced by a model.** -/
theorem areEquivalent_hoPullback_model [IsMultifusion k F] (hπ : IsDominant π)
    {B W : Superspace.{u + 1}} [SSet.KanComplex B.X] [SSet.KanComplex W.X] (Br : B ⟶ W) :
    AreEquivalent
      (hoPullback (Superspace.mapSpacePost N.involution.superspace Br)
        (Superspace.mapSpacePre (coveringMap _ _ _ : N.involution.superspace ⟶ _) W))
      (hoPullback (Superspace.mapSpacePost (spec k F) Br)
        (Superspace.mapSpacePre (specMap π) W)) := by
  have := faithful_restrict k π hπ
  have := isGroupoid_comma (SuperFiberFunctor.restrict (k := k) π)
  have hN (x : ((lowered P.Obj ⋙ N.sheets) ⋙ Numbers.elements).Elements) :
      N.points.map (N.involution.app x) = (pathInvolution k π).app (N.points.obj x) :=
    comma_hom_ext (P.fiber_parity x.1.down)
  have hF (x : SuperFiberFunctor k F) :
      (toComma (SuperFiberFunctor.restrict π)).map (SuperFiberFunctor.parityAction.app x) =
        (pathInvolution k π).app ((toComma (SuperFiberFunctor.restrict π)).obj x) :=
    comma_hom_ext (SuperFiberFunctor.restrict_parityAction π x)
  refine (areEquivalent_hoPullback_mapSpace (f' := pathSpecMap k π)
    (superspaceMap.{u + 1, max 1 u} N.points hN) P.toSpec
    (isEquivariantWeakEquivalence_superspaceMap.{u + 1, max 1 u} _ _ N.contracts_points)
    P.isEquivariantWeakEquivalence_toSpec rfl Br).symm.trans ?_
  exact areEquivalent_hoPullback_mapSpace (f' := pathSpecMap k π) (IdInvolution.superspaceMap _ hF)
    (𝟙 _) (isWeakEquivalence_nerveMap_toComma _) (isWeakEquivalence_id _) rfl Br

end FurtherProofs.MultifusionClassification
