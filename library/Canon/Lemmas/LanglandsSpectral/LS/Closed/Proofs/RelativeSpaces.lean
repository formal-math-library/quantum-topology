import Canon.Lemmas.Export.Higher.PullbackMapInvariance
import Canon.Lemmas.LanglandsSpectral.LS.Closed.Proofs.MapOverGluing
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting

/-!
# Spaces of maps with a given restriction

Let shapes over `B`, each with a part mapped to a fixed `Q`, depend functorially on `J`.  For an
object under `Q` the maps over `B` out of the shapes that restrict on the parts to the given map
out of `Q` form spaces, functorial in both, and a map of such data gives maps of the spaces.

## Main definitions

* `LanglandsSpectral.relativeSpaces`, with `LanglandsSpectral.relativeSpacesMap`.

## Main results

* `LanglandsSpectral.isWeakEquivalence_relativeSpacesMap`.
-/

universe u v w

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
open CartesianMonoidalCategory HomotopicalAlgebra
open SSet (leftFibrations)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u + 1}}

/-- A map over `B`, as a point of the maps over `B`. -/
def overPoint {A V : Over B} (m : A ⟶ V) : Δ[0] ⟶ (mapsOver.obj V).obj (op A) :=
  mapOver.curry _ _ (fst _ _ ≫ m.left) (by rw [Category.assoc, Over.w])

/-- The point of a composite with a map of shapes. -/
theorem overPoint_precomp {A A' V : Over B} (g : A' ⟶ A) (m : A ⟶ V) :
    overPoint m ≫ (mapsOver.obj V).map g.op = overPoint (g ≫ m) := by
  refine mapOver.hom_ext _ _ ?_
  change A'.left ◁ (mapOver.curry A.hom V.hom _ _ ≫ mapOver.precomp g.left (Over.w g) V.hom) ≫ _ =
    A'.left ◁ mapOver.curry A'.hom V.hom _ _ ≫ _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
    mapOver.whiskerLeft_curry_ev, whiskerRight_fst_assoc, Over.comp_left]

/-- The point of a composite with a map of targets. -/
theorem overPoint_postcomp {A V V' : Over B} (m : A ⟶ V) (r : V ⟶ V') :
    overPoint m ≫ (mapsOver.map r).app (op A) = overPoint (m ≫ r) := by
  refine mapOver.hom_ext _ _ ?_
  change A.left ◁ (mapOver.curry A.hom V.hom _ _ ≫ mapOver.postcomp A.hom r.left (Over.w r)) ≫ _ =
    A.left ◁ mapOver.curry A.hom V'.hom _ _ ≫ _
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
    ← Category.assoc, mapOver.whiskerLeft_curry_ev, mapOver.whiskerLeft_curry_ev,
    Over.comp_left, Category.assoc]

/-- A composite of maps of pullbacks is the map of the composites. -/
theorem pullbackMap_eq_comp {C : Type*} [Category* C] [HasPullbacks C]
    {X Y S X₁ Y₁ S₁ X' Y' S' : C} {f : X ⟶ S} {g : Y ⟶ S} {f₁ : X₁ ⟶ S₁} {g₁ : Y₁ ⟶ S₁}
    {f' : X' ⟶ S'} {g' : Y' ⟶ S'} {a₁ b₁ c₁ h₁ k₁} {a₂ b₂ c₂ h₂ k₂} {a b c h k}
    (ha : a = a₁ ≫ a₂) (hb : b = b₁ ≫ b₂) :
    pullback.map f g f' g' a b c h k =
      pullback.map f g f₁ g₁ a₁ b₁ c₁ h₁ k₁ ≫ pullback.map f₁ g₁ f' g' a₂ b₂ c₂ h₂ k₂ := by
  subst ha hb
  apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.lift_fst_assoc,
      pullback.lift_snd_assoc]

variable {J : Type w} [Category.{v} J] {Cyl End : J ⥤ Over B} (ι : End ⟶ Cyl) {Q : Over B}
  (q : End ⟶ (Functor.const J).obj Q)

/-- **The maps out of the shapes with the given restriction to the parts.** -/
def relativeSpaces : Under Q ⥤ Jᵒᵖ ⥤ SSet.{u + 1} where
  obj Z :=
    { obj := fun j => pullback ((mapsOver.obj Z.right).map (ι.app j.unop).op)
        (overPoint (q.app j.unop ≫ Z.hom))
      map := fun {i j} m => pullback.map _ _ _ _ ((mapsOver.obj Z.right).map (Cyl.map m.unop).op)
        (𝟙 _) ((mapsOver.obj Z.right).map (End.map m.unop).op)
        (by rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, ι.naturality])
        (by rw [Category.id_comp, overPoint_precomp, ← Category.assoc, q.naturality,
          Functor.const_obj_map]; exact congrArg (overPoint <| · ≫ _) (Category.comp_id _))
      map_id := fun j => by
        apply pullback.hom_ext <;> simp [pullback.map]
      map_comp := fun m m' => pullbackMap_eq_comp
        (by rw [unop_comp, Cyl.map_comp, op_comp, Functor.map_comp]) (Category.comp_id _).symm }
  map {Z Z'} r :=
    { app := fun j => pullback.map _ _ _ _ ((mapsOver.map r.right).app _) (𝟙 _)
        ((mapsOver.map r.right).app _) ((mapsOver.map r.right).naturality _)
        (by
          rw [Category.id_comp, overPoint_postcomp, Category.assoc]
          exact congrArg (fun m => overPoint (_ ≫ m)) (Under.w r))
      naturality := fun {i j} m => by
        apply pullback.hom_ext
        · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
            NatTrans.naturality]
        · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc] }
  map_id Z := by
    ext j : 2
    apply pullback.hom_ext <;> simp [pullback.map]
  map_comp r r' := by
    ext j : 2
    apply pullback.hom_ext
    · simp only [NatTrans.comp_app, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        Under.comp_right, Functor.map_comp]
    · simp only [NatTrans.comp_app, Category.assoc, pullback.lift_snd, Category.comp_id]

/-- The map out of the shape of a point of the spaces. -/
abbrev relativeSpaces.fst (Z : Under Q) (j : Jᵒᵖ) :
    ((relativeSpaces ι q).obj Z).obj j ⟶ (mapsOver.obj Z.right).obj (op (Cyl.obj j.unop)) :=
  pullback.fst _ _

/-- A map to the spaces is given by its maps out of the shapes. -/
theorem relativeSpaces.hom_ext {Z : Under Q} {j : Jᵒᵖ} {K : SSet.{u + 1}}
    {f g : K ⟶ ((relativeSpaces ι q).obj Z).obj j}
    (h : f ≫ relativeSpaces.fst ι q Z j = g ≫ relativeSpaces.fst ι q Z j) : f = g :=
  pullback.hom_ext h (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The maps along maps of shapes. -/
@[reassoc]
theorem relativeSpaces.map_fst (Z : Under Q) {i j : Jᵒᵖ} (m : i ⟶ j) :
    ((relativeSpaces ι q).obj Z).map m ≫ relativeSpaces.fst ι q Z j =
      relativeSpaces.fst ι q Z i ≫ (mapsOver.obj Z.right).map (Cyl.map m.unop).op :=
  pullback.lift_fst _ _ _

/-- The maps along maps of targets. -/
@[reassoc]
theorem relativeSpaces.map_app_fst {Z Z' : Under Q} (r : Z ⟶ Z') (j : Jᵒᵖ) :
    ((relativeSpaces ι q).map r).app j ≫ relativeSpaces.fst ι q Z' j =
      relativeSpaces.fst ι q Z j ≫ (mapsOver.map r.right).app (op (Cyl.obj j.unop)) :=
  pullback.lift_fst _ _ _

variable {Cyl' End' : J ⥤ Over B} {ι' : End' ⟶ Cyl'} {Q' : Over B}
  {q' : End' ⟶ (Functor.const J).obj Q'} (αC : Cyl' ⟶ Cyl) (αE : End' ⟶ End) (κ : Q' ⟶ Q)
  (hι : ι' ≫ αC = αE ≫ ι) (hq : αE ≫ q = q' ≫ (Functor.const J).map κ)

/-- A map of data gives maps of the spaces at one object and shape. -/
def relativeSpacesApp (Z : Under Q) (j : Jᵒᵖ) :
    ((relativeSpaces ι q).obj Z).obj j ⟶
      ((relativeSpaces ι' q').obj ((Under.map κ).obj Z)).obj j :=
  pullback.map _ _ _ _ ((mapsOver.obj Z.right).map (αC.app j.unop).op) (𝟙 _)
    ((mapsOver.obj Z.right).map (αE.app j.unop).op)
    (by
      erw [← Functor.map_comp, ← Functor.map_comp]
      rw [← op_comp, ← op_comp, ← NatTrans.comp_app, ← NatTrans.comp_app, hι])
    (by
      refine (overPoint_precomp _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      refine congrArg overPoint ?_
      rw [← Category.assoc, ← NatTrans.comp_app, hq]
      exact Category.assoc _ _ _)

include hι hq in
/-- Its map out of the shapes. -/
@[reassoc]
theorem relativeSpacesApp_fst (Z : Under Q) (j : Jᵒᵖ) :
    relativeSpacesApp ι q αC αE κ hι hq Z j ≫
        relativeSpaces.fst ι' q' ((Under.map κ).obj Z) j =
      relativeSpaces.fst ι q Z j ≫ (mapsOver.obj Z.right).map (αC.app j.unop).op :=
  pullback.lift_fst _ _ _

include αC in
/-- The maps of shapes commute with restriction. -/
theorem mapsOver_map_naturality (V : Over B) {i j : Jᵒᵖ} (m : i ⟶ j) :
    (mapsOver.obj V).map (Cyl.map m.unop).op ≫ (mapsOver.obj V).map (αC.app j.unop).op =
      (mapsOver.obj V).map (αC.app i.unop).op ≫ (mapsOver.obj V).map (Cyl'.map m.unop).op := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, αC.naturality]

/-- A map of data gives maps of the spaces. -/
def relativeSpacesMap : relativeSpaces ι q ⟶ Under.map κ ⋙ relativeSpaces ι' q' where
  app Z :=
    { app := relativeSpacesApp ι q αC αE κ hι hq Z
      naturality := fun {i j} m => relativeSpaces.hom_ext ι' q' (by
        refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
        refine (congrArg (_ ≫ ·) (relativeSpacesApp_fst ι q αC αE κ hι hq Z j)).trans ?_
        refine (relativeSpaces.map_fst_assoc ι q Z m _).trans ?_
        refine Eq.trans ?_ (congrArg (_ ≫ ·)
          (relativeSpaces.map_fst ι' q' ((Under.map κ).obj Z) m)).symm
        refine Eq.trans ?_ (relativeSpacesApp_fst_assoc ι q αC αE κ hι hq Z i _).symm
        refine Eq.trans (congrArg (relativeSpaces.fst ι q Z i ≫ ·) ?_) (Category.assoc _ _ _).symm
        exact mapsOver_map_naturality αC Z.right m) }
  naturality {Z Z'} r := NatTrans.ext (funext fun j => relativeSpaces.hom_ext ι' q' (by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (_ ≫ ·) (relativeSpacesApp_fst ι q αC αE κ hι hq Z' j)).trans ?_
    refine (relativeSpaces.map_app_fst_assoc ι q r j _).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·)
      (relativeSpaces.map_app_fst ι' q' ((Under.map κ).map r) j)).symm
    refine Eq.trans ?_ (relativeSpacesApp_fst_assoc ι q αC αE κ hι hq Z j _).symm
    exact (congrArg (relativeSpaces.fst ι q Z j ≫ ·)
      ((mapsOver.map r.right).naturality (αC.app j.unop).op).symm).trans
        (Category.assoc _ _ _).symm))

include hι hq in
/-- **The maps are weak equivalences** when restriction along the maps of shapes and of parts is
one. -/
theorem isWeakEquivalence_relativeSpacesMap {Z : Under Q} (hZ : leftFibrations Z.right.hom)
    {j : Jᵒᵖ} [Mono (ι.app j.unop).left] [Mono (ι'.app j.unop).left]
    (hC : HigherCat.IsWeakEquivalence ((mapsOver.obj Z.right).map (αC.app j.unop).op))
    (hE : HigherCat.IsWeakEquivalence ((mapsOver.obj Z.right).map (αE.app j.unop).op)) :
    HigherCat.IsWeakEquivalence
      (((relativeSpacesMap ι q (ι' := ι') (q' := q') αC αE κ hι hq).app Z).app j) := by
  have : SSet.KanComplex ((mapsOver.obj Z.right).obj (op (Cyl.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have : SSet.KanComplex ((mapsOver.obj Z.right).obj (op (End.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have : SSet.KanComplex ((mapsOver.obj Z.right).obj (op (Cyl'.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have : SSet.KanComplex ((mapsOver.obj ((Under.map κ).obj Z).right).obj (op (Cyl'.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have : SSet.KanComplex ((mapsOver.obj Z.right).obj (op (End'.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have : SSet.KanComplex ((mapsOver.obj ((Under.map κ).obj Z).right).obj (op (End'.obj j.unop))) :=
    hZ.kanComplex_mapOver _
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have : Fibration ((mapsOver.obj Z.right).map (ι.app j.unop).op) :=
    hZ.fibration_precomp (ι.app j.unop).left (Over.w _)
  have : Fibration ((mapsOver.obj ((Under.map κ).obj Z).right).map (ι'.app j.unop).op) :=
    hZ.fibration_precomp (ι'.app j.unop).left (Over.w _)
  change HigherCat.IsWeakEquivalence (relativeSpacesApp ι q αC αE κ hι hq Z j)
  rw [relativeSpacesApp]
  exact @Export.isWeakEquivalence_pullback_map _ _ _ _ _ _ ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› _ _ _ _ ‹_› this
    _ _ _ hC (HigherCat.isWeakEquivalence_id _) hE _ _

/-- The spaces are Kan complexes. -/
theorem kanComplex_relativeSpaces {Z : Under Q} (hZ : leftFibrations Z.right.hom) (j : Jᵒᵖ)
    [Mono (ι.app j.unop).left] : SSet.KanComplex (((relativeSpaces ι q).obj Z).obj j) := by
  have : Fibration ((mapsOver.obj Z.right).map (ι.app j.unop).op) :=
    hZ.fibration_precomp (ι.app j.unop).left (Over.w _)
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have : Fibration (pullback.snd ((mapsOver.obj Z.right).map (ι.app j.unop).op)
      (overPoint (q.app j.unop ≫ Z.hom))) :=
    HigherCat.fibration_of_isPullback (IsPullback.of_hasPullback _ _)
  exact (isFibrant_of_fibration (pullback.snd ((mapsOver.obj Z.right).map (ι.app j.unop).op)
    (overPoint (q.app j.unop ≫ Z.hom))) :)

end LanglandsSpectral

end
