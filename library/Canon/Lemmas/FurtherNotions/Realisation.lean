import Canon.Lemmas.FurtherNotions.InitialLifts
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar
import Canon.Lemmas.HigherCat.PartContraction

/-!
# The colimit of a simplicial Kan complex is its diagonal

Let `c` be a cocone under a simplicial object `Y` in Kan complexes. By the formula of Bousfield and
Kan the colimit of `Y` in the infinity-category of spaces consists of the chains of simplices with a
value at the first one. Both it and the diagonal of `Y` are weakly equivalent to such chains with a
simplex of the last one. So `c` is a colimit cocone when its map out of the diagonal is a weak
equivalence.

## Main definitions and results

* `FurtherNotions.Realisation.diagonalMap c`: the map out of the diagonal.
* `FurtherNotions.Realisation.isWeakEquivalence_labelledValues_iff`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite CoherentNerve InfinityCat HigherCat
  SatakeTheory.AnimatedEquivalence CobordismProgram.Bisimplicial CartesianMonoidalCategory
open Limits (Cocone)

noncomputable section

namespace FurtherNotions.Realisation

/-- The standard simplices, as a presheaf on the opposite of the simplex category. -/
abbrev simplices : SimplexCategoryᵒᵖᵒᵖ ⥤ SSet.{0} :=
  unopUnop _ ⋙ SSet.stdSimplex

/-- The point, as a presheaf on the opposite of the simplex category. -/
abbrev point : SimplexCategoryᵒᵖᵒᵖ ⥤ SSet.{0} :=
  (Functor.const _).obj (𝟙_ _)

/-- The simplices contract. -/
def contraction : simplices ⟶ (𝟭 SimplexCategoryᵒᵖ).op ⋙ point where
  app _ := toUnit _
  naturality _ _ _ := toUnit_unique _ _

/-- The map from each standard simplex to the point is a weak equivalence. -/
theorem isWeakEquivalence_contraction (p : SimplexCategoryᵒᵖᵒᵖ) :
    IsWeakEquivalence (contraction.app p) := by
  obtain ⟨⟨p⟩⟩ := p
  induction p using SimplexCategory.rec with | _ n
  have h : Limits.IsInitial (ULift.up 0 : ULift.{0} (Fin (n + 1))) :=
    .ofUniqueHom (fun i => homOfLE (Fin.zero_le i.down)) fun _ _ => Subsingleton.elim _ _
  exact ((contractsToPoint_nerve_of_isInitial h).of_retract _ _
    (SSet.stdSimplex.isoNerve n).hom_inv_id).isWeakEquivalence_toUnit

variable (S : SimplexCategoryᵒᵖ ⥤ Type)

/-- A simplex of the last simplex of a chain gives one of `S`. -/
def evaluation : coefficientBar simplices S ⟶ (Functor.const _).obj S where
  app n := sigmaDesc fun i => SSet.yonedaEquiv.symm
    (S.map (i.1.map (homOfLE (Fin.zero_le (Fin.last _)))) i.2)
  naturality n n' φ := by
    ext l ⟨⟨c, x⟩, θ⟩
    refine (Functor.map_comp_apply S (lastMap φ c) (SSet.stdSimplex.objEquiv θ).op _).trans
      (congrArg (S.map (SSet.stdSimplex.objEquiv θ).op) ?_)
    let b := (pullChain φ c).map (homOfLE (Fin.zero_le (Fin.last _)))
    refine ((Functor.map_comp_apply S b (lastMap φ c) _).symm.trans (Functor.map_comp_apply S
      (firstMap φ c) (b ≫ lastMap φ c) x).symm).trans (congrArg (fun f => S.map f x) ?_)
    exact (congrArg (firstMap φ c ≫ ·) (c.map_comp _ _).symm).trans (c.map_comp _ _).symm

/-- The nerve of a category with a terminal object contracts to a point. -/
theorem contractsToPoint_nerve_of_isTerminal {C : Type} [SmallCategory C] {z : C}
    (hz : Limits.IsTerminal z) : ContractsToPoint (nerve C) :=
  ⟨nervePointAt z, (homotopyClass_nerveMap_eq
    ({ app := fun c => hz.from c, naturality := fun _ _ _ => hz.hom_ext _ _ } :
      𝟭 C ⟶ (Functor.const C).obj z)).symm⟩

/-- The simplex of `S` that a simplex with a point gives. -/
abbrev value {l : SimplexCategoryᵒᵖ} (z : TwistedElement simplices S l) : S.obj l :=
  S.map (SSet.stdSimplex.objEquiv z.simplex).op z.coefficient

/-- Simplices with a point that are joined by a morphism give the same simplex of `S`. -/
theorem value_eq_of_hom {l : SimplexCategoryᵒᵖ} {z z' : TwistedElement simplices S l}
    (f : z ⟶ z') : value S z = value S z' := by
  refine (congrArg (fun θ => S.map (SSet.stdSimplex.objEquiv θ).op z.coefficient)
    f.map_simplex).symm.trans ?_
  exact (Functor.map_comp_apply S f.base (SSet.stdSimplex.objEquiv z'.simplex).op _).trans
    (congrArg (S.map _) f.map_coefficient)

/-- **The chains with a simplex of the last one are the simplices of `S`**, up to weak
equivalence. -/
theorem isWeakEquivalence_diag_evaluation : IsWeakEquivalence (diag.map (evaluation S)) := by
  refine isWeakEquivalence_diag_map_of_flip _ fun l => ?_
  refine (isWeakEquivalence_of_isIso (TwistedElement.chains simplices S l)).of_comp_left ?_
  refine isWeakEquivalence_of_contractsToPoint_fibres (I := S.obj l) _ fun y => ?_
  let P : ObjectProperty (TwistedElement simplices S l) := fun z => value S z = y
  let t : TwistedElement simplices S l := ⟨l, SSet.stdSimplex.objEquiv.symm (𝟙 _), y⟩
  have ht : P t := Functor.map_id_apply S l y
  have hT : Limits.IsTerminal (⟨t, ht⟩ : P.FullSubcategory) := by
    refine .ofUniqueHom (fun z => ObjectProperty.homMk ⟨(SSet.stdSimplex.objEquiv z.obj.simplex).op,
      SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv _)),
      z.property⟩) fun z g => ?_
    refine ObjectProperty.hom_ext _ (TwistedElement.hom_ext (Quiver.Hom.unop_inj ?_))
    exact (Category.id_comp _).symm.trans
      (congrArg SSet.stdSimplex.objEquiv g.hom.map_simplex)
  refine (contractsToPoint_nerve_of_isTerminal hT).of_retract
    { app := fun k => ↾fun c => P.lift (c.1 : ComposableArrows _ k.unop.len) fun i => ?_
      naturality := fun _ _ _ => rfl } (Subfunctor.lift (nerveMap P.ι) ?_) rfl
  · let c' : ComposableArrows (TwistedElement simplices S l) k.unop.len := c.1
    refine (value_eq_of_hom S (c'.map (homOfLE (Fin.le_last i)))).trans (Eq.trans ?_ c.2)
    exact congrArg (S.map (SSet.stdSimplex.objEquiv (c'.obj (Fin.last _)).simplex).op)
      (c'.map (homOfLE (Fin.zero_le (Fin.last _)))).map_coefficient.symm
  · rintro k _ ⟨c, rfl⟩
    let c' : ComposableArrows P.FullSubcategory k.unop.len := c
    refine Eq.trans ?_ (c'.obj (Fin.last _)).property
    exact congrArg (S.map (SSet.stdSimplex.objEquiv (c'.obj (Fin.last _)).obj.simplex).op)
      (c'.map (homOfLE (Fin.zero_le (Fin.last _)))).hom.map_coefficient

section Diagonal

open StrictColimit

/-- The bar construction of a presheaf, as a functor of the coefficients. -/
def barOf (P : SimplexCategoryᵒᵖᵒᵖ ⥤ SSet.{0}) : (SimplexCategoryᵒᵖ ⥤ Type) ⥤ SSet.{0} where
  obj S := diag.obj (coefficientBar P S)
  map β := diag.map (coefficientBarMap (𝟭 _) (𝟙 P) β)

variable {Y : SimplexCategoryᵒᵖ ⥤ Kan.{0}} (c : Cocone Y)

/-- The map out of the diagonal of a simplicial Kan complex that a cocone gives. -/
def diagonalMap : diag.obj (Y ⋙ ObjectProperty.ι _) ⟶ c.pt.obj where
  app d := (c.ι.app d).hom.app d
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun (z : (Y.obj d).obj.obj d) =>
    (NatTrans.naturality_apply (c.ι.app d').hom θ ((Y.map θ).hom.app d z)).trans
      (congrArg (fun f => c.pt.obj.map θ (f.hom.app d z)) (c.w θ))

/-- The chains with a simplex of the last one, with a value at the first one. -/
abbrev marked (Y : SimplexCategoryᵒᵖ ⥤ Kan.{0}) : SSet.{0} :=
  diag.obj (simplicesOf Y ⋙ barOf simplices)

/-- A constant bisimplicial set has the given simplicial set as diagonal. -/
def diagConst (S : SimplexCategoryᵒᵖ ⥤ Type) : diag.obj ((Functor.const _).obj S) ≅ S :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- The marked chains as elements of the diagonal. -/
def toDiagonal : marked Y ⟶ diag.obj (Y ⋙ ObjectProperty.ι _) :=
  diag.map (X := simplicesOf Y ⋙ barOf simplices) (Y := simplicesOf Y)
    { app := fun m => diag.map (evaluation ((simplicesOf Y).obj m)) ≫ (diagConst _).hom
      naturality := fun _ _ η => SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun w =>
        (congrArg _ (NatTrans.naturality_apply ((simplicesOf Y).map η) _ w.1.2).symm).trans
          (NatTrans.naturality_apply ((simplicesOf Y).map η) (SSet.stdSimplex.objEquiv w.2).op
            _).symm } ≫ (diagFlipIso _).hom

/-- The map from the marked chains to the diagonal is a weak equivalence. -/
theorem isWeakEquivalence_toDiagonal : IsWeakEquivalence (toDiagonal (Y := Y)) :=
  (isWeakEquivalence_diag_map _ fun m =>
    (isWeakEquivalence_diag_evaluation ((simplicesOf Y).obj m)).comp
      (isWeakEquivalence_of_isIso _)).comp (isWeakEquivalence_of_isIso _)

/-- The chains with a value at the first simplex are the elements of the formula of Bousfield and
Kan. -/
def ofPoint : diag.obj (simplicesOf Y ⋙ barOf point) ⟶
    shapeValues Y (labelledShape (coconeLabelling c)) where
  app d := ↾fun w => valueOver (labelledShape (coconeLabelling c)) w.1.1 w.1.2
  naturality d d' θ := ConcreteCategory.hom_ext _ _ fun w => by
    refine Eq.trans ?_ (map_valueOver (labelledShape (coconeLabelling c)) θ _ _ rfl).symm
    refine congrArg (valueOver (labelledShape (coconeLabelling c)) _) ?_
    exact congrArg (fun k => (Y.map k).hom.app d' _) (Category.comp_id (firstMap θ w.1.1)).symm

instance : IsIso (ofPoint c) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro d
  rw [isIso_iff_bijective]
  refine ⟨fun w w' h => ?_, fun w => ?_⟩
  · exact congrArg (fun u : (shapeValues Y _).obj d =>
      (⟨u.1.2, PUnit.unit⟩ : BarSimplex point ((simplicesOf Y).obj d) d.unop.len d)) h
  · obtain ⟨s, g, rfl⟩ := exists_eq_valueOver w
    exact ⟨⟨⟨s, g⟩, PUnit.unit⟩, rfl⟩

/-- The marked chains as elements of the formula of Bousfield and Kan. -/
def toValues : marked Y ⟶ shapeValues Y (labelledShape (coconeLabelling c)) :=
  diag.map (X := simplicesOf Y ⋙ barOf simplices) (Y := simplicesOf Y ⋙ barOf point)
    { app := fun m => diag.map (coefficientBarMap (𝟭 _) contraction (𝟙 ((simplicesOf Y).obj m)))
      naturality := fun _ _ _ => rfl } ≫ ofPoint c

/-- The map from the marked chains to the formula of Bousfield and Kan is a weak equivalence. -/
theorem isWeakEquivalence_toValues : IsWeakEquivalence (toValues c) :=
  (isWeakEquivalence_diag_map _ fun _ => isWeakEquivalence_diag_coefficientBarMap _
    isWeakEquivalence_contraction).comp (isWeakEquivalence_of_isIso _)

/-- On marked chains, the map out of the formula of Bousfield and Kan agrees with the map out of the
diagonal. -/
theorem toValues_comp :
    toValues c ≫ labelledValues (coconeLabelling c) = toDiagonal ≫ diagonalMap c :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun w => by
    let f := w.1.1.map (homOfLE (Fin.zero_le (Fin.last _)))
    let g := (SSet.stdSimplex.objEquiv w.2).op
    have h₁ := congrArg (fun k => k.hom.app d w.1.2) (c.w f)
    have h₂ := congrArg (fun k => k.hom.app d ((Y.map f).hom.app d w.1.2)) (c.w g)
    exact (h₂.trans h₁).symm

/-- **The map out of the formula of Bousfield and Kan is that out of the diagonal**, up to weak
equivalence. -/
theorem isWeakEquivalence_labelledValues_iff :
    IsWeakEquivalence (labelledValues (coconeLabelling c)) ↔
      IsWeakEquivalence (diagonalMap c) := by
  refine ⟨fun h => isWeakEquivalence_toDiagonal.of_comp_left ?_,
    fun h => (isWeakEquivalence_toValues c).of_comp_left ?_⟩
  · rw [← toValues_comp]
    exact (isWeakEquivalence_toValues c).comp h
  · rw [toValues_comp]
    exact isWeakEquivalence_toDiagonal.comp h

end Diagonal

end FurtherNotions.Realisation
