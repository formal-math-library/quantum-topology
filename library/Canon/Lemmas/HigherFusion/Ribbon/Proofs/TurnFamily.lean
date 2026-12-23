import Canon.HigherFusion.Ribbon.Proofs.TurnSplit
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridTransform
import Canon.Lemmas.HigherFusion.Ribbon.Proofs.GapFamilies

/-!
# The paths of the turn and the double braiding

Let `σ` be a section over a framed picture `X` with values in the grids of a braided category.  On a
cell with one gap the frames can be turned once along a path, which joins the value of `σ` to its
value at the turned element.  These paths do not fit together to a morphism from `σ` to the turned
section: where unit squares are merged they differ by the double braiding.  So here they go to the
turned section with the identity functor and the double braiding applied to its values.

## Main definitions

* `HigherFusion.mappedValues F`: the values on cells along a braided functor.
* `HigherFusion.doubleValues E`: those along the identity functor with the double braiding.
* `HigherFusion.turnFamily σ`: the paths of the turn, as a family on the cells with one gap.

## Main results

* `HigherFusion.exists_twistHom`: a twist is a morphism to the values with the double braiding.
* `HigherFusion.turnFamily_naturality`: the paths are natural in the section.
* `HigherFusion.extends_turnFamily_precomp_iff`: they are natural in the framed picture.
* `HigherFusion.exists_turnFamily_postcomp`: braided functors carry them to paths of the turn.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

namespace PseudoSection

universe w v u

variable {D : Type} [SmallCategory D] {P Q : D ⥤ Type w} {K K' : D ⥤ Cat.{v, u}}

/-- Restrictions commute with maps of the diagrams of values. -/
def postcompPrecomp (α : Q ⟶ P) (η : K ⟶ K') (φ : PseudoSection P K) :
    (postcomp η).obj ((precomp α).obj φ) ⟶ (precomp α).obj ((postcomp η).obj φ) where
  app {d} x := 𝟙 ((η.app d).toFunctor.obj (φ.obj (α.app d x)))
  naturality {d d'} f x := by
    refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ _)
      ((K'.map f).toFunctor.map_id _)).trans (Category.id_comp _)).symm)
    simp only [precomp, postcomp, pushObj_iso, Functor.mapIso_trans, Iso.trans_hom,
      Functor.mapIso_hom, eqToIso.hom, eqToHom_map]
    exact (Category.assoc _ _ _).symm

end PseudoSection

open PseudoSection

variable {E E' : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]
  [SmallCategory E'] [MonoidalCategory E'] [BraidedCategory E']
  {P : BoxCellᵒᵖ ⥤ Type} {φ ψ φ' ψ' : PseudoSection P (cellGroupoids E)} {e : BoxCell}

/-- Extensions are carried along morphisms of sections. -/
theorem GapFamily.Extends.of_homs {C : GapFamily φ ψ} {C' : GapFamily φ' ψ'} (a : φ ⟶ φ')
    (b : ψ' ⟶ ψ) (h : ∀ ⦃c : BoxCell⦄ (hc : HasOneGap c) (y : P.obj (op c)),
      C.app hc y = Hom.app a y ≫ C'.app hc y ≫ Hom.app b y) {x : P.obj (op e)}
    {T : φ'.obj x ⟶ ψ'.obj x} (hT : C'.Extends T) :
    C.Extends (Hom.app a x ≫ T ≫ Hom.app b x) := fun c hc u => by
  rw [carry_comp_hom (ψ := φ'), carry_comp_hom (ψ := ψ'), PseudoSection.carry_app,
    PseudoSection.carry_app, hT hc u, h]

/-- The values on cells along a braided functor. -/
abbrev mappedValues (F : E ⥤ E') [F.Braided] : cellGroupoids E ⟶ cellGroupoids E' :=
  Functor.whiskerLeft BoxCell.toIndex.op (gridDiagramMap F)

variable (E) in
/-- The values on cells along the identity functor with the double braiding. -/
abbrev doubleValues : cellGroupoids E ⟶ cellGroupoids E :=
  mappedValues (TensorCat.doubleBraiding E)

/-- The isomorphisms of a section with values along a braided functor. -/
theorem postcomp_gridDiagramMap_iso (F : E ⥤ E') [F.Braided] {d d' : BoxCellᵒᵖ} (f : d ⟶ d')
    (y : P.obj d) :
    (((postcomp (mappedValues F)).obj φ).iso f y).hom =
      ((gridDiagramMap F).app (BoxCell.toIndex.op.obj d')).toFunctor.map (φ.iso f y).hom :=
  Category.id_comp _

/-- The morphism to the double braiding at an element is carried to that at its restriction along
operators that are the identity on the indices of the first two directions. -/
theorem carry_toDouble {c c' : BoxCell} (hc : HasOneGap c) (hc' : HasOneGap c') (v : c' ⟶ c)
    (hv : ∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j) (y : P.obj (op c)) :
    φ.carry ((postcomp (doubleValues E)).obj φ) v.op
        (gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c)) (φ.obj y)) =
      gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c')) (φ.obj (P.map v.op y)) := by
  refine (Iso.inv_comp_eq (φ.iso v.op y)).2 ?_
  rw [postcomp_gridDiagramMap_iso]
  exact (congrArg (fun f => f ≫ _) (gridDiagram.map_toDouble (BoxCell.toIndex.map v).op
    (exists_unit_of_index v hc hc' hv 0 (by decide))
      (exists_unit_of_index v hc hc' hv 1 (by decide)) (φ.obj y))).trans
        (gridDiagram.toDouble_naturality (k := op (BoxCell.toIndex.obj c'))
          (φ.iso v.op y).hom).symm

/-- The path of the turn at an element is carried to that at its restriction. -/
theorem GapTurning.carry_elementPath (T : GapTurning P)
    {M : (Fin 3 → SimplexCategory)ᵒᵖ ⥤ Cat.{0, 0}} (φ : PseudoSection P (indexed M))
    {c c' : BoxCell} (hc : HasOneGap c) (hc' : HasOneGap c') (v : c' ⟶ c)
    (hv : ∀ i : Fin 3, i ≠ 2 → ∀ j, (v.1.2 i j : ℕ) = j) (y : P.obj (op c)) :
    φ.carry ((precomp T.shift).obj φ) v.op (T.elementPath φ hc y).hom =
      (T.elementPath φ hc' (P.map v.op y)).hom :=
  (Iso.inv_comp_eq (φ.iso v.op y)).2 (Conjugate.eq (Conjugate.trans
    ((Conjugate.refl _).comp (Conjugate.comp_eqToHom _
      (congrArg φ.obj (NatTrans.naturality_apply T.shift v.op y).symm)))
        (T.elementPath_map φ v hc hc' hv y)))

/-- A twist is a morphism from every section to the one with the double braiding, with the twist as
its values on all rectangles. -/
theorem exists_twistHom {θ : 𝟭 E ≅ 𝟭 E} (hθ : TensorCat.IsTwist θ)
    (φ : PseudoSection P (cellGroupoids E)) :
    ∃ m : φ ⟶ (postcomp (doubleValues E)).obj φ, ∀ {c : BoxCell} (y : P.obj (op c)) r s t,
      (gridDiagram.gap (k := op (BoxCell.toIndex.obj c)) r s t).map (Hom.app m y) =
        θ.hom.app ((gridDiagram.gap (k := op (BoxCell.toIndex.obj c)) r s t).obj (φ.obj y)) := by
  choose m hm using fun (c : BoxCell) (z : (gridDiagram E).obj (op (BoxCell.toIndex.obj c))) =>
    gridDiagram.exists_hom_twist hθ z
  refine ⟨{ app := fun {d} y => m d.unop (φ.obj y), naturality := fun {d d'} f y => ?_ },
    fun {c} y r s t => hm c (φ.obj y) t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)⟩
  rw [postcomp_gridDiagramMap_iso]
  exact gridDiagram.comp_eq_map_comp θ (BoxCell.toIndex.op.map f) (hm _ _) (hm _ _) (φ.iso f y).hom

/-- Values along a braided functor with the double braiding before or after it. -/
theorem exists_doubleHom (F : E ⥤ E') [F.Braided] (φ : PseudoSection P (cellGroupoids E)) :
    ∃ m : (postcomp (mappedValues F)).obj
          ((postcomp (doubleValues E)).obj φ) ⟶
        (postcomp (doubleValues E')).obj
          ((postcomp (mappedValues F)).obj φ),
      ∀ {c : BoxCell} (y : P.obj (op c)) r s t,
        (gridDiagram.gap (k := op (BoxCell.toIndex.obj c)) r s t).map (Hom.app m y) =
          𝟙 (F.obj ((gridDiagram.gap (k := op (BoxCell.toIndex.obj c)) r s t).obj (φ.obj y))) := by
  choose m hm using fun (c : BoxCell) (z : (gridDiagram E).obj (op (BoxCell.toIndex.obj c))) =>
    gridDiagram.exists_hom_doubleBraiding_map F z
  refine ⟨{ app := fun {d} y => m d.unop (φ.obj y), naturality := fun {d d'} f y => ?_ },
    fun {c} y r s t => hm c (φ.obj y) t (Fin.castSucc_le_succ r) (Fin.castSucc_le_succ s)⟩
  rw [postcomp_gridDiagramMap_iso, postcomp_gridDiagramMap_iso, postcomp_gridDiagramMap_iso,
    postcomp_gridDiagramMap_iso]
  exact gridDiagram.map_comp_eq_map_comp F (BoxCell.toIndex.op.map f) (hm _ _) (hm _ _)
    (φ.iso f y).hom

/-- The inverse of an isomorphism on the unit squares, then a morphism with its values, is the
identity there. -/
theorem gapTwist_symm_comp (θ : 𝟭 E ≅ 𝟭 E) {k : (Fin 3 → SimplexCategory)ᵒᵖ}
    {z : ((gridDiagram E).obj k : Cat)}
    {m : z ⟶ ((gridDiagramMap (TensorCat.doubleBraiding E)).app k).toFunctor.obj z}
    (hm : ∀ r s t, (gridDiagram.gap r s t).map m = θ.hom.app ((gridDiagram.gap r s t).obj z)) :
    gridDiagram.gapTwist θ.symm z ≫ m = gridDiagram.toDouble z :=
  gridDiagram.hom_ext_gap fun r s t => by
    rw [Functor.map_comp, gridDiagram.map_gap_gapTwist, hm, gridDiagram.map_gap_toDouble]
    exact θ.inv_hom_id_app _

variable {X : FramedPictureCell} (σ : PseudoSection (framedSet X) (cellGroupoids E))

/-- **The paths of the turn on the cells with one gap**, to the values at the turned frames with the
double braiding. -/
def turnFamily : GapFamily σ
    ((postcomp (doubleValues E)).obj ((precomp (turnShift X)).obj σ)) where
  app {c} hc y := ((framedTurning X).elementPath (M := gridDiagram E) σ hc y).hom ≫
    gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c)) (σ.obj ((turnShift X).app (op c) y))
  carry_app hc hc' v hv y := (carry_comp_hom (ψ := (precomp (turnShift X)).obj σ) v.op _ _).trans
    (congrArg₂ (fun f g => f ≫ g)
      ((framedTurning X).carry_elementPath (M := gridDiagram E) σ hc hc' v hv y)
        (carry_toDouble (φ := (precomp (turnShift X)).obj σ) hc hc' v hv y))

variable {σ}

/-- The paths of the turn are natural in the section. -/
theorem turnFamily_naturality {τ : PseudoSection (framedSet X) (cellGroupoids E)} (β : σ ⟶ τ)
    {c : BoxCell} (hc : HasOneGap c) (y : (framedSet X).obj (op c)) :
    (turnFamily σ).app hc y ≫
        Hom.app ((postcomp (doubleValues E)).map ((precomp (turnShift X)).map β)) y =
      Hom.app β y ≫ (turnFamily τ).app hc y := by
  refine (Category.assoc _ _ _).trans ((congrArg (fun f => _ ≫ f)
    (gridDiagram.toDouble_naturality (k := op (BoxCell.toIndex.obj c))
      (Hom.app β ((turnShift X).app (op c) y))).symm).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ _)
    ((framedTurning X).elementPath_naturality (M := gridDiagram E) β hc y)).trans
      (Category.assoc _ _ _))

/-- In a restriction along a framed picture the morphisms that agree with the paths of the turn are
those at the images. -/
theorem extends_turnFamily_precomp_iff {Y : FramedPictureCell} (g : Y ⟶ X)
    {y : (framedSet Y).obj (op e)} {T T'} (hT : Conjugate T' T) :
    (turnFamily ((precomp (framedMap g)).obj σ)).Extends (x := y) T' ↔
      (turnFamily σ).Extends (x := (framedMap g).app (op e) y) T := by
  have key : ∀ ⦃c : BoxCell⦄ (hc : c.cell.len = ![1, 1, 0]) (u : c ⟶ e),
      _ = (turnFamily ((precomp (framedMap g)).obj σ)).app (hasOneGap_of_len hc)
        ((framedSet Y).map u.op y) ↔ _ = (turnFamily σ).app (hasOneGap_of_len hc)
          ((framedSet X).map u.op ((framedMap g).app (op e) y)) := fun c hc u => by
    have hp {P Q : BoxCellᵒᵖ ⥤ Type} (α : Q ⟶ P) (φ : PseudoSection P (cellGroupoids E)) :=
      precomp_iso_conjugate (M := gridDiagram E) α φ u.op
    refine Conjugate.eq_iff (carry_conjugate u.op (hp _ _ _) ?_ hT) ?_
    · rw [postcomp_gridDiagramMap_iso, postcomp_gridDiagramMap_iso]
      exact Conjugate.map _ ((hp _ _ _).trans ((hp _ _ _).trans ((Conjugate.of_eq_congr
        (fun z => (σ.iso u.op z).hom) (framedMap_turnShift g y)).trans (hp _ _ _).symm)))
    · refine Conjugate.trans ?_ ((turnFamily σ).app_congr _ (framedMap_naturality g u y))
      exact ((framedTurning X).elementPath_precomp σ (framedTurning Y) (framedMap g)
        (fun _ z => framedMap_turnShift g z)
        (fun _ _ _ _ => ULift.ext _ _ (congrArg Quiver.Hom.op (Category.assoc _ _ _))) _ _).comp
          (Conjugate.of_eq_congr (fun z => gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c))
            (σ.obj z)) (framedMap_turnShift g _))
  exact ⟨fun h c hc u => (key hc u).1 (h hc u), fun h c hc u => (key hc u).2 (h hc u)⟩

variable (σ) in
/-- A braided functor carries the paths of the turn to those of the pushed section. -/
theorem exists_turnFamily_postcomp (F : E ⥤ E') [F.Braided] :
    ∃ m : (postcomp (mappedValues F)).obj
        ((postcomp (doubleValues E)).obj ((precomp (turnShift X)).obj σ)) ⟶
          (postcomp (doubleValues E')).obj
            ((precomp (turnShift X)).obj ((postcomp (mappedValues F)).obj σ)),
      ∀ {c : BoxCell} (hc : HasOneGap c) (y : (framedSet X).obj (op c)),
        (turnFamily ((postcomp (mappedValues F)).obj σ)).app hc y =
          ((mappedValues F).app (op c)).toFunctor.map ((turnFamily σ).app hc y) ≫ Hom.app m y := by
  obtain ⟨m, hm⟩ := exists_doubleHom F ((precomp (turnShift X)).obj σ)
  refine ⟨m ≫ (postcomp (doubleValues E')).map (postcompPrecomp _ _ σ), fun {c} hc y => ?_⟩
  let z := σ.obj ((turnShift X).app (op c) y)
  have h : gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c))
        (((mappedValues F).app (op c)).toFunctor.obj z) =
      ((mappedValues F).app (op c)).toFunctor.map
        (gridDiagram.toDouble (k := op (BoxCell.toIndex.obj c)) z) ≫ Hom.app m y ≫
          ((doubleValues E').app (op c)).toFunctor.map (𝟙 _) :=
    gridDiagram.hom_ext_gap (k := op (BoxCell.toIndex.obj c)) fun r s t => by
      let G := gridDiagram.gap (E := E') (k := op (BoxCell.toIndex.obj c)) r s t
      refine (gridDiagram.map_gap_toDouble _ r s t).trans (Eq.symm ((G.map_comp _ _).trans ?_))
      refine (congrArg₂ (fun f g => f ≫ g) ((congrArg F.map (gridDiagram.map_gap_toDouble z r s
        t)).trans (F.map_id _)) ((G.map_comp _ _).trans (congrArg₂ (fun f g => f ≫ g) (hm y r s t)
          ((((doubleValues E').app (op c)).toFunctor ⋙ G).map_id _)))).trans ?_
      exact (Category.id_comp _).trans (Category.id_comp _)
  refine (congrArg₂ (fun f g => f ≫ g) ((framedTurning X).elementPath_postcomp (M := gridDiagram E)
    (M' := gridDiagram E') σ (gridDiagramMap F) hc y).eq h).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ _) ?_)
  exact (Functor.map_comp _ _ _).symm

/-- Morphisms pushed along a braided functor, then along a morphism of sections, are carried along
operators as the morphisms are. -/
theorem carry_map_comp_app {P : BoxCellᵒᵖ ⥤ Type} (F : E ⥤ E') [F.Braided]
    {φ ψ : PseudoSection P (cellGroupoids E)} {χ : PseudoSection P (cellGroupoids E')}
    (m : (postcomp (mappedValues F)).obj ψ ⟶ χ) {c : BoxCell} (u : c ⟶ e) {x : P.obj (op e)}
    (T : φ.obj x ⟶ ψ.obj x) :
    ((postcomp (mappedValues F)).obj φ).carry χ u.op
        (((mappedValues F).app (op e)).toFunctor.map T ≫ Hom.app m x) =
      ((mappedValues F).app (op c)).toFunctor.map (φ.carry ψ u.op T) ≫
        Hom.app m (P.map u.op x) :=
  (carry_comp_hom (ψ := (postcomp (mappedValues F)).obj ψ) u.op _ _).trans
    (congrArg₂ (fun f g => f ≫ g) (carry_postcomp (mappedValues F) u.op T)
      (PseudoSection.carry_app m u.op x))

end HigherFusion

end
