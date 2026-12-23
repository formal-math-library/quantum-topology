import Canon.Lemmas.HigherCat.DiscreteRows
import Canon.Lemmas.HigherCat.LabelledDiagram
import Canon.Lemmas.InfinityCat.ConnectedPosetColimit
import Canon.Lemmas.InfinityCat.GoodOfCompatible

/-!
# The symmetric monoidal 2-category of rows with labelled equalities

The powers of the rows of natural numbers labelled by differences along simplices, with discrete
levels, form a `Γ`-object of composite algebras, and the row at `0` has good relative tensor
products.

## Main definitions and results

* `HigherCat.labelledCells`: the powers with discrete levels.
* `HigherCat.isAlgRows_labelledCells`: they are the `Γ`-object of composite algebras with no
  tensor products used.
* `HigherCat.hasGoodRelativeTensorProducts_labelledRows`
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace LabFam

variable {A : Type} [AddCommMonoid A]

/-- A functor to the natural numbers from the families of one number. -/
def memZero : Fibre A 1 ⥤ ℕ where
  obj x := x.mem 0
  map {x y} f := homOfLE (by
    have h := f.1.push_le 0
    rw [f.2, SumFam.push_some] at h
    exact h)

/-- Without labels the families of one number are the natural numbers. -/
noncomputable def fibreNatIso [Subsingleton A] : nerve ℕ ≅
    (fibre (proj A) (NFin.pt 1) : SSet.{0}) :=
  have : IsIso (nerveMap (memZero (A := A))) := isIso_nerveMap_of_bijective _
    ⟨fun x y h => Fibre.ext (funext fun i => by rw [Fin.eq_zero i]; exact h),
      fun a => ⟨⟨fun _ => a⟩, rfl⟩⟩
    fun x y => ⟨fun f g _ => Subtype.ext (hom_ext (f.2.trans g.2.symm) (Subsingleton.elim _ _)),
      fun u => ⟨⟨⟨some, fun b => (congrFun (SumFam.push_some x.mem) b).le.trans
        (by rw [Fin.eq_zero b]; exact leOfHom u), 0, fun _ _ => rfl⟩, rfl⟩,
        Subsingleton.elim _ _⟩⟩
  (asIso (nerveMap (memZero (A := A)))).symm ≪≫ fibreIso 1

/-- Any two objects of the base with one tensor product are joined by edges. -/
theorem nonempty_edge_NDelta_one (a b : (NDelta.{0} 1) _⦋0⦌) : Nonempty (Edge a b) := by
  obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
  exact ⟨nerve.edgeMk (Quiver.Hom.op
    (fun i => SimplexCategory.const (b.unop.down i) (a.unop.down i) 0 : b.unop ⟶ a.unop))⟩

/-- Without labels every map between fibres over `{*, 1}` preserves the colimits of simplicial
objects. -/
theorem preservesColimitsOfShape_fibre [Subsingleton A] {Z W : NFin.{0} _⦋0⦌}
    (hZ : Z = NFin.pt 1) (hW : W = NFin.pt 1)
    (G : (fibre (proj A) Z : SSet.{0}) ⟶ fibre (proj A) W) :
    PreservesColimitsOfShape (NDelta.{0} 1) G := by
  subst hZ hW
  have := (preservesColimitsOfShape_nerve_of_joined nonempty_edge_NDelta_one
    (NDelta.pt fun _ => ⦋0⦌) ((fibreNatIso (A := A)).hom ≫ G ≫ fibreNatIso.inv)).iso_comp_iso
      (fibreNatIso (A := A)).symm (fibreNatIso (A := A))
  simpa only [Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id,
    Category.comp_id] using this

/-- Without labels the families are compatible with the colimits of simplicial objects: a
simplicial object in the natural numbers is constant. -/
theorem isCompatibleWithColimitsOfShape_proj [Subsingleton A] :
    IsCompatibleWithColimitsOfShape (NDelta.{0} 1) (𝟙 NFin.{0}) (proj A) := by
  have k₀ : (NDelta.{0} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  refine ⟨fun Y hY => ?_, fun n Xs Y X e f he hf i V G _ => ?_⟩
  · obtain rfl : Y = NFin.pt 1 := hY
    exact (hasColimitsOfShape_nerve_of_joined nonempty_edge_NDelta_one k₀).of_iso (fibreNatIso (A := A))
  · have hX : X i = NFin.pt 1 :=
      (e i).tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) (he i).1).trans (NFin.rho n i).tgt_eq)
    have hY : Y = NFin.pt 1 :=
      f.tgt_eq.symm.trans ((congrArg (NFin.{0}.δ 0) hf).trans (NFin.fold n).tgt_eq)
    exact preservesColimitsOfShape_fibre hX hY G

end LabFam

end InfinityCat

namespace HigherCat

open InfinityCat

/-- The powers of the rows with discrete levels: the symmetric monoidal category with
2-morphisms of natural numbers and labelled equalities. -/
noncomputable def labelledCells : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 1 + 1) :=
  rowsDiscrete labelledRows isCoCartesianEdge_labelledRows

/-- The isomorphism of the nerve of families with the power of a row. -/
noncomputable def labelledPowerIso (l : (Fin 1 → SimplexCategory)ᵒᵖ) (k : SegalGamma) :
    (deltaPower (labelledRows.app l) 0 k : SSet.{0}) ≅
      nerve (LabFam.Fibre (Differences (l.unop 0)) (LabFam.powerCard k)) :=
  LabFam.powerIso k Differences.eq_zero_of_add_eq_zero

/-- The maps between the powers of the rows restrict the labels. -/
theorem labelledPowerIso_natural {l l' : (Fin 1 → SimplexCategory)ᵒᵖ} (f : l ⟶ l')
    (k : SegalGamma) :
    ((rowPower labelledRows isCoCartesianEdge_labelledRows).map f).app k ≫
        (labelledPowerIso l' k).hom =
      (labelledPowerIso l k).hom ≫ nerveMap
        (LabFam.mapFibre (Differences.restrict (f.unop 0)) (LabFam.powerCard k)) :=
  LabFam.deltaPowerPush_fromPower _ _ k Differences.eq_zero_of_add_eq_zero

/-- Every object of the power of a row comes from the row at `0`. -/
theorem surjective_labelledPower_map (l : Fin 1 → SimplexCategory) (k : SegalGamma) :
    Function.Surjective ((((rowPower labelledRows isCoCartesianEdge_labelledRows).map
      (toZero l).op).app k).app (op ⦋0⦌)) := by
  intro y
  obtain ⟨x, hx⟩ := ComposableArrows.mk₀_surjective ((labelledPowerIso (op l) k).hom.app _ y)
  refine ⟨(labelledPowerIso (op (zeroIndex 1)) k).inv.app _ (ComposableArrows.mk₀ ⟨x.mem⟩), ?_⟩
  apply ((isIso_iff_bijective ((labelledPowerIso (op l) k).hom.app (op ⦋0⦌))).1 inferInstance).1
  refine (congrArg (fun φ : (deltaPower (labelledRows.app (op (zeroIndex 1))) 0 k : SSet.{0}) ⟶
      nerve (LabFam.Fibre (Differences (l 0)) (LabFam.powerCard k)) =>
        φ.app (op ⦋0⦌) ((labelledPowerIso (op (zeroIndex 1)) k).inv.app (op ⦋0⦌)
          (ComposableArrows.mk₀ ⟨x.mem⟩))) (labelledPowerIso_natural (toZero l).op k)).trans ?_
  refine (congrArg ((nerveMap _).app (op ⦋0⦌))
    (congrArg (fun φ : nerve (LabFam.Fibre (Differences ⦋0⦌) (LabFam.powerCard k)) ⟶
        nerve (LabFam.Fibre (Differences ⦋0⦌) (LabFam.powerCard k)) =>
          φ.app (op ⦋0⦌) (ComposableArrows.mk₀ ⟨x.mem⟩))
      (labelledPowerIso (op (zeroIndex 1)) k).inv_hom_id)).trans ?_
  exact (nerveMap_app_mk₀ _ _).trans hx.symm

/-- The powers with discrete levels form the `Γ`-object of composite algebras in the rows. -/
theorem isAlgRows_labelledCells : IsAlgRows labelledRows 0 labelledCells :=
  isAlgRows_rowsDiscrete labelledRows isCoCartesianEdge_labelledRows
    (fun _ _ a b f hf => LabFam.fibre_iso_eq_eqToHom Differences.eq_zero_of_add_eq_zero a b f hf)
    (fun l k => (labelledPowerIso (op l) k).symm) surjective_labelledPower_map

/-- The row at `0` has good relative tensor products. -/
theorem hasGoodRelativeTensorProducts_labelledRows (D : SSet.{0}) (r : D ⟶ NDelta.{0} 1)
    (hr : IsDeltaOfSymmetric (labelledRows.app (op (zeroIndex 1))) r) :
    HasGoodRelativeTensorProducts r := by
  obtain ⟨t, sq⟩ := hr
  exact hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq LabFam.isSymmetricMonoidal_proj
    LabFam.isCompatibleWithColimitsOfShape_proj

end HigherCat
