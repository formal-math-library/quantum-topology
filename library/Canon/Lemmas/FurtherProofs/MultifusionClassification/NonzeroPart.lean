/-
The objects of a context of invertible bimodules that are not zero.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.TwoOfThree
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BimoduleContexts
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Contraction
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Related.Projections
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Zero
import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings

/-!
# The nonzero part of a context of invertible bimodules

The nonzero objects of a context of invertible bimodules are closed under tensor products and duals,
and the context is a completion of them.  They are a string of Witt equivalences.

## Main definitions

* `BimoduleContext.nonzero X`: the nonzero objects, as a relation with the zero linear Gray
  category.
* `BimoduleContext.nonzeroPart X`: the string of Witt equivalences.
* `BimoduleContext.nonzeroMap Φ`: morphisms of contexts on the nonzero objects.

## Main results

* `BimoduleContext.isWeakEquivalence_nonzero`: the nonzero objects are a model of the context.
* `BimoduleContext.exists_nonzeroMap`: morphisms of contexts restrict to the nonzero objects.
-/

universe u

open CategoryTheory HigherFusion Limits TensorCat
open LinearGrayCat.Functor (IsWeakEquivalence)
open FurtherProofs.GrayCategories (cell_eq_iff functor_ext mkTwoFun zeroCat zeroGray)

namespace FurtherProofs.MultifusionClassification.BimoduleContext

open PairPredicates

variable {k : Type u} [Field k] {l m n : ℕ}

section

variable (X : BimoduleContext k n) {i j p : Fin (n + 1)}

/-- Units are not zero. -/
theorem not_isZero_unit : ¬ IsZero (𝟙 (X.toCentralCat.toGrayCat.unit i)) := fun h =>
  one_ne_zero ((X.isInvertible.isFusion i).unit_end.1 ((map_one _).trans
    ((h.eq_of_src (𝟙 _) 0).trans (map_zero _).symm)))

/-- Tensor products of nonzero objects are not zero. -/
theorem not_isZero_tensor {x : X.toCentralCat.toGrayCat.hom i j}
    {y : X.toCentralCat.toGrayCat.hom j p} (hx : ¬ IsZero (𝟙 x)) (hy : ¬ IsZero (𝟙 y)) :
    ¬ IsZero (𝟙 (X.toCentralCat.toGrayCat.tensor x y)) :=
  let ⟨_, hz⟩ := (X.isInvertible.isConnectedAt i).exists_isCondensate hx
  MultifusionClassification.not_isZero_tensor hz hy

/-- The nonzero objects, as a relation with the zero linear Gray category. -/
def nonzeroRelation : GrayRelation X.toCentralCat.toGrayCat (zeroGray.{u, u} k (Fin (n + 1))) where
  obj x _ := ¬ IsZero (𝟙 x)
  one _ _ := True
  two _ _ := True
  unit _ := X.not_isZero_unit
  tensor a b := X.not_isZero_tensor a.mem b.mem
  one_id _ := trivial
  one_comp _ _ := trivial
  one_left _ _ _ _ := trivial
  one_right _ _ _ _ := trivial
  exists_two _ _ _ := ⟨PUnit.unit, trivial⟩
  eq_of_two _ _ := rfl
  two_add _ _ := trivial
  two_smul _ := fun _ => trivial
  two_id _ := trivial
  two_comp _ _ := trivial
  two_whiskerLeft _ := fun _ => trivial
  two_whiskerRight _ _ := trivial
  two_left _ := fun _ => trivial
  two_right _ := fun _ => trivial
  two_interchange _ _ := trivial

/-- The nonzero objects, as a relation that respects the central functors. -/
def nonzero : Related.{u, u} k (Fin (n + 1)) (SuperVec k).1 where
  left := X.toCentralCat
  right := zeroCat k (Fin (n + 1)) (SuperVec k).1
  rel := X.nonzeroRelation
  one_fn _ _ := trivial
  two_fn _ _ _ _ := trivial
  two_unit _ := trivial
  two_mul _ _ _ := trivial
  two_half _ _ _ _ := trivial

/-- Nonzero objects have nonzero duals. -/
theorem hasDuals_nonzeroRelation : X.nonzeroRelation.HasDuals := fun a => by
  obtain ⟨⟨b, hb⟩, c, hc⟩ := X.isInvertible.hasDuals a.fst
  exact ⟨⟨⟨b, ⟨⟩, ShortProofs.HigherFusion.WittInvertible.not_isZero_id_dual hb a.mem⟩, hb⟩,
    ⟨c, ⟨⟩, FurtherNotions.WittBimodule.not_isZero_id_leftDual hc a.mem⟩, hc⟩

/-- **The nonzero objects are a model of the context.** -/
theorem isWeakEquivalence_nonzero : IsWeakEquivalence X.nonzero.fstHom.functor :=
  GrayRelation.isWeakEquivalence_fst X.isInvertible X.hasDuals_nonzeroRelation (o := 0)
    (fun i => let ⟨x, hx⟩ := X.isInvertible.exists_not_isZero i 0; ⟨⟨x, ⟨⟩, hx⟩, hx⟩)
    fun _ => ⟨GrayCategories.ZeroArrow.mk, trivial⟩

/-- The string of Witt equivalences of the nonzero objects. -/
abbrev nonzeroPart : WittContext.{u, u} k n :=
  (InvertibleContext.of_isWeakEquivalence X.isInvertible X.nonzero.fstHom
    X.isWeakEquivalence_nonzero (GrayRelation.hasDuals_gray X.hasDuals_nonzeroRelation
      X.isWeakEquivalence_nonzero)).toWittContext fun x => GrayRelation.not_isZero x.mem

end

/-! ### Restrictions -/

variable (f : Fin (m + 1) → Fin (n + 1)) (Y : BimoduleContext k n)

/-- A nonzero object of a restriction. -/
def ofReindex (i j : Fin (m + 1)) (a : ((reindex f).obj Y).nonzeroRelation.gray.hom i j) :
    (Y.nonzeroRelation.gray.reindex f).hom i j :=
  let x := Obj.fst a
  let y := Obj.snd a
  Obj.mk (P := Y.nonzeroRelation.P) (i := f i) (j := f j) x y (Obj.mem a)

/-- The nonzero objects of a restriction are those of the context. -/
def reindexFunctor :
    ((reindex f).obj Y).nonzeroRelation.gray ⟶ Y.nonzeroRelation.gray.reindex f where
  obj := ofReindex f Y
  fn i j := mkTwoFun (ofReindex f Y i j)
    (fun a b =>
      { obj := fun g =>
          let x := Hom.fst g
          let y := Hom.snd g
          Hom.mk (a := ofReindex f Y i j a) (b := ofReindex f Y i j b) x y trivial
        map := fun η => η
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl })
    (fun _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ _ => HEq.rfl) (fun _ _ => HEq.rfl)
  obj_unit _ := rfl
  obj_tensor _ _ := rfl
  fn_left _ _ _ := HEq.rfl
  fn_right _ _ _ := HEq.rfl
  fn_interchange _ _ := HEq.rfl

/-- The nonzero objects in a restriction of the context. -/
abbrev inclusion : CentralCat.reindex f Y.nonzero.cat ⟶ CentralCat.reindex f Y.toCentralCat :=
  CentralCat.reindexHom f Y.nonzero.fstHom

theorem isWeakEquivalence_inclusion : IsWeakEquivalence (inclusion f Y).functor where
  isEquivalence i j := Y.isWeakEquivalence_nonzero.isEquivalence (f i) (f j)
  generates i j := Y.isWeakEquivalence_nonzero.generates (f i) (f j)

variable {f Y}

/-- 2-morphisms of nonzero objects are equal, with their ends, if they are equal in the context. -/
theorem cell_nonzero {i j : Fin (n + 1)} {a b a' b' : Y.nonzeroRelation.pairs i j} {f g : a ⟶ b}
    {f' g' : a' ⟶ b'} {θ : f ⟶ g} {θ' : f' ⟶ g'}
    (h : GrayCategories.cell (B := Y.toCentralCat.toGrayCat.hom i j) (f := Hom.fst f)
        (g := Hom.fst g) θ =
      GrayCategories.cell (B := Y.toCentralCat.toGrayCat.hom i j) (f := Hom.fst f')
        (g := Hom.fst g') θ') : GrayCategories.cell θ = GrayCategories.cell θ' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := cell_eq_iff.1 h
  obtain rfl : a = a' := Obj.ext h₁ rfl
  obtain rfl : b = b' := Obj.ext h₂ rfl
  obtain rfl : f = f' := Hom.ext (eq_of_heq h₃) rfl
  obtain rfl : g = g' := Hom.ext (eq_of_heq h₄) rfl
  exact congrArg GrayCategories.cell (eq_of_heq h₅)

/-- Morphisms to the nonzero objects are equal if they are equal in the context. -/
theorem nonzero_hom_ext {Z : CentralCat.{u, u} k (Fin (m + 1)) (SuperVec k).1}
    {Θ Θ' : Z ⟶ CentralCat.reindex f Y.nonzero.cat} (h : Θ ≫ inclusion f Y = Θ' ≫ inclusion f Y) :
    Θ = Θ' :=
  hom_ext_of_faithful (inclusion f Y)
    (fun i j x y => ((isWeakEquivalence_inclusion f Y).isEquivalence i j x y).faithful)
    (functor_ext fun {i j x y _ _} α => cell_nonzero
      (congrArg (fun Ψ : Z ⟶ CentralCat.reindex f Y.toCentralCat =>
        GrayCategories.cell (((Ψ.functor.fn i j).map x y).map α)) h)) h

variable {X : BimoduleContext k m} (Φ : X ⟶ (reindex f).obj Y)

/-- Weak equivalences carry nonzero objects to nonzero objects. -/
def nonzeroRelationMap :
    GrayRelation.Map X.nonzeroRelation ((reindex f).obj Y).nonzeroRelation where
  left := Φ.1.functor
  right := 𝟙 _
  obj a := not_isZero_obj Φ.1.functor (Φ.2.isEquivalence _ _ _ _).faithful a.mem
  one _ := trivial

/-- **Morphisms of contexts restrict to the nonzero objects.** -/
theorem exists_nonzeroMap : ∃ Θ : X.nonzeroPart ⟶ (WittContext.reindex f).obj Y.nonzeroPart,
    Θ.1 ≫ inclusion f Y = X.nonzero.fstHom ≫ Φ.1 := by
  obtain ⟨Θ, -, hΘ⟩ := Cells.exists_lift (inclusion f Y)
    (isWeakEquivalence_inclusion f Y).isEquivalence (X.nonzero.fstHom ≫ Φ.1)
    ((nonzeroRelationMap Φ).gray ≫ reindexFunctor f Y) rfl
  refine ⟨⟨Θ, isEquivalence_endMap
    (isWeakEquivalence_of_comp_right (isWeakEquivalence_inclusion f Y) ?_)⟩, hΘ⟩
  exact (congrArg (fun Ψ => IsWeakEquivalence (CentralCat.Hom.functor Ψ)) hΘ).mpr
    (X.isWeakEquivalence_nonzero.comp Φ.2)

/-- The restriction of a morphism of contexts to the nonzero objects. -/
noncomputable def nonzeroMap : X.nonzeroPart ⟶ (WittContext.reindex f).obj Y.nonzeroPart :=
  (exists_nonzeroMap Φ).choose

theorem nonzeroMap_inclusion : (nonzeroMap Φ).1 ≫ inclusion f Y = X.nonzero.fstHom ≫ Φ.1 :=
  (exists_nonzeroMap Φ).choose_spec

theorem nonzeroMap_id (X : BimoduleContext k n) : nonzeroMap (f := id) (𝟙 X) = 𝟙 X.nonzeroPart :=
  InducedWideCategory.Hom.ext (nonzero_hom_ext (f := id) (nonzeroMap_inclusion (f := id) (𝟙 X)))

theorem nonzeroMap_comp {e : Fin (l + 1) → Fin (m + 1)} {W : BimoduleContext k l}
    (Ψ : W ⟶ (reindex e).obj X) :
    nonzeroMap (f := f ∘ e) (Y := Y) (Ψ ≫ (reindex e).map Φ) =
      nonzeroMap Ψ ≫ (WittContext.reindex e).map (nonzeroMap Φ) := by
  have h₁ := congrArg (· ≫ CentralCat.reindexHom e Φ.1) (nonzeroMap_inclusion Ψ)
  have h₂ := congrArg (fun Θ => (nonzeroMap Ψ).1 ≫ CentralCat.reindexHom e Θ)
    (nonzeroMap_inclusion Φ)
  refine InducedWideCategory.Hom.ext
    (nonzero_hom_ext (f := f ∘ e) (Y := Y) ((nonzeroMap_inclusion _).trans ?_))
  refine (Category.assoc W.nonzero.fstHom Ψ.1 (CentralCat.reindexHom e Φ.1)).symm.trans
    (h₁.symm.trans ?_)
  refine (Category.assoc (nonzeroMap Ψ).1 (inclusion e X) (CentralCat.reindexHom e Φ.1)).trans
    (h₂.symm.trans ?_)
  exact (Category.assoc (nonzeroMap Ψ).1 (CentralCat.reindexHom e (nonzeroMap Φ).1)
    (inclusion (f ∘ e) Y)).symm

end FurtherProofs.MultifusionClassification.BimoduleContext
