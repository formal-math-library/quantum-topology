/-
The category of endomorphisms of the unit of a condensed algebra is smaller.
-/
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.Dominant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.Dominance
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Condensation.PairContext

/-!
# Condensation lowers the dimension

Let `P i` be products of split algebras of a linear Gray monoid `D`, the first one trivial.  The
free modules over the trivial algebra, as free modules over another one, are a bimodule on which the
endomorphisms of the unit of `D` act dominantly; the action is not full if the algebra is not
trivial.  So the algebra condenses the category of endomorphisms of the unit to a smaller one.

## Main definitions

* `SplitAlgebra.freeWord P i`: the bimodule.

## Main results

* `SplitAlgebra.isDominant_freeWord`: the action of the endomorphisms of the unit is dominant.
* `SplitAlgebra.not_full_actLeft`: the action is not full.
* `SplitAlgebra.two_mul_FPdimCat_le`: the dimensions of the two categories of endomorphisms.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion Limits TensorCat
open ShortProofs.HigherFusion (InvertibleContext)

namespace FurtherProofs.MultifusionClassification.SplitAlgebra

attribute [local instance 1] StrictBicategory.category

section

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

/-- Every endomorphism of `x` that is not zero receives a nonzero 2-morphism from the product of `x`
with an endomorphism of the unit. -/
def IsDominant {ι : Type} {i j : ι} {D : LinearGrayCat.{w, u} k ι} (x : D.hom i j) : Prop :=
  ∀ Y : x ⟶ x, 𝟙 Y ≠ 0 → ∃ (z : D.EndUnit j) (f : (D.actLeft x).obj z ⟶ Y), f ≠ 0

variable {n : ℕ} {S : Fin (n + 1) → SplitAlgebra D} {P : ∀ i, (S i).Product}
  (he : (P 0).algebroid.IsTrivial PUnit.unit) {i : Fin (n + 1)}

/-- The free modules over the trivial algebra, as free modules over another one. -/
noncomputable def freeWord (P : ∀ i, (S i).Product) (i : Fin (n + 1)) : (gray P).hom i 0 :=
  Algebroid.wordObject _ _ _ PUnit.unit (D.unit 0) PUnit.unit

/-- The free modules over the trivial algebra are multiplied by the object of the algebra. -/
theorem isCore_freeWord (P : ∀ i, (S i).Product) (i : Fin (n + 1)) :
    IsCore (freeWord P i).1 (S i).obj where
  arr_app p := congrArg (leftArr D (S i).obj) (leftArr_unit D (arr (Algebroid.ModuleHom.app p ⟨⟩)))
  cell_component κ := congrArg (Cells.tensorLeft D (S i).obj)
    (Cells.tensorLeft_unit D (Cells.cell (Algebroid.ModuleHom.component κ ⟨⟩)))

/-- The values of the action of the endomorphisms of the unit. -/
theorem arr_value_actLeft (z : (gray P).EndUnit 0) :
    arr (((values P i 0).map _ _).obj (((gray P).actLeft (freeWord P i)).obj z)) =
      leftArr D (S i).obj (arr (((values P 0 0).map _ _).obj z)) :=
  (congrArg (mapArr (values P i 0)) (arr_actLeft (gray P) (freeWord P i) z)).trans
    ((isCore_freeWord P i).arr_app (ActedFamily.Trans.app z (rankOne P 0)))

/-- Linear endomorphisms of free modules on objects equal to the unit. -/
theorem Product.exists_retract_arr {S : SplitAlgebra D} (P : S.Product) {s : D.hom 0 0}
    (hs : s = D.unit 0) {b : D.tensor S.obj s ⟶ D.tensor S.obj s} (hb : P.scalars.IsLinear b) :
    ∃ (z : D.unit 0 ⟶ D.unit 0) (q : D.tensor S.obj s ⟶ D.tensor S.obj s),
      arr q = leftArr D S.obj (arr z) ∧ Nonempty (Retract b q) := by
  subst hs
  obtain ⟨z, h⟩ := P.exists_retract_left hb
  exact ⟨z, _, rfl, h⟩

include he in
/-- The object of the trivial algebra is the unit. -/
theorem freeWord_snd : ((freeWord P i).1.obj (rankOne P 0)).2 = D.unit 0 := by
  have h : (S 0).obj = D.unit 0 := he.obj
  change D.tensor (D.unit 0) (D.tensor (S 0).obj (D.unit 0)) = D.unit 0
  rw [h, D.unit_tensor, D.unit_tensor]

include he in
/-- Endomorphisms of the unit are values, up to isomorphisms. -/
theorem exists_value_unit (z : D.unit 0 ⟶ D.unit 0) : ∃ (a : (gray P).EndUnit 0)
    (z' : wordValue P ((gray P).unit 0) ⟶ wordValue P ((gray P).unit 0)), arr z' = arr z ∧
      Nonempty (((values P 0 0).map _ _).obj a ≅ z') := by
  have h : D.unit 0 = wordValue P ((gray P).unit 0) := (he.value_eq (rankOne P 0) PUnit.unit).symm
  have : ((values P 0 0).map ((gray P).unit 0) ((gray P).unit 0)).IsEquivalence :=
    Algebroid.isEquivalence_unitValueFun _ _ _ he _ _
  exact ⟨_, castArr z h h, arr_castArr _ _ _, ⟨((values P 0 0).map _ _).objObjPreimageIso _⟩⟩

omit he in
/-- Objects that map to retracts of an image receive nonzero morphisms. -/
theorem exists_ne_zero_of_retract {A : Type u₁} [Category.{v₁} A] [HasZeroMorphisms A] {B : Type*}
    [Category* B] (F : A ⥤ B) [F.Full] [F.Faithful] {X Y : A} {q : B} (e : F.obj X ≅ q)
    (r : Retract (F.obj Y) q) (hY : 𝟙 Y ≠ 0) : ∃ f : X ⟶ Y, f ≠ 0 := by
  refine ⟨F.preimage (e.hom ≫ r.r), fun h => hY (F.map_injective ?_)⟩
  have h' := congrArg (fun f => F.preimage (r.i ≫ e.inv) ≫ f) h
  have h'' := congrArg F.map (h'.trans comp_zero)
  rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, e.inv_hom_id_assoc,
    r.retract] at h''
  exact (F.map_id Y).trans h''

include he in
/-- **The action of the endomorphisms of the unit is dominant.** -/
theorem isDominant_freeWord : IsDominant (freeWord P i) := by
  intro Y hY
  have := values_full (U := freeWord P i) (V := freeWord P i)
  have := values_faithful (U := freeWord P i) (V := freeWord P i)
  obtain ⟨z, q, hq, ⟨r⟩⟩ : ∃ (z : D.unit 0 ⟶ D.unit 0)
      (q : wordValue P (freeWord P i) ⟶ wordValue P (freeWord P i)),
      arr q = leftArr D (S i).obj (arr z) ∧
        Nonempty (Retract (((values P i 0).map _ _).obj Y) q) :=
    (P i).exists_retract_arr (freeWord_snd he)
      (Product.isLinear_arrow (ActedFamily.Trans.app Y (rankOne P 0)))
  obtain ⟨a, z', hz, ⟨e⟩⟩ := exists_value_unit he z
  exact ⟨a, exists_ne_zero_of_retract ((values P i 0).map _ _)
    (castIso (((D.left (S i).obj).map _ _).mapIso e) (arr_value_actLeft a).symm
      ((congrArg (leftArr D (S i).obj) hz).trans hq.symm)) r hY⟩

/-- The values of the action of the endomorphisms of the unit, on 2-morphisms. -/
theorem cell_value_actLeft {z z' : (gray P).EndUnit 0} (θ : z ⟶ z') :
    Cells.cell (((values P i 0).map _ _).map (((gray P).actLeft (freeWord P i)).map θ)) =
      Cells.tensorLeft D (S i).obj (Cells.cell (((values P 0 0).map _ _).map θ)) :=
  (congrArg (Cells.mapFun (values P i 0)) (Cells.cell_actLeft (gray P) (freeWord P i) θ)).trans
    ((isCore_freeWord P i).cell_component (ActedFamily.component θ (rankOne P 0)))

include he in
/-- **The action of the endomorphisms of the unit is not full** if the monad is not the identity. -/
theorem not_full_actLeft [Simple (𝟙 (D.unit 0))] (P' : (S i).reverse.Product)
    (hS : 𝟙 (S i).mon ≠ 0) (hi : IsEmpty ((S i).mon ≅ 𝟙 (D.unit 0))) :
    ¬ ((gray P).actLeft (freeWord P i)).Full := by
  intro hF
  have := values_full (U := freeWord P i) (V := freeWord P i)
  obtain ⟨a, z', hz, ⟨e⟩⟩ := exists_value_unit he (S i).mon
  let w : D.hom 0 0 := wordValue P ((gray P).unit 0)
  have hw : w = D.unit 0 := he.value_eq (rankOne P 0) PUnit.unit
  let L : (w ⟶ w) ⥤ (D.tensor (S i).obj w ⟶ D.tensor (S i).obj w) := (D.left (S i).obj).map w w
  let v : (gray P).EndUnit 0 ⥤ (w ⟶ w) := (values P 0 0).map _ _
  have h₀ : arr (v.obj (𝟙 ((gray P).unit 0))) = idArr (D.unit 0) :=
    (congrArg arr ((values P 0 0).map_id _)).trans (congrArg idArr hw)
  have h₁ : arr ((S i).reverse.monAt (S i).obj) = arr (L.obj z') :=
    ((S i).arr_monAfter (S i).obj).trans (congrArg (leftArr D (S i).obj) hz.symm)
  have h₂ : arr (𝟙 (S i).obj) = arr (L.obj (v.obj (𝟙 ((gray P).unit 0)))) :=
    (((congrArg (leftArr D (S i).obj) h₀).trans (leftArr_id D _ _)).trans
      (congrArg idArr (D.tensor_unit _))).symm
  let s : L.obj z' ⟶ L.obj (v.obj (𝟙 ((gray P).unit 0))) :=
    castCell (B := D.hom 0 0) P'.scalar h₁ h₂
  have hs : Cells.cell s = Cells.cell P'.scalar :=
    Algebroid.ModuleHom.cell_of_cell (cell_castCell _ _ _)
  obtain ⟨κ, hκ⟩ := ((values P i 0).map (freeWord P i) (freeWord P i)).map_surjective
    (castCell (L.map e.hom ≫ s) (arr_value_actLeft a).symm
      (arr_value_actLeft (𝟙 ((gray P).unit 0))).symm)
  obtain ⟨θ, rfl⟩ := ((gray P).actLeft (freeWord P i)).map_surjective κ
  have h₃ := (cell_value_actLeft θ).symm.trans ((congrArg Cells.cell hκ).trans
    ((Algebroid.ModuleHom.cell_of_cell (cell_castCell _ _ _)).trans (Cells.cell_comp _ _)))
  refine hi.false (P'.nonempty_iso_of_scalar (φ := castCell (e.inv ≫ v.map θ) hz h₀) ?_ hS).some
  have h₄ : Cells.cell (L.map e.inv) * Cells.cell (L.map e.hom) = 1 := by
    rw [← Cells.cell_comp, ← L.map_comp, e.inv_hom_id, L.map_id, Cells.cell_id]
  refine (congrArg _ ((Algebroid.ModuleHom.cell_of_cell (cell_castCell _ _ _)).trans
    (Cells.cell_comp _ _))).trans ((map_mul _ _ _).trans ?_)
  refine (congrArg (Cells.cell (L.map e.inv) * ·) h₃).trans ?_
  rw [← mul_assoc, h₄, one_mul, hs]

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- In a Morita context, a dominant action on the endomorphisms of a 1-morphism that is not full
lowers the dimension. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.two_mul_FPdimCat_le {ι : Type}
    {X : CentralCat.{u, u} k ι (SuperVec k).1} (hX : InvertibleContext k X) {i j : ι}
    (x : X.toGrayCat.hom i j) [IsFusion k (x ⟶ x)] [∀ l, IsFusion k (X.toGrayCat.EndUnit l)]
    (hd : IsDominant x)
    (hn : ¬ (X.toGrayCat.actLeft x).Full) :
    2 * FPdimCat k (X.toGrayCat.EndUnit i) ≤ FPdimCat k (X.toGrayCat.EndUnit j) := by
  have h₁ := hX.mugerCenter_eq
  have h₂ (l) := (X.central.linear l).1
  have h₃ (l) := (X.central.linear l).2
  have h₄ (l) := (h₁ l).1
  have h₅ (l) := (h₁ l).2.1
  have := IsFusion.simple_unit k (x ⟶ x)
  have hx : ¬ IsZero (𝟙 x) := Simple.not_isZero (MonoidalCategoryStruct.tensorUnit (x ⟶ x))
  exact (hX.isWittEquivalence hx).isWittEquivalenceOver.two_mul_FPdimCat_le_of_dominant
    (h₁ j).2.2 (h₁ i).2.2 (fun Y _ => hd Y (id_nonzero Y)) hn

variable {D : LinearGrayCat.{u, u} k (Fin 1)} {n : ℕ} {S : Fin (n + 1) → SplitAlgebra D}
  {P : ∀ i, (S i).Product} {J : (gray P).CentralFunctor (SuperVec k).1}
  (hW : InvertibleContext k (⟨gray P, J⟩ : CentralCat k (Fin (n + 1)) (SuperVec k).1))
  (he : (P 0).algebroid.IsTrivial PUnit.unit) {i : Fin (n + 1)}

include hW he

/-- **Condensation lowers the dimension.** -/
theorem two_mul_FPdimCat_le [Simple (𝟙 (D.unit 0))] (P' : (S i).reverse.Product)
    (hS : 𝟙 (S i).mon ≠ 0) (hi : IsEmpty ((S i).mon ≅ 𝟙 (D.unit 0)))
    [IsFusion k (freeWord P i ⟶ freeWord P i)] [∀ l, IsFusion k ((gray P).EndUnit l)] :
    2 * FPdimCat k ((gray P).EndUnit i) ≤ FPdimCat k ((gray P).EndUnit 0) :=
  hW.two_mul_FPdimCat_le (freeWord P i) (isDominant_freeWord he) (not_full_actLeft he P' hS hi)

end FurtherProofs.MultifusionClassification.SplitAlgebra
