/-
Braided functors from a product of the categories of regions.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.GeneratingFunctor
import Canon.Lemmas.FurtherTheory.RTDefect.OrderedFunctors

/-!
# The universal property of a product of regions

The families of objects of the regions generate their product, through the functor
`(X i) ↦ X 0 ⊠ ⋯ ⊠ X (n - 1)`.  So the product of the regions is the universal linear braided
category with finite direct sums to which they have braided functors whose images centralise each
other.

## Main results

* `FurtherTheory.RTDefect.exists_extension_slots`: linear braided functors on the regions whose
  images centralise each other extend to the product.
* `FurtherTheory.RTDefect.exists_iso_slots`: the extension is unique up to monoidal isomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT.RTDefect
open Functor.LaxMonoidal Functor.OplaxMonoidal PiTensorProduct
open scoped TensorProduct

noncomputable section

universe v u

namespace FurtherTheory.RTDefect

/-- A monoidal transformation between composites of monoidal functors respects the comparisons of
the unit. -/
theorem map_unit_comp {A : Type*} [Category* A] [MonoidalCategory A] {B : Type*} [Category* B]
    [MonoidalCategory B] {D : Type*} [Category* D] [MonoidalCategory D] {S : A ⥤ B} [S.Monoidal]
    {F F' : B ⥤ D} [F.Monoidal] [F'.Monoidal] (τ : S ⋙ F ⟶ S ⋙ F') [NatTrans.IsMonoidal τ]
    {X : A} (s : X ⟶ 𝟙_ A) :
    F.map (S.map s ≫ η S) ≫ η F ≫ ε F' = τ.app X ≫ F'.map (S.map s ≫ η S) := by
  have h₁ : F.map (S.map s) ≫ τ.app (𝟙_ A) = τ.app X ≫ F'.map (S.map s) := τ.naturality s
  have h₂ := NatTrans.IsMonoidal.unit (τ := τ)
  rw [comp_ε, comp_ε] at h₂
  have h₃ : τ.app (𝟙_ A) ≫ F'.map (η S) = F.map (η S) ≫ η F ≫ ε F' := by
    rw [← cancel_epi (ε F ≫ F.map (ε S)), ← Category.assoc, h₂]
    simp [← Functor.map_comp, ← Functor.map_comp_assoc]
  rw [F.map_comp, F'.map_comp, ← reassoc_of% h₁, h₃, Category.assoc]

section Multilinear

variable (k : Type*) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] [MonoidalLinear k E]

/-- The ordered tensor product of morphisms is linear in each of them. -/
theorem exists_orderedTensor_multilinear : ∀ {m : ℕ} (X Y : Fin m → E),
    ∃ M : MultilinearMap k (fun i => X i ⟶ Y i) (orderedTensor X ⟶ orderedTensor Y),
      ∀ f, M f = orderedTensorHom f
  | 0, _, _ => ⟨MultilinearMap.constOfIsEmpty k _ (𝟙 (𝟙_ E)), fun _ => rfl⟩
  | m + 1, X, Y => by
    obtain ⟨M, hM⟩ := exists_orderedTensor_multilinear (fun i => X i.succ) fun i => Y i.succ
    exact ⟨LinearMap.uncurryLeft
      { toFun := fun f => (tensorHomₗ k _ _ _ _ f).compMultilinearMap M
        map_add' := fun f g => MultilinearMap.ext fun _ =>
          LinearMap.congr_fun ((tensorHomₗ k _ _ _ _).map_add f g) _
        map_smul' := fun a f => MultilinearMap.ext fun _ =>
          LinearMap.congr_fun ((tensorHomₗ k _ _ _ _).map_smul a f) _ },
      fun f => congrArg (f 0 ⊗ₘ ·) (hM _)⟩

end Multilinear

section Insertion

variable {n : ℕ} {C : Fin n → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  {D : Type u} [Category.{v} D] [MonoidalCategory D]

attribute [local instance] Functor.constUnitMonoidalB

open PiLinearProduct

instance isMonoidal_slotSelfIso (j : Fin n) : NatTrans.IsMonoidal (slotSelfIso (C := C) j).hom := by
  have h : ∀ (d : Decidable (j = j)) (h : slotOf (C := C) j j d = 𝟭 (C j)),
      letI := slotOfMonoidal (C := C) j j d
      NatTrans.IsMonoidal (eqToHom h)
    | .isTrue _, _ => inferInstanceAs (NatTrans.IsMonoidal (𝟙 (𝟭 (C j))))
    | .isFalse h, _ => absurd rfl h
  exact h _ (slot_self j)

instance isMonoidal_slotNeIso {j l : Fin n} (hjl : j ≠ l) :
    NatTrans.IsMonoidal (slotNeIso (C := C) hjl).hom := by
  have h : ∀ (d : Decidable (j = l))
      (h : slotOf (C := C) j l d = (Functor.const (C j)).obj (𝟙_ (C l))),
      letI := slotOfMonoidal (C := C) j l d
      NatTrans.IsMonoidal (eqToHom h)
    | .isTrue h, _ => absurd h hjl
    | .isFalse _, _ =>
      inferInstanceAs (NatTrans.IsMonoidal (𝟙 ((Functor.const (C j)).obj (𝟙_ (C l)))))
  exact h _ (slot_ne hjl)

/-- The functor that puts an object of the region `l` among units of the others. -/
abbrev insertion (l : Fin n) : C l ⥤ ∀ i, C i :=
  Functor.pi' fun i => slot (C := C) l i

/-- The member `i` of the families that this functor gives. -/
def insertionEvalIso (l i : Fin n) : insertion (C := C) l ⋙ Pi.eval C i ≅ slot l i :=
  Iso.refl _

instance isMonoidal_insertionEvalIso (l i : Fin n) :
    NatTrans.IsMonoidal (insertionEvalIso (C := C) l i).hom where
  unit := (Category.comp_id _).trans (Category.id_comp _)
  tensor X Y := by
    refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_)
    exact ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
      (Category.id_comp _)).symm

/-- A functor of one region, after the insertion of another. -/
def insertionNeIso (B : ∀ i, C i ⥤ D) [∀ i, (B i).Monoidal] {l a : Fin n} (h : a ≠ l) :
    insertion (C := C) l ⋙ Pi.eval C a ⋙ B a ≅ (Functor.const (C l)).obj (𝟙_ D) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (insertionEvalIso l a ≪≫ slotNeIso h.symm) (B a) ≪≫ constUnitIso (B a)

/-- A functor of one region, after the insertion of this region. -/
def insertionSelfIso (B : ∀ i, C i ⥤ D) (l : Fin n) :
    insertion (C := C) l ⋙ Pi.eval C l ⋙ B l ≅ B l :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (insertionEvalIso l l ≪≫ slotSelfIso l) (B l) ≪≫ (B l).leftUnitor

instance (B : ∀ i, C i ⥤ D) [∀ i, (B i).Monoidal] {l a : Fin n} (h : a ≠ l) :
    NatTrans.IsMonoidal (insertionNeIso B h).hom := by
  simp only [insertionNeIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

instance (B : ∀ i, C i ⥤ D) [∀ i, (B i).Monoidal] (l : Fin n) :
    NatTrans.IsMonoidal (insertionSelfIso B l).hom := by
  simp only [insertionSelfIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom]
  infer_instance

/-- The functor of the families, after the insertion of one region. -/
def insertionIso (B : ∀ i, C i ⥤ D) [∀ i, (B i).Monoidal] (l : Fin n) :
    insertion l ⋙ orderedFunctor (fun i => Pi.eval C i ⋙ B i) ≅ B l :=
  collapseFunctorIso l (insertion l) _ (insertionSelfIso B l) fun _ h => insertionNeIso B h

variable [∀ i, BraidedCategory (C i)] [BraidedCategory D]

/-- The restriction of the functor of the families to one region is monoidal. -/
theorem isMonoidal_insertionIso (B : ∀ i, C i ⥤ D) [∀ i, (B i).Braided]
    (hB : ∀ i j, i ≠ j → ∀ X Y, Centralize ((B i).obj X) ((B j).obj Y)) (l : Fin n) :
    letI := orderedBraided (fun i => Pi.eval C i ⋙ B i) fun i j h X Y => hB i j h (X i) (Y j)
    NatTrans.IsMonoidal (insertionIso B l).hom :=
  isMonoidal_collapseFunctorIso _ _ _ _ _ inferInstance _ fun _ _ => inferInstance

end Insertion

variable {k : Type v} [Field k] {n : ℕ} {C : Fin n → Type u}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (R : RegionProduct k θ)

/-- The functor `(X i) ↦ X 0 ⊠ ⋯ ⊠ X (n - 1)` of the families of objects of the regions. -/
abbrev familyFunctor : (∀ i, C i) ⥤ R.carrier :=
  orderedFunctor fun i => Pi.eval C i ⋙ R.slot i

/-- The families of objects of the regions generate the product of the regions. -/
theorem generates_familyFunctor : Generates k (familyFunctor R) where
  exists_biproduct := R.exists_biproduct
  span_map X Y := by
    obtain ⟨e, he⟩ := R.exists_homEquiv X Y
    have : Set.range ((familyFunctor R).map : (X ⟶ Y) → _) = e '' Set.range (tprod k) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun f => (he f).symm)
    rw [this]
    refine (Submodule.map_span e.toLinearMap _).symm.trans ?_
    rw [span_tprod_eq_top, Submodule.map_top]
    exact LinearEquiv.range e

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D]

/-- **Functors on a product of regions are determined by their restrictions**: monoidal isomorphisms
between the restrictions of two linear braided functors come from a monoidal isomorphism of the
functors. -/
theorem exists_iso_slots [BraidedCategory D] {F F' : R.carrier ⥤ D} [F.Braided] [F.Additive]
    [F.Linear k] [F'.Braided] [F'.Additive] [F'.Linear k] (τ : ∀ i, R.slot i ⋙ F ≅ R.slot i ⋙ F')
    (hτ : ∀ i, NatTrans.IsMonoidal (τ i).hom) :
    ∃ κ : F ≅ F', NatTrans.IsMonoidal κ.hom ∧
      ∀ i X, κ.hom.app ((R.slot i).obj X) = (τ i).hom.app X := by
  have hR := fun i j (h : i ≠ j) (X Y : ∀ i, C i) => R.braiding_slot i j h (X i) (Y j)
  let _ : (familyFunctor R).Braided := orderedBraided _ hR
  let t : ∀ i, (Pi.eval C i ⋙ R.slot i) ⋙ F ≅ (Pi.eval C i ⋙ R.slot i) ⋙ F' := fun i =>
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (Pi.eval C i) (τ i) ≪≫
      (Functor.associator _ _ _).symm
  have ht : ∀ i, NatTrans.IsMonoidal (t i).hom := fun i => by
    simp only [t, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
    infer_instance
  have := isMonoidal_comparisonIso _ hR t ht
  have : NatTrans.IsMonoidal (Iso.refl (familyFunctor R ⋙ F')).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 _))
  obtain ⟨κ, hκ, hκ', -⟩ := (generates_familyFunctor R).exists_unique_extension_iso
    (comparisonIso _ t) (Iso.refl (familyFunctor R ⋙ F'))
  refine ⟨κ, hκ, fun l X => ?_⟩
  let c := (insertionIso R.slot l).app X
  have h := orderedComparison_collapseIso l (fun i => (t i).app ((insertion l).obj X))
    ((τ l).hom.app X) ((insertionSelfIso R.slot l).app X) ?_
    (fun i hi => (insertionNeIso R.slot hi).app X) fun i hi => ?_
  · have h' : F.map c.hom ≫ κ.hom.app ((R.slot l).obj X) = κ.hom.app _ ≫ F'.map c.hom :=
      κ.hom.naturality c.hom
    refine (cancel_epi (F.map c.hom)).1 (h'.trans (Eq.trans (congrArg (· ≫ _) ?_) h.symm))
    exact (Category.comp_id _).symm.trans (hκ' _)
  · have h' : ((insertionSelfIso R.slot l).app X).hom =
        (R.slot l).map ((PiLinearProduct.slotSelfIso l).hom.app X) :=
      (Category.id_comp _).trans ((Category.comp_id _).trans
        (congrArg (R.slot l).map (Category.id_comp _)))
    have h'' : ((t l).app ((insertion l).obj X)).hom = (τ l).hom.app ((insertion l).obj X l) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [h', h'']
    exact (τ l).hom.naturality _
  · have h' : ((insertionNeIso R.slot hi).app X).hom =
        (R.slot i).map ((PiLinearProduct.slotNeIso hi.symm).hom.app X) ≫ η (R.slot i) :=
      (Category.id_comp _).trans (congrArg (fun z => (R.slot i).map z ≫ η (R.slot i))
        (Category.id_comp _))
    have h'' : ((t i).app ((insertion l).obj X)).hom = (τ i).hom.app ((insertion l).obj X i) :=
      (Category.id_comp _).trans (Category.comp_id _)
    rw [h', h'']
    exact map_unit_comp (τ i).hom ((PiLinearProduct.slotNeIso hi.symm).hom.app X)

variable [MonoidalLinear k D]

/-- The ordered tensor product of linear functors on the regions is linear over the product of the
regions. -/
theorem isLinearOver_orderedFunctor (B : ∀ i, C i ⥤ D) [∀ i, (B i).Additive]
    [∀ i, (B i).Linear k] :
    IsLinearOver k (familyFunctor R) (orderedFunctor fun i => Pi.eval C i ⋙ B i) := fun X Y => by
  obtain ⟨e, he⟩ := R.exists_homEquiv X Y
  obtain ⟨M, hM⟩ := exists_orderedTensor_multilinear k (fun i => (B i).obj (X i))
    fun i => (B i).obj (Y i)
  refine ⟨lift (M.compLinearMap fun i => (B i).mapLinearMap k) ∘ₗ e.symm.toLinearMap, fun f => ?_⟩
  have h : e.symm ((familyFunctor R).map f) = tprod k f := e.symm_apply_eq.2 (he f).symm
  refine (congrArg (lift _) h).trans ((lift.tprod _).trans ?_)
  exact hM _

/-- **A product of regions extends functors**: linear braided functors on the regions whose images
centralise each other are the restrictions of a linear braided functor on the product. -/
theorem exists_extension_slots [BraidedCategory D] [HasFiniteBiproducts D] (B : ∀ i, C i ⥤ D)
    [∀ i, (B i).Braided] [∀ i, (B i).Additive] [∀ i, (B i).Linear k]
    (hB : ∀ i j, i ≠ j → ∀ X Y, Centralize ((B i).obj X) ((B j).obj Y)) :
    ∃ (F : R.carrier ⥤ D) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k)
      (σ : ∀ i, R.slot i ⋙ F ≅ B i), ∀ i, NatTrans.IsMonoidal (σ i).hom := by
  have := R.hasFiniteBiproducts
  have hR := fun i j (h : i ≠ j) (X Y : ∀ i, C i) => R.braiding_slot i j h (X i) (Y j)
  have hB' := fun i j (h : i ≠ j) (X Y : ∀ i, C i) => hB i j h (X i) (Y j)
  let _ : (familyFunctor R).Braided := orderedBraided _ hR
  let _ : (orderedFunctor fun i => Pi.eval C i ⋙ B i).Braided := orderedBraided _ hB'
  obtain ⟨F, hF, hF', hF'', e, he⟩ := (generates_familyFunctor R).exists_braided_extension
    (isLinearOver_orderedFunctor R B)
  have hc := isMonoidal_insertionIso B hB
  have hs := isMonoidal_insertionIso R.slot R.braiding_slot
  refine ⟨F, hF, hF', hF'', fun i => Functor.isoWhiskerRight (insertionIso R.slot i).symm F ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (insertion i) e ≪≫ insertionIso B i,
    fun i => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

end FurtherTheory.RTDefect

end
