import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.GeneratorRetraction
import Canon.Lemmas.HigherFusion.FusionTwo.UnitEnd
import Canon.Lemmas.HigherFusion.Suspension.UnitEndMonoidal
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralSum
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.FusionEmbedding
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitConjugation

/-!
# The centre of a connected fusion 2-category

In the Drinfeld centre of a fusion 2-category, 1-morphisms have direct sums and split idempotents.
When the fusion 2-category is connected, every 2-morphism between 1-morphisms of the centre is one
of the centre.  So the endomorphisms of the unit of the centre form a fusion category.

## Main results

* `FurtherProofs.EmergentFermions.cellCompatible_of_retraction`
* `FurtherProofs.EmergentFermions.isFusion_endUnit_of_connected`
-/

universe w₀ w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {M : Type u₂} [Bicategory.{w₂, v₂} M] {C : MonoidalBicategory M}

/-- When every object is a retract of the unit, every 2-morphism between 1-morphisms of the centre
is one of the centre. -/
theorem cellCompatible_of_retraction (r : ∀ x, PointRetraction C.tensorUnit.unit x) {a a' : M}
    {h : TwoHalfBraiding C a} {h' : TwoHalfBraiding C a'} {F H : TwoHalfBraiding.Hom h h'}
    (η : F.hom ⟶ H.hom) : CellCompatible F.cell H.cell η := fun x =>
  let m := Reduction.mapRetract (tensorLeftBy C.toTensorAssociator a) (r x)
  (related_unit η).of_map F.natural H.natural (r x).point
    fun hij => eq_of_whiskerLeft_eq_of_section m.i m.r m.retract hij

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br C}

/-- The 1-morphisms of a Drinfeld centre have split idempotents when those below do. -/
theorem isIdempotentComplete_of_isDrinfeldCentre (hK : K.IsDrinfeldCentre) (b b' : Z)
    [IsIdempotentComplete (K.obj b ⟶ K.obj b')] : IsIdempotentComplete (b ⟶ b') := by
  have := hK.isEquivalence_lift b b'
  exact (Idempotents.isIdempotentComplete_iff_of_equivalence (K.lift b b').asEquivalence).2
    (HalfBraided.isIdempotentComplete ⟨K.obj b, K.halfBraiding b⟩ ⟨K.obj b', K.halfBraiding b'⟩)

variable {k : Type w₀} [Field k] [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear k (a ⟶ b)]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- The 1-morphisms of a Drinfeld centre have direct sums when those below do. -/
theorem hasBinaryBiproducts_of_isDrinfeldCentre (hC : C.IsLinear k) (hK : K.IsDrinfeldCentre)
    (hl : K.toPseudofunctor.IsLinear k) (b b' : Z)
    [HasFiniteBiproducts (K.obj b ⟶ K.obj b')] : HasBinaryBiproducts (b ⟶ b') := by
  have := hK.isEquivalence_lift b b'
  have := hl.additive b b'
  refine ⟨fun f g => ?_⟩
  let L := K.lift b b'
  let j (t : Bool) : b ⟶ b' := bif t then f else g
  obtain ⟨S, i, p, hip, hne, hs⟩ := exists_centralSum hC fun t => L.obj (j t)
  let e := L.objObjPreimageIso S
  let u (t) : j t ⟶ L.objPreimage S := L.preimage (i t ≫ e.inv)
  let q (t) : L.objPreimage S ⟶ j t := L.preimage (e.hom ≫ p t)
  have huq (s t) : L.map (u s ≫ q t) = i s ≫ p t := by simp [u, q]
  have h₁ (t) : u t ≫ q t = 𝟙 _ := L.map_injective (by rw [huq, hip, L.map_id])
  have h₂ {s t} (hst : s ≠ t) : u s ≫ q t = 0 := L.map_injective (Subtype.ext
    ((congrArg Subtype.val (huq s t)).trans ((hne s t hst).trans
      ((K.toPseudofunctor.mapFunctor b b').map_zero _ _).symm)))
  refine HasBinaryBiproduct.mk ⟨{
    pt := L.objPreimage S
    fst := q true
    snd := q false
    inl := u true
    inr := u false
    inl_fst := h₁ true
    inl_snd := h₂ Bool.noConfusion
    inr_fst := h₂ Bool.noConfusion
    inr_snd := h₁ false }, isBinaryBilimitOfTotal _ (L.map_injective (Subtype.ext ?_))⟩
  have hq (t) : K.map₂ (q t ≫ u t) = e.hom.1 ≫ ((p t).1 ≫ (i t).1) ≫ e.inv.1 :=
    congrArg Subtype.val (show L.map (q t ≫ u t) = e.hom ≫ (p t ≫ i t) ≫ e.inv by simp [u, q])
  have hs' : e.hom.1 ≫ ((p true).1 ≫ (i true).1) ≫ e.inv.1 +
      e.hom.1 ≫ ((p false).1 ≫ (i false).1) ≫ e.inv.1 = 𝟙 _ := by
    rw [← Preadditive.comp_add, ← Preadditive.add_comp, ← Fintype.sum_bool
      (fun t => (p t).1 ≫ (i t).1), hs, Category.id_comp]
    exact congrArg Subtype.val e.hom_inv_id
  exact (K.toPseudofunctor.mapFunctor b b').map_add.trans
    ((congrArg₂ (· + ·) (hq true) (hq false)).trans (hs'.trans (K.map₂_id _).symm))

/-- **The endomorphisms of the unit of the centre of a connected fusion 2-category** form a fusion
category. -/
theorem isFusion_endUnit_of_connected [IsAlgClosed k] (hC : IsFusionTwoCategory k C)
    (hconn : ∀ d : M, ¬ IsZero (𝟙 d) → ∃ f : C.tensorUnit.unit ⟶ d, ¬ IsZero f)
    (hK : K.IsDrinfeldCentre) (hl : K.toPseudofunctor.IsLinear k) :
    TensorCat.IsFusion k (EndMonoidal MZ.tensorUnit.unit) := by
  have := hC.isLinear.toLocallyLinear
  have hM := hC.isFiniteSemisimpleTwoCategory
  have := isFusion_endUnit hC
  let I := MZ.tensorUnit.unit
  have := (hM.isFiniteSemisimple (K.obj I) (K.obj I)).1
  have hr (x : M) : Nonempty (PointRetraction C.tensorUnit.unit x) :=
    let ⟨r, _⟩ := Reduction.exists_pointRetraction_of_connected hM _ hconn x
    ⟨r⟩
  have := isIdempotentComplete_of_isDrinfeldCentre hK I I
  have := hasBinaryBiproducts_of_isDrinfeldCentre hC.isLinear hK hl I I
  have := hK.isEquivalence_lift I I
  have := hl.additive I I
  have := hl.linear I I
  let G₁ := K.toPseudofunctor.endFunctor I
  have hη {f g : I ⟶ I} (η : K.map f ⟶ K.map g) : CellCompatible (K.cell f) (K.cell g) η :=
    cellCompatible_of_retraction (F := (K.lift I I).obj f) (H := (K.lift I I).obj g)
      (fun x => (hr x).some) η
  have : G₁.Full := ⟨fun {f g} η => ⟨(K.lift I I).preimage (X := f) (Y := g) ⟨η, hη η⟩,
    congrArg Subtype.val ((K.lift I I).map_preimage (X := f) (Y := g) ⟨η, hη η⟩)⟩⟩
  have : G₁.Faithful := ⟨fun h => (K.lift I I).map_injective (Subtype.ext h)⟩
  have : G₁.Additive := ⟨fun {_ _ _ _} => (K.toPseudofunctor.mapFunctor I I).map_add⟩
  have : G₁.Linear k := ⟨fun η c => (K.toPseudofunctor.mapFunctor I I).map_smul c η⟩
  let G₂ := K.ι.endFunctor
  have : G₂.IsEquivalence := endFunctor_isEquivalence K.ι
  have : G₂.Additive := ⟨fun {_ _ η θ} => by
    show K.ι.hom ◁ (η + θ) ▷ K.ι.inv = _
    rw [LocallyLinear.add_whiskerRight (k := k), LocallyLinear.whiskerLeft_add (k := k)]
    rfl⟩
  have : G₂.Linear k := ⟨fun η c => by
    show K.ι.hom ◁ (c • η) ▷ K.ι.inv = _
    rw [LocallyLinear.smul_whiskerRight, LocallyLinear.whiskerLeft_smul]
    rfl⟩
  exact isFusion_of_embedding k (G₁ ⋙ G₂)

end FurtherProofs.EmergentFermions

end
