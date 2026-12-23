/-
Special orbifold data and ribbon functors.
-/
import Canon.DefectTQFT.Orbifold.SpecialDatum
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.Frobenius.OpenClosed.FunctorImage
import Canon.TensorCat.Ribbon

/-!
# The image of a special orbifold datum under a ribbon functor

A ribbon functor carries every string diagram to one of the same shape, once the products, the unit
and the duals of images are identified with the images of products, of the unit and of duals.  So
it carries the labels of a special orbifold datum to a special orbifold datum.

## Main definitions

* `FurtherNotions.PushForward.IsImage i j f f'`: `f'` is the image of `f`, up to the isomorphisms `i`
  and `j` of its ends.  All that a string diagram is made of has such images, as instances.
* `FurtherNotions.PushForward.datum`: the image of a special orbifold datum.
-/

universe v' u' v u

noncomputable section

namespace FurtherNotions.PushForward

open CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {F : C ⥤ D} {X Y Z : C}
  {X' Y' Z' : D}

/-- `f'` is the image of `f`, up to isomorphisms of the ends. -/
class IsImage (i : X' ≅ F.obj X) (j : outParam (Y' ≅ F.obj Y)) (f : X ⟶ Y) (f' : X' ⟶ Y') :
    Prop where
  comp_hom : f' ≫ j.hom = i.hom ≫ F.map f

namespace IsImage

variable {i : X' ≅ F.obj X} {j : Y' ≅ F.obj Y} {k : Z' ≅ F.obj Z}

/-- Equal morphisms have equal images. -/
theorem eq (i : X' ≅ F.obj X) {j : Y' ≅ F.obj Y} {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (h : f = g)
    [hf : IsImage i j f f'] [hg : IsImage i j g g'] : f' = g' := by
  rw [← cancel_mono j.hom, hf.comp_hom, hg.comp_hom, h]

theorem inv {f : X ≅ Y} {f' : X' ≅ Y'} (h : IsImage i j f.hom f'.hom) :
    IsImage j i f.inv f'.inv :=
  ⟨by rw [Iso.inv_comp_eq, reassoc_of% h.comp_hom, ← F.map_comp, Iso.hom_inv_id, F.map_id,
    Category.comp_id]⟩

instance id : IsImage i i (𝟙 X) (𝟙 X') :=
  ⟨by simp⟩

instance comp {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Y ⟶ Z} {g' : Y' ⟶ Z'} [hf : IsImage i j f f']
    [hg : IsImage j k g g'] : IsImage i k (f ≫ g) (f' ≫ g') :=
  ⟨by rw [Category.assoc, hg.comp_hom, reassoc_of% hf.comp_hom, F.map_comp]⟩

instance map {f : X ⟶ Y} : IsImage (Iso.refl (F.obj X)) (Iso.refl (F.obj Y)) f (F.map f) :=
  ⟨by simp⟩

instance mapIso_hom {f : X ≅ Y} :
    IsImage (Iso.refl (F.obj X)) (Iso.refl (F.obj Y)) f.hom (F.mapIso f).hom :=
  map

instance mapIso_inv {f : X ≅ Y} :
    IsImage (Iso.refl (F.obj Y)) (Iso.refl (F.obj X)) f.inv (F.mapIso f).inv :=
  map

end IsImage

variable [MonoidalCategory C] [MonoidalCategory D]

section Monoidal

variable [F.Monoidal]

/-- The unit object and the image of the unit object. -/
def unitIso : 𝟙_ D ≅ F.obj (𝟙_ C) :=
  Functor.Monoidal.εIso F

/-- A product of objects and the image of a product. -/
def prodIso (i : X' ≅ F.obj X) (j : Y' ≅ F.obj Y) : X' ⊗ Y' ≅ F.obj (X ⊗ Y) :=
  (i ⊗ᵢ j) ≪≫ Functor.Monoidal.μIso F X Y

theorem prodIso_hom (i : X' ≅ F.obj X) (j : Y' ≅ F.obj Y) :
    (prodIso i j).hom = (i.hom ⊗ₘ j.hom) ≫ Functor.LaxMonoidal.μ F X Y :=
  rfl

namespace IsImage

variable {i : X' ≅ F.obj X} {j : Y' ≅ F.obj Y} {k : Z' ≅ F.obj Z}

instance tensorHom {W : C} {W' : D} {l : W' ≅ F.obj W} {f : X ⟶ Y} {f' : X' ⟶ Y'} {g : Z ⟶ W}
    {g' : Z' ⟶ W'} [hf : IsImage i j f f'] [hg : IsImage k l g g'] :
    IsImage (prodIso i k) (prodIso j l) (f ⊗ₘ g) (f' ⊗ₘ g') :=
  ⟨by rw [prodIso_hom, prodIso_hom, MonoidalCategory.tensorHom_comp_tensorHom_assoc, hf.comp_hom,
    hg.comp_hom, Category.assoc, ← Functor.LaxMonoidal.μ_natural,
    MonoidalCategory.tensorHom_comp_tensorHom_assoc]⟩

instance whiskerLeft {f : X ⟶ Y} {f' : X' ⟶ Y'} [IsImage i j f f'] :
    IsImage (prodIso k i) (prodIso k j) (Z ◁ f) (Z' ◁ f') := by
  rw [← id_tensorHom, ← id_tensorHom]
  infer_instance

instance whiskerRight {f : X ⟶ Y} {f' : X' ⟶ Y'} [IsImage i j f f'] :
    IsImage (prodIso i k) (prodIso j k) (f ▷ Z) (f' ▷ Z') := by
  rw [← tensorHom_id, ← tensorHom_id]
  infer_instance

instance associator_hom : IsImage (prodIso (prodIso i j) k) (prodIso i (prodIso j k))
    (α_ X Y Z).hom (α_ X' Y' Z').hom := by
  constructor
  have h₁ : (prodIso i j).hom ⊗ₘ k.hom = ((i.hom ⊗ₘ j.hom) ⊗ₘ k.hom) ≫
      Functor.LaxMonoidal.μ F X Y ▷ F.obj Z := by
    rw [prodIso_hom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : i.hom ⊗ₘ (prodIso j k).hom = (i.hom ⊗ₘ j.hom ⊗ₘ k.hom) ≫
      F.obj X ◁ Functor.LaxMonoidal.μ F Y Z := by
    rw [prodIso_hom, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [prodIso_hom i (prodIso j k), prodIso_hom (prodIso i j) k, h₁, h₂, Category.assoc,
    Category.assoc, Category.assoc, Functor.LaxMonoidal.associativity, associator_naturality_assoc]

instance associator_inv : IsImage (prodIso i (prodIso j k)) (prodIso (prodIso i j) k)
    (α_ X Y Z).inv (α_ X' Y' Z').inv :=
  inv associator_hom

instance leftUnitor_hom : IsImage (prodIso unitIso i) i (λ_ X).hom (λ_ X').hom :=
  ⟨by simp [prodIso_hom, unitIso, MonoidalCategory.tensorHom_def']⟩

instance leftUnitor_inv : IsImage i (prodIso unitIso i) (λ_ X).inv (λ_ X').inv :=
  inv leftUnitor_hom

instance rightUnitor_hom : IsImage (prodIso i unitIso) i (ρ_ X).hom (ρ_ X').hom :=
  ⟨by simp [prodIso_hom, unitIso, MonoidalCategory.tensorHom_def]⟩

instance rightUnitor_inv : IsImage i (prodIso i unitIso) (ρ_ X).inv (ρ_ X').inv :=
  inv rightUnitor_hom

end IsImage

section Duals

variable [RightRigidCategory C] [RightRigidCategory D]

/-- The dual of an image and the image of the dual. -/
def dualIso (F : C ⥤ D) [F.Monoidal] (X : C) : ((F.obj X)ᘁ : D) ≅ F.obj (Xᘁ : C) :=
  rightDualIso HasRightDual.exact (Functor.Monoidal.mapExactPairing F X (Xᘁ : C))

instance IsImage.coevaluation : IsImage unitIso (prodIso (Iso.refl _) (dualIso F X))
    (η_ X (Xᘁ : C)) (η_ (F.obj X) ((F.obj X)ᘁ : D)) := by
  constructor
  have h := ExactPairing.coevaluation_whiskerLeft_rightDualIso_hom HasRightDual.exact
    (Functor.Monoidal.mapExactPairing F X (Xᘁ : C))
  rw [prodIso_hom, Iso.refl_hom, id_tensorHom]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  change (Functor.LaxMonoidal.ε F ≫ F.map (η_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.δ F _ _) ≫ _ = _
  simp [unitIso]

instance IsImage.evaluation : IsImage (prodIso (dualIso F X) (Iso.refl _)) unitIso
    (ε_ X (Xᘁ : C)) (ε_ (F.obj X) ((F.obj X)ᘁ : D)) := by
  constructor
  have h := ExactPairing.rightDualIso_hom_whiskerRight_evaluation HasRightDual.exact
    (Functor.Monoidal.mapExactPairing F X (Xᘁ : C))
  rw [prodIso_hom, Iso.refl_hom, tensorHom_id]
  refine (congrArg (· ≫ _) h.symm).trans ?_
  change (_ ≫ Functor.LaxMonoidal.μ F _ _ ≫ F.map (ε_ X (Xᘁ : C)) ≫
    Functor.OplaxMonoidal.η F) ≫ _ = _
  simp [unitIso, dualIso]

end Duals

section Actions

variable {A M N : C} {A' M' N' : D} {a : A' ≅ F.obj A} {m : M' ≅ F.obj M} {n : N' ≅ F.obj N}

instance IsImage.actLeftBy [MonObj A] [MonObj A'] [IsImage unitIso a η[A] η[A']] {l : A ⊗ M ⟶ M}
    {l' : A' ⊗ M' ⟶ M'} [IsImage (prodIso a m) m l l'] {f : A ⟶ A} {f' : A' ⟶ A'}
    [IsImage a a f f'] : IsImage m m (actLeftBy l f) (actLeftBy l' f') := by
  unfold DefectTQFT.actLeftBy
  infer_instance

instance IsImage.actRightBy [MonObj A] [MonObj A'] [IsImage unitIso a η[A] η[A']] {r : M ⊗ A ⟶ M}
    {r' : M' ⊗ A' ⟶ M'} [IsImage (prodIso m a) m r r'] {f : A ⟶ A} {f' : A' ⟶ A'}
    [IsImage a a f f'] : IsImage m m (actRightBy r f) (actRightBy r' f') := by
  unfold DefectTQFT.actRightBy
  infer_instance

instance IsImage.contraction [FrobeniusObj A] [FrobeniusObj A'] [IsImage unitIso a η[A] η[A']]
    [IsImage a (prodIso a a) Δ[A] Δ[A']] {r : M ⊗ A ⟶ M} {r' : M' ⊗ A' ⟶ M'}
    [IsImage (prodIso m a) m r r'] {l : A ⊗ N ⟶ N} {l' : A' ⊗ N' ⟶ N'}
    [IsImage (prodIso a n) n l l'] :
    IsImage (prodIso m n) (prodIso m n) (contraction r l) (contraction r' l') := by
  unfold DefectTQFT.contraction
  infer_instance

instance IsImage.actFirstLeft {l : A ⊗ M ⟶ M} {l' : A' ⊗ M' ⟶ M'} [IsImage (prodIso a m) m l l'] :
    IsImage (prodIso a (prodIso m n)) (prodIso m n) (actFirstLeft l N) (actFirstLeft l' N') := by
  unfold DefectTQFT.actFirstLeft
  infer_instance

instance IsImage.actSecondRight {r : N ⊗ A ⟶ N} {r' : N' ⊗ A' ⟶ N'}
    [IsImage (prodIso n a) n r r'] : IsImage (prodIso (prodIso m n) a) (prodIso m n)
      (actSecondRight r M) (actSecondRight r' M') := by
  unfold DefectTQFT.actSecondRight
  infer_instance

end Actions

section Algebra

open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

variable {A : C}

instance IsImage.one [MonObj A] : IsImage unitIso (Iso.refl (F.obj A)) η[A] η[F.obj A] :=
  ⟨by simp [unitIso]⟩

instance IsImage.mul [MonObj A] : IsImage (prodIso (Iso.refl (F.obj A)) (Iso.refl (F.obj A)))
    (Iso.refl (F.obj A)) μ[A] μ[F.obj A] :=
  ⟨by simp [prodIso_hom]⟩

instance IsImage.counit [ComonObj A] : IsImage (Iso.refl (F.obj A)) unitIso ε[A] ε[F.obj A] :=
  ⟨by simp [unitIso]⟩

instance IsImage.comul [ComonObj A] : IsImage (Iso.refl (F.obj A))
    (prodIso (Iso.refl (F.obj A)) (Iso.refl (F.obj A))) Δ[A] Δ[F.obj A] :=
  ⟨by simp [prodIso_hom]⟩

end Algebra

end Monoidal

variable [BraidedCategory C] [BraidedCategory D] {G : C ⥤ D} [G.Braided]

section Braided

variable {i : X' ≅ G.obj X} {j : Y' ≅ G.obj Y}

instance IsImage.braiding_hom :
    IsImage (prodIso i j) (prodIso j i) (β_ X Y).hom (β_ X' Y').hom :=
  ⟨by simp [prodIso_hom]⟩

instance IsImage.braiding_inv :
    IsImage (prodIso j i) (prodIso i j) (β_ X Y).inv (β_ X' Y').inv :=
  IsImage.inv IsImage.braiding_hom

instance IsImage.tensorObj_one [MonObj X] [MonObj Y] [MonObj X'] [MonObj Y']
    [IsImage unitIso i η[X] η[X']] [IsImage unitIso j η[Y] η[Y']] :
    IsImage unitIso (prodIso i j) η[X ⊗ Y] η[X' ⊗ Y'] := by
  rw [MonObj.tensorObj.one_def, MonObj.tensorObj.one_def]
  infer_instance

instance IsImage.tensorObj_mul [MonObj X] [MonObj Y] [MonObj X'] [MonObj Y']
    [IsImage (prodIso i i) i μ[X] μ[X']] [IsImage (prodIso j j) j μ[Y] μ[Y']] :
    IsImage (prodIso (prodIso i j) (prodIso i j)) (prodIso i j) μ[X ⊗ Y] μ[X' ⊗ Y'] := by
  rw [MonObj.tensorObj.mul_def, MonObj.tensorObj.mul_def, tensorμ, tensorμ]
  infer_instance

variable {A M N : C} {A' M' N' : D} {a : A' ≅ G.obj A} {m : M' ≅ G.obj M} {n : N' ≅ G.obj N}

instance IsImage.actFirstRight {ov : Bool} {r : M ⊗ A ⟶ M} {r' : M' ⊗ A' ⟶ M'}
    [IsImage (prodIso m a) m r r'] : IsImage (prodIso (prodIso m n) a) (prodIso m n)
      (actFirstRight ov r N) (actFirstRight ov r' N') := by
  unfold DefectTQFT.actFirstRight
  cases ov <;> dsimp only [BraidedCategory.crossLeftwards, Iso.symm_hom] <;> infer_instance

variable [MonObj A] [MonObj A'] [IsImage unitIso a η[A] η[A']] {r : M ⊗ (A ⊗ A) ⟶ M}
  {r' : M' ⊗ (A' ⊗ A') ⟶ M'} [IsImage (prodIso m (prodIso a a)) m r r']

instance IsImage.actFactorFst : IsImage (prodIso m a) m (actFactorFst r) (actFactorFst r') := by
  unfold DefectTQFT.actFactorFst
  infer_instance

instance IsImage.actFactorSnd : IsImage (prodIso m a) m (actFactorSnd r) (actFactorSnd r') := by
  unfold DefectTQFT.actFactorSnd
  infer_instance

end Braided

variable [RightRigidCategory C] [RightRigidCategory D]

section Ribbon

variable {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} [h : Fact (TensorCat.PreservesTwist G θ θ')]

instance IsImage.twist {i : X' ≅ G.obj X} : IsImage i i (θ.hom.app X) (θ'.hom.app X') :=
  ⟨by rw [h.out]; exact (θ'.hom.naturality i.hom).symm⟩

instance IsImage.evaluationTwisted : IsImage (prodIso (Iso.refl (G.obj X)) (dualIso G X)) unitIso
    (evaluationTwisted θ X) (evaluationTwisted θ' (G.obj X)) := by
  have h₁ : IsImage (prodIso (Iso.refl (G.obj X)) (dualIso G X))
      (prodIso (Iso.refl (G.obj X)) (dualIso G X)) (θ.hom.app X ▷ (Xᘁ : C))
      (θ'.hom.app (G.obj X) ▷ ((G.obj X)ᘁ : D)) := IsImage.whiskerRight
  exact IsImage.comp (hf := h₁)

instance IsImage.coevaluationTwisted : IsImage unitIso
    (prodIso (dualIso G X) (Iso.refl (G.obj X))) (TensorCat.coevaluationTwisted θ X)
      (TensorCat.coevaluationTwisted θ' (G.obj X)) := by
  unfold TensorCat.coevaluationTwisted
  infer_instance

variable {A : C} {A' : D} {a : A' ≅ G.obj A}

omit h in
instance IsImage.dualActLeft {l : A ⊗ X ⟶ X} {l' : A' ⊗ G.obj X ⟶ G.obj X}
    [IsImage (prodIso a (Iso.refl (G.obj X))) (Iso.refl (G.obj X)) l l'] :
    IsImage (prodIso (dualIso G X) a) (dualIso G X) (dualActLeft l) (dualActLeft l') := by
  simp only [DefectTQFT.dualActLeft, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

instance IsImage.dualActRight {r : X ⊗ A ⟶ X} {r' : G.obj X ⊗ A' ⟶ G.obj X}
    [IsImage (prodIso (Iso.refl (G.obj X)) a) (Iso.refl (G.obj X)) r r'] :
    IsImage (prodIso a (dualIso G X)) (dualIso G X) (dualActRight θ r) (dualActRight θ' r') := by
  simp only [DefectTQFT.dualActRight, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

variable {T : C} {f : T ⊗ T ⟶ T ⊗ T} {f' : G.obj T ⊗ G.obj T ⟶ G.obj T ⊗ G.obj T}
  [IsImage (prodIso (Iso.refl (G.obj T)) (Iso.refl (G.obj T)))
    (prodIso (Iso.refl (G.obj T)) (Iso.refl (G.obj T))) f f']

instance IsImage.crossedCap : IsImage (prodIso (Iso.refl (G.obj T)) (dualIso G T))
    (prodIso (Iso.refl (G.obj T)) (dualIso G T)) (crossedCap θ f) (crossedCap θ' f') := by
  simp only [DefectTQFT.crossedCap, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

instance IsImage.crossedCup : IsImage (prodIso (Iso.refl (G.obj T)) (dualIso G T))
    (prodIso (Iso.refl (G.obj T)) (dualIso G T)) (crossedCup θ f) (crossedCup θ' f') := by
  simp only [DefectTQFT.crossedCup, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

omit h in
instance IsImage.bentLeftTop : IsImage (prodIso (dualIso G T) (Iso.refl (G.obj T)))
    (prodIso (Iso.refl (G.obj T)) (dualIso G T)) (bentLeftTop f) (bentLeftTop f') := by
  simp only [DefectTQFT.bentLeftTop, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

instance IsImage.bentLeftBottom : IsImage (prodIso (Iso.refl (G.obj T)) (dualIso G T))
    (prodIso (dualIso G T) (Iso.refl (G.obj T))) (bentLeftBottom θ f) (bentLeftBottom θ' f') := by
  simp only [DefectTQFT.bentLeftBottom, monoidalComp, MonoidalCoherence.iso, Iso.symm_hom,
    Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  infer_instance

variable [MonObj A] [MonObj (G.obj A)]
  [IsImage (prodIso (Iso.refl (G.obj A)) (Iso.refl (G.obj A))) (Iso.refl (G.obj A)) μ[A] μ[G.obj A]]
  {e : A ⟶ 𝟙_ C} {e' : G.obj A ⟶ 𝟙_ D} [IsImage (Iso.refl (G.obj A)) unitIso e e']

omit h in
instance IsImage.pairingMapRight : IsImage (Iso.refl (G.obj A)) (dualIso G A)
    (TensorCat.pairingMapRight A e) (TensorCat.pairingMapRight (G.obj A) e') := by
  unfold TensorCat.pairingMapRight
  infer_instance

instance IsImage.pairingMapLeft : IsImage (Iso.refl (G.obj A)) (dualIso G A)
    (TensorCat.pairingMapLeft A θ e) (TensorCat.pairingMapLeft (G.obj A) θ' e') := by
  unfold TensorCat.pairingMapLeft
  infer_instance

end Ribbon

section Datum

variable (G)

/-- The image of an endomorphism of the unit object. -/
def unitMap : End (𝟙_ C) →* End (𝟙_ D) where
  toFun f := Functor.LaxMonoidal.ε G ≫ G.map f ≫ Functor.OplaxMonoidal.η G
  map_one' := by simp [End.one_def]
  map_mul' f g := by simp [End.mul_def]

instance IsImage.smul_one {φ : (End (𝟙_ C))ˣ} {n : ℤ} : IsImage (F := G) unitIso unitIso
    (((φ ^ n : (End (𝟙_ C))ˣ) : End (𝟙_ C)) • (1 : End (𝟙_ C)))
    (((Units.map (unitMap G) φ ^ n : (End (𝟙_ D))ˣ) : End (𝟙_ D)) • (1 : End (𝟙_ D))) := by
  have h (f : End (𝟙_ C)) : IsImage (F := G) unitIso unitIso f (unitMap G f) :=
    ⟨by simp [unitIso, unitMap]⟩
  rw [← map_zpow, smul_eq_mul, smul_eq_mul, _root_.mul_one, _root_.mul_one]
  exact h _

/-- The image of an endomorphism of a product. -/
def mapEnd {T : C} (f : T ⊗ T ⟶ T ⊗ T) : G.obj T ⊗ G.obj T ⟶ G.obj T ⊗ G.obj T :=
  Functor.LaxMonoidal.μ G T T ≫ G.map f ≫ Functor.OplaxMonoidal.δ G T T

instance IsImage.mapEnd {T : C} {f : T ⊗ T ⟶ T ⊗ T} :
    IsImage (prodIso (Iso.refl (G.obj T)) (Iso.refl (G.obj T)))
      (prodIso (Iso.refl (G.obj T)) (Iso.refl (G.obj T))) f (mapEnd G f) :=
  ⟨by simp [prodIso_hom, PushForward.mapEnd]⟩

variable {A M : C}

/-- The image of a left action. -/
def mapActLeft (l : A ⊗ M ⟶ M) : G.obj A ⊗ G.obj M ⟶ G.obj M :=
  Functor.LaxMonoidal.μ G A M ≫ G.map l

instance IsImage.mapActLeft {l : A ⊗ M ⟶ M} : IsImage (prodIso (Iso.refl (G.obj A))
    (Iso.refl (G.obj M))) (Iso.refl (G.obj M)) l (mapActLeft G l) :=
  ⟨by simp [prodIso_hom, PushForward.mapActLeft]⟩

/-- The image of a right action of a product. -/
def mapActRight (r : M ⊗ (A ⊗ A) ⟶ M) : G.obj M ⊗ (G.obj A ⊗ G.obj A) ⟶ G.obj M :=
  G.obj M ◁ Functor.LaxMonoidal.μ G A A ≫ Functor.LaxMonoidal.μ G M (A ⊗ A) ≫ G.map r

instance IsImage.mapActRight {r : M ⊗ (A ⊗ A) ⟶ M} :
    IsImage (prodIso (Iso.refl (G.obj M)) (prodIso (Iso.refl (G.obj A)) (Iso.refl (G.obj A))))
      (Iso.refl (G.obj M)) r (mapActRight G r) :=
  ⟨by simp [prodIso_hom, PushForward.mapActRight]⟩

open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj FrobeniusObj.map

variable [MonObj A] (m : BimoduleStructure A (A ⊗ A) M)

/-- The image of a bimodule. -/
def bimodule : BimoduleStructure (G.obj A) (G.obj A ⊗ G.obj A) (G.obj M) :=
  let a := Iso.refl (G.obj A)
  let i := Iso.refl (G.obj M)
  { actLeft := mapActLeft G m.actLeft
    actRight := mapActRight G m.actRight
    one_actLeft := IsImage.eq (prodIso unitIso i) m.one_actLeft
    mul_actLeft := IsImage.eq (prodIso (prodIso a a) i) m.mul_actLeft
    actRight_one := IsImage.eq (prodIso i unitIso) m.actRight_one
    actRight_mul := IsImage.eq (prodIso i (prodIso (prodIso a a) (prodIso a a))) m.actRight_mul
    actLeft_actRight := IsImage.eq (prodIso (prodIso a i) (prodIso a a)) m.actLeft_actRight }

instance IsImage.bimodule_actLeft : IsImage (prodIso (Iso.refl (G.obj A)) (Iso.refl (G.obj M)))
    (Iso.refl (G.obj M)) m.actLeft (bimodule G m).actLeft :=
  IsImage.mapActLeft G

instance IsImage.bimodule_actRight : IsImage (prodIso (Iso.refl (G.obj M))
    (prodIso (Iso.refl (G.obj A)) (Iso.refl (G.obj A)))) (Iso.refl (G.obj M)) m.actRight
      (bimodule G m).actRight :=
  IsImage.mapActRight G

variable {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}

/-- **The image of a special orbifold datum under a ribbon functor.** -/
def datum (hG : TensorCat.IsRibbonFunctor G θ θ') (O : SpecialOrbifoldDatum (End (𝟙_ C)) θ) :
    SpecialOrbifoldDatum (End (𝟙_ D)) θ' :=
  have : Fact (TensorCat.PreservesTwist G θ θ') := ⟨hG.2.2⟩
  let a := Iso.refl (G.obj O.A)
  let t := Iso.refl (G.obj O.T)
  { exists_mulEquiv_end := ⟨MulEquiv.refl _, fun c => (_root_.mul_one c).symm⟩
    isRibbon := hG.2.1
    A := G.obj O.A
    comul_mul := IsImage.eq a O.comul_mul
    symmetric := IsImage.eq a O.symmetric
    T := G.obj O.T
    bimodule := bimodule G O.bimodule
    alpha := mapEnd G O.alpha
    alphaBar := mapEnd G O.alphaBar
    psi := G.mapIso O.psi
    phi := Units.map (unitMap G) O.phi
    psi_mul_left := IsImage.eq (prodIso a a) O.psi_mul_left
    psi_mul_right := IsImage.eq (prodIso a a) O.psi_mul_right
    contraction_alpha := IsImage.eq (prodIso t t) O.contraction_alpha
    alpha_contraction := IsImage.eq (prodIso t t) O.alpha_contraction
    contraction_alphaBar := IsImage.eq (prodIso t t) O.contraction_alphaBar
    alphaBar_contraction := IsImage.eq (prodIso t t) O.alphaBar_contraction
    alpha_left := IsImage.eq (prodIso a (prodIso t t)) O.alpha_left
    alpha_right_first := IsImage.eq (prodIso (prodIso t t) a) O.alpha_right_first
    alpha_right_second := IsImage.eq (prodIso (prodIso t t) a) O.alpha_right_second
    alpha_right_third := IsImage.eq (prodIso (prodIso t t) a) O.alpha_right_third
    alphaBar_left := IsImage.eq (prodIso a (prodIso t t)) O.alphaBar_left
    alphaBar_right_first := IsImage.eq (prodIso (prodIso t t) a) O.alphaBar_right_first
    alphaBar_right_second := IsImage.eq (prodIso (prodIso t t) a) O.alphaBar_right_second
    alphaBar_right_third := IsImage.eq (prodIso (prodIso t t) a) O.alphaBar_right_third
    pentagon := IsImage.eq (prodIso (prodIso t t) t) O.pentagon
    alphaBar_alpha := IsImage.eq (prodIso t t) O.alphaBar_alpha
    alpha_alphaBar := IsImage.eq (prodIso t t) O.alpha_alphaBar
    crossed_alpha_alphaBar := IsImage.eq (prodIso t (dualIso G O.T)) O.crossed_alpha_alphaBar
    crossed_alphaBar_alpha := IsImage.eq (prodIso t (dualIso G O.T)) O.crossed_alphaBar_alpha
    bent_alpha_alphaBar := IsImage.eq (prodIso (dualIso G O.T) t) O.bent_alpha_alphaBar
    bent_alphaBar_alpha := IsImage.eq (prodIso t (dualIso G O.T)) O.bent_alphaBar_alpha
    loop_fst_snd := IsImage.eq a O.loop_fst_snd
    loop_zero_fst := IsImage.eq a O.loop_zero_fst
    loop_zero_snd := IsImage.eq a O.loop_zero_snd }

end Datum

end FurtherNotions.PushForward

end
