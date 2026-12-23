import Canon.Bridge.Proofs.TensorCat.Pivotal
import Canon.FrobeniusSchur.GeneralizedIndicator
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Other.Proofs.Category.FSIndicator.Generalized

/-!
# Generalized Frobenius–Schur indicators

The generalized indicator of an object `V` of a pivotal category, for an object `X` of the Drinfeld
centre, is the trace of a power of a rotation of the morphisms from `X` to a tensor power of `V`.
In `Canon.generalizedIndicator` the rotation is a partial trace: a loop `V` is laid around the whole
morphism.  In `FrobeniusSchur.generalizedIndicator` a pair of dual factors is created beside `X` and
one of them is carried past `X`.  Since the half-braiding of `X` is natural and multiplicative, the
two rotations are the same operator, and so the indicators are equal, for all objects, all pairs of
integers and all pivotal structures.

## Main results

* `Published.Links.GeneralizedIndicator.pivotalEquiv`: the two forms of a pivotal structure.
* `Published.Links.GeneralizedIndicator.conj_rotationPow`: the rotations agree.
* `Published.Links.GeneralizedIndicator.generalizedIndicator_eq`: the indicators agree.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published.Links.GeneralizedIndicator

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-! ### Tensor powers -/

/-- The identification of the two tensor powers `Canon.tensorPow V n` and `BraidRep.tensorPow V n`
of an object, both bracketed to the right. -/
def powIso (V : C) : ∀ n : ℕ, Canon.tensorPow V n ≅ BraidRep.tensorPow V n
  | 0 => Iso.refl _
  | n + 1 => whiskerLeftIso V (powIso V n)

omit [MonoidalCategory C] in
/-- If two isomorphisms form a commuting square with two morphisms, so do their inverses. -/
theorem inv_square {S S' T T' : C} {s : T ≅ S} {s' : T' ≅ S'} {e : T ⟶ T'} {e' : S ⟶ S'}
    (h : s.hom ≫ e' = e ≫ s'.hom) : s.inv ≫ e = e' ≫ s'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A commuting square of morphisms that carry a factor from right to left gives one with a further
factor on the left. -/
theorem whisker_square {V S S' T T' : C} {e : T ⟶ T'} {e' : S ⟶ S'} {s : T ⊗ V ⟶ S}
    {s' : T' ⊗ V ⟶ S'} (h : s ≫ e' = e ▷ V ≫ s') :
    ((α_ V T V).hom ≫ V ◁ s) ≫ V ◁ e' = (V ◁ e) ▷ V ≫ (α_ V T' V).hom ≫ V ◁ s' := by
  rw [Category.assoc, ← whiskerLeft_comp, h]
  simp

/-- The isomorphisms that carry a factor from the right of a tensor power to its left agree. -/
theorem tensorPowSuccIso_hom_comp (V : C) : ∀ n : ℕ,
    (Canon.tensorPowSuccIso V n).hom ≫ V ◁ (powIso V n).hom =
      (powIso V n).hom ▷ V ≫ (FrobeniusSchur.tensorPowShift V n).hom
  | 0 => by
    change ((λ_ V).hom ≫ (ρ_ V).inv) ≫ V ◁ 𝟙 _ = 𝟙 _ ▷ V ≫ (λ_ V).hom ≫ (ρ_ V).inv
    simp
  | n + 1 => whisker_square (tensorPowSuccIso_hom_comp V n)

/-! ### Rotations -/

/-- Creating a pair `A ⊗ B` to the right of `X` and carrying `A` past `X` gives the same as creating
the pair to the left of `X` and carrying `B` back past `X`. -/
theorem crossing_pair (X : Center C) {A B : C} (d : 𝟙_ C ⟶ A ⊗ B) :
    (ρ_ X.1).inv ≫ X.1 ◁ d ≫ (α_ X.1 A B).inv ≫ (X.2.β A).hom ▷ B ≫ (α_ A X.1 B).hom =
      (λ_ X.1).inv ≫ d ▷ X.1 ≫ (α_ A B X.1).hom ≫ A ◁ (X.2.β B).inv := by
  have h := X.2.naturality d
  rw [TensorCat.halfBraiding_unit_hom, X.2.monoidal] at h
  rw [← cancel_mono (A ◁ (X.2.β B).hom), ← cancel_mono (α_ A B X.1).inv]
  simp only [Category.assoc] at h ⊢
  rw [h]
  simp

section Pivotal

variable [RightRigidCategory C]

variable (C) in
/-- The pivotal structures `CategoryTheory.PivotalCategoryB` and `Canon.PivotalCategory` are the
same: both are given by the pivotal isomorphisms, with the same laws. -/
def pivotalEquiv : PivotalCategoryB C ≃ Canon.PivotalCategory C where
  toFun _ := PivotalCategoryB.toOther C
  invFun P := ⟨P.pivotalIso, P.pivotalIso_naturality, P.pivotalIso_tensor⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [PivotalCategoryB C]

/-- Laying a loop `V` around a morphism from `X` from the left is the same as creating a dual pair
to the right of `X` and carrying its first factor past `X`. -/
theorem leftPartialTrace_comp (X : Center C) (V : C) {T T' : C} {e : T ⟶ T'}
    {s : T ⊗ V ⟶ V ⊗ T} {s' : T' ⊗ V ⟶ V ⊗ T'} (h : s ≫ V ◁ e = e ▷ V ≫ s') (f : X.1 ⟶ T) :
    letI := PivotalCategoryB.toOther C
    Canon.leftPartialTrace V ((X.2.β V).inv ≫ f ▷ V ≫ s) ≫ e =
      FrobeniusSchur.generalizedIndicator.around X
        (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫ (Vᘁ : C) ◁ (PivotalCategoryB.pivotalIso V).inv) (f ≫ e) ≫
        (Vᘁ : C) ◁ s' ≫ (α_ (Vᘁ : C) V T').inv ≫ ε_ V (Vᘁ : C) ▷ T' ≫ (λ_ T').hom := by
  let _ := PivotalCategoryB.toOther C
  have hs : (α_ (Vᘁ : C) V T).inv ≫ ε_ V (Vᘁ : C) ▷ T ≫ (λ_ T).hom ≫ e =
      (Vᘁ : C) ◁ V ◁ e ≫ (α_ (Vᘁ : C) V T').inv ≫ ε_ V (Vᘁ : C) ▷ T' ≫ (λ_ T').hom := by
    rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
    simp
  have key := congrArg (fun g => g ≫ (Vᘁ : C) ◁ ((f ≫ e) ▷ V ≫ s') ≫ (α_ (Vᘁ : C) V T').inv ≫
    ε_ V (Vᘁ : C) ▷ T' ≫ (λ_ T').hom) (crossing_pair X (Canon.pivotalCoevaluation V))
  rw [Canon.leftPartialTrace]
  simp only [Category.assoc, hs, ← whiskerLeft_comp_assoc, h] at key ⊢
  simp only [comp_whiskerRight, Category.assoc, whiskerLeft_comp] at key ⊢
  rw [← key]
  simp only [FrobeniusSchur.generalizedIndicator.around, Canon.pivotalCoevaluation,
    whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rfl

/-- Laying a loop `V` around a morphism from `X` from the right is the same as creating a dual pair
to the right of `X` and carrying its first factor `V` past `X`. -/
theorem rightPartialTrace_comp (X : Center C) (V : C) {T T' : C} {e : T ⟶ T'}
    {s : V ⊗ T ⟶ T ⊗ V} {s' : V ⊗ T' ⟶ T' ⊗ V} (h : s ≫ e ▷ V = V ◁ e ≫ s') (f : X.1 ⟶ T) :
    letI := PivotalCategoryB.toOther C
    Canon.rightPartialTrace V ((X.2.β V).hom ≫ V ◁ f ≫ s) ≫ e =
      FrobeniusSchur.generalizedIndicator.around X (η_ V (Vᘁ : C)) (f ≫ e) ≫
        (α_ V T' (Vᘁ : C)).inv ≫ s' ▷ (Vᘁ : C) ≫ (α_ T' V (Vᘁ : C)).hom ≫
        T' ◁ ((PivotalCategoryB.pivotalIso V).hom ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ≫
        (ρ_ T').hom := by
  let _ := PivotalCategoryB.toOther C
  have hs : (α_ T V (Vᘁ : C)).hom ≫ T ◁ Canon.pivotalEvaluation V ≫ (ρ_ T).hom ≫ e =
      e ▷ V ▷ (Vᘁ : C) ≫ (α_ T' V (Vᘁ : C)).hom ≫ T' ◁ Canon.pivotalEvaluation V ≫
        (ρ_ T').hom := by
    rw [← rightUnitor_naturality, whisker_exchange_assoc]
    simp
  rw [Canon.rightPartialTrace]
  simp only [Category.assoc, hs, ← comp_whiskerRight_assoc, h]
  simp only [FrobeniusSchur.generalizedIndicator.around, Canon.pivotalEvaluation,
    comp_whiskerRight, Category.assoc, whiskerLeft_comp, whisker_assoc, Iso.inv_hom_id_assoc]
  rfl

end Pivotal

/-! ### Indicators -/

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The identification of the morphisms from `X` to the two tensor powers of `V`. -/
def homEquiv (X : Center C) (V : C) (n : ℕ) :
    (X.1 ⟶ Canon.tensorPow V n) ≃ₗ[k] (X.1 ⟶ BraidRep.tensorPow V n) :=
  Linear.homCongr k (Iso.refl X.1) (powIso V n)

theorem homEquiv_apply (X : Center C) (V : C) (n : ℕ) (f : X.1 ⟶ Canon.tensorPow V n) :
    homEquiv k X V n f = f ≫ (powIso V n).hom :=
  congrArg (· ≫ (powIso V n).hom) (Category.id_comp f)

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- The rotations that take the first tensor factor to the last place are the same operator. -/
theorem conj_rotateForward (X : Center C) (V : C) (n : ℕ) :
    letI := PivotalCategoryB.toOther C
    (homEquiv k X V n).conjRingEquiv (Canon.rotateForward k X V n) =
      FrobeniusSchur.generalizedIndicator.turn k X V n := by
  let _ := PivotalCategoryB.toOther C
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := (homEquiv k X V n).surjective g
  rw [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_apply_apply, homEquiv_apply,
    homEquiv_apply]
  exact leftPartialTrace_comp X V (tensorPowSuccIso_hom_comp V n) f

/-- The rotations that take the last tensor factor to the first place are the same operator. -/
theorem conj_rotateBackward (X : Center C) (V : C) (n : ℕ) :
    letI := PivotalCategoryB.toOther C
    (homEquiv k X V n).conjRingEquiv (Canon.rotateBackward k X V n) =
      FrobeniusSchur.generalizedIndicator.turnBack k X V n := by
  let _ := PivotalCategoryB.toOther C
  refine LinearMap.ext fun g => ?_
  obtain ⟨f, rfl⟩ := (homEquiv k X V n).surjective g
  rw [LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_apply_apply, homEquiv_apply,
    homEquiv_apply]
  exact rightPartialTrace_comp X V (inv_square (tensorPowSuccIso_hom_comp V n)) f

/-- The rotations by any number of steps, forwards or backwards, are the same operator. -/
theorem conj_rotationPow (X : Center C) (V : C) (n : ℕ) (l : ℤ) :
    letI := PivotalCategoryB.toOther C
    (homEquiv k X V n).conjRingEquiv (Canon.rotationPow k X V n l) =
      FrobeniusSchur.generalizedIndicator.operatorNat k X V n l := by
  let _ := PivotalCategoryB.toOther C
  cases l with
  | ofNat j =>
    refine (map_pow _ (Canon.rotateForward k X V n) j).trans ?_
    rw [conj_rotateForward]
    exact (if_pos (Int.natCast_nonneg j)).symm
  | negSucc j =>
    refine (map_pow _ (Canon.rotateBackward k X V n) (j + 1)).trans ?_
    rw [conj_rotateBackward]
    exact (if_neg (Int.negSucc_not_nonneg j).1).symm

/-- **The generalized Frobenius–Schur indicators agree.** For every pivotal structure on a linear
category, every object `X` of the centre, every object `V` and all integers `m` and `l`, the
indicators `Canon.generalizedIndicator` and `FrobeniusSchur.generalizedIndicator` are equal. Every
pivotal structure of the first kind is the image of one of the second (`pivotalEquiv`). -/
theorem generalizedIndicator_eq (X : Center C) (V : C) (m l : ℤ) :
    letI := pivotalEquiv C inferInstance
    Canon.generalizedIndicator k X V m l = FrobeniusSchur.generalizedIndicator k X V m l := by
  let _ := PivotalCategoryB.toOther C
  cases m with
  | ofNat n =>
    refine (LinearMap.trace_conj' _ (homEquiv k X V n)).symm.trans ?_
    exact congrArg (LinearMap.trace k _) (conj_rotationPow k X V n l)
  | negSucc n =>
    refine (LinearMap.trace_conj' _ (homEquiv k X (Vᘁ : C) (n + 1))).symm.trans ?_
    exact congrArg (LinearMap.trace k _) (conj_rotationPow k X (Vᘁ : C) (n + 1) (-l))

end Published.Links.GeneralizedIndicator
