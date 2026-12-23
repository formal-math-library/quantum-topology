/-
The half-braiding and the unit of a coend in terms of its coaction.
-/
import Canon.CategoryTheory.Monoidal.Center.InducedObject
import Canon.Lemmas.Links3.Category.DualCoendCentre
import Canon.Lemmas.TensorCat.BraidingTranspose
import Canon.Lemmas.TensorCat.Shimizu.CentrePairing
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Published3.Category.UniversalCoaction
import Canon.TensorCat.CoendAntipode

/-!
# The half-braiding and the unit of a coend, from its coactions

Let `F` be an object of a monoidal category with left duals, with morphisms `i_L : L ⊗ L∨ ⟶ F`. If
the coactions on the objects `L∨` extend to a natural family `δ_Z : Z ⟶ Z ⊗ F`, then the family
determines the half-braiding of the coend and its unit.

* `Published.Links.Coend.slide_comp`: a morphism `F ⊗ U ⟶ U ⊗ F` that turns `δ_Z` into `δ_{Z ⊗ U}`
  undoes the morphism with which `U` passes the components of the coend.
* `Published.Links.Coend.coendUnit_eq_inclusion`: the unit of the coend.
* `Published.Links.Coend.isInducedObject`, `Published.Links.Coend.whiskerRight_comp_β`: in a rigid
  category the coend with its half-braiding is the value at the unit object of the left adjoint of
  forgetting half-braidings, and the half-braiding after the unit is the universal coaction.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open Published3 (dualCoendSlide universalCoaction)

namespace Published.Links.Coend

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism that a coaction comes from is the coaction followed by the evaluation. -/
theorem whiskerLeft_coaction_comp_evaluation [LeftRigidCategory C] {F : C}
    (i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F) (L : C) :
    L ◁ dualCoaction i L ≫ (α_ L (ᘁL : C) F).inv ≫ ε_ (ᘁL : C) L ▷ F ≫ (λ_ F).hom = i L :=
  (tensorLeftHomEquiv (ᘁL : C) (ᘁL : C) L F).symm_apply_apply (i L)

/-- Let `δ_Z : Z ⟶ Z ⊗ F` be a natural family which is the coaction of the coend on the objects
`L∨`. If `σ : F ⊗ U ⟶ U ⊗ F` turns `δ_Z` into `δ_{Z ⊗ U}`, then it undoes the morphism with which
`U` passes the components of the coend. -/
theorem slide_comp [LeftRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}
    (δ : ∀ Z : C, Z ⟶ Z ⊗ F) (hδ : ∀ {Z Z' : C} (f : Z ⟶ Z'), f ≫ δ Z' = δ Z ≫ f ▷ F)
    (hi : ∀ L : C, dualCoaction i L = δ (ᘁL : C)) {U : C} (σ : F ⊗ U ⟶ U ⊗ F)
    (hσ : ∀ Z : C, δ Z ▷ U ≫ (α_ Z F U).hom ≫ Z ◁ σ = δ (Z ⊗ U) ≫ (α_ Z U F).hom) (L : C) :
    dualCoendSlide i U L ≫ σ = U ◁ i L := by
  -- the morphism `L∨ ⟶ (U ⊗ L)∨ ⊗ U`
  set m : (ᘁL : C) ⟶ (ᘁ(U ⊗ L) : C) ⊗ U :=
    (ρ_ (ᘁL : C)).inv ≫ (ᘁL : C) ◁ η_ (ᘁU : C) U ≫ (α_ (ᘁL : C) (ᘁU : C) U).inv ≫
      (leftDualTensorIso U L).inv ▷ U with hm
  have h₁ : ∀ L : C, L ◁ δ (ᘁL : C) ≫ (α_ L (ᘁL : C) F).inv ≫ ε_ (ᘁL : C) L ▷ F ≫ (λ_ F).hom =
      i L := fun L => by rw [← hi]; exact whiskerLeft_coaction_comp_evaluation i L
  have h₂ : (U ⊗ L) ◁ m ≫ (α_ (U ⊗ L) (ᘁ(U ⊗ L) : C) U).inv ≫ ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L) ▷ U ≫
      (λ_ U).hom = (α_ U L (ᘁL : C)).hom ≫ U ◁ ε_ (ᘁL : C) L ≫ (ρ_ U).hom := by
    rw [hm]
    calc
      _ = 𝟙 _ ⊗≫ ((U ⊗ L) ⊗ (ᘁL : C)) ◁ η_ (ᘁU : C) U ⊗≫
            ((U ⊗ L) ◁ (leftDualTensorIso U L).inv ≫ ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L)) ▷ U ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ U ◁ ((L ⊗ (ᘁL : C)) ◁ η_ (ᘁU : C) U ≫ ε_ (ᘁL : C) L ▷ ((ᘁU : C) ⊗ U)) ⊗≫
            ε_ (ᘁU : C) U ▷ U ⊗≫ 𝟙 _ := by
        rw [leftDualTensorIso_inv_comp_evaluation]; monoidal
      _ = 𝟙 _ ⊗≫ U ◁ ε_ (ᘁL : C) L ⊗≫ (U ◁ η_ (ᘁU : C) U ⊗≫ ε_ (ᘁU : C) U ▷ U) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = _ := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  have h₃ : dualCoendSlide i U L = (α_ U L (ᘁL : C)).inv ≫ (U ⊗ L) ◁ m ≫
      (α_ (U ⊗ L) (ᘁ(U ⊗ L) : C) U).inv ≫ i (U ⊗ L) ▷ U := by
    rw [dualCoendSlide, hm]
    monoidal
  rw [h₃, ← h₁ (U ⊗ L)]
  calc
    _ = 𝟙 _ ⊗≫ (U ⊗ L) ◁ m ⊗≫ ((U ⊗ L) ◁ δ (ᘁ(U ⊗ L) : C)) ▷ U ⊗≫
          (ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L) ▷ (F ⊗ U) ≫ 𝟙_ C ◁ σ) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ L) ◁ m ⊗≫ (U ⊗ L) ◁ (δ (ᘁ(U ⊗ L) : C) ▷ U ≫ (α_ _ F U).hom ≫ _ ◁ σ) ⊗≫
          ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L) ▷ (U ⊗ F) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ L) ◁ (m ≫ δ ((ᘁ(U ⊗ L) : C) ⊗ U)) ⊗≫
          ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L) ▷ (U ⊗ F) ⊗≫ 𝟙 _ := by
      rw [hσ]; monoidal
    _ = 𝟙 _ ⊗≫ (U ⊗ L) ◁ δ (ᘁL : C) ⊗≫ ((U ⊗ L) ◁ m ≫ (α_ (U ⊗ L) (ᘁ(U ⊗ L) : C) U).inv ≫
          ε_ (ᘁ(U ⊗ L) : C) (U ⊗ L) ▷ U ≫ (λ_ U).hom) ▷ F ⊗≫ 𝟙 _ := by
      rw [hδ]; monoidal
    _ = U ◁ (L ◁ δ (ᘁL : C) ≫ (α_ L (ᘁL : C) F).inv ≫ ε_ (ᘁL : C) L ▷ F ≫ (λ_ F).hom) := by
      rw [h₂]; monoidal
    _ = _ := by rw [h₁]

/-- The universal family of a conjugation coend of the unit object, as a family `Z ⟶ Z ⊗ T`, at a
tensor product. -/
theorem u_tensor (K : ConjCoend (𝟙_ C)) (Z U : C) :
    ((λ_ Z).inv ≫ K.u Z) ▷ U ≫ (α_ Z K.T U).hom ≫ Z ◁ K.β U =
      ((λ_ (Z ⊗ U)).inv ≫ K.u (Z ⊗ U)) ≫ (α_ Z U K.T).hom := by
  simp only [comp_whiskerRight_assoc, K.u_β, leftUnitor_tensor_inv, Category.assoc]

/-- The unit of the coend is the inclusion of the unit object into its conjugation coend. -/
theorem coendUnit_eq_inclusion [LeftRigidCategory C] (K : ConjCoend (𝟙_ C))
    {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ K.T}
    (hi : ∀ L : C, dualCoaction i L = (λ_ (ᘁL : C)).inv ≫ K.u (ᘁL : C)) :
    coendUnit (𝟭 C) i = K.ι := by
  let : HasLeftDual (𝟙_ C) := LeftRigidCategory.leftDual (𝟙_ C)
  set e : 𝟙_ C ⟶ (ᘁ(𝟙_ C) : C) := η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (ρ_ _).hom with he
  have h₁ : coendUnit (𝟭 C) i = e ≫ (λ_ _).inv ≫ i (𝟙_ C) := by
    simp [coendUnit, e]
  have h₂ : e ≫ dualCoaction i (𝟙_ C) = ((λ_ (𝟙_ C)).inv ≫ K.u (𝟙_ C)) ≫ e ▷ K.T := by
    rw [hi, leftUnitor_inv_naturality_assoc, K.u_natural, Category.assoc]
  have h₃ : 𝟙_ C ◁ e ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) = (λ_ (𝟙_ C)).hom := by
    have h := ExactPairing.coevaluation_evaluation (ᘁ(𝟙_ C) : C) (𝟙_ C)
    calc
      _ = (𝟙_ C ◁ η_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ≫ (α_ (𝟙_ C) (ᘁ(𝟙_ C) : C) (𝟙_ C)).inv ≫
            ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ 𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom := by
        rw [he]; monoidal
      _ = _ := by
        rw [h]; monoidal
  rw [h₁, ← whiskerLeft_coaction_comp_evaluation i (𝟙_ C)]
  calc
    _ = (λ_ _).inv ≫ 𝟙_ C ◁ (e ≫ dualCoaction i (𝟙_ C)) ≫ (α_ _ _ _).inv ≫
          ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C) ▷ K.T ≫ (λ_ K.T).hom := by monoidal
    _ = (λ_ _).inv ≫ K.u (𝟙_ C) ≫ (λ_ _).inv ≫ (α_ _ _ _).inv ≫
          (𝟙_ C ◁ e ≫ ε_ (ᘁ(𝟙_ C) : C) (𝟙_ C)) ▷ K.T ≫ (λ_ K.T).hom := by
      rw [h₂]; monoidal
    _ = _ := by
      rw [h₃, ConjCoend.ι]; monoidal

section Rigid

open Published3.DualCoend

variable [LeftRigidCategory C] [RightRigidCategory C] {F : C} {i : ∀ L : C, L ⊗ (ᘁL : C) ⟶ F}

/-- The coaction on `L∨` belongs to the universal family of the conjugation coend. -/
theorem dualCoaction_eq (h : IsDualCoend (𝟭 C) F i) (L : C) :
    dualCoaction i L = (λ_ (ᘁL : C)).inv ≫ (conjCoend h).u (ᘁL : C) := by
  have e : dualCoaction i L = coaction i (ᘁL : C) L := by rw [coaction, leg_leftDual]; rfl
  exact (e.trans (coaction_congr h.1 _ _ _)).trans (Iso.inv_hom_id_assoc (λ_ (ᘁL : C)) _).symm

/-- The unit of a coend in a rigid category is the inclusion of the unit object into the conjugation
coend. -/
theorem coendUnit_eq (h : IsDualCoend (𝟭 C) F i) : coendUnit (𝟭 C) i = (conjCoend h).ι :=
  coendUnit_eq_inclusion (conjCoend h) (dualCoaction_eq h)

/-- The coend with its half-braiding is the value at the unit object of the left adjoint of
forgetting half-braidings. -/
theorem isInducedObject (h : IsDualCoend (𝟭 C) F i) :
    Center.IsInducedObject (⟨F, halfBraiding h⟩ : Center C) (coendUnit (𝟭 C) i) := by
  rw [coendUnit_eq h]
  exact fun Y => ((conjCoend h).homEquiv Y).bijective

/-- The half-braiding of the coend after its unit is the universal coaction. -/
theorem whiskerRight_comp_β (h : IsDualCoend (𝟭 C) F i) (Y : C) :
    coendUnit (𝟭 C) i ▷ Y ≫ ((halfBraiding h).β Y).hom =
      (λ_ Y).hom ≫ (universalCoaction (isRightDualCoend_toRightCoendLeg h)).app Y :=
  (congrArg (fun t => t ▷ Y ≫ ((halfBraiding h).β Y).hom) (coendUnit_eq h)).trans
    ((conjCoend h).ι_β Y)

end Rigid

end Published.Links.Coend
