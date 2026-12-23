import Canon.Lemmas.CoendAlgebra.Crossing
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The coaction of the coend algebra, and the exchange of its matrices

In a braided category the coend algebra `F = ∫^V V* ⊗ V` coacts on every object with a dual.  A map
`j : F ⟶ M` into an algebra turns the coaction on `V` into an endomorphism of `V ⊗ M`, which is the
matrix of `V` with entries in `M`.  The relations of these matrices follow from the relations of
the maps `j`.

## Main results

* `FurtherNotions.ModuliAlgebra.operator_fusion`: for a map of algebras, the matrix at `V ⊗ W` is the
  product of those at `V` and at `W`, up to a braiding.
* `FurtherNotions.ModuliAlgebra.operator_exchange_braiding`: the exchange relation of two maps whose
  products are exchanged by the braiding of `F ⊗ F`.
* `FurtherNotions.ModuliAlgebra.operator_exchange_linked`: the exchange relation of two maps whose
  products are exchanged by the linked crossing of `F ⊗ F`.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj

noncomputable section

namespace FurtherNotions.ModuliAlgebra

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  (A : CoendAlgebra C)

/-- The coaction `V ⟶ V ⊗ F` of the coend algebra `F = ∫^V V* ⊗ V` on an object with a right
dual: the coevaluation of `V`, followed by the leg `V* ⊗ V ⟶ F`. -/
def coact (V : C) [HasRightDual V] : V ⟶ V ⊗ A.X :=
  (λ_ V).inv ≫ η_ V (Vᘁ) ▷ V ≫ (α_ V (Vᘁ) V).hom ≫ V ◁ A.ι V

variable {A}

/-- The coaction is natural. -/
theorem coact_naturality {V W : C} [HasRightDual V] [HasRightDual W] (f : V ⟶ W) :
    coact A V ≫ f ▷ A.X = f ≫ coact A W := by
  calc
    _ = (λ_ V).inv ≫ (η_ V (Vᘁ) ≫ f ▷ (Vᘁ : C)) ▷ V ≫ (α_ W (Vᘁ) V).hom ≫ W ◁ A.ι V := by
      simp only [coact, Category.assoc, comp_whiskerRight]
      rw [whisker_exchange, associator_naturality_left_assoc]
    _ = (λ_ V).inv ≫ η_ W (Wᘁ) ▷ V ≫ (α_ W (Wᘁ) V).hom ≫ W ◁ (fᘁ ▷ V ≫ A.ι V) := by
      rw [← coevaluation_comp_rightAdjointMate, comp_whiskerRight, Category.assoc,
        associator_naturality_middle_assoc, whiskerLeft_comp]
    _ = _ := by
      rw [A.dinatural, whiskerLeft_comp, ← associator_naturality_right_assoc,
        ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, coact]

/-- The coefficients of the coaction are the legs of the coend algebra. -/
theorem evaluation_coact (V : C) [HasRightDual V] :
    (Vᘁ : C) ◁ coact A V ≫ (α_ _ _ _).inv ≫ ε_ V (Vᘁ) ▷ A.X ≫ (λ_ A.X).hom = A.ι V := by
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ)) ▷ V ⊗≫ (((Vᘁ : C) ⊗ V) ◁ A.ι V ≫ ε_ V (Vᘁ) ▷ A.X) ⊗≫
          𝟙 _ := by
      rw [coact]; monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ) ⊗≫ ε_ V (Vᘁ) ▷ (Vᘁ : C)) ▷ V ⊗≫ A.ι V := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']; monoidal

/-- The coaction on the unit object is by the unit of `F`. -/
theorem coact_unit : coact A (𝟙_ C) = (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ A.one := by
  have h : η_ (𝟙_ C) ((𝟙_ C)ᘁ : C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [coact, h, A.one_eq]
  change (λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫
    𝟙_ C ◁ A.ι (𝟙_ C) = _
  monoidal

/-- The coaction of the matrix units `V* ⊗ V` on `V`, from the coevaluation of `V`. -/
def coev (V : C) [HasRightDual V] : V ⟶ V ⊗ ((Vᘁ : C) ⊗ V) :=
  (λ_ V).inv ≫ η_ V (Vᘁ) ▷ V ≫ (α_ V (Vᘁ) V).hom

/-- The coaction of the matrix units of a tensor product, from those of its two factors. -/
theorem coev_tensor (V W : C) [HasRightDual V] [HasRightDual W] :
    (coev V ⊗ₘ coev W) ≫ tensorμ V ((Vᘁ : C) ⊗ V) W ((Wᘁ : C) ⊗ W) ≫
        (V ⊗ W) ◁ coendBraid (Vᘁ) V (Wᘁ) W = @coev C _ _ (V ⊗ W) hasRightDualTensor := by
  calc
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ) ▷ V ▷ W ⊗≫
          V ◁ (((Vᘁ : C) ⊗ V) ◁ η_ W (Wᘁ) ≫
            (β_ ((Vᘁ : C) ⊗ V) (W ⊗ (Wᘁ : C))).hom) ▷ W ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]
      simp only [coev, tensorμ, coendBraid, tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ) ▷ V ▷ W ⊗≫
          V ◁ ((β_ ((Vᘁ : C) ⊗ V) (𝟙_ C)).hom ≫ η_ W (Wᘁ) ▷ ((Vᘁ : C) ⊗ V)) ▷ W ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
      rw [braiding_tensorUnit_right]
      change _ = (λ_ (V ⊗ W)).inv ≫
        (η_ V (Vᘁ) ⊗≫ (V ◁ η_ W (Wᘁ)) ▷ (Vᘁ : C) ⊗≫ 𝟙 _) ▷ (V ⊗ W) ≫ (α_ _ _ _).hom
      monoidal

variable {V W P Q : C}

/-- The map `ε` on `W`, then the braiding of `V` and `W`, then `δ` on `V`. -/
def exchangeLeft (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) : V ⊗ W ⟶ (W ⊗ V) ⊗ (P ⊗ Q) :=
  V ◁ ε ⊗≫ (β_ V W).hom ▷ Q ⊗≫ W ◁ δ ▷ Q ⊗≫ 𝟙 _

/-- The braiding of `V` and `W`, then `δ` on `V`, a crossing `γ` back, `ε` on `W`, and the braiding
once more. -/
def exchangeRight (γ : W ⊗ V ⟶ V ⊗ W) (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) :
    V ⊗ W ⟶ (W ⊗ V) ⊗ (Q ⊗ P) :=
  (β_ V W).hom ≫ W ◁ δ ⊗≫ γ ▷ P ⊗≫ V ◁ ε ▷ P ⊗≫ (β_ V W).hom ▷ (Q ⊗ P)

/-- In `exchangeLeft` the two maps can be applied before the braiding. -/
theorem exchangeLeft_eq (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) : exchangeLeft δ ε =
    δ ▷ W ⊗≫ (V ⊗ P) ◁ ε ⊗≫ V ◁ (β_ P W).hom ▷ Q ⊗≫ (β_ V W).hom ▷ (P ⊗ Q) := by
  calc
    _ = V ◁ ε ⊗≫ ((β_ V W).hom ≫ W ◁ δ) ▷ Q ⊗≫ 𝟙 _ := by
      simp only [exchangeLeft]; monoidal
    _ = V ◁ ε ⊗≫ (δ ▷ W ≫ (β_ (V ⊗ P) W).hom) ▷ Q ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_left]
    _ = 𝟙 _ ⊗≫ (V ◁ ε ≫ δ ▷ (W ⊗ Q)) ⊗≫ V ◁ (β_ P W).hom ▷ Q ⊗≫ (β_ V W).hom ▷ (P ⊗ Q) := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- Two coactions are exchanged by the braiding. -/
theorem exchangeLeft_braiding (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) :
    exchangeLeft δ ε ≫ (W ⊗ V) ◁ (β_ P Q).hom = exchangeRight (β_ V W).inv δ ε := by
  calc
    _ = δ ▷ W ⊗≫ (V ⊗ P) ◁ ε ⊗≫ V ◁ (β_ P W).hom ▷ Q ⊗≫
          ((β_ V W).hom ▷ (P ⊗ Q) ≫ (W ⊗ V) ◁ (β_ P Q).hom) := by
      rw [exchangeLeft_eq]; monoidal
    _ = δ ▷ W ⊗≫ V ◁ (P ◁ ε ≫ (β_ P (W ⊗ Q)).hom) ⊗≫ (β_ V W).hom ▷ (Q ⊗ P) := by
      rw [← whisker_exchange, BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = δ ▷ W ⊗≫ V ◁ (β_ P W).hom ⊗≫ ((β_ V W).hom ≫ (β_ V W).inv) ▷ P ⊗≫ V ◁ ε ▷ P ⊗≫
          (β_ V W).hom ▷ (Q ⊗ P) := by
      rw [BraidedCategory.braiding_naturality_right, Iso.hom_inv_id]; monoidal
    _ = (δ ▷ W ≫ (β_ (V ⊗ P) W).hom) ⊗≫ (β_ V W).inv ▷ P ⊗≫ V ◁ ε ▷ P ⊗≫
          (β_ V W).hom ▷ (Q ⊗ P) := by
      rw [BraidedCategory.braiding_tensor_left_hom]; monoidal
    _ = _ := by
      rw [BraidedCategory.braiding_naturality_left, exchangeRight]; monoidal

/-- The coevaluation of `V` passes `W` as `V` does, or as its dual does backwards. -/
theorem coev_braiding [HasRightDual V] (W : C) :
    (β_ V W).hom ≫ W ◁ coev V ⊗≫ (β_ W V).hom ▷ ((Vᘁ : C) ⊗ V) =
      coev V ▷ W ⊗≫ V ◁ (Vᘁ : C) ◁ (β_ V W).hom ⊗≫ V ◁ (β_ W (Vᘁ : C)).inv ▷ V ⊗≫ 𝟙 _ := by
  calc
    _ = (β_ V W).hom ⊗≫ (W ◁ η_ V (Vᘁ) ⊗≫ (β_ W V).hom ▷ (Vᘁ : C) ⊗≫
          V ◁ ((β_ W (Vᘁ : C)).hom ≫ (β_ W (Vᘁ : C)).inv)) ▷ V ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id, coev]; monoidal
    _ = (β_ V W).hom ⊗≫ ((W ◁ η_ V (Vᘁ) ≫ (β_ W (V ⊗ (Vᘁ : C))).hom) ⊗≫
          V ◁ (β_ W (Vᘁ : C)).inv) ▷ V ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (β_ V W).hom ≫ η_ V (Vᘁ) ▷ (W ⊗ V)) ⊗≫
          V ◁ (β_ W (Vᘁ : C)).inv ▷ V ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by
      rw [whisker_exchange, coev]; monoidal

/-- The linked braid, one pair after the other. -/
theorem linkedBraid_hom_eq (a b c d : C) : (linkedBraid a b c d).hom =
    𝟙 _ ⊗≫ (β_ (a ⊗ b) c).hom ▷ d ⊗≫ c ◁ (a ◁ (β_ b d).hom ⊗≫ (β_ d a).inv ▷ b) ⊗≫ 𝟙 _ := by
  simp only [linkedBraid, tensorμ, tensorδ, tensorHom_def,
    BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- Two coactions are exchanged by the linked braid. -/
theorem exchangeLeft_linkedBraid (V W : C) [HasRightDual V] [HasRightDual W] :
    exchangeLeft (coev V) (coev W) ≫ (W ⊗ V) ◁ (linkedBraid (Vᘁ) V (Wᘁ) W).hom =
      exchangeRight (β_ W V).hom (coev V) (coev W) := by
  let P : C := (Vᘁ : C) ⊗ V
  let f : P ⊗ W ⟶ W ⊗ P := 𝟙 _ ⊗≫ (Vᘁ : C) ◁ (β_ V W).hom ⊗≫ (β_ W (Vᘁ : C)).inv ▷ V ⊗≫ 𝟙 _
  calc
    _ = coev V ▷ W ⊗≫ (V ⊗ P) ◁ coev W ⊗≫ V ◁ (β_ P W).hom ▷ ((Wᘁ : C) ⊗ W) ⊗≫
          ((β_ V W).hom ▷ (P ⊗ ((Wᘁ : C) ⊗ W)) ≫ (W ⊗ V) ◁ (linkedBraid (Vᘁ) V (Wᘁ) W).hom) := by
      rw [exchangeLeft_eq]; monoidal
    _ = coev V ▷ W ⊗≫ V ◁ (P ◁ η_ W (Wᘁ) ≫ (β_ P (W ⊗ (Wᘁ : C))).hom) ▷ W ⊗≫
          V ◁ (W ⊗ (Wᘁ : C)) ◁ f ⊗≫ (β_ V W).hom ▷ (((Wᘁ : C) ⊗ W) ⊗ P) := by
      rw [← whisker_exchange, linkedBraid_hom_eq, BraidedCategory.braiding_tensor_right_hom, coev,
        coev]
      monoidal
    _ = coev V ▷ W ⊗≫ V ◁ (η_ W (Wᘁ) ▷ (P ⊗ W) ≫ (W ⊗ (Wᘁ : C)) ◁ f) ⊗≫
          (β_ V W).hom ▷ (((Wᘁ : C) ⊗ W) ⊗ P) := by
      rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = (coev V ▷ W ⊗≫ V ◁ (Vᘁ : C) ◁ (β_ V W).hom ⊗≫ V ◁ (β_ W (Vᘁ : C)).inv ▷ V ⊗≫
          𝟙 ((V ⊗ W) ⊗ P)) ⊗≫ V ◁ coev W ▷ P ⊗≫ (β_ V W).hom ▷ (((Wᘁ : C) ⊗ W) ⊗ P) := by
      rw [← whisker_exchange, coev, coev]; monoidal
    _ = _ := by
      rw [← coev_braiding W, exchangeRight]; monoidal

section Algebra

variable {M : C} [MonObj M]

/-- The extension `V ⊗ M ⟶ W ⊗ M` of a map `V ⟶ W ⊗ P`, read in the algebra `M`. -/
def operator (δ : V ⟶ W ⊗ P) (p : P ⟶ M) : V ⊗ M ⟶ W ⊗ M :=
  δ ▷ M ≫ (α_ W P M).hom ≫ W ◁ (p ▷ M ≫ μ)

omit [BraidedCategory C] in
/-- Two successive left multiplications of `M`, by `q` and then by `p`, are one by their product. -/
theorem mul_mul_eq (p : P ⟶ M) (q : Q ⟶ M) :
    P ◁ (q ▷ M ≫ μ) ≫ p ▷ M ≫ μ = (α_ P Q M).inv ≫ ((p ⊗ₘ q) ≫ μ) ▷ M ≫ μ := by
  rw [comp_whiskerRight, Category.assoc, MonObj.mul_assoc, whiskerLeft_comp, Category.assoc,
    whisker_exchange_assoc, whisker_exchange_assoc, tensorHom_def]
  monoidal

/-- An endomorphism of `W ⊗ M`, applied to the last two factors of `(V ⊗ W) ⊗ M`. -/
def onRight (V : C) (f : W ⊗ M ⟶ W ⊗ M) : (V ⊗ W) ⊗ M ⟶ (V ⊗ W) ⊗ M :=
  (α_ V W M).hom ≫ V ◁ f ≫ (α_ V W M).inv

/-- Two operators with one braiding between them are the operator of `exchangeLeft`. -/
theorem onRight_exchangeLeft (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) (p : P ⟶ M) (q : Q ⟶ M) :
    onRight V (operator ε q) ≫ (β_ V W).hom ▷ M ≫ onRight W (operator δ p) =
      operator (exchangeLeft δ ε) ((p ⊗ₘ q) ≫ μ) := by
  calc
    onRight V (operator ε q) ≫ (β_ V W).hom ▷ M ≫ onRight W (operator δ p)
      = 𝟙 _ ⊗≫ V ◁ ε ▷ M ⊗≫ ((V ⊗ W) ◁ (q ▷ M ≫ μ) ≫ (β_ V W).hom ▷ M) ⊗≫ W ◁ δ ▷ M ⊗≫
          (W ⊗ V) ◁ (p ▷ M ≫ μ) := by
      simp only [onRight, operator]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ ε ▷ M ⊗≫ (β_ V W).hom ▷ (Q ⊗ M) ⊗≫ W ◁ (V ◁ (q ▷ M ≫ μ) ≫ δ ▷ M) ⊗≫
          (W ⊗ V) ◁ (p ▷ M ≫ μ) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ ε ▷ M ⊗≫ (β_ V W).hom ▷ (Q ⊗ M) ⊗≫ W ◁ δ ▷ (Q ⊗ M) ⊗≫
          (W ⊗ V) ◁ (P ◁ (q ▷ M ≫ μ) ≫ p ▷ M ≫ μ) := by
      rw [whisker_exchange]; monoidal
    _ = operator (exchangeLeft δ ε) ((p ⊗ₘ q) ≫ μ) := by
      rw [mul_mul_eq, operator, exchangeLeft]; monoidal

/-- Two operators between three crossings are the operator of `exchangeRight`. -/
theorem onRight_exchangeRight (γ : W ⊗ V ⟶ V ⊗ W) (δ : V ⟶ V ⊗ P) (ε : W ⟶ W ⊗ Q) (p : P ⟶ M)
    (q : Q ⟶ M) :
    (β_ V W).hom ▷ M ≫ onRight W (operator δ p) ≫ γ ▷ M ≫ onRight V (operator ε q) ≫
        (β_ V W).hom ▷ M =
      operator (exchangeRight γ δ ε) ((q ⊗ₘ p) ≫ μ) := by
  calc
    (β_ V W).hom ▷ M ≫ onRight W (operator δ p) ≫ γ ▷ M ≫ onRight V (operator ε q) ≫
        (β_ V W).hom ▷ M
      = ((β_ V W).hom ≫ W ◁ δ) ▷ M ⊗≫ ((W ⊗ V) ◁ (p ▷ M ≫ μ) ≫ γ ▷ M) ⊗≫ V ◁ ε ▷ M ⊗≫
          ((V ⊗ W) ◁ (q ▷ M ≫ μ) ≫ (β_ V W).hom ▷ M) := by
      simp only [onRight, operator]; monoidal
    _ = ((β_ V W).hom ≫ W ◁ δ) ▷ M ⊗≫ γ ▷ (P ⊗ M) ⊗≫ V ◁ (W ◁ (p ▷ M ≫ μ) ≫ ε ▷ M) ⊗≫
          (β_ V W).hom ▷ (Q ⊗ M) ≫ (W ⊗ V) ◁ (q ▷ M ≫ μ) := by
      rw [whisker_exchange, whisker_exchange]; monoidal
    _ = ((β_ V W).hom ≫ W ◁ δ) ▷ M ⊗≫ γ ▷ (P ⊗ M) ⊗≫ V ◁ ε ▷ (P ⊗ M) ⊗≫
          ((V ⊗ W) ◁ Q ◁ (p ▷ M ≫ μ) ≫ (β_ V W).hom ▷ (Q ⊗ M)) ≫ (W ⊗ V) ◁ (q ▷ M ≫ μ) := by
      rw [whisker_exchange]; monoidal
    _ = ((β_ V W).hom ≫ W ◁ δ) ▷ M ⊗≫ γ ▷ (P ⊗ M) ⊗≫ V ◁ ε ▷ (P ⊗ M) ⊗≫
          (β_ V W).hom ▷ (Q ⊗ (P ⊗ M)) ≫ (W ⊗ V) ◁ (Q ◁ (p ▷ M ≫ μ) ≫ q ▷ M ≫ μ) := by
      rw [whisker_exchange]; monoidal
    _ = operator (exchangeRight γ δ ε) ((q ⊗ₘ p) ≫ μ) := by
      rw [mul_mul_eq, operator, exchangeRight]; monoidal

variable (j l : A.X ⟶ M)

/-- The operator of the coaction of `F`, by the leg at `V`. -/
theorem operator_coact (V : C) [HasRightDual V] :
    operator (coact A V) j = operator (coev V) (A.ι V ≫ j) := by
  have h : coact A V = coev V ≫ V ◁ A.ι V := by simp only [coact, coev, Category.assoc]
  rw [h, operator, operator]
  monoidal

/-- The coaction does not depend on the right dual. -/
theorem coact_congr (V : C) (i i' : HasRightDual V) :
    @coact C _ _ _ A V i = @coact C _ _ _ A V i' := by
  have h := @coact_naturality C _ _ _ A V V i i' (𝟙 V)
  rwa [id_whiskerRight, Category.comp_id, Category.id_comp] at h

variable {j l}

/-- **Fusion**: the operators of a map of algebras on a tensor product. -/
theorem operator_fusion (hj : (j ⊗ₘ j) ≫ μ = A.mul ≫ j) (V W : C) [HasRightDual V]
    [HasRightDual W] :
    operator (@coact C _ _ _ A (V ⊗ W) hasRightDualTensor) j ≫ (β_ V W).hom ▷ M =
      onRight V (operator (coact A W) j) ≫ (β_ V W).hom ▷ M ≫
        onRight W (operator (coact A V) j) := by
  rw [operator_coact, operator_coact, operator_coact, onRight_exchangeLeft,
    ← tensorHom_comp_tensorHom, Category.assoc, hj, ← Category.assoc (A.ι V ⊗ₘ A.ι W), A.mul_ι,
    exchangeLeft_eq, ← coev_tensor]
  generalize @CoendAlgebra.ι C _ _ _ A (V ⊗ W) hasRightDualTensor = i
  calc
    operator ((coev V ⊗ₘ coev W) ≫ tensorμ V ((Vᘁ : C) ⊗ V) W ((Wᘁ : C) ⊗ W) ≫
        (V ⊗ W) ◁ coendBraid (Vᘁ) V (Wᘁ) W) (i ≫ j) ≫ (β_ V W).hom ▷ M
      = ((coev V ⊗ₘ coev W) ≫ tensorμ V ((Vᘁ : C) ⊗ V) W ((Wᘁ : C) ⊗ W)) ▷ M ⊗≫
        ((V ⊗ W) ◁ ((coendBraid (Vᘁ) V (Wᘁ) W ≫ i ≫ j) ▷ M ≫ μ) ≫ (β_ V W).hom ▷ M) := by
      rw [operator]; monoidal
    _ = _ := by
      rw [whisker_exchange, tensorμ, tensorHom_def, operator]
      monoidal

omit [BraidedCategory C] in
/-- Operators agree when a map `c` of the middle objects carries one pair of maps to the other. -/
theorem operator_congr {P' : C} {f : V ⟶ W ⊗ P} {g : V ⟶ W ⊗ P'} {c : P ⟶ P'} {p : P ⟶ M}
    {p' : P' ⟶ M} (hf : f ≫ W ◁ c = g) (hp : p = c ≫ p') : operator f p = operator g p' := by
  rw [hp, ← hf, operator, operator]
  monoidal

/-- **The exchange** of the operators of two maps whose products are exchanged by the braiding. -/
theorem operator_exchange_braiding (h : (j ⊗ₘ l) ≫ μ = (β_ A.X A.X).hom ≫ (l ⊗ₘ j) ≫ μ) (V W : C)
    [HasRightDual V] [HasRightDual W] :
    onRight V (operator (coact A W) l) ≫ (β_ V W).hom ▷ M ≫ onRight W (operator (coact A V) j) =
      (β_ V W).hom ▷ M ≫ onRight W (operator (coact A V) j) ≫ (β_ V W).inv ▷ M ≫
        onRight V (operator (coact A W) l) ≫ (β_ V W).hom ▷ M := by
  rw [onRight_exchangeLeft, onRight_exchangeRight]
  exact operator_congr (exchangeLeft_braiding _ _) h

/-- **The exchange** of the operators of two maps whose products are exchanged by the linked
crossing. -/
theorem operator_exchange_linked [∀ X : C, (tensorLeft X).IsLeftAdjoint]
    (h : (j ⊗ₘ l) ≫ μ = A.linkedCrossing.hom ≫ (l ⊗ₘ j) ≫ μ) (V W : C) [HasRightDual V]
    [HasRightDual W] :
    onRight V (operator (coact A W) l) ≫ (β_ V W).hom ▷ M ≫ onRight W (operator (coact A V) j) =
      (β_ V W).hom ▷ M ≫ onRight W (operator (coact A V) j) ≫ (β_ W V).hom ▷ M ≫
        onRight V (operator (coact A W) l) ≫ (β_ V W).hom ▷ M := by
  rw [operator_coact, operator_coact, onRight_exchangeLeft, onRight_exchangeRight]
  refine operator_congr (exchangeLeft_linkedBraid V W) ?_
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, h,
    ← Category.assoc, A.ι_linkedCrossing_hom, Category.assoc]

end Algebra

end FurtherNotions.ModuliAlgebra

end
