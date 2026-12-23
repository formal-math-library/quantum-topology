import Canon.Lemmas.AGS.Normalisation
import Canon.Lemmas.FurtherTheory.AGS.LoopUnit

/-!
# The coend algebra is a bialgebra

The comultiplications of the matrix units `Vᘁ ⊗ V` combine to a coproduct `F ⟶ F ⊗ F` of the coend
of a braided category.  It is a map of algebras to the braided tensor product, so a map of algebras
from `F` to an algebra `A` extends to one from `F` to `A ⊗ F`, the product of the two matrices.

## Main results

* `FurtherTheory.AGS.exists_coproduct`: the coproduct of the coend respects products and units.
* `FurtherTheory.AGS.exists_tensorHom_coproduct`: the map to a braided tensor product with the
  coend.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj
open _root_.AGS

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The comultiplication of the matrix units with its associators written out. -/
theorem matrixComonoid_comul (V : C) [HasRightDual V] :
    (matrixComonoid V).comul = (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ≫
      (Vᘁ : C) ◁ (α_ V (Vᘁ : C) V).hom ≫ (α_ (Vᘁ : C) V ((Vᘁ : C) ⊗ V)).inv := by
  show (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _ = _
  monoidal

/-- The embedding of an earlier factor into a tensor power with one more factor. -/
theorem factorIncl_castSucc {A : C} (e : 𝟙_ C ⟶ A) (n : ℕ) (i : Fin n) :
    factorIncl e (n + 1) i.castSucc = factorIncl e n i ≫
      (ρ_ (GluingPattern.tensorPow A n)).inv ≫ GluingPattern.tensorPow A n ◁ e := by
  simp only [factorIncl, Fin.lastCases_castSucc]
  rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc]
  rfl

/-- The embedding of the last factor into a tensor power. -/
theorem factorIncl_last {A : C} (e : 𝟙_ C ⟶ A) (n : ℕ) :
    factorIncl e (n + 1) (Fin.last n) = (λ_ A).inv ≫ GluingPattern.tensorPowUnit e n ▷ A := by
  simp only [factorIncl, Fin.lastCases_last]
  rfl

/-- The comultiplication of the matrix units followed by two members of a dinatural family is
dinatural. -/
theorem dinatural_comul {V W T : C} [HasRightDual V] [HasRightDual W] (f : V ⟶ W)
    (iV : (Vᘁ : C) ⊗ V ⟶ T) (iW : (Wᘁ : C) ⊗ W ⟶ T) (h : fᘁ ▷ V ≫ iV = (Wᘁ : C) ◁ f ≫ iW) :
    fᘁ ▷ V ≫ (matrixComonoid V).comul ≫ (iV ⊗ₘ iV) =
      (Wᘁ : C) ◁ f ≫ (matrixComonoid W).comul ≫ (iW ⊗ₘ iW) := by
  rw [matrixComonoid_comul, matrixComonoid_comul]
  calc
    _ = 𝟙 _ ⊗≫ (fᘁ ▷ (𝟙_ C) ≫ (Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        iV ▷ ((Vᘁ : C) ⊗ V) ⊗≫ T ◁ iV := by
      rw [MonoidalCategory.tensorHom_def]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ η_ V (Vᘁ : C) ▷ V ⊗≫ (fᘁ ▷ V ≫ iV) ▷ ((Vᘁ : C) ⊗ V) ⊗≫ T ◁ iV := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ (η_ V (Vᘁ : C) ≫ f ▷ (Vᘁ : C)) ▷ V ⊗≫
        iW ▷ ((Vᘁ : C) ⊗ V) ⊗≫ T ◁ iV := by
      rw [h]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ η_ W (Wᘁ : C) ▷ V ⊗≫
        (((Wᘁ : C) ⊗ W) ◁ (fᘁ ▷ V) ≫ iW ▷ ((Vᘁ : C) ⊗ V)) ⊗≫ T ◁ iV := by
      rw [← coevaluation_comp_rightAdjointMate]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ η_ W (Wᘁ : C) ▷ V ⊗≫ iW ▷ ((Wᘁ : C) ⊗ V) ⊗≫
        T ◁ (fᘁ ▷ V ≫ iV) := by
      rw [whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ η_ W (Wᘁ : C) ▷ V ⊗≫ (iW ▷ ((Wᘁ : C) ⊗ V) ≫
        T ◁ ((Wᘁ : C) ◁ f)) ⊗≫ T ◁ iW := by
      rw [h]
      monoidal
    _ = 𝟙 _ ⊗≫ (Wᘁ : C) ◁ (η_ W (Wᘁ : C) ▷ V ≫ (W ⊗ (Wᘁ : C)) ◁ f) ⊗≫
        iW ▷ ((Wᘁ : C) ⊗ W) ⊗≫ T ◁ iW := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, MonoidalCategory.tensorHom_def]
      monoidal

variable [BraidedCategory C]

/-- A pair of strands that starts behind `c` slides free of the pair that crosses it. -/
theorem insert_comp_braiding (x b : C) {c d w y : C} (t : 𝟙_ C ⟶ w ⊗ y) :
    (x ⊗ b) ◁ (c ◁ ((λ_ d).inv ≫ t ▷ d)) ⊗≫ (β_ (x ⊗ b) (c ⊗ w)).hom ▷ (y ⊗ d) ⊗≫
        (c ⊗ w) ◁ ((β_ (x ⊗ b) y).hom ▷ d) =
      𝟙 ((x ⊗ b) ⊗ (c ⊗ d)) ⊗≫ (β_ (x ⊗ b) c).hom ▷ d ⊗≫ (c ◁ t) ▷ ((x ⊗ b) ⊗ d) ⊗≫
        𝟙 ((c ⊗ w) ⊗ ((y ⊗ (x ⊗ b)) ⊗ d)) := by
  calc
    _ = 𝟙 _ ⊗≫ ((x ⊗ b) ◁ ((ρ_ c).inv ≫ c ◁ t ≫ (α_ c w y).inv) ≫
        (β_ (x ⊗ b) ((c ⊗ w) ⊗ y)).hom) ▷ d ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom (x ⊗ b) (c ⊗ w) y]
      monoidal
    _ = _ := by
      rw [braiding_naturality_right]
      monoidal

/-- **The braid of the product of the coend respects inserted pairs of strands.** -/
theorem insert_comp_coendBraid {a b c d v x w y : C} (u : 𝟙_ C ⟶ v ⊗ x) (t : 𝟙_ C ⟶ w ⊗ y) :
    ((a ◁ ((λ_ b).inv ≫ u ▷ b) ≫ a ◁ (α_ v x b).hom ≫ (α_ a v (x ⊗ b)).inv) ⊗ₘ
        (c ◁ ((λ_ d).inv ≫ t ▷ d) ≫ c ◁ (α_ w y d).hom ≫ (α_ c w (y ⊗ d)).inv)) ≫
      tensorμ (a ⊗ v) (x ⊗ b) (c ⊗ w) (y ⊗ d) ≫ (coendBraid a v c w ⊗ₘ coendBraid x b y d) =
    coendBraid a b c d ≫ (c ⊗ a) ◁ ((λ_ (b ⊗ d)).inv ≫
      (u ⊗≫ (v ◁ t) ▷ x ⊗≫ 𝟙 ((v ⊗ w) ⊗ (y ⊗ x))) ▷ (b ⊗ d)) ≫
        (c ⊗ a) ◁ (α_ (v ⊗ w) (y ⊗ x) (b ⊗ d)).hom ≫
          (α_ (c ⊗ a) (v ⊗ w) ((y ⊗ x) ⊗ (b ⊗ d))).inv := by
  calc
    _ = 𝟙 _ ⊗≫ (a ◁ u ▷ b) ▷ (c ⊗ d) ⊗≫
        (a ⊗ v) ◁ ((x ⊗ b) ◁ (c ◁ ((λ_ d).inv ≫ t ▷ d)) ⊗≫
          (β_ (x ⊗ b) (c ⊗ w)).hom ▷ (y ⊗ d) ⊗≫ (c ⊗ w) ◁ ((β_ (x ⊗ b) y).hom ▷ d)) ⊗≫
        (β_ (a ⊗ v) c).hom ▷ (w ⊗ (y ⊗ ((x ⊗ b) ⊗ d))) ⊗≫ 𝟙 _ := by
      rw [tensorμ, coendBraid, coendBraid, MonoidalCategory.tensorHom_def,
        MonoidalCategory.tensorHom_def']
      monoidal
    _ = 𝟙 _ ⊗≫ (a ◁ u ▷ b) ▷ (c ⊗ d) ⊗≫ (a ⊗ v) ◁ ((β_ (x ⊗ b) c).hom ▷ d) ⊗≫
        (((a ⊗ v) ⊗ c) ◁ (t ▷ ((x ⊗ b) ⊗ d)) ≫
          (β_ (a ⊗ v) c).hom ▷ ((w ⊗ y) ⊗ ((x ⊗ b) ⊗ d))) ⊗≫ 𝟙 _ := by
      rw [insert_comp_braiding]
      monoidal
    _ = 𝟙 _ ⊗≫ ((a ◁ ((λ_ b).inv ≫ u ▷ b) ⊗≫ 𝟙 ((a ⊗ v) ⊗ (x ⊗ b))) ▷ c ≫
          (β_ ((a ⊗ v) ⊗ (x ⊗ b)) c).hom) ▷ d ⊗≫
        (c ⊗ (a ⊗ v)) ◁ (t ▷ ((x ⊗ b) ⊗ d)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, BraidedCategory.braiding_tensor_left_hom (a ⊗ v) (x ⊗ b) c]
      monoidal
    _ = _ := by
      rw [braiding_naturality_left, coendBraid]
      monoidal

/-- A coproduct that inserts pairs of strands respects a product along the braid of the coend. -/
theorem mul_comp_coproduct {a b c d T : C} {u : 𝟙_ C ⟶ b ⊗ a} {t : 𝟙_ C ⟶ d ⊗ c}
    {i : a ⊗ b ⟶ T} {j : c ⊗ d ⟶ T} {l : (c ⊗ a) ⊗ (b ⊗ d) ⟶ T} {m : T ⊗ T ⟶ T} {Δ : T ⟶ T ⊗ T}
    (hi : i ≫ Δ = (a ◁ ((λ_ b).inv ≫ u ▷ b) ≫ a ◁ (α_ b a b).hom ≫ (α_ a b (a ⊗ b)).inv) ≫
      (i ⊗ₘ i))
    (hj : j ≫ Δ = (c ◁ ((λ_ d).inv ≫ t ▷ d) ≫ c ◁ (α_ d c d).hom ≫ (α_ c d (c ⊗ d)).inv) ≫
      (j ⊗ₘ j))
    (hl : l ≫ Δ = ((c ⊗ a) ◁ ((λ_ (b ⊗ d)).inv ≫
      (u ⊗≫ (b ◁ t) ▷ a ⊗≫ 𝟙 ((b ⊗ d) ⊗ (c ⊗ a))) ▷ (b ⊗ d)) ≫
        (c ⊗ a) ◁ (α_ (b ⊗ d) (c ⊗ a) (b ⊗ d)).hom ≫
          (α_ (c ⊗ a) (b ⊗ d) ((c ⊗ a) ⊗ (b ⊗ d))).inv) ≫ (l ⊗ₘ l))
    (hm : (i ⊗ₘ j) ≫ m = coendBraid a b c d ≫ l) :
    (i ⊗ₘ j) ≫ m ≫ Δ = (i ⊗ₘ j) ≫ (Δ ⊗ₘ Δ) ≫ tensorμ T T T T ≫ (m ⊗ₘ m) := by
  have e := congrArg (· ≫ (l ⊗ₘ l))
    (insert_comp_coendBraid (a := a) (b := b) (c := c) (d := d) u t).symm
  simp only [Category.assoc] at e hl
  rw [reassoc_of% hm, hl, tensorHom_comp_tensorHom_assoc, hi, hj]
  refine e.trans ?_
  rw [← tensorHom_comp_tensorHom _ _ (i ⊗ₘ i) (j ⊗ₘ j), Category.assoc,
    reassoc_of% tensorμ_natural i i j j, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hm]

/-- **The coend algebra is a bialgebra**: the comultiplications of the matrix units combine to a
coproduct, which respects products and units. -/
theorem exists_coproduct (F : CoendAlgebra C) :
    ∃ Δ : F.X ⟶ F.X ⊗ F.X,
      (∀ (V : C) [HasRightDual V], F.ι V ≫ Δ = (matrixComonoid V).comul ≫ (F.ι V ⊗ₘ F.ι V)) ∧
      F.mul ≫ Δ = (Δ ⊗ₘ Δ) ≫ tensorμ F.X F.X F.X F.X ≫ (F.mul ⊗ₘ F.mul) ∧
      F.one ≫ Δ = (λ_ (𝟙_ C)).inv ≫ (F.one ⊗ₘ F.one) := by
  obtain ⟨Δ, hΔ, -⟩ := F.universal (F.X ⊗ F.X)
    (fun V _ => (matrixComonoid V).comul ≫ (F.ι V ⊗ₘ F.ι V))
    fun V W _ _ f => dinatural_comul f _ _ (F.dinatural V W f)
  have h := fun (V : C) [HasRightDual V] =>
    (hΔ V).trans (congrArg (· ≫ (F.ι V ⊗ₘ F.ι V)) (matrixComonoid_comul V))
  refine ⟨Δ, hΔ, F.tensor_ext fun V W _ _ => ?_, ?_⟩
  · exact mul_comp_coproduct (h V) (h W) (@h (V ⊗ W) hasRightDualTensor) (F.mul_ι V W)
  · have e : ∀ i : 𝟙_ C ⊗ 𝟙_ C ⟶ F.X, (λ_ (𝟙_ C)).inv ≫
        (𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ (ρ_ (𝟙_ C)).inv ▷ 𝟙_ C) ≫ 𝟙_ C ◁ (α_ _ _ _).hom ≫
          (α_ _ _ _).inv) ≫ (i ⊗ₘ i) =
        (λ_ (𝟙_ C)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ i ⊗ₘ (λ_ (𝟙_ C)).inv ≫ i) := fun i => by
      rw [← tensorHom_comp_tensorHom]
      monoidal
    rw [F.one_eq, Category.assoc]
    exact (congrArg _ (h (𝟙_ C))).trans (e _)

/-- The first factor of a braided tensor product of algebras is a subalgebra. -/
theorem isMonHom_inl (A B : C) [MonObj A] [MonObj B] :
    IsMonHom ((ρ_ A).inv ≫ A ◁ η[B] : A ⟶ A ⊗ B) := by
  have : IsMonHom η[B] := (default : Mon.trivial C ⟶ Mon.mk B).isMonHom_hom
  infer_instance

/-- In a braided tensor product of algebras the two factors multiply to the identity. -/
theorem inl_inr_mul (A B : C) [MonObj A] [MonObj B] :
    ((ρ_ A).inv ≫ A ◁ η[B] ⊗ₘ (λ_ B).inv ≫ η[A] ▷ B) ≫ μ[A ⊗ B] = 𝟙 (A ⊗ B) := by
  calc
    _ = ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ ((𝟙 A ⊗ₘ η[B]) ⊗ₘ (η[A] ⊗ₘ 𝟙 B)) ≫
        tensorμ A B A B ≫ (μ[A] ⊗ₘ μ[B]) := by
      rw [tensorHom_comp_tensorHom_assoc, id_tensorHom, tensorHom_id]
      rfl
    _ = ((ρ_ A).inv ⊗ₘ (λ_ B).inv) ≫ tensorμ A (𝟙_ C) (𝟙_ C) B ≫
        ((ρ_ A).hom ⊗ₘ (λ_ B).hom) := by
      rw [reassoc_of% tensorμ_natural (𝟙 A) η[B] η[A] (𝟙 B), tensorHom_comp_tensorHom,
        id_tensorHom, tensorHom_id, MonObj.mul_one, MonObj.one_mul]
    _ = _ := by
      rw [tensorμ, braiding_tensorUnit_left]
      monoidal

/-- The coproduct of the coend extends a map of algebras `e` from the coend to the braided tensor
product with the coend: on matrices it is the product of `e` and the new factor. -/
theorem exists_tensorHom_coproduct (F : CoendAlgebra C) {A : C} [MonObj A] (e : F.X ⟶ A)
    (he : @IsMonHom C _ _ F.X A (coendMonObj F) _ e) :
    letI := coendMonObj F
    ∃ E : F.X ⟶ A ⊗ F.X, IsMonHom E ∧ ∀ (V : C) [HasRightDual V],
      F.ι V ≫ E = (matrixComonoid V).comul ≫ (F.ι V ≫ e ⊗ₘ F.ι V) := by
  let _ := coendMonObj F
  obtain ⟨Δ, hι, hmul, hone⟩ := exists_coproduct F
  have : IsMonHom Δ := ⟨hone, hmul⟩
  exact ⟨Δ ≫ e ▷ F.X, inferInstance, fun V _ => by
    rw [← Category.assoc, hι, Category.assoc, tensorHom_comp_whiskerRight]⟩

/-- A scalar of the first matrix passes to the front of a product with a dinatural family. -/
theorem comul_comp_tensorHom [RightRigidCategory C] (F : CoendAlgebra C) {V T : C} (f : V ⟶ V)
    (x : (Vᘁ : C) ⊗ V ⟶ T) :
    (matrixComonoid V).comul ≫ ((Vᘁ : C) ◁ f ≫ x ⊗ₘ F.ι V) =
      (Vᘁ : C) ◁ f ≫ (matrixComonoid V).comul ≫ (x ⊗ₘ F.ι V) := by
  have h : ((Vᘁ : C) ◁ f) ▷ ((Vᘁ : C) ⊗ V) ≫ (x ⊗ₘ F.ι V) = ((Vᘁ : C) ◁ f ≫ x ⊗ₘ F.ι V) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  rw [← h, reassoc_of% Monodromy.comul_comp_whiskerRight V f,
    reassoc_of% Monodromy.whiskerLeft_comp_comul V f, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, F.dinatural]

end FurtherTheory.AGS
