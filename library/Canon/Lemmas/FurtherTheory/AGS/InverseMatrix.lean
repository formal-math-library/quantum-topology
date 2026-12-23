import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Algebra

/-!
# The inverse of the matrices of a loop

In a rigid braided category the coend maps `Vᘁ ⊗ V ⟶ F` are matrices with entries in the coend
algebra `F`.  They have an inverse for the product of matrices: the coend map of the dual object
after the comparison of an object with its double dual along the braiding.  The inclusion of a
factor into the algebra of a gluing pattern respects units and products, so the matrices of every
loop of every pattern have an inverse, and so have their multiples by automorphisms of the objects.

## Main results

* `FurtherTheory.AGS.matrixComul`: the insertion of the coevaluation, by which matrices multiply.
* `FurtherTheory.AGS.factor_laws`: a factor of a tensor power is a subalgebra.
* `FurtherTheory.AGS.exists_inverseMatrix`: the matrices of a loop have an inverse.
-/

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj

namespace FurtherTheory.AGS

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Factors

open GluingPattern

variable {T F : C} {ηT : 𝟙_ C ⟶ T} {μT : T ⊗ T ⟶ T} {ηF : 𝟙_ C ⟶ F} {μF : F ⊗ F ⟶ F}
  {τ : F ⊗ T ⟶ T ⊗ F}

/-- The first factor multiplies in itself in the product along a passing map. -/
theorem passingMul_left (h : IsPassing ηT μT ηF μF τ) (hF : ηF ▷ F ≫ μF = (λ_ F).hom) :
    ((ρ_ T).inv ≫ T ◁ ηF ⊗ₘ (ρ_ T).inv ≫ T ◁ ηF) ≫ passingMul μT μF τ =
      μT ≫ (ρ_ T).inv ≫ T ◁ ηF := by
  calc
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ ηF ⊗≫ T ◁ (ηF ▷ T ≫ τ) ▷ F ⊗≫ (T ⊗ T) ◁ μF ≫ μT ▷ F := by
      simp only [passingMul, MonoidalCategory.tensorHom_def']; monoidal
    _ = 𝟙 _ ⊗≫ (T ⊗ T) ◁ ηF ⊗≫ (T ⊗ T) ◁ (ηF ▷ F ≫ μF) ⊗≫ μT ▷ F := by
      rw [h.one_left]; monoidal
    _ = 𝟙 _ ⊗≫ ((T ⊗ T) ◁ ηF ≫ μT ▷ F) := by rw [hF]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

/-- The second factor multiplies in itself in the product along a passing map. -/
theorem passingMul_right (h : IsPassing ηT μT ηF μF τ) (hT : T ◁ ηT ≫ μT = (ρ_ T).hom) :
    ((λ_ F).inv ≫ ηT ▷ F ⊗ₘ (λ_ F).inv ≫ ηT ▷ F) ≫ passingMul μT μF τ =
      μF ≫ (λ_ F).inv ≫ ηT ▷ F := by
  calc
    _ = 𝟙 _ ⊗≫ ηT ▷ (F ⊗ F) ⊗≫ T ◁ (F ◁ ηT ≫ τ) ▷ F ⊗≫ μT ▷ (F ⊗ F) ≫ T ◁ μF := by
      simp only [passingMul, MonoidalCategory.tensorHom_def]; monoidal
    _ = 𝟙 _ ⊗≫ ηT ▷ (F ⊗ F) ⊗≫ (T ◁ ηT ≫ μT) ▷ (F ⊗ F) ⊗≫ T ◁ μF := by
      rw [h.one_right]; monoidal
    _ = 𝟙 _ ⊗≫ (ηT ▷ (F ⊗ F) ≫ T ◁ μF) := by rw [hT]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- **A factor of a tensor power is a subalgebra**: a family `f` of maps that puts the unit `e` in
every other factor respects the product and the unit, when the crossings pass the unit and the
product and satisfy the braid relation. -/
theorem factor_laws {e : 𝟙_ C ⟶ F} {m : F ⊗ F ⟶ F} (he : e ▷ F ≫ m = (λ_ F).hom)
    (he' : F ◁ e ≫ m = (ρ_ F).hom) (hm : m ▷ F ≫ m = (α_ F F F).hom ≫ F ◁ m ≫ m)
    {f : ∀ k, Fin k → (F ⟶ tensorPow F k)}
    (hf : ∀ k, f (k + 1) = Fin.lastCases ((λ_ F).inv ≫ tensorPowUnit e k ▷ F)
      fun i => (ρ_ F).inv ≫ (f k i ⊗ₘ e))
    (c : ℕ → ℕ → (F ⊗ F ⟶ F ⊗ F)) :
    ∀ k, (∀ i j, i < j → j < k → IsPassing e m e m (c i j)) →
      (∀ i j l, i < j → j < l → l < k → IsBraided (c i j) (c i l) (c j l)) → ∀ i : Fin k,
      (f k i ⊗ₘ f k i) ≫ tensorPowMul (fun _ => m) c k = m ≫ f k i ∧
        e ≫ f k i = tensorPowUnit e k
  | 0, _, _, i => i.elim0
  | k + 1, hc, hb, i => by
    have hc' := fun i j hij (hj : j < k) => hc i j hij (by omega)
    have hb' := fun i j l hij hjl (hl : l < k) => hb i j l hij hjl (by omega)
    have h := isPassing_passAcross c k k (fun i hi => hc i k hi (by omega))
      fun i l hil hl => hb i l k hil hl (by omega)
    induction i using Fin.lastCases with
    | last =>
      rw [show f (k + 1) (Fin.last k) = (λ_ F).inv ≫ tensorPowUnit e k ▷ F from
        (congrFun (hf k) _).trans (Fin.lastCases_last ..)]
      refine ⟨passingMul_right h (tensorPowMul_laws he he' hm c k hc' hb').2.1, ?_⟩
      show e ≫ (λ_ F).inv ≫ tensorPowUnit e k ▷ F = (λ_ _).inv ≫ (tensorPowUnit e k ⊗ₘ e)
      rw [leftUnitor_inv_naturality_assoc, MonoidalCategory.tensorHom_def']
    | cast i =>
      obtain ⟨h₁, h₂⟩ := factor_laws he he' hm hf c k hc' hb' i
      have hi : f (k + 1) i.castSucc =
          f k i ≫ (ρ_ (tensorPow F k)).inv ≫ tensorPow F k ◁ e := by
        refine (congrFun (hf k) _).trans ((Fin.lastCases_castSucc ..).trans ?_)
        rw [MonoidalCategory.tensorHom_def, rightUnitor_inv_naturality_assoc]
        rfl
      have key : ∀ g : F ⟶ tensorPow F k ⊗ F,
          g = f k i ≫ (ρ_ (tensorPow F k)).inv ≫ tensorPow F k ◁ e →
          (g ⊗ₘ g) ≫ passingMul (tensorPowMul (fun _ => m) c k) m (passAcross c k k) = m ≫ g ∧
            e ≫ g = (λ_ _).inv ≫ (tensorPowUnit e k ⊗ₘ e) := by
        rintro _ rfl
        refine ⟨?_, ?_⟩
        · rw [← tensorHom_comp_tensorHom, Category.assoc, passingMul_left h he, reassoc_of% h₁]
        · rw [reassoc_of% h₂, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
            MonoidalCategory.tensorHom_def]
      exact key _ hi

end Factors

/-- The comultiplication of the matrix units `Vᘁ ⊗ V`: it inserts the coevaluation of `V` between
the two factors. -/
def matrixComul (V : C) [HasRightDual V] :
    (Vᘁ : C) ⊗ V ⟶ ((Vᘁ : C) ⊗ V) ⊗ (Vᘁ : C) ⊗ V :=
  (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _

section Automorphism

variable [RightRigidCategory C]

/-- An automorphism of `V` and the inverse of its transpose cancel at the inserted coevaluation. -/
theorem matrixComul_comp_left (V : C) (c : V ⟶ V) [IsIso c] :
    matrixComul V ≫ (((Vᘁ : C) ◁ c) ⊗ₘ (((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ V)) = matrixComul V := by
  have h : η_ V (Vᘁ : C) ≫ c ▷ (Vᘁ : C) ≫ V ◁ ((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) = η_ V (Vᘁ : C) := by
    rw [← whisker_exchange, coevaluation_comp_rightAdjointMate_assoc, ← comp_whiskerRight,
      IsIso.inv_hom_id, id_whiskerRight, Category.comp_id]
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _ =
    (Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _
  rw [MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ (Vᘁ : C) ◁ ((η_ V (Vᘁ : C) ≫ c ▷ (Vᘁ : C) ≫ V ◁ ((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ)) ▷ V) ⊗≫
        𝟙 _ := by monoidal
    _ = _ := by rw [h]; monoidal

/-- An automorphism of `V` and the inverse of its transpose pass the inserted coevaluation. -/
theorem matrixComul_comp_right (V : C) (c : V ⟶ V) [IsIso c] :
    matrixComul V ≫ ((((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ V) ⊗ₘ ((Vᘁ : C) ◁ c)) =
      (((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ V ≫ (Vᘁ : C) ◁ c) ≫ matrixComul V := by
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _ =
    _ ≫ ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _)
  rw [MonoidalCategory.tensorHom_def]
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V) ≫
        ((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ ((V ⊗ (Vᘁ : C)) ⊗ V)) ⊗≫
          (Vᘁ : C) ◁ ((V ⊗ (Vᘁ : C)) ◁ c) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ (𝟙_ C ⊗ V) ⊗≫
        (Vᘁ : C) ◁ (η_ V (Vᘁ : C) ▷ V ≫ (V ⊗ (Vᘁ : C)) ◁ c) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Automorphism

variable [BraidedCategory C]

/-- The swapped pairing of an object with its dual compares it with its double dual. -/
theorem exists_doubleDual (V : C) [RightRigidCategory C] :
    ∃ ψ : V ⟶ ((Vᘁ : C)ᘁ : C),
      η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ∧
      ψ ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) =
        (β_ (Vᘁ : C) V).inv ≫ ε_ V (Vᘁ : C) := by
  let swap : ExactPairing (Vᘁ : C) V :=
    @exactPairing_swap C _ _ (reverseBraiding C) V (Vᘁ : C) _
  let d : HasRightDual (Vᘁ : C) := @HasRightDual.mk C _ _ (Vᘁ : C) V swap
  refine ⟨@rightAdjointMate C _ _ (Vᘁ : C) (Vᘁ : C) (RightRigidCategory.rightDual _) d (𝟙 _),
    ?_, ?_⟩
  · have e := @coevaluation_comp_rightAdjointMate C _ _ (Vᘁ : C) (Vᘁ : C)
      (RightRigidCategory.rightDual _) d (𝟙 _)
    simp only [id_whiskerRight, Category.comp_id] at e
    refine Eq.trans ?_ e
    exact (Category.assoc _ _ _).symm
  · have e := @rightAdjointMate_comp_evaluation C _ _ (Vᘁ : C) (Vᘁ : C)
      (RightRigidCategory.rightDual _) d (𝟙 _)
    simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
    exact e

variable [RightRigidCategory C]

omit [BraidedCategory C] in
/-- The mate of the coevaluation is the evaluation of the dual. -/
theorem mate_coevaluation (V : C) :
    @rightAdjointMate C _ _ (𝟙_ C) (V ⊗ (Vᘁ : C)) hasRightDualUnit hasRightDualTensor
        (η_ V (Vᘁ : C)) = ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
  unfold rightAdjointMate
  show (ρ_ (((Vᘁ : C)ᘁ : C) ⊗ (Vᘁ : C))).inv ≫ _ ◁ (ρ_ (𝟙_ C)).inv ≫ _ ◁ η_ V (Vᘁ : C) ▷ 𝟙_ C ≫
    (α_ _ _ _).inv ≫ (𝟙 _ ⊗≫ ((Vᘁ : C)ᘁ : C) ◁ ε_ V (Vᘁ : C) ▷ (Vᘁ : C) ⊗≫
      ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = _
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C)ᘁ : C) ◁ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫
        ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ⊗≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

omit [BraidedCategory C] in
/-- The mate of the evaluation is the coevaluation of the dual. -/
theorem mate_evaluation (V : C) :
    @rightAdjointMate C _ _ ((Vᘁ : C) ⊗ V) (𝟙_ C) hasRightDualTensor hasRightDualUnit
        (ε_ V (Vᘁ : C)) = η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) := by
  unfold rightAdjointMate
  show (ρ_ (𝟙_ C)).inv ≫ _ ◁ (η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ⊗≫
      ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ ((Vᘁ : C)ᘁ : C) ⊗≫
        𝟙 (((Vᘁ : C) ⊗ V) ⊗ ((Vᘁ : C) ⊗ ((Vᘁ : C)ᘁ : C)))) ≫
      _ ◁ ε_ V (Vᘁ : C) ▷ ((Vᘁ : C) ⊗ ((Vᘁ : C)ᘁ : C)) ≫
    (α_ _ _ _).inv ≫ (ρ_ (𝟙_ C)).hom ▷ ((Vᘁ : C) ⊗ ((Vᘁ : C)ᘁ : C)) ≫
      (λ_ ((Vᘁ : C) ⊗ ((Vᘁ : C)ᘁ : C))).hom = _
  calc
    _ = 𝟙 _ ⊗≫ η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ⊗≫
        ε_ V (Vᘁ : C) ▷ (Vᘁ : C)) ▷ ((Vᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- A new pair of strands slides free of the strand that crosses it from the right. -/
theorem slide_right (V : C) {B : C} (ψ : V ⟶ B) :
    matrixComul V ≫ ((Vᘁ : C) ⊗ V) ◁ ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫
        coendBraid (Vᘁ : C) V B (Vᘁ : C) =
      ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ (ρ_ _).inv ≫
        (B ⊗ (Vᘁ : C)) ◁ η_ V (Vᘁ : C) := by
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _ = _
  rw [coendBraid]
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        ((Vᘁ : C) ⊗ V) ◁ (β_ (Vᘁ : C) V).hom ⊗≫
        (((Vᘁ : C) ⊗ V) ◁ ψ ≫ (β_ ((Vᘁ : C) ⊗ V) B).hom) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        ((Vᘁ : C) ⊗ V) ◁ (β_ (Vᘁ : C) V).hom ⊗≫
        (β_ ((Vᘁ : C) ⊗ V) V).hom ▷ (Vᘁ : C) ⊗≫
        (ψ ▷ ((Vᘁ : C) ⊗ V)) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        (α_ (Vᘁ : C) V (Vᘁ : C)).inv ▷ V ⊗≫ (β_ (((Vᘁ : C) ⊗ V) ⊗ (Vᘁ : C)) V).hom ⊗≫
        (ψ ▷ ((Vᘁ : C) ⊗ V)) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_left_hom ((Vᘁ : C) ⊗ V) (Vᘁ : C) V]
      monoidal
    _ = 𝟙 _ ⊗≫ ((((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ≫ (α_ (Vᘁ : C) V (Vᘁ : C)).inv) ▷ V ≫
        (β_ (((Vᘁ : C) ⊗ V) ⊗ (Vᘁ : C)) V).hom) ⊗≫
        (ψ ▷ ((Vᘁ : C) ⊗ V)) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (ρ_ (Vᘁ : C)).hom ▷ V ≫ (β_ (Vᘁ : C) V).hom ≫ V ◁ (ρ_ (Vᘁ : C)).inv ⊗≫
        (V ◁ ((Vᘁ : C) ◁ η_ V (Vᘁ : C))) ⊗≫
        (ψ ▷ ((Vᘁ : C) ⊗ V)) ▷ (Vᘁ : C) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom (Vᘁ : C) (𝟙_ C) V,
        braiding_tensorUnit_left]
      monoidal
    _ = 𝟙 _ ⊗≫ (β_ (Vᘁ : C) V).hom ⊗≫
        ((V ⊗ (Vᘁ : C)) ◁ η_ V (Vᘁ : C) ≫ (ψ ▷ (Vᘁ : C)) ▷ (V ⊗ (Vᘁ : C))) ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- A new pair of strands slides free of the strand that crosses it from the left. -/
theorem slide_left (V : C) {B : C} (ψ : V ⟶ B)
    {c : 𝟙_ C ⟶ (Vᘁ : C) ⊗ B}
    (h : η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ = c) :
    matrixComul V ≫ ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ▷ ((Vᘁ : C) ⊗ V) ≫
        coendBraid B (Vᘁ : C) (Vᘁ : C) V =
      (λ_ _).inv ≫ c ▷ ((Vᘁ : C) ⊗ V) := by
  subst h
  show ((Vᘁ : C) ◁ ((λ_ V).inv ≫ η_ V (Vᘁ : C) ▷ V) ⊗≫ 𝟙 _) ≫ _ = _
  rw [coendBraid]
  calc
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        (β_ (Vᘁ : C) V).hom ▷ (Vᘁ : C) ▷ V ⊗≫
        ((ψ ▷ (Vᘁ : C)) ▷ (Vᘁ : C) ≫ (β_ (B ⊗ (Vᘁ : C)) (Vᘁ : C)).hom) ▷ V ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C)) ▷ V ⊗≫
        (β_ (Vᘁ : C) V).hom ▷ (Vᘁ : C) ▷ V ⊗≫ (V ◁ (β_ (Vᘁ : C) (Vᘁ : C)).hom) ▷ V ⊗≫
        ((β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ) ▷ ((Vᘁ : C) ⊗ V) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_left, BraidedCategory.braiding_tensor_left_hom V (Vᘁ : C) (Vᘁ : C)]
      monoidal
    _ = 𝟙 _ ⊗≫ ((Vᘁ : C) ◁ η_ V (Vᘁ : C) ≫ (β_ (Vᘁ : C) (V ⊗ (Vᘁ : C))).hom) ▷ V ⊗≫
        ((β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ) ▷ ((Vᘁ : C) ⊗ V) ⊗≫ 𝟙 _ := by
      rw [BraidedCategory.braiding_tensor_right_hom (Vᘁ : C) V (Vᘁ : C)]
      monoidal
    _ = 𝟙 _ ⊗≫ η_ V (Vᘁ : C) ▷ ((Vᘁ : C) ⊗ V) ⊗≫
        ((β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ) ▷ ((Vᘁ : C) ⊗ V) ⊗≫ 𝟙 _ := by
      rw [braiding_naturality_right, braiding_tensorUnit_right]
      monoidal
    _ = _ := by monoidal

variable (F : CoendAlgebra C)

/-- The coend map of the dual, after the comparison with the double dual, inverts from the
right. -/
theorem conv_right (V : C) (ψ : V ⟶ ((Vᘁ : C)ᘁ : C))
    (h₂ : ψ ▷ (Vᘁ : C) ≫ ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) = (β_ (Vᘁ : C) V).inv ≫ ε_ V (Vᘁ : C)) :
    matrixComul V ≫
        (F.ι V ⊗ₘ ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ F.ι (Vᘁ : C)) ≫ F.mul =
      ε_ V (Vᘁ : C) ≫ (λ_ (𝟙_ C)).inv ≫ @CoendAlgebra.ι C _ _ _ F (𝟙_ C) hasRightDualUnit := by
  have e : (F.ι V ⊗ₘ ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ F.ι (Vᘁ : C)) ≫ F.mul =
      ((Vᘁ : C) ⊗ V) ◁ ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫
        coendBraid (Vᘁ : C) V ((Vᘁ : C)ᘁ : C) (Vᘁ : C) ≫
          @CoendAlgebra.ι C _ _ _ F (V ⊗ (Vᘁ : C)) hasRightDualTensor := by
    rw [← F.mul_ι, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have d := @CoendAlgebra.dinatural C _ _ _ F (𝟙_ C) (V ⊗ (Vᘁ : C)) hasRightDualUnit
    hasRightDualTensor (η_ V (Vᘁ : C))
  rw [mate_coevaluation] at d
  rw [e]
  refine (congrArg (matrixComul V ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (slide_right V ψ)).trans ?_))
  refine (Category.assoc _ _ _).trans ((congrArg _ ((Category.assoc _ _ _).trans
    (congrArg _ d.symm))).trans ?_)
  show ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ (ρ_ _).inv ≫
    ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ▷ 𝟙_ C ≫ _ = _
  rw [← reassoc_of% rightUnitor_inv_naturality (ε_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)), Category.assoc,
    reassoc_of% h₂, Iso.hom_inv_id_assoc, ← unitors_inv_equal]

/-- The coend map of the dual, after the comparison with the double dual, inverts from the
left. -/
theorem conv_left (V : C) (ψ : V ⟶ ((Vᘁ : C)ᘁ : C))
    (h₁ : η_ V (Vᘁ : C) ≫ (β_ V (Vᘁ : C)).hom ≫ (Vᘁ : C) ◁ ψ =
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C)) :
    matrixComul V ≫
        (((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ F.ι (Vᘁ : C) ⊗ₘ F.ι V) ≫ F.mul =
      ε_ V (Vᘁ : C) ≫ (λ_ (𝟙_ C)).inv ≫ @CoendAlgebra.ι C _ _ _ F (𝟙_ C) hasRightDualUnit := by
  have e : (((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ≫ F.ι (Vᘁ : C) ⊗ₘ F.ι V) ≫ F.mul =
      ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ▷ ((Vᘁ : C) ⊗ V) ≫
        coendBraid ((Vᘁ : C)ᘁ : C) (Vᘁ : C) (Vᘁ : C) V ≫
          @CoendAlgebra.ι C _ _ _ F ((Vᘁ : C) ⊗ V) hasRightDualTensor := by
    rw [← F.mul_ι, ← tensorHom_id ((β_ (Vᘁ : C) V).hom ≫ ψ ▷ (Vᘁ : C)) ((Vᘁ : C) ⊗ V),
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  have d := @CoendAlgebra.dinatural C _ _ _ F ((Vᘁ : C) ⊗ V) (𝟙_ C) hasRightDualTensor
    hasRightDualUnit (ε_ V (Vᘁ : C))
  rw [mate_evaluation] at d
  rw [e]
  refine (congrArg (matrixComul V ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (slide_left V ψ h₁)).trans ?_))
  refine (Category.assoc _ _ _).trans ((congrArg _ d).trans ?_)
  show (λ_ ((Vᘁ : C) ⊗ V)).inv ≫ 𝟙_ C ◁ ε_ V (Vᘁ : C) ≫ _ = _
  rw [← reassoc_of% leftUnitor_inv_naturality (ε_ V (Vᘁ : C))]

/-- A matrix that inverts the coend map inverts its image under a map `f` of algebras, also after an
automorphism `c` of the object. -/
theorem inverse_whiskerLeft {A : C} [MonObj A] {f : F.X ⟶ A} (hone : F.one ≫ f = η[A])
    (hmul : (f ⊗ₘ f) ≫ μ[A] = F.mul ≫ f) (V : C) (c : V ⟶ V) [IsIso c] {N : (Vᘁ : C) ⊗ V ⟶ F.X}
    (h₁ : matrixComul V ≫ (F.ι V ⊗ₘ N) ≫ F.mul = ε_ V (Vᘁ : C) ≫ F.one)
    (h₂ : matrixComul V ≫ (N ⊗ₘ F.ι V) ≫ F.mul = ε_ V (Vᘁ : C) ≫ F.one) :
    matrixComul V ≫ ((Vᘁ : C) ◁ c ≫ F.ι V ≫ f) ▷ _ ≫
          A ◁ (((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ V ≫ N ≫ f) ≫ μ[A] = ε_ V (Vᘁ : C) ≫ η[A] ∧
      matrixComul V ≫ (((inv c)ᘁ : (Vᘁ : C) ⟶ Vᘁ) ▷ V ≫ N ≫ f) ▷ _ ≫
          A ◁ ((Vᘁ : C) ◁ c ≫ F.ι V ≫ f) ≫ μ[A] = ε_ V (Vᘁ : C) ≫ η[A] := by
  have key : ∀ (a b : (Vᘁ : C) ⊗ V ⟶ (Vᘁ : C) ⊗ V) (p q : (Vᘁ : C) ⊗ V ⟶ F.X),
      (a ≫ p ≫ f) ▷ _ ≫ A ◁ (b ≫ q ≫ f) ≫ μ[A] = (a ⊗ₘ b) ≫ (p ⊗ₘ q) ≫ F.mul ≫ f :=
    fun a b p q => by
      rw [← MonoidalCategory.tensorHom_def_assoc, ← tensorHom_comp_tensorHom_assoc,
        ← tensorHom_comp_tensorHom_assoc, hmul]
  constructor
  · rw [key, reassoc_of% matrixComul_comp_left V c, reassoc_of% h₁, hone]
  · rw [key, reassoc_of% matrixComul_comp_right V c, reassoc_of% h₂, hone, ← whisker_exchange_assoc,
      rightAdjointMate_comp_evaluation_assoc, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]

variable [∀ X : C, (tensorLeft X).IsLeftAdjoint]

omit [RightRigidCategory C] in
/-- A family `f` of maps that puts the unit in every other factor consists of maps of algebras from
the coend algebra to the algebra of a gluing pattern. -/
theorem factor_algebra {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C)
    {f : ∀ k, Fin k → (F.X ⟶ GluingPattern.tensorPow F.X k)}
    (hf : ∀ k, f (k + 1) = Fin.lastCases ((λ_ F.X).inv ≫ GluingPattern.tensorPowUnit F.one k ▷ F.X)
      fun i => (ρ_ F.X).inv ≫ (f k i ⊗ₘ F.one)) (i : Fin n) :
    (f n i ⊗ₘ f n i) ≫ μ[(GluingPattern.algebra P F).X] = F.mul ≫ f n i ∧
      F.one ≫ f n i = η[(GluingPattern.algebra P F).X] :=
  factor_laws F.one_mul F.mul_one F.mul_assoc hf (P.crossing F.linkedCrossing F.nestedCrossing) n
    (fun i j hij hj => GluingPattern.isPassing_crossing F P (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩)
      (by simp [Fin.ext_iff, hij.ne]))
    (fun i j l hij hjl hl => GluingPattern.isBraided_crossing F P (i := ⟨i, by omega⟩)
      (j := ⟨j, by omega⟩) (l := ⟨l, hl⟩) (by simp [Fin.ext_iff, hij.ne])
      (by simp [Fin.ext_iff, (hij.trans hjl).ne]) (by simp [Fin.ext_iff, hjl.ne])) i

/-- **The matrices of a loop have an inverse**, also after an automorphism of every object: let `f` be
a family of maps that puts the unit in every other factor of the algebra of a gluing pattern.  Then
the coend maps followed by the `i`-th map of `f`, and preceded by the automorphisms `c`, are
invertible for the product of matrices. -/
theorem exists_inverseMatrix {n : ℕ} (P : GluingPattern n) (F : CoendAlgebra C)
    {f : ∀ k, Fin k → (F.X ⟶ GluingPattern.tensorPow F.X k)}
    (hf : ∀ k, f (k + 1) = Fin.lastCases ((λ_ F.X).inv ≫ GluingPattern.tensorPowUnit F.one k ▷ F.X)
      fun i => (ρ_ F.X).inv ≫ (f k i ⊗ₘ F.one)) {i : Fin n} {c : ∀ V : C, V ⟶ V}
    [∀ V, IsIso (c V)] {M : ∀ V : C, (Vᘁ : C) ⊗ V ⟶ (GluingPattern.algebra P F).X}
    (hM : ∀ V, M V = (Vᘁ : C) ◁ c V ≫ F.ι V ≫ f n i) :
    ∃ N : ∀ V : C, (Vᘁ : C) ⊗ V ⟶ (GluingPattern.algebra P F).X, ∀ V : C,
      matrixComul V ≫ M V ▷ _ ≫ (GluingPattern.algebra P F).X ◁ N V ≫
          μ[(GluingPattern.algebra P F).X] = ε_ V (Vᘁ : C) ≫ η[(GluingPattern.algebra P F).X] ∧
      matrixComul V ≫ N V ▷ _ ≫ (GluingPattern.algebra P F).X ◁ M V ≫
          μ[(GluingPattern.algebra P F).X] = ε_ V (Vᘁ : C) ≫ η[(GluingPattern.algebra P F).X] := by
  obtain rfl := funext hM
  choose ψ h₁ h₂ using fun V : C => exists_doubleDual V
  have h := factor_algebra P F hf i
  exact ⟨_, fun V => inverse_whiskerLeft F (A := (GluingPattern.algebra P F).X) h.2 h.1 V (c V)
    ((conv_right F V _ (h₂ V)).trans (congrArg _ F.one_eq.symm))
    ((conv_left F V _ (h₁ V)).trans (congrArg _ F.one_eq.symm))⟩

end FurtherTheory.AGS
