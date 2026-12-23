import Canon.Lemmas.FurtherTheory.RelativeTensor.RightMultiplication
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitFunctor
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas

/-!
# The tensor product as a functor out of the bar construction

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category.  It acts on itself from both sides, and there
is a functor from the bar construction `A ×_A A` to its underlying infinity-category that is the
tensor product over `[0]` and localises the bar construction at its coCartesian edges.

## Main results

* `FurtherTheory.exists_selfTensorProduct`: the functor `A ×_A A ⟶ A`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A : SSet.{u}} {p : A ⟶ NDelta.{u} 1}

/-- A functor from the bar construction `A ×_A A` to the infinity-category that `A` acts on from the
right is the tensor product over `[0]` if it is the action there: it sends `(x, y)` to `x ⊗ y`, read
in the underlying infinity-category through `R`. -/
theorem areNaturallyEquivalent_tensor_of_action (hp : IsDeltaMonoidal 1 p)
    {P : pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶
      (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{u})}
    (hP : ∀ {F D : (fibre (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A) ≫ p)
          (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}) ⟶ tensoredUnderlying p _}
        {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p
            (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{u}) ⟶
          (tensoredUnderlying p
            (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{u})}
        {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        (_ : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A) ≫ p)
          (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F)
        (_ : IsAssociatedFunctor (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A) ≫ p)
          (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D)
        (_ : AreNaturallyEquivalent D
          (lift (fibreMap _ rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T))
        (_ : S ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A)),
        AreNaturallyEquivalent ((fibre _ _).ι ≫ P)
          (barEnds p _ _ ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T))
    {R : (tensoredUnderlying p
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{u}) ⟶
        (deltaUnderlying 1 p : SSet.{u})}
    {L : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
        (deltaUnderlying 1 p : SSet.{u})}
    {μ : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
        (deltaUnderlying 1 p : SSet.{u})}
    (hR : R ≫ (deltaUnderlying 1 p).ι =
        (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal p) (𝟙 A))
    (hL : L ≫ (deltaUnderlying 1 p).ι =
        (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A))
    (hμ : IsMonoidalProduct p μ) :
    AreNaturallyEquivalent ((fibre _ _).ι ≫ P ≫ R) (barEnds p _ _ ≫ (R ⊗ₘ L) ≫ μ) := by
  have h : IsLeftTensored (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) :=
    LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
      hp.reversedMonoidal ⟨Category.id_comp _, fun _ he => he⟩
  obtain ⟨F, D, T, hF, hD, hT, -⟩ := RightTensored.exists_action.{0} h
  have := quasicategory_nDelta_one.{u}
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{u}) := quasicategory_fibre _ _
  have e₁ := (hP hF hD hT hL).comp_right R
  have e₂ := (UnitBar.areNaturallyEquivalent_rightAction hp ⟨Category.id_comp p, fun _ he => he⟩ hF
    hD hT hR hμ).comp_left (barEnds p _ _ ≫ lift (snd _ _ ≫ L) (fst _ _))
  have hid : fibreMap (𝟙 A) (Category.id_comp p) (NDelta.pt fun _ => ⦋1⦌) =
      𝟙 (deltaUnderlying 1 p : SSet.{u}) :=
    (cancel_mono (deltaUnderlying 1 p).ι).1 (Subcomplex.lift_ι _ _)
  have key : ∀ {K X Y Z : SSet.{u}} (a : K ⟶ X ⊗ Y) (R : X ⟶ Z) (L : Y ⟶ Z) (μ : Z ⊗ Z ⟶ Z),
      (a ≫ lift (snd X Y ≫ L) (fst X Y)) ≫ lift (snd Z X ≫ R) (fst Z X ≫ 𝟙 Z) ≫ μ =
        a ≫ (R ⊗ₘ L) ≫ μ := fun a R L μ => by
    have e : lift (snd _ _ ≫ L) (fst _ _) ≫ lift (snd _ _ ≫ R) (fst _ _ ≫ 𝟙 _) = (R ⊗ₘ L) := by
      ext1 <;> simp
    rw [← e, Category.assoc, Category.assoc]
  rw [hid] at e₂
  have e₃ := (congrArg (AreNaturallyEquivalent _) (key _ R L μ)).mp e₂
  simp only [Category.assoc] at e₁ e₃
  exact e₁.trans e₃

open UnitBar in
/-- **The tensor product as a functor out of the bar construction.**  For a monoidal
infinity-category there is a localisation `P` of the bar construction of its two actions on itself,
at the coCartesian edges, that is `(x, y) ↦ x ⊗ y` over `[0]`. -/
theorem exists_selfTensorProduct (hp : IsDeltaMonoidal 1 p) :
    ∃ P : pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶ (deltaUnderlying 1 p : SSet.{u}),
      IsLocalization P {e | IsCoCartesianEdge (barToBase p
        (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e} ∧
      ∀ {R : (tensoredUnderlying p
            (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        {L : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        {μ : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
          (deltaUnderlying 1 p : SSet.{u})}
        (_ : R ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal p) (𝟙 A))
        (_ : L ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A))
        (_ : IsMonoidalProduct p μ),
        AreNaturallyEquivalent ((fibre _ _).ι ≫ P) (barEnds p _ _ ≫ (R ⊗ₘ L) ≫ μ) := by
  have h : IsLeftTensored (reversedMonoidal p)
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) :=
    LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
      hp.reversedMonoidal ⟨Category.id_comp _, fun _ he => he⟩
  obtain ⟨P, σ, hloc, -, -, -, hP⟩ := exists_unitFunctor h
  obtain ⟨R', hR', hRe⟩ := exists_isEquivalence_rightSource hp hp (Category.id_comp p)
  refine ⟨P ≫ R', CatTransfer.isLocalization_comp_isEquivalence hloc hRe,
    fun {R L μ} hR hL hμ => ?_⟩
  obtain rfl : R = R' := (cancel_mono (deltaUnderlying 1 p).ι).1 (hR.trans hR'.symm)
  exact areNaturallyEquivalent_tensor_of_action hp hP hR hL hμ

end FurtherTheory
