import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.FoundationalLemmas.TensorPresentableTensor
import Canon.Lemmas.FoundationalLemmas.UnitAndTensor
import Canon.Lemmas.InfinityCat.Operators.DualisableCompact

/-!
# ⊗-presentable and presentably symmetric monoidal infinity-categories

As the tensor product is symmetric, preservation of small colimits by tensoring with each object
on one side is preservation in each variable. So a symmetric monoidal infinity-category is
⊗-presentable relative to an uncountable regular cardinal exactly when it is presentable relative
to it and presentably symmetric monoidal.

## Main results

* `FoundationalLemmas.TensorPresentable.isTensorPresentable_iff_isPresentablySymmetricMonoidal`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FoundationalLemmas.TensorPresentable

variable {C : SymmetricMonoidalInfinityCategory.{u}}
  {T : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶
    (underlying C.proj : SSet.{u})}

/-- Fixing the second variable of a tensor product is naturally equivalent to fixing the first
at the same object. -/
theorem areNaturallyEquivalent_tensor_const_swap (hT : C.IsTensorProduct T)
    (y : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    AreNaturallyEquivalent (lift (SSet.const y) (𝟙 _) ≫ T) (lift (𝟙 _) (SSet.const y) ≫ T) := by
  have := quasicategory_underlying C
  have h := (areNaturallyEquivalent_braiding_tensor hT).comp_left
    (lift (𝟙 (underlying C.proj : SSet.{u})) (SSet.const y))
  rwa [comp_lift_assoc, lift_snd, lift_fst] at h

/-- A symmetric monoidal infinity-category is ⊗-presentable relative to a cardinal exactly when
the cardinal is uncountable and regular, the underlying infinity-category is presentable relative
to it, and the category is presentably symmetric monoidal. -/
theorem isTensorPresentable_iff_isPresentablySymmetricMonoidal (κ : Cardinal.{w})
    (C : SymmetricMonoidalInfinityCategory.{u}) :
    C.IsTensorPresentable κ ↔ κ.IsRegular ∧ Cardinal.aleph0 < κ ∧
      IsPresentableRelativeTo κ (underlying C.proj : SSet.{u}) ∧
        C.IsPresentablySymmetricMonoidal.{w} := by
  have := quasicategory_underlying C
  constructor
  · intro h
    obtain ⟨hκ, h₀, ⟨hc, hl, S, hS, hk, hg⟩, -⟩ := id h
    refine ⟨hκ, h₀, ⟨hc, hl, S, hS, hk, hg⟩, ⟨inferInstance, hc, hl, κ, S, hκ, hS, hk, hg⟩,
      fun T hT => ?_⟩
    obtain ⟨-, -, -, hV⟩ := (isTensorPresentable_iff_of_isTensorProduct hT κ).1 h
    exact ⟨fun y => preservesSmallColimits_of_areNaturallyEquivalent
      (fun K hK => hasColimitsOfShape_of_isCocomplete hc hK) (hV y)
      (areNaturallyEquivalent_tensor_const_swap hT y), hV⟩
  · rintro ⟨hκ, h₀, hP, -, hC⟩
    obtain ⟨T, hT⟩ := Operators.exists_tensorProduct C
    exact (isTensorPresentable_iff_of_isTensorProduct hT κ).2 ⟨hκ, h₀, hP, (hC T hT).2⟩

end FoundationalLemmas.TensorPresentable
