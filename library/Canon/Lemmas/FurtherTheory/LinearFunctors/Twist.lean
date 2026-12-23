import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.InfinityCat.LeftTensoredHomotopy

/-!
# Automorphisms of a monoidal functor

A monoidal functor `f : A ⟶ B` makes `B` a module over `A`.  An automorphism of `f` acts on every
object of `B` that is the tensor product of an object of `A` with the unit, and it twists the
identity of `B` to another linear functor.

## Main results

* `FurtherTheory.UnitValue.exists_moduleTransformation`
* `FurtherTheory.UnitValue.exists_twist`, `FurtherTheory.UnitValue.isEquivalence_underlying_twist`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityCat.SectionKan leftModuleOfFunctor
open LanglandsTheory.RankOne (addMarked_app_pt)
open MonoidalClosed (uncurry curry curry_natural_left curry_natural_right curry_uncurry)

namespace FurtherTheory.UnitValue

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}
  {σ : A ⊗ Δ[1] ⟶ B}

/-- An automorphism of a monoidal functor acts on the functor of modules that it induces. -/
theorem exists_moduleTransformation (hf : IsMonoidalFunctor p q f) (σ₀ : ι₀ ≫ σ = f)
    (σ₁ : ι₁ ≫ σ = f) (hσ : σ ≫ q = fst _ _ ≫ p)
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor q (𝟙 B)}
    (hF : F ≫ toAlgebra q (𝟙 B) = toAlgebra p (𝟙 A) ≫ f)
    (hF' : F ≫ arrow q (𝟙 B) = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f) :
    ∃ H : leftModuleOfFunctor p (𝟙 A) ⊗ Δ[1] ⟶ leftModuleOfFunctor q (𝟙 B),
      ι₀ ≫ H = F ∧ ι₁ ≫ H = F ∧ H ≫ toAlgebra q (𝟙 B) = toAlgebra p (𝟙 A) ▷ Δ[1] ≫ σ ∧
        H ≫ source q (𝟙 B) = source p (𝟙 A) ▷ Δ[1] ≫ σ := by
  let U : SSet.{u} := leftModuleOfFunctor p (𝟙 A)
  let a : Δ[1] ⊗ U ⟶ A := uncurry (arrow p (𝟙 A))
  let k : U ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
    curry ((α_ Δ[1] U Δ[1]).inv ≫ a ▷ Δ[1] ≫ σ)
  have hk : ∀ {ε : U ⟶ U ⊗ Δ[1]} {ε' : A ⟶ A ⊗ Δ[1]} (_ : ε' ≫ σ = f)
      (_ : Δ[1] ◁ ε ≫ (α_ Δ[1] U Δ[1]).inv ≫ a ▷ Δ[1] = a ≫ ε'),
      ε ≫ k = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f := fun h h' => by
    rw [← curry_natural_left, reassoc_of% h', h, curry_natural_right, curry_uncurry]
  have k₀ : ι₀ ≫ k = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f := hk σ₀ (by ext d x <;> rfl)
  have k₁ : ι₁ ≫ k = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f := hk σ₁ (by ext d x <;> rfl)
  have ke : ∀ i, k ≫ arrowEnd B i = (arrow p (𝟙 A) ≫ arrowEnd A i) ▷ Δ[1] ≫ σ := fun i => by
    rw [curry_arrowEnd, ← InfinityCat.lift_const_uncurry]
    rfl
  have ke₁ : k ≫ arrowEnd B 1 = toAlgebra p (𝟙 A) ▷ Δ[1] ≫ σ := by rw [ke, arrow_one]
  have hkp : k ≫ (ihom (Δ[1] : SSet.{u})).map q =
      (k ≫ arrowEnd B 1 ≫ q) ≫ NDelta.markedArrow := by
    have h₁ : k ≫ (ihom (Δ[1] : SSet.{u})).map q = curry (Δ[1] ◁ fst U Δ[1] ≫ a ≫ p) := by
      rw [← curry_natural_right, Category.assoc, Category.assoc, hσ]
      rfl
    have h₂ : k ≫ arrowEnd B 1 ≫ q = fst _ _ ≫ toAlgebra p (𝟙 A) ≫ p := by
      rw [reassoc_of% ke₁, hσ]
      rfl
    rw [h₁, h₂, curry_natural_left, curry_natural_right, curry_uncurry, arrow_map]
    simp only [Category.assoc, U]
  have hkc : ∀ y, IsCoCartesianEdge q (ihomEdge (k.app _ y)) := by
    have h : ∀ {ε : U ⟶ U ⊗ Δ[1]} (_ : ε ≫ k = arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map f) z,
        IsCoCartesianEdge q (ihomEdge (k.app _ (ε.app _ z))) := fun {ε} h z => by
      rw [← NatTrans.comp_app_apply, h, NatTrans.comp_app_apply, ihomEdge_map_app]
      exact hf.2 _ (selfTensored.isCoCartesianEdge_vertex
        ((pullback.snd _ (selfTensored.toOperad p)).app _ z))
    rintro ⟨z, t⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    match i with
    | 0 => exact h k₀ z
    | 1 => exact h k₁ z
  have hL := Subcomplex.lift_ι k (selfTensored.range_le k hkp hkc)
  obtain ⟨H, hH, hH'⟩ : ∃ H : U ⊗ Δ[1] ⟶ leftModuleOfFunctor q (𝟙 B),
      H ≫ toAlgebra q (𝟙 B) = toAlgebra p (𝟙 A) ▷ Δ[1] ≫ σ ∧ H ≫ arrow q (𝟙 B) = k :=
    ⟨pullback.lift (toAlgebra p (𝟙 A) ▷ Δ[1] ≫ σ) (Subcomplex.lift k _)
      (by rw [Category.comp_id, ← ke₁]; exact (congrArg (· ≫ arrowEnd B 1) hL).symm),
      pullback.lift_fst _ _ _, (pullback.lift_snd_assoc _ _ _ _).trans hL⟩
  refine ⟨H, moduleMap_ext ?_ ?_, moduleMap_ext ?_ ?_, hH, ?_⟩
  · rw [Category.assoc, hH, ι₀_comp_assoc, σ₀, hF]
  · rw [Category.assoc, hH', k₀, hF']
  · rw [Category.assoc, hH, ι₁_comp_assoc, σ₁, hF]
  · rw [Category.assoc, hH', k₁, hF']
  · exact (congrArg (· ≫ arrowEnd B 0) hH').trans (ke 0)

/-- An automorphism of a monoidal functor `f : A ⟶ B` twists the identity of `B`, as a module over
`A`, to a linear functor. -/
theorem exists_twist (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q)
    (hf : IsMonoidalFunctor p q f) (σ₀ : ι₀ ≫ σ = f) (σ₁ : ι₁ ≫ σ = f)
    (hσ : IsInvertibleTransformation σ)
    {j : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q (𝟙 B)}
    (hj : j ≫ toAlgebra q (𝟙 B) = toAlgebra q f ≫ f) (hj' : j ≫ arrow q (𝟙 B) = arrow q f) :
    ∃ (Θ : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f)
      (G : leftModuleOfFunctor q f ⊗ Δ[1] ⟶ leftModuleOfFunctor q (𝟙 B)),
      IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) Θ ∧ ι₀ ≫ G = j ∧ ι₁ ≫ G = Θ ≫ j ∧
        G ≫ toAlgebra q (𝟙 B) = toAlgebra q f ▷ Δ[1] ≫ σ ∧ IsInvertibleTransformation G := by
  have := quasicategory_nDelta_one.{u}
  have hr : InfinityCat.IsIsofibration (toAlgebra q (𝟙 B)) := isIsofibration_toAlgebra hq hq
  have := hr.1
  have := hr.2.1
  obtain ⟨G, G₀, Gr, hG⟩ := hr.exists_lift_transformation j (toAlgebra q f ▷ Δ[1] ≫ σ)
    (by rw [ι₀_comp_assoc, σ₀, hj]) (hσ.restrict _)
  have sq := isPullback_moduleMap (φ := f) (Category.comp_id f).symm hj hj'
  have h : (ι₁ ≫ G) ≫ toAlgebra q (𝟙 B) = toAlgebra q f ≫ f := by
    rw [Category.assoc, Gr, ι₁_comp_assoc, σ₁]
  refine ⟨sq.lift _ _ h, G, ⟨sq.lift_snd _ _ h, fun e he => ?_⟩, G₀, (sq.lift_fst _ _ h).symm, Gr,
    hG⟩
  have hj₀ : j ≫ source q (𝟙 B) = source q f := congrArg (· ≫ arrowEnd B 0) hj'
  obtain ⟨h₁, h₂⟩ := (hf.isCoCartesianEdge_module_iff hp hq e).1 he
  refine (hf.isCoCartesianEdge_module_iff hp hq _).2 ⟨?_, ?_⟩
  · rwa [← NatTrans.comp_app_apply, sq.lift_snd _ _ h]
  · rw [← NatTrans.comp_app_apply, ← hj₀, ← Category.assoc, sq.lift_fst _ _ h, Category.assoc]
    refine isCoCartesianEdge_app_end hq.1 (G ≫ source q (𝟙 B)) e ?_ fun k => ?_
    · rwa [reassoc_of% G₀, hj₀]
    · exact isCoCartesianEdge_of_isInvertibleEdge hq.1 (Edge.mk' _)
        ((isInvertibleEdge_iff_edge _).1 (hG.image (source q (𝟙 B)) k))

/-- The functor of underlying infinity-categories of a twisted identity is an equivalence. -/
theorem isEquivalence_underlying_twist (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) (hσq : σ ≫ q = fst _ _ ≫ p)
    {j : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q (𝟙 B)}
    (hj' : j ≫ arrow q (𝟙 B) = arrow q f) {Θ : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}
    (hΘ : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) Θ)
    {G : leftModuleOfFunctor q f ⊗ Δ[1] ⟶ leftModuleOfFunctor q (𝟙 B)} (G₀ : ι₀ ≫ G = j)
    (G₁ : ι₁ ≫ G = Θ ≫ j) (Gt : G ≫ toAlgebra q (𝟙 B) = toAlgebra q f ▷ Δ[1] ≫ σ)
    (hG : IsInvertibleTransformation G) : InfinityCat.IsEquivalence hΘ.underlying := by
  have := hq.isCoCartesianFibration.1
  have := hq.isCoCartesianFibration.quasicategory_nDelta
  have := (isIsofibration_toAlgebra (f := 𝟙 B) hq.isCoCartesianFibration
    hq.isCoCartesianFibration).1
  have hS := ModuleAlong.isEquivalence_fibreSource_zero hp hq hf.1
  have hj : j ≫ source q (𝟙 B) = source q f := congrArg (· ≫ arrowEnd B 0) hj'
  refine hS.of_comp_right (hS.of_areNaturallyEquivalent (areNaturallyEquivalent_lift_fibre
    ((fibre (toAlgebra q f ≫ p) _).ι ▷ Δ[1] ≫ G ≫ source q (𝟙 B)) ?_ ?_ ?_
    ((hG.image _).restrict _)))
  · rw [ι₀_comp_assoc, reassoc_of% G₀, hj, ModuleAlong.fibreSource_ι]
  · rw [ι₁_comp_assoc, reassoc_of% G₁, hj, Category.assoc, ModuleAlong.fibreSource_ι]
    rfl
  · rw [Category.assoc, Category.assoc, ModuleAlong.source_comp (Category.id_comp q),
      Category.assoc, reassoc_of% Gt, reassoc_of% hσq, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc, reassoc_of% fibre_ι_comp (toAlgebra q f ≫ p), const_comp, comp_const,
      addMarked_app_pt]

end FurtherTheory.UnitValue
