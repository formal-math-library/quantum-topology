/-
Finite semisimple linear categories from separable functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.NaturalRetract

/-!
# Semisimplicity is reflected by separable functors

Let `H i : A ⥤ B i` be finitely many linear functors to finite semisimple categories, such that the
morphisms `(H i).obj a ⟶ (H i).obj a'` are given by the morphisms `a ⟶ (P i).obj a'` for a functor
`P i`, as for the monad of an adjunction.  If the units `a ⟶ (P i).obj a` together have a natural
retraction, then `A` is finite semisimple.

* `FurtherProofs.MultifusionClassification.isFiniteSemisimple_of_cover`: the criterion.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  {I : Type*} [Fintype I] {B : I → Type u₂} [∀ i, Category.{v₂} (B i)] [∀ i, Preadditive (B i)]
  [∀ i, Linear k (B i)] {H : ∀ i, A ⥤ B i} [∀ i, (H i).Additive] [∀ i, (H i).Linear k]
  {P : I → A ⥤ A} {c : ∀ i, 𝟭 A ⟶ P i} {r : ∀ i, P i ⟶ 𝟭 A} {e : ∀ i, P i ⋙ H i ⟶ H i}

/-- A linear category is finite semisimple if finitely many functors to finite semisimple categories
with adjoints have units with a common retraction. -/
theorem isFiniteSemisimple_of_cover (h : ∀ i, Linear.IsFiniteSemisimple k (B i))
    (hcr : ∀ a, ∑ i, (c i).app a ≫ (r i).app a = 𝟙 a)
    (hce : ∀ i a, (H i).map ((c i).app a) ≫ (e i).app a = 𝟙 ((H i).obj a))
    (he : ∀ i (a a' : A), Function.Bijective fun f : a ⟶ (P i).obj a' =>
      (H i).map f ≫ (e i).app a')
    (hG : ∀ i (b : B i), ∃ g : A, ∀ (a : A) (t : (H i).obj a ⟶ b), t ≠ 0 → ∃ f : a ⟶ g, f ≠ 0)
    [HasFiniteBiproducts A] [IsIdempotentComplete A] : Linear.IsFiniteSemisimple k A := by
  have hreg {a a' : A} (η : a ⟶ a') : ∃ τ : a' ⟶ a, η ≫ τ ≫ η = η := by
    choose σ hσ using fun i => Linear.IsFiniteSemisimple.exists_regular (h i) ((H i).map η)
    choose τ hτ using fun i => (he i a' a).surjective (σ i)
    simp only at hτ
    have h₁ (i : I) : η ≫ τ i ≫ (P i).map η = η ≫ (c i).app a' := (he i a a').injective (by
      have h₂ := (e i).naturality η
      simp only [Functor.comp_map] at h₂
      simp only [Functor.map_comp, Category.assoc]
      rw [h₂, reassoc_of% hτ i, hσ]
      exact ((congrArg (_ ≫ ·) (hce i a')).trans (Category.comp_id _)).symm)
    refine ⟨∑ i, τ i ≫ (r i).app a, ?_⟩
    rw [Preadditive.sum_comp, Preadditive.comp_sum]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans
      ((Preadditive.comp_sum _ _ _).symm.trans ((congrArg (η ≫ ·) (hcr a')).trans
        (Category.comp_id η)))
    have h₂ := (r i).naturality η
    simp only [Functor.id_map] at h₂
    rw [Category.assoc, ← h₂, ← Category.assoc, ← Category.assoc, Category.assoc η, h₁ i,
      Category.assoc]
  have hfaith {a a' : A} {η : a ⟶ a'} (hη : ∀ i, (H i).map η = 0) : η = 0 := by
    have h₁ (i : I) : η ≫ (c i).app a' = 0 := (he i a a').injective (by
      simp [hη i])
    rw [← Category.comp_id η, ← hcr a', Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [reassoc_of% h₁ i, zero_comp]
  have hfin (a a' : A) : Module.Finite k (a ⟶ a') := by
    have (i : I) := (h i).2.1 ((H i).obj a) ((H i).obj a')
    refine Module.Finite.of_injective (LinearMap.pi fun i =>
      ((H i).mapLinearMap k : (a ⟶ a') →ₗ[k] _)) ((injective_iff_map_eq_zero _).2 fun η hη => ?_)
    exact hfaith fun i => congrFun hη i
  choose S hS using fun i => (h i).2.2
  choose g hg using hG
  have hG' (b : A) (hb : 𝟙 b ≠ 0) : ∃ (j : Σ i, S i) (f : g j.1 j.2.1 ⟶ b), f ≠ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, (H i).map (𝟙 b) ≠ 0 := by
      by_contra! hcon
      exact hb (hfaith hcon)
    obtain ⟨n, T, ι, p, hT, hsum⟩ := Linear.IsFiniteSemisimple.exists_cover (h i) ((H i).obj b)
    obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
      by_contra! hcon
      refine hi ?_
      rw [(H i).map_id, ← hsum]
      exact Finset.sum_eq_zero fun j _ => by rw [hcon j, zero_comp]
    obtain ⟨U, hU, ⟨φ⟩⟩ := hS i (T j) (hT j)
    obtain ⟨f, hf⟩ := hg i U b (p j ≫ φ.hom) fun h₀ => hj (by
      rw [← Category.comp_id (p j), ← φ.hom_inv_id, reassoc_of% h₀, zero_comp])
    obtain ⟨f', hf'⟩ := hreg f
    exact ⟨⟨i, U, hU⟩, f', fun h₀ => hf (by rw [← hf', h₀, zero_comp, comp_zero])⟩
  have := SemisimpleAbelian.isFiniteAbelian_of_regular k hreg hfin
    (fun j : Σ i, S i => g j.1 j.2.1) hG'
  have := SemisimpleAbelian.isSemisimple_of_regular k hreg fun b : A => hfin b b
  exact TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian k A

end FurtherProofs.MultifusionClassification
