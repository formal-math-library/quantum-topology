/-
The multifusion completion of linear Gray monoids over a braided category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.SumCompletion
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Completion.Central
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Sums

/-!
# Multifusion completions

Linear Gray monoids with a central functor from a braided category are completed under direct sums
and condensations.

* `FurtherProofs.MultifusionClassification.exists_completion_of_sums`: the completion, for any
  functor that adds direct sums.
* `FurtherProofs.MultifusionClassification.exists_multifusion_completion`: premultifusion
  2-categories have functorial multifusion completions.
-/

universe u v₁ u₁

open CategoryTheory Bicategory HigherFusion Limits FurtherProofs.GrayCategories

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] (E : Type u₁) [Category.{v₁} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E]

/-- A functor that adds direct sums to linear Gray monoids gives multifusion completions. -/
theorem exists_completion_of_sums {S : LinearGrayCat.{u, u} k (Fin 1) ⥤ LinearGrayCat k (Fin 1)}
    (σ : 𝟭 _ ⟶ S) (h : ∀ D, IsAdditivelyDense (σ.app D))
    (hσ : ∀ (D : LinearGrayCat.{u, u} k (Fin 1)) {i j : Fin 1} (x y : D.hom i j),
      (((σ.app D).fn i j).map x y).Full ∧ (((σ.app D).fn i j).map x y).Faithful)
    (h₁ : ∀ D (x y : (S.obj D).hom 0 0), HasFiniteBiproducts (x ⟶ y))
    (h₂ : ∀ (D : LinearGrayCat.{u, u} k (Fin 1)) {n : ℕ} (x : Fin n → D.hom 0 0),
      Nonempty (FamilyDirectSum fun s => ((σ.app D).obj 0 0 (x s) : (S.obj D).hom 0 0))) :
    ∃ (K : CentralCat.{u, u} k (Fin 1) E ⥤ CentralCat.{u, u} k (Fin 1) E) (η : 𝟭 _ ⟶ K),
      (∀ θ X, K.map ((CentralCat.twist θ).app X) = (CentralCat.twist θ).app (K.obj X)) ∧
      ∀ X, IsPremultifusion X.toGrayCat →
        LinearGrayCat.Functor.IsWeakEquivalence (η.app X).functor ∧
          (K.obj X).toGrayCat.IsMultifusion :=
  ⟨centralLift σ h ⋙ completed,
    centralLiftInclusion σ h ≫ Functor.whiskerLeft (centralLift σ h) completedInclusion,
    fun θ X => (congrArg completed.map (centralLift_map_twist σ h θ X)).trans
      (completed_map_twist θ _),
    fun _ hX => hX.isMultifusion_completion (h _) (fun x y => (hσ _ x y).1)
      (fun x y => (hσ _ x y).2) (h₁ _) (h₂ _)⟩

/-- **Premultifusion 2-categories over a braided category have multifusion completions**, which are
functorial and respect the twists of the central functors. -/
theorem exists_multifusion_completion :
    ∃ (K : CentralCat.{u, u} k (Fin 1) E ⥤ CentralCat.{u, u} k (Fin 1) E) (η : 𝟭 _ ⟶ K),
      (∀ θ X, K.map ((CentralCat.twist θ).app X) = (CentralCat.twist θ).app (K.obj X)) ∧
      ∀ X, IsPremultifusion X.toGrayCat →
        LinearGrayCat.Functor.IsWeakEquivalence (η.app X).functor ∧
          (K.obj X).toGrayCat.IsMultifusion :=
  exists_completion_of_sums k E sumsInclusion isAdditivelyDense_sumsInclusion
    sumsInclusion_bijective (fun D => hasFiniteBiproducts_sums D) fun D _ x => ⟨directSum D x⟩

end FurtherProofs.MultifusionClassification
