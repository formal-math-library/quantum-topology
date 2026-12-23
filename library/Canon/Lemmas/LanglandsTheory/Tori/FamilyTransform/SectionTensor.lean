import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Existence
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PostComposition

/-!
# Tensoring a family on correspondences with a section

The pointwise tensor product of the values tensors two families of sections on correspondences.
So a section `K` of a family on correspondences over the operators, a kernel, gives a map of the
family to itself over the operators, `F ↦ F ⊗ K`, natural in the spaces.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry I*, Chapter 7, §1.

## Main definitions

* `LanglandsTheory.FamilyTransform.tensor`: the tensor product of two families of sections.
* `LanglandsTheory.FamilyTransform.tensorSection`: tensoring with a section.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat

noncomputable section

namespace LanglandsTheory.FamilyTransform

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {B E W W' : SSet.{w}}
  [SSet.Quasicategory B] (ω : W ⟶ nerve (Operation π)) (β : W ⟶ B) {p : E ⟶ B ⊗ NFin.{w}}
  (τ : PointwiseTensor p) (hp : IsCoCartesianFibration p)

include hp in
/-- The tensor product carries coCartesian pairs to coCartesian edges. -/
theorem isCoCartesianEdge_map_pair (e : (Limits.pullback p p) _⦋1⦌)
    (he : IsCoCartesianEdge (pullback.fst p p ≫ p) e) :
    IsCoCartesianEdge p (τ.map.app _ e) := by
  have := quasicategory_tensor_NFin B
  obtain ⟨h₀, h₁⟩ := he.members_of_isPullback hp hp (IsPullback.of_hasPullback p p)
  exact τ.isCoCartesianEdge_map hp e h₀ h₁

/-- **The tensor product of two families of sections on correspondences.** -/
def tensor :
    Limits.pullback (correspondenceFamily.proj ω β p) (correspondenceFamily.proj ω β p) ⟶
      correspondenceFamily ω β p :=
  pair ω β (IsPullback.of_hasPullback p p) rfl
      (fun _ h h' => isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h') ≫
    postcomp ω β τ.map τ.map_comp (isCoCartesianEdge_map_pair τ hp)

/-- It lies over the operators. -/
@[reassoc]
theorem tensor_proj : tensor ω β τ hp ≫ correspondenceFamily.proj ω β p =
    pullback.fst _ _ ≫ correspondenceFamily.proj ω β p := by
  rw [tensor, Category.assoc, postcomp_proj, pair_proj]

/-- On a chain the value is the tensor product of the values. -/
theorem tensor_value {d : SimplexCategoryᵒᵖ}
    (z : (Limits.pullback (correspondenceFamily.proj ω β p)
      (correspondenceFamily.proj ω β p)).obj d) :
    ((tensor ω β τ hp).app d z).2.1 =
      (pairSimplex ω β (IsPullback.of_hasPullback p p) rfl
        (fun _ h h' => isCoCartesianEdge_comp_of_isPullback (IsPullback.of_hasPullback p p) h h')
        _ _ (pairChain ω β z)).2.1 ≫ τ.map :=
  rfl

variable (K : nerve O ⟶ correspondenceFamily ω β p)
  (hK : K ≫ correspondenceFamily.proj ω β p = 𝟙 (nerve O))

/-- **Tensoring with a section**, as a map of the family over the operators. -/
def tensorSection : correspondenceFamily ω β p ⟶ correspondenceFamily ω β p :=
  pullback.lift (𝟙 _) (correspondenceFamily.proj ω β p ≫ K)
      (by rw [Category.id_comp, Category.assoc, hK, Category.comp_id]) ≫
    tensor ω β τ hp

/-- It lies over the operators. -/
@[reassoc]
theorem tensorSection_proj :
    tensorSection ω β τ hp K hK ≫ correspondenceFamily.proj ω β p =
      correspondenceFamily.proj ω β p := by
  rw [tensorSection, Category.assoc, tensor_proj, pullback.lift_fst_assoc, Category.id_comp]

end LanglandsTheory.FamilyTransform
