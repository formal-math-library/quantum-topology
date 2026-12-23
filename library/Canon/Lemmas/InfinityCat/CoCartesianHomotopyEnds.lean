import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy

/-!
# The ends of homotopies with coCartesian components

A homotopy with coCartesian components to the total space of a coCartesian fibration can be chosen
to end at any map that is naturally equivalent over the base to its end.

## Main results

* `InfinityCat.exists_coCartesianHomotopy_of_areNaturallyEquivalentOver`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- **A homotopy with coCartesian components has every end that is equivalent to its end.** -/
theorem exists_coCartesianHomotopy_of_areNaturallyEquivalentOver [Quasicategory S]
    (hq : IsCoCartesianFibration q) (a : K ⊗ Δ[1] ⟶ X)
    (ha : ∀ k : K _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    {G : K ⟶ X} (hG : AreNaturallyEquivalentOver q (ι₁ ≫ a) G) :
    ∃ c : K ⊗ Δ[1] ⟶ X, c ≫ q = a ≫ q ∧ ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = G ∧
      ∀ k : K _⦋0⦌, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c)) := by
  have hin := hq.1
  obtain ⟨b, hb, h₀, h₁⟩ := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 hG
  have hπ : ∀ (i : Fin 3) (r : Δ[1] ⟶ Δ[1]), stdSimplex.δ i ≫ stdSimplex.σ 1 = r →
      K ◁ stdSimplex.δ i ≫ K ◁ stdSimplex.σ 1 ≫ a ≫ q = K ◁ r ≫ a ≫ q := fun i r h => by
    rw [← whiskerLeft_comp_assoc, h]
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a b h₀.symm (K ◁ stdSimplex.σ 1 ≫ a ≫ q)
    ((hπ 2 (𝟙 _) (stdSimplex.δ_comp_σ_succ (i := (1 : Fin 2)))).trans
      (by rw [whiskerLeft_id, Category.id_comp])) (by
      rw [hb.comp_eq, hπ 0 (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ?_]
      · have h : K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : Δ[1] ⟶ Δ[1]) =
            fst K Δ[1] ≫ ι₁ := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
        rw [h, Category.assoc, Category.assoc]
      · ext d x
        apply SSet.stdSimplex.ext
        intro l
        have key : ∀ y : Fin 2, Fin.predAbove (1 : Fin 2) (Fin.succAbove (0 : Fin 3) y) = 1 := by
          decide
        exact key ((stdSimplex.asOrderHom x) l))
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ?_⟩
  · rw [Category.assoc, hσq]
    exact (hπ 1 (𝟙 _) (stdSimplex.δ_comp_σ_self (i := (1 : Fin 2)))).trans
      (by rw [whiskerLeft_id, Category.id_comp])
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← h₁, ← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hin t
      (by rw [face, hσ₂]; exact ha k) (by rw [face, hσ₀]; exact hb.component k)
    rwa [face] at hlong

end InfinityCat
