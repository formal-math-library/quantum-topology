import Canon.Lemmas.InfinityCat.CoCartesianHomotopy

/-!
# Composites with transformations over the constant one

A transformation followed by one over the constant transformation has a composite over the base of
the first.  It has coCartesian components if both transformations do.

## Main results

* `InfinityCat.exists_composite_triangles`: the composite.
* `InfinityCat.exists_coCartesian_composite`: the composite with coCartesian components.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- A transformation followed by one over the constant one has a composite over its base. -/
theorem exists_composite_triangles [InnerFibration q] (a c : K ⊗ Δ[1] ⟶ X) (hac : ι₁ ≫ a = ι₀ ≫ c)
    (hcq : c ≫ q = fst _ _ ≫ ι₁ ≫ a ≫ q) :
    ∃ b : K ⊗ Δ[1] ⟶ X, ι₀ ≫ b = ι₀ ≫ a ∧ ι₁ ≫ b = ι₁ ≫ c ∧ b ≫ q = a ≫ q ∧
      ∀ k : K _⦋0⦌, ∃ t : X _⦋2⦌,
        X.δ 2 t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a) ∧
        X.δ 0 t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c) ∧
        X.δ 1 t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b) ∧
        q.app _ t = S.σ 1 (q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a))) := by
  let π : K ⊗ Δ[2] ⟶ S :=
    K ◁ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ a ≫ q
  have hσ : ∀ i : Fin 3, i ≠ 0 →
      K ◁ stdSimplex.δ i ≫ K ◁ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) = 𝟙 _ := by
    intro i hi
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_id]
    refine congrArg (K ◁ ·) ?_
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    change (1 : Fin 2).predAbove (i.succAbove (stdSimplex.asOrderHom x l)) = _
    generalize hy : stdSimplex.asOrderHom x l = y
    revert hi
    fin_cases i <;> fin_cases y <;> simp_all <;> exact hy.symm
  have hπ₀ : K ◁ stdSimplex.δ (0 : Fin 3) ≫ π = c ≫ q := by
    rw [hcq, ← Category.assoc (fst K Δ[1]), ← Category.assoc, ← Category.assoc, Category.assoc]
    refine congrArg (· ≫ a ≫ q) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d ⟨x, y⟩
    apply SSet.stdSimplex.ext
    intro l
    change (1 : Fin 2).predAbove ((0 : Fin 3).succAbove (stdSimplex.asOrderHom y l)) = 1
    generalize stdSimplex.asOrderHom y l = z
    fin_cases z <;> rfl
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a c hac π
    (by rw [← Category.assoc, hσ 2 (by decide), Category.id_comp]) hπ₀
  have face (k : K _⦋0⦌) (i : Fin 3) : X.δ i (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)) =
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) := by
    rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, ?_, fun k => ⟨_, (face k 2).trans (by rw [hσ₂]),
    (face k 0).trans (by rw [hσ₀]), face k 1, ?_⟩⟩
  · rw [← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  · rw [Category.assoc, hσq, ← Category.assoc, hσ 1 (by decide), Category.id_comp]
  · rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, hσq]
    have h : lift (SSet.const k) (𝟙 Δ[2]) ≫
        K ◁ SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
          SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ lift (SSet.const k) (𝟙 Δ[1]) :=
      CartesianMonoidalCategory.hom_ext _ _ (by
        rw [Category.assoc, whiskerLeft_fst, Category.assoc, lift_fst, lift_fst]
        rfl) (by
        rw [Category.assoc, whiskerLeft_snd, Category.assoc, lift_snd, lift_snd_assoc]
        rfl)
    change SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ K ◁ _ ≫ a ≫ q) = _
    rw [reassoc_of% h]
    exact (yonedaEquiv_naturality (SimplexCategory.σ (1 : Fin 2)) _).symm

/-- A transformation with coCartesian components followed by one over the constant one has a
composite over its base with coCartesian components. -/
theorem exists_coCartesian_composite [Quasicategory S] (hq : InnerFibration q)
    (a c : K ⊗ Δ[1] ⟶ X) (hac : ι₁ ≫ a = ι₀ ≫ c) (hcq : c ≫ q = fst _ _ ≫ ι₁ ≫ a ≫ q)
    (ha : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ c))) :
    ∃ b : K ⊗ Δ[1] ⟶ X, ι₀ ≫ b = ι₀ ≫ a ∧ ι₁ ≫ b = ι₁ ≫ c ∧ b ≫ q = a ≫ q ∧
      ∀ k : K _⦋0⦌,
        IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b)) := by
  obtain ⟨b, h₀, h₁, hb, h⟩ := exists_composite_triangles a c hac hcq
  refine ⟨b, h₀, h₁, hb, fun k => ?_⟩
  obtain ⟨t, ht₂, ht₀, ht₁, -⟩ := h k
  exact ht₁ ▸ IsCoCartesianEdge.long_of_triangle hq t (ht₂ ▸ ha k) (ht₀ ▸ hc k)

end InfinityCat
