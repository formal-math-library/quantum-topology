import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianHomotopyUnique
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# Ends of coCartesian homotopies with equivalent starts

For a coCartesian fibration over a quasicategory, homotopies with coCartesian components over one
homotopy of the base whose starts are naturally equivalent over the base have naturally equivalent
ends.  A natural equivalence between maps into a base change is one before the base change.

## Main results

* `InfinityCat.IsCoCartesianFibration.areNaturallyEquivalentOver_ends`;
* `InfinityCat.areNaturallyEquivalentOver_of_isPullback`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- Homotopies with coCartesian components over one homotopy of the base with equivalent starts
have equivalent ends. -/
theorem IsCoCartesianFibration.areNaturallyEquivalentOver_ends [Quasicategory S]
    (hp : IsCoCartesianFibration p) (a b : K ⊗ Δ[1] ⟶ X) (hab : a ≫ p = b ≫ p)
    (ha : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ k : K _⦋0⦌, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ b)))
    (h : AreNaturallyEquivalentOver p (ι₀ ≫ a) (ι₀ ≫ b)) :
    AreNaturallyEquivalentOver p (ι₁ ≫ a) (ι₁ ≫ b) := by
  have := hp.1
  obtain ⟨v, hv, hv₀, hv₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  let s : ⦋2⦌ ⟶ ⦋1⦌ := SimplexCategory.σ 0
  have e₂ : SimplexCategory.δ (2 : Fin 3) ≫ s = SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by
    ext i; fin_cases i <;> rfl
  have e₀ : SimplexCategory.δ (0 : Fin 3) ≫ s = 𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_self
  have e₁ : SimplexCategory.δ (1 : Fin 3) ≫ s = 𝟙 ⦋1⦌ := SimplexCategory.δ_comp_σ_succ
  let π : K ⊗ Δ[2] ⟶ S := K ◁ stdSimplex.map s ≫ b ≫ p
  have face : ∀ i : Fin 3, K ◁ stdSimplex.δ i ≫ π =
      K ◁ stdSimplex.map (SimplexCategory.δ i ≫ s) ≫ b ≫ p := fun i => by
    erw [CategoryTheory.Functor.map_comp, MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  have hconst : K ◁ stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ 0) =
      fst K (Δ[1] : SSet.{u}) ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσp⟩ := exists_prism_over v b hv₁ π (by
      rw [face, e₂, hconst, Category.assoc, hv.comp_eq, Category.assoc, hab])
    (by
        rw [face, e₀]
        erw [CategoryTheory.Functor.map_id]
        rw [MonoidalCategory.whiskerLeft_id, Category.id_comp])
  let c := K ◁ stdSimplex.δ 1 ≫ σ
  have hcp : c ≫ p = b ≫ p := by
    rw [Category.assoc, hσp, face, e₁]
    erw [CategoryTheory.Functor.map_id]
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hc₀ : ι₀ ≫ c = ι₀ ≫ a := by
    rw [← hv₀, ← hσ₂, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  have hc₁ : ι₁ ≫ c = ι₁ ≫ b := by
    rw [← hσ₀, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ σ) (CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_)
    ext d x
    apply SSet.stdSimplex.ext
    intro l
    rfl
  have hc : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge p (SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ c)) := fun k => by
    let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (const k) (𝟙 Δ[2]) ≫ σ)
    have face' : ∀ i : Fin 3,
        X.δ i t = SSet.yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hp.1 t
      (by rw [face', hσ₂]; exact hv.component k) (by rw [face', hσ₀]; exact hb k)
    rwa [face'] at hlong
  obtain ⟨e, he₀, he₁, hep, he⟩ := hp.exists_invertible_between_ends a c (hcp.trans hab.symm)
    hc₀ ha hc
  rw [hc₁] at he₁
  exact areNaturallyEquivalentOver_of_transformation e he₀ he₁ hep he

/-- Maps into a base change that are naturally equivalent after it are naturally equivalent. -/
theorem areNaturallyEquivalentOver_of_isPullback {C Z T : SSet.{u}} {iZ : Z ⟶ X} {r : Z ⟶ T}
    {f : T ⟶ S} (sq : IsPullback iZ r p f) (hp : IsCoCartesianFibration p) {F G : C ⟶ Z}
    (hFG : F ≫ r = G ≫ r) (h : AreNaturallyEquivalentOver p (F ≫ iZ) (G ≫ iZ)) :
    AreNaturallyEquivalentOver r F G := by
  obtain ⟨v, hv, hv₀, hv₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hp).1 h
  let w : C ⊗ Δ[1] ⟶ Z := sq.lift v (fst _ _ ≫ F ≫ r) (by
    rw [hv.comp_eq]; simp only [Category.assoc, sq.w])
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy (hp.of_isPullback sq)).2
    ⟨w, ⟨sq.lift_snd _ _ _, fun c => ?_⟩, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_⟩
  · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq _).1 ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
    exact hv.component c
  · rw [Category.assoc, sq.lift_fst, hv₀]
  · rw [Category.assoc, sq.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, sq.lift_fst, hv₁]
  · rw [Category.assoc, sq.lift_snd, ι₁_fst_assoc, hFG]

end InfinityCat
