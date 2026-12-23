import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.InnerFibrationInverse
import Canon.Lemmas.InfinityCat.NerveQCat

/-!
# Homotopies with coCartesian components

Let `q : X ⟶ S` be an inner fibration over a quasicategory.  The end of a homotopy with
coCartesian components carries an edge to a coCartesian edge as soon as the start does.  Two
composable homotopies with coCartesian components over two sides of a prism in `S` whose long
side is constant have a composite over the constant homotopy, and it is invertible: at each
vertex it is a coCartesian edge over a degenerate one.

## Main results

* `InfinityCat.isCoCartesianEdge_app_end`: the end of a coCartesian homotopy.
* `InfinityCat.exists_invertible_composite`: the composite over a constant homotopy.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S K : SSet.{u}} {q : X ⟶ S}

/-- The end of a homotopy with coCartesian components carries an edge to a coCartesian edge if
the start does. -/
theorem isCoCartesianEdge_app_end [Quasicategory S] (hq : InnerFibration q)
    (h : K ⊗ Δ[1] ⟶ X) (e : K _⦋1⦌) (he : IsCoCartesianEdge q ((ι₀ ≫ h).app _ e))
    (hh : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h))) :
    IsCoCartesianEdge q ((ι₁ ≫ h).app _ e) := by
  let i : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 Δ[1])
  have hcomp : ∀ k : K _⦋0⦌,
      SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) = h.app _ (K.σ 0 k, i) := fun k => by
    refine congrArg (h.app _) (Prod.ext ?_ rfl)
    exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => K.map r.op k) (Subsingleton.elim _ _)
  let t₁ : X _⦋2⦌ := h.app _ (K.σ 1 e, (Δ[1] : SSet.{u}).σ 0 i)
  let t₂ : X _⦋2⦌ := h.app _ (K.σ 0 e, (Δ[1] : SSet.{u}).σ 1 i)
  have hδ : ∀ (j : Fin 3) (a : K _⦋2⦌) (b : (Δ[1] : SSet.{u}) _⦋2⦌),
      X.δ j (h.app _ (a, b)) = h.app _ (K.δ j a, (Δ[1] : SSet.{u}).δ j b) := fun j a b =>
    (δ_naturality_apply h j ((a, b) : (K ⊗ Δ[1] : SSet.{u}) _⦋2⦌)).symm
  have d₁ : IsCoCartesianEdge q (X.δ 1 t₁) := by
    refine IsCoCartesianEdge.long_of_triangle hq t₁ ?_ ?_
    · refine cast (congrArg (IsCoCartesianEdge q) (Eq.symm ((hδ 2 _ _).trans ?_))) he
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact δ_comp_σ_succ_apply (1 : Fin 2) e
      · apply SSet.stdSimplex.ext
        intro l
        fin_cases l <;> rfl
    · refine cast (congrArg (IsCoCartesianEdge q)
        (Eq.symm ((hδ 0 _ _).trans ?_))) (hh (K.δ 0 e))
      rw [hcomp]
      refine congrArg (h.app _) (Prod.ext ?_ ?_)
      · exact ConcreteCategory.congr_hom
          (SimplicialObject.δ_comp_σ_of_le K (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e
      · exact δ_comp_σ_self_apply (0 : Fin 2) i
  have hsame : X.δ 1 t₁ = X.δ 1 t₂ := by
    rw [hδ, hδ]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact (δ_comp_σ_self_apply (1 : Fin 2) e).trans (δ_comp_σ_succ_apply (0 : Fin 2) e).symm
    · exact (δ_comp_σ_succ_apply (0 : Fin 2) i).trans (δ_comp_σ_self_apply (1 : Fin 2) i).symm
  have key := IsCoCartesianEdge.second_of_triangle hq t₂ ?_ (hsame ▸ d₁)
  · refine cast (congrArg (IsCoCartesianEdge q) ((hδ 0 _ _).trans ?_)) key
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_self_apply (0 : Fin 2) e
    · apply SSet.stdSimplex.ext
      intro l
      fin_cases l <;> rfl
  · refine cast (congrArg (IsCoCartesianEdge q)
      (Eq.symm ((hδ 2 _ _).trans ?_))) (hh (K.δ 1 e))
    rw [hcomp]
    refine congrArg (h.app _) (Prod.ext ?_ ?_)
    · exact δ_comp_σ_of_gt'_apply (i := (2 : Fin 3)) (j := (0 : Fin 2)) (by decide) e
    · exact δ_comp_σ_succ_apply (1 : Fin 2) i

/-- A face of the simplex of maps of a prism is the simplex of the restricted prism. -/
theorem δ_yonedaEquiv_curry {Y : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (f : K ⊗ Δ[n + 1] ⟶ Y) :
    ((ihom K).obj Y).δ i (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      SSet.yonedaEquiv (MonoidalClosed.curry (K ◁ stdSimplex.δ i ≫ f)) := by
  rw [MonoidalClosed.curry_natural_left, stdSimplex.yonedaEquiv_δ_comp]

/-- The image of the simplex of maps of a prism is the simplex of the composite prism. -/
theorem ihom_map_yonedaEquiv_curry {n : ℕ} (f : K ⊗ Δ[n] ⟶ X) :
    ((ihom K).map q).app _ (SSet.yonedaEquiv (MonoidalClosed.curry f)) =
      SSet.yonedaEquiv (MonoidalClosed.curry (f ≫ q)) := by
  rw [MonoidalClosed.curry_natural_right, SSet.yonedaEquiv_comp]

/-- An end of a cylinder, seen as a face. -/
theorem whiskerLeft_δ_eq_fst_ι (i j : Fin 2) (hij : i ≠ j) : K ◁ stdSimplex.δ i =
    fst K (Δ[0] : SSet.{u}) ≫ lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d ⟨x, y⟩
  apply SSet.stdSimplex.ext
  intro l
  change i.succAbove _ = j
  refine Eq.trans (congrArg i.succAbove (Subsingleton.elim (α := Fin 1) _ 0)) ?_
  revert hij
  fin_cases i <;> fin_cases j <;> simp

/-- Two composable homotopies over two sides of a prism of the base are two sides of a prism
over it. -/
theorem exists_prism_over [InnerFibration q] (a b : K ⊗ Δ[1] ⟶ X)
    (hab : ι₁ ≫ a = ι₀ ≫ b) (π : K ⊗ Δ[2] ⟶ S) (h₂ : K ◁ stdSimplex.δ 2 ≫ π = a ≫ q)
    (h₀ : K ◁ stdSimplex.δ 0 ≫ π = b ≫ q) :
    ∃ σ : K ⊗ Δ[2] ⟶ X, K ◁ stdSimplex.δ 2 ≫ σ = a ∧ K ◁ stdSimplex.δ 0 ≫ σ = b ∧
      σ ≫ q = π := by
  obtain ⟨s, hs₂, hs₀, hsq⟩ := exists_triangle_over ((ihom K).map q)
    (SSet.yonedaEquiv (MonoidalClosed.curry a)) (SSet.yonedaEquiv (MonoidalClosed.curry b))
    (by
      rw [δ_yonedaEquiv_curry, δ_yonedaEquiv_curry, whiskerLeft_δ_eq_fst_ι 0 1 (by decide),
        whiskerLeft_δ_eq_fst_ι 1 0 (by decide), Category.assoc, Category.assoc]
      exact congrArg (fun φ => SSet.yonedaEquiv (MonoidalClosed.curry (fst K Δ[0] ≫ φ))) hab)
    (SSet.yonedaEquiv (MonoidalClosed.curry π))
    (by rw [δ_yonedaEquiv_curry, h₂, ihom_map_yonedaEquiv_curry])
    (by rw [δ_yonedaEquiv_curry, h₀, ihom_map_yonedaEquiv_curry])
  obtain ⟨σ, rfl⟩ : ∃ σ, SSet.yonedaEquiv (MonoidalClosed.curry σ) = s :=
    ⟨MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s), by
      rw [MonoidalClosed.curry_uncurry, Equiv.apply_symm_apply]⟩
  rw [δ_yonedaEquiv_curry] at hs₂ hs₀
  rw [ihom_map_yonedaEquiv_curry] at hsq
  exact ⟨σ, MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₂),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hs₀),
    MonoidalClosed.curry_injective (SSet.yonedaEquiv.injective hsq)⟩

/-- Two composable homotopies with coCartesian components over a prism whose long side is
constant have an invertible composite over the constant homotopy. -/
theorem exists_invertible_composite [Quasicategory S] (hq : InnerFibration q) {G : K ⟶ S}
    (a b : K ⊗ Δ[1] ⟶ X) (hab : ι₁ ≫ a = ι₀ ≫ b) (π : K ⊗ Δ[2] ⟶ S)
    (h₂ : K ◁ stdSimplex.δ 2 ≫ π = a ≫ q) (h₀ : K ◁ stdSimplex.δ 0 ≫ π = b ≫ q)
    (h₁ : K ◁ stdSimplex.δ 1 ≫ π = fst _ _ ≫ G)
    (ha : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a)))
    (hb : ∀ k : K _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ b))) :
    ∃ c : K ⊗ Δ[1] ⟶ X, ι₀ ≫ c = ι₀ ≫ a ∧ ι₁ ≫ c = ι₁ ≫ b ∧ c ≫ q = fst _ _ ≫ G ∧
      IsInvertibleTransformation c := by
  obtain ⟨σ, hσ₂, hσ₀, hσq⟩ := exists_prism_over a b hab π h₂ h₀
  have hcq : (K ◁ stdSimplex.δ 1 ≫ σ) ≫ q = fst _ _ ≫ G := by rw [Category.assoc, hσq, h₁]
  refine ⟨K ◁ stdSimplex.δ 1 ≫ σ, ?_, ?_, hcq, fun k => ?_⟩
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
  · let t : X _⦋2⦌ := SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[2]) ≫ σ)
    have face : ∀ i : Fin 3,
        X.δ i t = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ i ≫ σ) :=
      fun i => by
      rw [reassoc_of% (lift_const_comp_whiskerLeft_δ k i), stdSimplex.yonedaEquiv_δ_comp]
    have hlong := IsCoCartesianEdge.long_of_triangle hq t
      (by rw [face, hσ₂]; exact ha k) (by rw [face, hσ₀]; exact hb k)
    rw [face] at hlong
    have hdeg : q.app _ (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ K ◁ stdSimplex.δ 1 ≫ σ)) =
        S.σ 0 (G.app _ k) := by
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hcq, component_fst_comp]
    obtain ⟨I⟩ := hlong.invStruct_of_degenerate hdeg
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end InfinityCat
