/-
Foam homology and coloured homology of a forward diagram, with the shifts between them.
-/
import Canon.FoamCategories.FoamComplex
import Canon.Lemmas.FurtherTheory.FoamComparison.Stage
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.Comparison.BulletScalars
import Canon.Lemmas.FoamCategories.Comparison.EmptyDiagram

/-!
# The comparison for forward diagrams

Every diagram with forward crossings has a coloured model at every large stage, so the dual foam
homology of its complex is its coloured homology, moved by the constants of the diagram: at every
crossing of two strands of colour `c` these are Wu's shifts `∓ c` and `± c (n + 1 - c)`.

* `FurtherTheory.FoamComparison.exists_isColouredModel_of_forward`: **the models**.
* `FurtherTheory.FoamComparison.exists_dualFoamHomology_equiv_of_forward`: **the comparison**.
-/

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody FoamCat
  FoamCat.ColouredKR Diagram.Layered

noncomputable section

namespace FurtherTheory.FoamComparison

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- **Models of every diagram with forward crossings**: at each large stage the functors of the
factorizations, after the reflection, are a coloured model of the diagram, in degrees moved by the
constants of the diagram. -/
theorem exists_isColouredModel_of_forward (hn : 2 ≤ n) (D : LinkDiagram n)
    (hD : ∀ l ∈ D.1, IsForwardLayer l) :
    ∃ s₀ : ℕ, ∀ s, s₀ ≤ s → ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B)
      (d : B → ℤ) (G : ℤ → _ ⥤ ModuleCat.{0} k),
      IsColouredModel D (-(diagramConstants n D.1).1) (-(diagramConstants n D.1).2.1) s d G := by
  obtain ⟨s₁, hs₁⟩ := exists_stage_fitsStage D.1
  refine ⟨max s₁ 1, fun s hs => ?_⟩
  have hf := hs₁ s (le_trans (le_max_left _ _) hs)
  have hs1 : 1 ≤ s := le_trans (le_max_right _ _) hs
  have hn0 : n ≠ 0 := by omega
  have hM : n ≤ n * s := Nat.le_mul_of_pos_right n hs1
  have hΦ := (respectsRelations : RespectsRelations k (n * s) (2 * s)).isFoamation
  have hb : IsBounded (n * s) (stageWeight s ([] : List (Strand n))) := fun a => by
    have := isBounded_stageWeight_empty (n := n) (s := s) a
    have : (n : ℤ) ≤ (n * s : ℕ) := by exact_mod_cast hM
    constructor <;> omega
  have hl : (eraseZeros (labels (stageWeight s ([] : List (Strand n))))).sum ≤ n * s := by
    rw [eraseZeros_labels_stageWeight_empty hn0, List.sum_replicate, smul_eq_mul, mul_comm]
  have hx : AlgebraicIndependent k (fun i : Fin (n * s) =>
      algebraMap (MvPolynomial (Fin (n * s)) k) (FractionRing (MvPolynomial (Fin (n * s)) k))
        (MvPolynomial.X i)) :=
    (MvPolynomial.algebraicIndependent_X _ _).map' (f := IsScalarTower.toAlgHom k _ _)
      (IsFractionRing.injective _ _)
  by_cases h0 : D.1 = []
  · let G : ℤ → (killedWeight (k := k) n (stageWeight s ([] : List (Strand n))) ⟶
        killedWeight n (stageWeight s ([] : List (Strand n))))ᵒᵖ ⥤ ModuleCat.{0} k := fun j =>
      piFunctor fun ε => hΦ.modelFunctor (n := n) hb hx hl ε j
    have hu := fun j t => hΦ.nonempty_modelFunctor_unit (n := n) hb hx hl
      isBounded_stageWeight_empty j t
    refine ⟨Finset (Fin (straightWeb (eraseZeros (labels (stageWeight s
      ([] : List (Strand n)))))).numRows), inferInstance, inferInstance,
      (straightWeb (eraseZeros (labels (stageWeight s ([] : List (Strand n)))))).genDegree n, G,
      ?_⟩
    have hc : diagramConstants n D.1 = 0 := by rw [h0]; rfl
    simp only [hc, Prod.fst_zero, Prod.snd_zero, neg_zero]
    exact { additive := fun _ => inferInstance
            map_smul := fun j X Z r f => ModuleCat.hom_ext (LinearMap.ext fun x => funext fun ε =>
              congrArg (fun g => g.hom (x ε)) (hΦ.modelFunctor_map_smul hb hx hl ε j r f))
            map_eq_zero := fun j _ _ ht f => ModuleCat.hom_ext (LinearMap.ext fun x =>
              funext fun ε => congrArg (fun g => g.hom (x ε))
                (hΦ.modelFunctor_map_eq_zero hb hx hl ε j ht f))
            unit := hu
            homology := exists_colouredHomology_nil h0 _ G hu }
  have hL : 0 < (stageLayers s D.1).length := by
    obtain ⟨l, ls, hl⟩ := List.exists_cons_of_ne_nil h0
    have := length_layerTokens_pos s l
    rw [hl]
    simp [stageLayers]
    omega
  obtain ⟨G, hG⟩ := exists_isColouredModel_stage hΦ hb hx hl D hD hf hL hn0 hM
  exact ⟨_, inferInstance, inferInstance, _, G, hG⟩

/-- **The comparison for a diagram with forward crossings**: at all large stages, for every
foamation, the dual foam homology of the diagram is its coloured homology in both parities, moved
by the constants of the diagram. -/
theorem exists_dualFoamHomology_equiv_of_forward (hn : 2 ≤ n) (D : LinkDiagram n)
    (hD : ∀ l ∈ D.1, IsForwardLayer l) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ (Φ : Pseudofunctor (CategorifiedGl k (2 * s)) (NFoam k n))
      (hΦ : IsFoamation n Φ) (i j : ℤ),
      Nonempty (dualFoamHomology (foamComplex hΦ D) i j ≃ₗ[k]
        colouredKRHomology k D 0 (i + (diagramConstants n D.1).1)
            (j + (diagramConstants n D.1).2.1) ×
          colouredKRHomology k D 1 (i + (diagramConstants n D.1).1)
            (j + (diagramConstants n D.1).2.1)) := by
  obtain ⟨s₀, h₀⟩ := exists_isColouredModel_of_forward (k := k) hn D hD
  refine ⟨s₀, fun s hle Φ hΦ i j => ?_⟩
  obtain ⟨B, _, _, d, G, hG⟩ := h₀ s hle
  have := hG.additive
  obtain ⟨W, _, _, w, hw⟩ := hG.homology
  rw [← sub_neg_eq_add i, ← sub_neg_eq_add j]
  exact hΦ.nonempty_dualFoamHomology_of_model (by omega) D
    (fun l hl _ _ _ => (hD l hl).forward) (hasScalarEnd_replicate (one_le_two.trans hn) s) G hG.map_smul hG.map_eq_zero d hG.unit
    (fun i j => ModuleCat.of k
      (colouredKRHomology k D 0 (i - -(diagramConstants n D.1).1)
          (j - -(diagramConstants n D.1).2.1) ×
        colouredKRHomology k D 1 (i - -(diagramConstants n D.1).1)
          (j - -(diagramConstants n D.1).2.1))) w hw i j

end FurtherTheory.FoamComparison

end
