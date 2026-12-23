import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.GridBifunctors

/-!
# Bifunctors on little cubes are determined on grids

A functor of two variables which in the second is an algebra over little `d`-cubes is determined by
its values on the grids of boxes there, for `1 ≤ d`.  So a bifunctor on little `k`-cubes and little
`l`-cubes is determined by its values on pairs of grids.

## Main results

* `FurtherNotions.Additivity.GridUniqueness.areNaturallyEquivalentOver_of_grid`
* `FurtherNotions.Additivity.GridUniqueness.areNaturallyEquivalentOver_of_grids`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat ChainFactorization FactorizationHomology FieldTheoryResults.DefectTriple

noncomputable section

namespace FurtherNotions.Additivity.GridUniqueness

variable {L V : SSet.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q]

/-- A functor of two variables which in the second is an algebra over little cubes is determined by
its values on grids there. -/
theorem areNaturallyEquivalentOver_of_grid [Quasicategory L] {β : L ⊗ NFin.{u} ⟶ NFin.{u}}
    (hβ : IsPartitionFamily β) {d : ℕ} (hd : 1 ≤ d)
    (b b' : L ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V)
    (hb : b ≫ q = L ◁ cubeFamilies.proj d ≫ β) (hb' : b' ≫ q = L ◁ cubeFamilies.proj d ≫ β)
    (hbc : ∀ a e, IsCoCartesianEdge (cubeFamilies.proj d) e →
      IsCoCartesianEdge q (b.app (op ⦋1⦌) (L.σ 0 a, e)))
    (hbc' : ∀ a e, IsCoCartesianEdge (cubeFamilies.proj d) e →
      IsCoCartesianEdge q (b'.app (op ⦋1⦌) (L.σ 0 a, e)))
    (h : AreNaturallyEquivalentOver q (L ◁ CubeGrid.toCubeFamilies d ≫ b)
      (L ◁ CubeGrid.toCubeFamilies d ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  have hW := isSymmetricMonoidal_powers (q := q) (β := β) inferInstance hβ
  have lifts : ∀ c : L ⊗ (cubeFamilies.{u} d : SSet.{u}) ⟶ V,
      c ≫ q = L ◁ cubeFamilies.proj d ≫ β →
      (∀ a e, IsCoCartesianEdge (cubeFamilies.proj d) e →
        IsCoCartesianEdge q (c.app (op ⦋1⦌) (L.σ 0 a, e))) →
      ∃ m : (cubeFamilies.{u} d : SSet.{u}) ⟶ powers q β,
        IsSymMonFunctor (cubeFamilies.proj d) (powers.proj q β) m ∧
        L ◁ m ≫ powers.eval q β = c := fun c hc hcc => by
    obtain ⟨m, hm, he⟩ := exists_powers_hom q β (cubeFamilies.proj d) c hc
    exact ⟨m, ⟨hm, fun e hec => isCoCartesianEdge_powers hq fun a =>
      (congrArg (IsCoCartesianEdge q) (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋1⦌))
        ((L.σ 0 a, e) : (L ⊗ (cubeFamilies.{u} d : SSet.{u}) : SSet.{u}) _⦋1⦌))).mpr
        (hcc a e hec)⟩, he⟩
  obtain ⟨m, hm, he⟩ := lifts b hb hbc
  obtain ⟨m', hm', he'⟩ := lifts b' hb' hbc'
  have ht : AreNaturallyEquivalentOver (powers.proj q β) (CubeGrid.toCubeFamilies d ≫ m)
      (CubeGrid.toCubeFamilies d ≫ m') := by
    refine areNaturallyEquivalentOver_of_eval hq
      (by rw [Category.assoc, Category.assoc, hm.1, hm'.1]) ?_
    rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc, he, he']
    exact h
  have hfin := areNaturallyEquivalentOver_eval
    (areNaturallyEquivalentOver_of_toCubeFamilies hd hW hm hm' ht)
  rwa [he, he'] at hfin

variable {k l : ℕ}

/-- Degenerate edges of unions of cubes are coCartesian. -/
theorem isCoCartesianEdge_σ_cubeFamilies (x : (cubeFamilies.{u} k : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (cubeFamilies.proj.{u} k) ((cubeFamilies.{u} k : SSet.{u}).σ 0 x) :=
  isCoCartesianEdge_σ_zero (D := FinPtd.{u}) (isCoCartesianFibration_cubeFamilies k).1 x

/-- **A bifunctor on little `k`-cubes and little `l`-cubes is determined by its values on pairs of
grids.** -/
theorem areNaturallyEquivalentOver_of_grids (hk : 1 ≤ k) (hl : 1 ≤ l)
    (b b' : (cubeFamilies.{u} k : SSet.{u}) ⊗ (cubeFamilies.{u} l : SSet.{u}) ⟶ V)
    (hb : b ≫ q = smashProj (cubeFamilies.proj k) (cubeFamilies.proj l))
    (hb' : b' ≫ q = smashProj (cubeFamilies.proj k) (cubeFamilies.proj l))
    (hbc : ∀ e e', IsCoCartesianEdge (cubeFamilies.proj k) e →
      IsCoCartesianEdge (cubeFamilies.proj l) e' → IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e')))
    (hbc' : ∀ e e', IsCoCartesianEdge (cubeFamilies.proj k) e →
      IsCoCartesianEdge (cubeFamilies.proj l) e' → IsCoCartesianEdge q (b'.app (op ⦋1⦌) (e, e')))
    (h : AreNaturallyEquivalentOver q
      ((CubeGrid.toCubeFamilies k ⊗ₘ CubeGrid.toCubeFamilies l) ≫ b)
      ((CubeGrid.toCubeFamilies k ⊗ₘ CubeGrid.toCubeFamilies l) ≫ b')) :
    AreNaturallyEquivalentOver q b b' := by
  let G := nerve (CubeGrid.{u} k)
  let K := (cubeFamilies.{u} k : SSet.{u})
  let M := (cubeFamilies.{u} l : SSet.{u})
  have : Quasicategory M := quasicategory_cubeFamilies l
  have h₁ : AreNaturallyEquivalentOver q (CubeGrid.toCubeFamilies k ▷ M ≫ b)
      (CubeGrid.toCubeFamilies k ▷ M ≫ b') := by
    have key : ∀ c : K ⊗ M ⟶ V, c ≫ q = smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) →
        (CubeGrid.toCubeFamilies k ▷ M ≫ c) ≫ q = G ◁ cubeFamilies.proj l ≫
          smashProj (CubeGrid.toCubeFamilies.{u} k ≫ cubeFamilies.proj k) (𝟙 _) := fun c hc => by
      rw [Category.assoc, hc, whiskerLeft_smashProj]
      exact whiskerRight_comp_smashProj _ _ _
    have keyc : ∀ c : K ⊗ M ⟶ V, (∀ e e', IsCoCartesianEdge (cubeFamilies.proj k) e →
        IsCoCartesianEdge (cubeFamilies.proj l) e' → IsCoCartesianEdge q (c.app (op ⦋1⦌) (e, e'))) →
        ∀ a e, IsCoCartesianEdge (cubeFamilies.proj l) e →
        IsCoCartesianEdge q ((CubeGrid.toCubeFamilies k ▷ M ≫ c).app (op ⦋1⦌) (G.σ 0 a, e)) :=
      fun c hc a e he => hc ((CubeGrid.toCubeFamilies k).app (op ⦋1⦌) (G.σ 0 a)) e (by
        rw [σ_naturality_apply]
        exact isCoCartesianEdge_σ_cubeFamilies _) he
    refine areNaturallyEquivalentOver_of_grid (isPartitionFamily_smashProj _) hl _ _ (key b hb)
      (key b' hb') (keyc b hbc) (keyc b' hbc') ?_
    rw [tensorHom_def', Category.assoc, Category.assoc] at h
    exact h
  have h₂ : AreNaturallyEquivalentOver q ((β_ M K).hom ≫ b) ((β_ M K).hom ≫ b') := by
    refine areNaturallyEquivalentOver_of_grid
      (isPartitionFamily_braiding_smashProj (cubeFamilies.proj l)) hk _ _
      (by rw [Category.assoc, hb, whiskerLeft_braiding_smashProj])
      (by rw [Category.assoc, hb', whiskerLeft_braiding_smashProj])
      (fun a e he => hbc e _ he (isCoCartesianEdge_σ_cubeFamilies a))
      (fun a e he => hbc' e _ he (isCoCartesianEdge_σ_cubeFamilies a)) ?_
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left _ h₁
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left (β_ K M).hom h₂
  rwa [SymmetricCategory.symmetry_assoc, SymmetricCategory.symmetry_assoc] at h₃

end FurtherNotions.Additivity.GridUniqueness

end
