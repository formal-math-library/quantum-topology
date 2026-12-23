import Canon.ChainFactorization.DefectTriple.Proofs.Dunn.DunnEquivalence
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairsRight
import Canon.Lemmas.FurtherNotions.Additivity.Proofs.GridPairCubes
import Canon.Lemmas.FurtherNotions.Additivity.Proofs.GridUniqueness

/-!
# Dunn additivity for little cubes

For `k, l ≥ 1` restriction along the product of little `k`-cubes with little `l`-cubes is an
equivalence from algebras over little `(k + l)`-cubes to bifunctors on little `k`-cubes and little
`l`-cubes (Lurie, *Higher algebra*, Theorem 5.1.2.2): both sides are determined by their values on
grids of boxes, and a grid of boxes in the `(k + l)`-cube is a pair of grids.

## Main results

* `FurtherNotions.Additivity.Cubes.areNaturallyEquivalentOver_of_cubesProduct`
* `FurtherNotions.Additivity.Cubes.exists_isSymMonFunctor_cubesProduct`
* `FurtherNotions.Additivity.Cubes.exists_isEquivalence_cubesProduct`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat ChainFactorization FactorizationHomology FieldTheoryResults.DefectTriple FurtherTheory

noncomputable section

namespace FurtherNotions.Additivity.Cubes

open GridPairs GridPairCubes GridUniqueness

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} [IsSymmetricMonoidal q] {k l n : ℕ}

/-- **Algebras over little `(k + l)`-cubes with equivalent restrictions to products are
equivalent.** -/
theorem areNaturallyEquivalentOver_of_cubesProduct (hn : 1 ≤ n) (h : k + l = n)
    {F F' : (cubeFamilies.{u} n : SSet.{u}) ⟶ V}
    (hF : IsSymMonFunctor (cubeFamilies.proj n) q F)
    (hF' : IsSymMonFunctor (cubeFamilies.proj n) q F')
    (e : AreNaturallyEquivalentOver q (cubesProduct h ≫ F) (cubesProduct h ≫ F')) :
    AreNaturallyEquivalentOver q F F' := by
  subst h
  have h := CatTransfer.areNaturallyEquivalentOver_comp_left
    (gridPairMap k l ≫ (CubeGrid.toCubeFamilies k ⊗ₘ CubeGrid.toCubeFamilies l)) e
  have hg := gridPairMap_cubesProduct.{u} (k := k) (l := l)
  rw [Category.assoc, Category.assoc, reassoc_of% hg, reassoc_of% hg] at h
  exact areNaturallyEquivalentOver_of_toCubeFamilies hn inferInstance hF hF' h

/-- The product of little cubes takes pairs of coCartesian edges to coCartesian edges. -/
theorem isCoCartesianEdge_cubesProduct (h : k + l = n) (e : (cubeFamilies.{u} k : SSet.{u}) _⦋1⦌)
    (e' : (cubeFamilies.{u} l : SSet.{u}) _⦋1⦌) (he : IsCoCartesianEdge (cubeFamilies.proj k) e)
    (he' : IsCoCartesianEdge (cubeFamilies.proj l) e') :
    IsCoCartesianEdge (cubeFamilies.proj n) ((cubesProduct h).app (op ⦋1⦌) (e, e')) := by
  let K := (cubeFamilies.{u} k : SSet.{u})
  let M := (cubeFamilies.{u} l : SSet.{u})
  have hd : ∀ (i : Fin 3) {a : K _⦋2⦌} {b : M _⦋2⦌} {a' : K _⦋1⦌} {b' : M _⦋1⦌},
      K.δ i a = a' → M.δ i b = b' →
      (IsCoCartesianEdge (cubeFamilies.proj n) ((cubeFamilies.{u} n : SSet.{u}).δ i
        ((cubesProduct h).app (op ⦋2⦌) (a, b))) ↔
        IsCoCartesianEdge (cubeFamilies.proj n) ((cubesProduct h).app (op ⦋1⦌) (a', b'))) :=
      fun i a b a' b' ha hb => by
    refine iff_of_eq (congrArg (IsCoCartesianEdge (cubeFamilies.proj n)) ?_)
    rw [← ha, ← hb]
    exact (δ_naturality_apply (cubesProduct h) i ((a, b) : (K ⊗ M : SSet.{u}) _⦋2⦌)).symm
  refine (hd 1 (δ_comp_σ_self_apply (i := 1) e) (δ_comp_σ_succ_apply (i := 0) e')).1
    (IsCoCartesianEdge.long_of_triangle (isCoCartesianFibration_cubeFamilies n).1
      ((cubesProduct h).app _ (K.σ 1 e, M.σ 0 e')) ?_ ?_)
  · exact (hd 2 (δ_comp_σ_succ_apply (i := 1) e)
      (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) e')).2
      (isCoCartesianEdge_cubesProduct_σ h e he _)
  · exact (hd 0 (δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl e)
      (δ_comp_σ_self_apply (i := 0) e')).2 (isCoCartesianEdge_cubesProduct_σ_left h _ e' he')

/-- Where every box of the target receives exactly one, so it is for both parts, unless the target
has no box. -/
theorem existsUnique_pair {g g' : CubeGrid.{u} (k + l)} (f : g ⟶ g')
    (hf : ∀ a, ∃! i, Grid.cells.map f i = some a) (h : DeltaN.numCells g'.shape ≠ 0) :
    (∀ a, ∃! i, Grid.cells.map ((pairGrid k l).map f).1 i = some a) ∧
      ∀ a, ∃! i, Grid.cells.map ((pairGrid k l).map f).2 i = some a := by
  rw [numCells_pair, mul_ne_zero_iff] at h
  exact existsUnique_of_prod (cellPair g) (cellPair g') _ _ _ (cells_map_pair_iff f) hf
    ⟨0, Nat.pos_of_ne_zero h.1⟩ ⟨0, Nat.pos_of_ne_zero h.2⟩

/-- Splitting takes the edge of a morphism to the pair of those of its two parts. -/
theorem gridPairMap_app_mk₁ {g g' : CubeGrid.{u} (k + l)} (f : g ⟶ g') :
    (gridPairMap.{u} k l).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      (ComposableArrows.mk₁ ((pairGrid k l).map f).1,
        ComposableArrows.mk₁ ((pairGrid k l).map f).2) :=
  Prod.ext (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **Every bifunctor on little `k`-cubes and little `l`-cubes is the restriction of an algebra over
little `(k + l)`-cubes to products**, for `k, l ≥ 1`. -/
theorem exists_isSymMonFunctor_cubesProduct (hk : 1 ≤ k) (hl : 1 ≤ l) (h : k + l = n)
    (b : (cubeFamilies.{u} k : SSet.{u}) ⊗ (cubeFamilies.{u} l : SSet.{u}) ⟶ V)
    (hb : b ≫ q = smashProj (cubeFamilies.proj k) (cubeFamilies.proj l))
    (hbc : ∀ e e', IsCoCartesianEdge (cubeFamilies.proj k) e →
      IsCoCartesianEdge (cubeFamilies.proj l) e' → IsCoCartesianEdge q (b.app (op ⦋1⦌) (e, e'))) :
    ∃ F : (cubeFamilies.{u} n : SSet.{u}) ⟶ V, IsSymMonFunctor (cubeFamilies.proj n) q F ∧
      AreNaturallyEquivalentOver q (cubesProduct h ≫ F) b := by
  subst h
  have hq := (IsSymmetricMonoidal.isCoCartesianFibration (p := q))
  have := hq.1
  let t := CubeGrid.toCubeFamilies.{u} k ⊗ₘ CubeGrid.toCubeFamilies.{u} l
  have ht : ∀ c : (cubeFamilies.{u} k : SSet.{u}) ⊗ (cubeFamilies.{u} l : SSet.{u}) ⟶ V,
      c ≫ q = smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) →
      (t ≫ c) ≫ q = smashProj (nerveMap Grid.cells) (nerveMap Grid.cells) := fun c hc => by
    rw [Category.assoc, hc, ← toCubeFamilies_proj, ← toCubeFamilies_proj]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (tensorHom_comp_tensorHom _ _ _ _))
  have hg : (gridPairMap k l ≫ t ≫ b) ≫ q = nerveMap Grid.cells := by
    rw [Category.assoc, ht b hb]
    exact gridPairMap_cells
  obtain ⟨F, hF, hFg⟩ := Iterated.exists_isSymMonFunctor_of_grids
    (inferInstance : IsSymmetricMonoidal q) (Nat.add_pos_left hk l) _ hg fun {X Y} f hf => by
      by_cases h : DeltaN.numCells Y.shape = 0
      · refine IsSymmetricMonoidal.isCoCartesianEdge_of_target_zero inferInstance
          ((app_δ_zero_comp hg _).trans ?_)
        refine (congrArg ((nerveMap (Grid.cells : CubeGrid.{u} (k + l) ⥤ FinPtd.{u})).app (op ⦋0⦌))
          (ComposableArrows.ext₀ rfl :
            (nerve (CubeGrid.{u} (k + l))).δ 0 (ComposableArrows.mk₁ f) =
              ComposableArrows.mk₀ Y)).trans ?_
        refine Eq.trans ?_ (congrArg (fun n => NFin.pt.{u} n) h)
        exact ComposableArrows.ext₀ rfl
      · obtain ⟨h₁, h₂⟩ := existsUnique_pair f hf h
        refine (congrArg (fun z => IsCoCartesianEdge q ((t ≫ b).app (op ⦋1⦌) z))
          (gridPairMap_app_mk₁ f)).mpr ?_
        exact hbc _ _ (isCoCartesianEdge_toCubeFamilies _ h₁)
          (isCoCartesianEdge_toCubeFamilies _ h₂)
  have hPF : (cubesProduct rfl ≫ F) ≫ q =
      smashProj (cubeFamilies.proj k) (cubeFamilies.proj l) := by
    rw [Category.assoc, hF.1, cubesProduct_comp_proj]
  refine ⟨F, hF, areNaturallyEquivalentOver_of_grids hk hl _ _ hPF hb
    (fun e e' he he' => hF.2 _ (isCoCartesianEdge_cubesProduct rfl e e' he he')) hbc ?_⟩
  refine hq.areNaturallyEquivalentOver_of_precomp isEquivalence_gridPairMap
    ((ht _ hPF).trans (ht b hb).symm) ?_
  rwa [reassoc_of% gridPairMap_cubesProduct.{u} (k := k) (l := l)]

variable (q) in
/-- **Dunn additivity**: for `k, l ≥ 1` restriction along the product of little cubes is an
equivalence from algebras over little `(k + l)`-cubes to bifunctors on little `k`-cubes and little
`l`-cubes. -/
theorem exists_isEquivalence_cubesProduct (hk : 1 ≤ k) (hl : 1 ≤ l) (h : k + l = n) :
    ∃ E : (FunTensor (cubeFamilies.proj.{u} n) q : SSet.{u}) ⟶
        FunBitensor (cubeFamilies.proj.{u} k) (cubeFamilies.proj.{u} l) q,
      IsEquivalence E ∧
        E ≫ (FunBitensor (cubeFamilies.proj.{u} k) (cubeFamilies.proj.{u} l) q).ι =
          (FunTensor (cubeFamilies.proj.{u} n) q).ι ≫
            (MonoidalClosed.pre (cubesProduct h)).app V :=
  exists_isEquivalence_restrict (cubesProduct h) (cubesProduct_comp_proj h)
    (isCoCartesianEdge_cubesProduct h)
    (fun _ _ b hb hbc => exists_isSymMonFunctor_cubesProduct hk hl h b hb hbc)
    fun _ _ _ _ hF hF' => areNaturallyEquivalentOver_of_cubesProduct (by omega) h hF hF'

end FurtherNotions.Additivity.Cubes

end
