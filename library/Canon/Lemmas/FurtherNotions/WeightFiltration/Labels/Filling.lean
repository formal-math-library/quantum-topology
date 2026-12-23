/-
Fillings of labelled simplices in contractible neighbourhoods.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.FurtherNotions.WeightFiltration.Labels.Labelling

/-!
# Filling labelled simplices

Let the points of a space have neighbourhoods whose finite intersections are empty or contractible.
Then a combination of labelled simplices in the neighbourhoods of their labels bounds if its
boundary is zero and the simplices have positive dimension.
-/

open AlgebraicTopology CategoryTheory Finsupp Simplicial Set

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {S : Type} [TopologicalSpace S] {b q : ℕ}

/-- The boundary of a combination of labelled simplices, label by label. -/
theorem curry_simplexBoundary (z : LabelledChain S b (q + 1)) (L : Fin (b + 1) → S) :
    (simplexBoundary S b q z).curry L = simplexSum S q (z.curry L) := by
  obtain ⟨F, hF'⟩ : ∃ F : ∀ q, LabelledChain S b q →ₗ[ℤ] singularChain S q,
      ∀ q z, F q z = z.curry L :=
    ⟨fun q => lapply L ∘ₗ (curryLinearEquiv ℤ).toLinearMap, fun _ _ => rfl⟩
  suffices h : F q ∘ₗ simplexBoundary S b q = simplexSum S q ∘ₗ F (q + 1) by
    rw [← hF', ← hF']
    exact LinearMap.congr_fun h z
  refine Finsupp.lhom_ext fun u k => ?_
  have hF (q : ℕ) (u : LabelledSimplex S b q) : F q (single u k) = single u.1 (single u.2 k) L := by
    rw [hF', curry_single]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, simplexBoundary, alternatingSum_single, map_sum,
    hF]
  by_cases h : u.1 = L
  · rw [h, single_eq_same, alternatingSum_single]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hF]
    exact congrArg _ (by rw [← h]; exact single_eq_same)
  · rw [single_eq_of_ne (Ne.symm h), map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, hF]
    exact (congrArg _ (single_eq_of_ne (Ne.symm h))).trans (smul_zero _)

/-- **Fillings.**  Let the finite intersections of the neighbourhoods `N x` be empty or
contractible.  A combination of labelled simplices of positive dimension in the neighbourhoods of
their labels bounds such a combination if its boundary is zero. -/
theorem exists_simplexBoundary_eq {N : S → Set S}
    (hN : ∀ F : Finset S, F.Nonempty → (⋂ x ∈ F, N x).Nonempty →
      ContractibleSpace ↥(⋂ x ∈ F, N x))
    {z : LabelledChain S b (q + 1)} (hz : z ∈ supported ℤ ℤ (near N b (q + 1)))
    (h : simplexBoundary S b q z = 0) :
    ∃ y ∈ supported ℤ ℤ (near N b (q + 2)), simplexBoundary S b (q + 1) y = z := by
  classical
  have hL (L : Fin (b + 1) → S) : ∃ y : singularChain S (q + 2), (z.curry L = 0 → y = 0) ∧
      (∀ σ ∈ y.support, ∀ t j, SingularSimplex.toMap σ t ∈ N (L j)) ∧
        simplexSum S (q + 1) y = z.curry L := by
    by_cases h0 : z.curry L = 0
    · exact ⟨0, fun _ => rfl, by simp, by rw [h0, map_zero]⟩
    have hc : ∀ σ ∈ (z.curry L).support, ∀ t,
        SingularSimplex.toMap σ t ∈ ⋂ x ∈ Finset.univ.image L, N x := fun σ hσ t => by
      have h1 : z.curry L σ ≠ 0 := mem_support_iff.1 hσ
      have h2 : (L, σ) ∈ z.support := mem_support_iff.2 h1
      simpa using hz h2 t
    obtain ⟨σ, hσ⟩ := support_nonempty_iff.2 h0
    have := hN (Finset.univ.image L) (Finset.univ_nonempty.image L)
      ⟨_, hc σ hσ (stdSimplex.vertex 0)⟩
    have hb : simplexSum S q (z.curry L) = 0 := by
      rw [← curry_simplexBoundary, h]
      rfl
    obtain ⟨y, hy, hyz⟩ :=
      exists_boundary_eq_of_contractibleSpace ((mem_singularChainsIn_iff _).2 hc) hb
    exact ⟨y, fun h' => absurd h' h0, fun σ hσ t j => by
      simpa using mem_iInter₂.1 ((mem_singularChainsIn_iff _).1 hy σ hσ t) (L j), hyz⟩
  choose y hy₀ hy hyz using hL
  let Y : (Fin (b + 1) → S) →₀ singularChain S (q + 2) :=
    onFinset z.curry.support y fun L hL => mem_support_iff.2 fun h => hL (hy₀ L h)
  refine ⟨Y.uncurry, fun u hu => ?_, ?_⟩
  · have h1 : Y.uncurry u ≠ 0 := mem_support_iff.1 (Finset.mem_coe.1 hu)
    exact hy u.1 u.2 (mem_support_iff.2 h1)
  refine (curryLinearEquiv ℤ).injective (Finsupp.ext fun L => ?_)
  refine (curry_simplexBoundary _ L).trans ?_
  rw [curry_uncurry]
  exact hyz L

end FurtherNotions.WeightFiltration
