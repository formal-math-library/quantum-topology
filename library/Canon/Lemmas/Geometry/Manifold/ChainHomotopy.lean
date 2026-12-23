/-
Smooth singular chains under smooth homotopies.
-/
import Canon.Lemmas.Geometry.Manifold.ChainCross

/-!
# Chains under homotopies

For a smooth map `G : ℝ × N → X` the image of the product `[0, 1] × z` of the unit interval with a
cycle `z` bounds the difference of the images of `z` by the ends of `G`.  When `G` does not depend
on the first variable this image is itself a boundary: the product read on the second factor is a
degenerate chain.

## Main results

* `Manifold.chainBoundary_pushChain_crossOne_one`, `Manifold.chainBoundary_pushChain_crossOne_two`,
  `Manifold.chainBoundary_pushChain_crossOne_three`: the homotopy formula in dimensions one, two
  and three.
* `Manifold.exists_chainBoundary_eq_pushChain_snd_crossOne`: the product of a one-simplex with a
  two-cycle, read on the second factor, is a boundary.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {X : Type w} [TopologicalSpace X] [ChartedSpace H'' X]

/-- The image of the image of a chain is the image by the composite. -/
theorem pushChain_pushChain {f : M → N} (hf : ContMDiff I J ∞ f) {g : N → X}
    (hg : ContMDiff J K ∞ g) (k : ℕ) (c : SmoothSimplex I M k →₀ ℤ) :
    pushChain hg k (pushChain hf k c) = pushChain (hg.comp hf) k c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n =>
    simp only [pushChain_single]
    rfl

/-- Equal smooth maps give the same image of a chain. -/
theorem pushChain_congr {f f' : M → N} (hf : ContMDiff I J ∞ f) (hf' : ContMDiff I J ∞ f')
    (h : ∀ x, f x = f' x) (k : ℕ) (c : SmoothSimplex I M k →₀ ℤ) :
    pushChain hf k c = pushChain hf' k c := by
  obtain rfl : f = f' := funext h
  rfl

/-- A chain pushed forward by a map that fixes every point is unchanged. -/
theorem pushChain_eq_self {f : M → M} (hf : ContMDiff I I ∞ f) (h : ∀ x, f x = x) (k : ℕ)
    (c : SmoothSimplex I M k →₀ ℤ) : pushChain hf k c = c := by
  rw [pushChain_congr hf contMDiff_id h]
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ n => rw [pushChain_single]; rfl

open SmoothSimplex

/-- **The homotopy formula** for a chain of dimension one: the boundary of the image of
`[0, 1] × z` by `G` and the image of `[0, 1] × ∂z` add up to `G₁ z - G₀ z`. -/
theorem chainBoundary_pushChain_crossOne_one [IsManifold J ∞ N] [IsManifold K ∞ X]
    {G : ℝ × N → X} (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) K ∞ G) (z : SmoothSimplex J N 1 →₀ ℤ) :
    chainBoundary 1 (pushChain hG 2 (crossOne 1 (Finsupp.single unitPath 1) z)) +
        pushChain hG 1 (crossOne 0 (Finsupp.single unitPath 1) (chainBoundary 0 z)) =
      pushChain (f := fun y => G (1, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 1 z -
        pushChain (f := fun y => G (0, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 1 z := by
  rw [chainBoundary_pushChain hG, ← map_add, chainBoundary_crossOne_one, map_sub,
    pushChain_pushChain, pushChain_pushChain]
  congr 1

/-- **The homotopy formula** for a cycle of dimension two: the image of `[0, 1] × z` by `G` has
boundary `G₁ z - G₀ z`. -/
theorem chainBoundary_pushChain_crossOne_two [IsManifold J ∞ N] [IsManifold K ∞ X]
    {G : ℝ × N → X} (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) K ∞ G)
    {z : SmoothSimplex J N 2 →₀ ℤ} (hz : chainBoundary 1 z = 0) :
    chainBoundary 2 (pushChain hG 3 (crossOne 2 (Finsupp.single unitPath 1) z)) =
      pushChain (f := fun y => G (1, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 2 z -
        pushChain (f := fun y => G (0, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 2 z := by
  have h := chainBoundary_crossOne_two (J := J) unitPath z
  rw [hz, map_zero, add_zero] at h
  rw [chainBoundary_pushChain hG, h, map_sub, pushChain_pushChain, pushChain_pushChain]
  congr 1

/-- **The homotopy formula** for a chain of dimension three: the boundary of the image of
`[0, 1] × z` by `G` and the image of `[0, 1] × ∂z` add up to `G₁ z - G₀ z`. -/
theorem chainBoundary_pushChain_crossOne_three [IsManifold J ∞ N] [IsManifold K ∞ X]
    {G : ℝ × N → X} (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) K ∞ G) (z : SmoothSimplex J N 3 →₀ ℤ) :
    chainBoundary 3 (pushChain hG 4 (crossOne 3 (Finsupp.single unitPath 1) z)) +
        pushChain hG 3 (crossOne 2 (Finsupp.single unitPath 1) (chainBoundary 2 z)) =
      pushChain (f := fun y => G (1, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 z -
        pushChain (f := fun y => G (0, y)) (hG.comp (contMDiff_const.prodMk contMDiff_id)) 3 z := by
  rw [chainBoundary_pushChain hG, ← map_add, chainBoundary_crossOne_three, map_sub,
    pushChain_pushChain, pushChain_pushChain]
  congr 1

/-- The sum of the simplices obtained from a `k`-simplex by repeating one vertex three times, as
a map of chains that raises the dimension by two. -/
def tripleVertex (k : ℕ) :
    (SmoothSimplex J N k →₀ ℤ) →ₗ[ℤ] (SmoothSimplex J N (k + 2) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun τ => ∑ j : Fin (k + 1),
    Finsupp.single (τ.comap (j.predAbove ∘ j.castSucc.predAbove)) (1 : ℤ)

/-- The product of a one-simplex with a two-simplex, read on the second factor, is the boundary
of the tripled simplex less the tripled boundary. -/
theorem pushChain_snd_crossOne_single [IsManifold J ∞ N] (σ : SmoothSimplex I M 1)
    (τ : SmoothSimplex J N 2) :
    pushChain (I := I.prod J) (J := J) contMDiff_snd 3
        (crossOne 2 (Finsupp.single σ 1) (Finsupp.single τ 1)) +
      tripleVertex 1 (chainBoundary 1 (Finsupp.single τ 1)) =
    chainBoundary 3 (tripleVertex 2 (Finsupp.single τ 1)) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → (SmoothSimplex J N 3 →₀ ℤ),
      ∀ g, Finsupp.single (τ.comap g) (1 : ℤ) = T (g 0) (g 1) (g 2) (g 3) :=
    ⟨fun a b c d => Finsupp.single (τ.comap
      ![Fin.ofNat 3 a, Fin.ofNat 3 b, Fin.ofNat 3 c, Fin.ofNat 3 d]) 1, fun g => by
        have hv : ![g 0, g 1, g 2, g 3] = g := funext fun i => by fin_cases i <;> rfl
        simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, hv]⟩
  have hsnd (f : Fin 4 → Fin 2) (g : Fin 4 → Fin 3) :
      ((σ.comap f).prod (τ.comap g)).map (I := I.prod J) (J := J) contMDiff_snd = τ.comap g := rfl
  simp only [crossOne_single, tripleVertex, chainBoundary_single, map_sum, map_smul,
    pushChain_single, hsnd, Finsupp.linearCombination_single, comap_comap, one_mul, one_smul, hT]
  simp [Fin.sum_univ_succ, val_succAbove, val_predAbove]
  abel

/-- The product of a one-simplex with a cycle of dimension two, read on the second factor, is a
boundary. -/
theorem exists_chainBoundary_eq_pushChain_snd_crossOne [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) {z : SmoothSimplex J N 2 →₀ ℤ} (hz : chainBoundary 1 z = 0) :
    ∃ w : SmoothSimplex J N 4 →₀ ℤ, chainBoundary 3 w =
      pushChain (I := I.prod J) (J := J) contMDiff_snd 3 (crossOne 2 (Finsupp.single σ 1) z) := by
  refine ⟨tripleVertex 2 z, ?_⟩
  have h : ∀ c : SmoothSimplex J N 2 →₀ ℤ,
      pushChain (I := I.prod J) (J := J) contMDiff_snd 3 (crossOne 2 (Finsupp.single σ 1) c) +
        tripleVertex 1 (chainBoundary 1 c) = chainBoundary 3 (tripleVertex 2 c) := by
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add]; rw [← ha, ← hb]; abel
    | single τ n =>
      rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
      simp only [map_smul, ← smul_add, pushChain_snd_crossOne_single]
  rw [← h z, hz, map_zero, add_zero]

end Manifold
