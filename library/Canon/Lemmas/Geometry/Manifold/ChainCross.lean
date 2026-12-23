/-
The product of a smooth singular chain of dimension one with a smooth singular chain.
-/
import Canon.Geometry.Manifold.SmoothSingularChains.Functorial
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Products of smooth singular chains with chains of dimension one

Two smooth singular simplices of the same dimension in `M` and in `N` have a pair, a simplex of
`M × N`.  The product of a one-simplex `σ` of `M` with a `k`-simplex `τ` of `N` is the alternating
sum of the `k + 1` pairs `(σ ∘ e_j, τ ∘ p_j)`, where the affine map `e_j` sends the first `j + 1`
vertices to the start of the edge and the others to its end, and `p_j` repeats the vertex `j`.

## Main definitions and results

* `Manifold.SmoothSimplex.prod`: the pair of two simplices.
* `Manifold.crossOne`: the product of chains of dimension one with chains, bilinear.
* `Manifold.chainBoundary_crossOne_two`, `Manifold.chainBoundary_crossOne_three`: the boundary of
  the product, in the dimensions two and three of the second factor.
* `Manifold.crossOne_pushChain`: the product is natural in both factors.
-/

open scoped Manifold ContDiff

universe u v u' v'

noncomputable section

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]

namespace SmoothSimplex

/-- The pair `(σ, τ)` of two smooth singular simplices of the same dimension, a smooth singular
simplex of the product. -/
def prod {k : ℕ} (σ : SmoothSimplex I M k) (τ : SmoothSimplex J N k) :
    SmoothSimplex (I.prod J) (M × N) k :=
  ⟨fun x => (σ.1 x, τ.1 x), by
    obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
    obtain ⟨U', g', hU', hsub', hg', hτ⟩ := τ.2
    exact ⟨U ∩ U', fun x => (g x, g' x), hU.inter hU', fun x hx => ⟨hsub hx, hsub' hx⟩,
      (hg.mono Set.inter_subset_left).prodMk (hg'.mono Set.inter_subset_right),
      fun x => Prod.ext (hσ x) (hτ x)⟩⟩

/-- The composite of a pair with an affine map of simplices is the pair of the composites. -/
theorem prod_comap {k m : ℕ} (σ : SmoothSimplex I M k) (τ : SmoothSimplex J N k)
    (f : Fin (m + 1) → Fin (k + 1)) : (σ.prod τ).comap f = (σ.comap f).prod (τ.comap f) :=
  rfl

/-- A simplex composed with a map of all vertices to the vertex `i` is constant at the value of
the simplex at that vertex. -/
theorem comap_const_fun {k m : ℕ} (σ : SmoothSimplex I M k) (i : Fin (k + 1)) :
    σ.comap (fun _ : Fin (m + 1) => i) = const I M m (σ.1 (stdSimplex.vertex i)) := by
  refine Subtype.ext (funext fun x => congrArg σ.1 (Subtype.ext (funext fun l => ?_)))
  show FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (m + 1) => i) x.1 l = (Pi.single i (1 : ℝ) : Fin (k + 1) → ℝ) l
  rw [FunOnFinite.linearMap_apply_apply, Pi.single_apply]
  by_cases h : l = i
  · subst h
    simp [x.2.2]
  · simp [h, Ne.symm h]

/-- A pair whose first member is constant at `p` is the image of the second under `y ↦ (p, y)`. -/
theorem const_prod {k : ℕ} (p : M) (τ : SmoothSimplex J N k) :
    (const I M k p).prod τ =
      τ.map (J := I.prod J) (f := fun y => (p, y)) (contMDiff_const.prodMk contMDiff_id) :=
  rfl

end SmoothSimplex

open SmoothSimplex

/-- The affine map from the standard `(k + 1)`-simplex to the edge that sends the vertices
`0, …, j` to the start and the others to the end. -/
def edgeMap {k : ℕ} (j : Fin (k + 1)) (i : Fin (k + 2)) : Fin 2 :=
  if i ≤ j.castSucc then 0 else 1

/-- The number of the vertex of the edge to which `edgeMap j` sends the vertex `i`. -/
theorem val_edgeMap {k : ℕ} (j : Fin (k + 1)) (i : Fin (k + 2)) :
    (edgeMap j i : ℕ) = if (i : ℕ) ≤ j then 0 else 1 := by
  unfold edgeMap
  simp only [Fin.le_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The number of the vertex `p.succAbove i`. -/
theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i : ℕ) = if (i : ℕ) < p then (i : ℕ) else (i : ℕ) + 1 := by
  unfold Fin.succAbove
  simp only [Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> rfl

/-- The number of the vertex `p.predAbove i`. -/
theorem val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i : ℕ) = if (p : ℕ) < i then (i : ℕ) - 1 else (i : ℕ) := by
  by_cases h : (p : ℕ) < i
  · rw [Fin.predAbove_of_castSucc_lt p i h, if_pos h]
    rfl
  · rw [Fin.predAbove_of_le_castSucc p i (not_lt.1 h), if_neg h]
    rfl

/-- The product `σ × τ` of a smooth singular one-chain with a smooth singular `k`-chain, a chain
of dimension `k + 1` of the product. -/
def crossOne (k : ℕ) :
    (SmoothSimplex I M 1 →₀ ℤ) →ₗ[ℤ] (SmoothSimplex J N k →₀ ℤ) →ₗ[ℤ]
      (SmoothSimplex (I.prod J) (M × N) (k + 1) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun σ => Finsupp.linearCombination ℤ fun τ =>
    ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) •
      Finsupp.single ((σ.comap (edgeMap j)).prod (τ.comap j.predAbove)) (1 : ℤ)

/-- The product of two simplices is the alternating sum of the pairs. -/
theorem crossOne_single {k : ℕ} (σ : SmoothSimplex I M 1) (τ : SmoothSimplex J N k) (m n : ℤ) :
    crossOne k (Finsupp.single σ m) (Finsupp.single τ n) = (m * n) •
      ∑ j : Fin (k + 1), (-1 : ℤ) ^ (j : ℕ) •
        Finsupp.single ((σ.comap (edgeMap j)).prod (τ.comap j.predAbove)) (1 : ℤ) := by
  simp only [crossOne, Finsupp.linearCombination_single, LinearMap.smul_apply, smul_smul]

/-- The product is natural in both factors. -/
theorem crossOne_pushChain
    {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u'} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {J₁ : ModelWithCorners ℝ E₂ H₂} {N₁ : Type v'} [TopologicalSpace N₁] [ChartedSpace H₂ N₁]
    {f : M → M₁} (hf : ContMDiff I I₁ ∞ f) {g : N → N₁} (hg : ContMDiff J J₁ ∞ g) (k : ℕ)
    (a : SmoothSimplex I M 1 →₀ ℤ) (b : SmoothSimplex J N k →₀ ℤ) :
    crossOne k (pushChain hf 1 a) (pushChain hg k b) =
      pushChain (hf.prodMap hg) (k + 1) (crossOne k a b) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, LinearMap.add_apply, hc, hd]
  | single σ m =>
    induction b using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd => simp only [map_add, hc, hd]
    | single τ n =>
      simp only [pushChain_single, crossOne_single, map_smul, map_sum]
      rfl

/-- The boundary formula `∂(σ × τ) + σ × ∂τ = σ₁ × τ - σ₀ × τ` for a simplex `τ` of dimension
one, with `σ₀` and `σ₁` the ends of `σ`. -/
theorem chainBoundary_crossOne_single_one [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (τ : SmoothSimplex J N 1) :
    chainBoundary 1 (crossOne 1 (Finsupp.single σ 1) (Finsupp.single τ 1)) +
      crossOne 0 (Finsupp.single σ 1) (chainBoundary 0 (Finsupp.single τ 1)) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 1 (Finsupp.single τ 1) -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 1 (Finsupp.single τ 1) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → (SmoothSimplex (I.prod J) (M × N) 1 →₀ ℤ),
      ∀ f g, Finsupp.single ((σ.comap f).prod (τ.comap g)) (1 : ℤ) =
        T (f 0) (f 1) (g 0) (g 1) :=
    ⟨fun a b a' b' =>
      Finsupp.single ((σ.comap ![Fin.ofNat 2 a, Fin.ofNat 2 b]).prod
        (τ.comap ![Fin.ofNat 2 a', Fin.ofNat 2 b'])) 1, fun f g => by
        have hv {m : ℕ} (f : Fin 2 → Fin m) : ![f 0, f 1] = f :=
          funext fun i => by fin_cases i <;> rfl
        simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, hv]⟩
  rw [pushChain_single, pushChain_single, ← const_prod, ← const_prod]
  conv_rhs => rw [← τ.comap_id]
  rw [← comap_const_fun, ← comap_const_fun, hT, hT]
  simp only [crossOne_single, chainBoundary_single, map_sum, map_smul, prod_comap, comap_comap,
    one_mul, one_smul, hT]
  simp [Fin.sum_univ_succ, val_edgeMap, val_succAbove, val_predAbove, neg_smul, one_smul]
  abel

/-- The boundary formula `∂(σ × τ) + σ × ∂τ = σ₁ × τ - σ₀ × τ` for a simplex `τ` of dimension
two, with `σ₀` and `σ₁` the ends of `σ`. -/
theorem chainBoundary_crossOne_single_two [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (τ : SmoothSimplex J N 2) :
    chainBoundary 2 (crossOne 2 (Finsupp.single σ 1) (Finsupp.single τ 1)) +
      crossOne 1 (Finsupp.single σ 1) (chainBoundary 1 (Finsupp.single τ 1)) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 2 (Finsupp.single τ 1) -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 2 (Finsupp.single τ 1) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      (SmoothSimplex (I.prod J) (M × N) 2 →₀ ℤ),
      ∀ f g, Finsupp.single ((σ.comap f).prod (τ.comap g)) (1 : ℤ) =
        T (f 0) (f 1) (f 2) (g 0) (g 1) (g 2) :=
    ⟨fun a b c a' b' c' =>
      Finsupp.single ((σ.comap ![Fin.ofNat 2 a, Fin.ofNat 2 b, Fin.ofNat 2 c]).prod
        (τ.comap ![Fin.ofNat 3 a', Fin.ofNat 3 b', Fin.ofNat 3 c'])) 1, fun f g => by
        have hv {m : ℕ} (f : Fin 3 → Fin m) : ![f 0, f 1, f 2] = f :=
          funext fun i => by fin_cases i <;> rfl
        simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, hv]⟩
  rw [pushChain_single, pushChain_single, ← const_prod, ← const_prod]
  conv_rhs => rw [← τ.comap_id]
  rw [← comap_const_fun, ← comap_const_fun, hT, hT]
  simp only [crossOne_single, chainBoundary_single, map_sum, map_smul, prod_comap, comap_comap,
    one_mul, one_smul, hT]
  simp [Fin.sum_univ_succ, val_edgeMap, val_succAbove, val_predAbove, neg_smul, one_smul]
  abel

/-- The boundary formula `∂(σ × τ) + σ × ∂τ = σ₁ × τ - σ₀ × τ` for a simplex `τ` of dimension
three, with `σ₀` and `σ₁` the ends of `σ`. -/
theorem chainBoundary_crossOne_single_three [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (τ : SmoothSimplex J N 3) :
    chainBoundary 3 (crossOne 3 (Finsupp.single σ 1) (Finsupp.single τ 1)) +
      crossOne 2 (Finsupp.single σ 1) (chainBoundary 2 (Finsupp.single τ 1)) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 3 (Finsupp.single τ 1) -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 3 (Finsupp.single τ 1) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
      (SmoothSimplex (I.prod J) (M × N) 3 →₀ ℤ),
      ∀ f g, Finsupp.single ((σ.comap f).prod (τ.comap g)) (1 : ℤ) =
        T (f 0) (f 1) (f 2) (f 3) (g 0) (g 1) (g 2) (g 3) :=
    ⟨fun a b c d a' b' c' d' =>
      Finsupp.single ((σ.comap ![Fin.ofNat 2 a, Fin.ofNat 2 b, Fin.ofNat 2 c, Fin.ofNat 2 d]).prod
        (τ.comap ![Fin.ofNat 4 a', Fin.ofNat 4 b', Fin.ofNat 4 c', Fin.ofNat 4 d'])) 1, fun f g => by
        have hv {m : ℕ} (f : Fin 4 → Fin m) : ![f 0, f 1, f 2, f 3] = f :=
          funext fun i => by fin_cases i <;> rfl
        simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self, hv]⟩
  rw [pushChain_single, pushChain_single, ← const_prod, ← const_prod]
  conv_rhs => rw [← τ.comap_id]
  rw [← comap_const_fun, ← comap_const_fun, hT, hT]
  simp only [crossOne_single, chainBoundary_single, map_sum, map_smul, prod_comap, comap_comap,
    one_mul, one_smul, hT]
  simp [Fin.sum_univ_succ, val_edgeMap, val_succAbove, val_predAbove, neg_smul, one_smul]
  abel

/-- The boundary of the product of a one-simplex with a chain of dimension one. -/
theorem chainBoundary_crossOne_one [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (z : SmoothSimplex J N 1 →₀ ℤ) :
    chainBoundary 1 (crossOne 1 (Finsupp.single σ 1) z) +
      crossOne 0 (Finsupp.single σ 1) (chainBoundary 0 z) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 1 z -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 1 z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add]; rw [add_sub_add_comm, ← hc, ← hd]; abel
  | single τ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add, ← smul_sub, chainBoundary_crossOne_single_one]

/-- The boundary of the product of a one-simplex with a chain of dimension two. -/
theorem chainBoundary_crossOne_two [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (z : SmoothSimplex J N 2 →₀ ℤ) :
    chainBoundary 2 (crossOne 2 (Finsupp.single σ 1) z) +
      crossOne 1 (Finsupp.single σ 1) (chainBoundary 1 z) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 2 z -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 2 z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add]; rw [add_sub_add_comm, ← hc, ← hd]; abel
  | single τ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add, ← smul_sub, chainBoundary_crossOne_single_two]

/-- The boundary of the product of a one-simplex with a chain of dimension three. -/
theorem chainBoundary_crossOne_three [IsManifold I ∞ M] [IsManifold J ∞ N]
    (σ : SmoothSimplex I M 1) (z : SmoothSimplex J N 3 →₀ ℤ) :
    chainBoundary 3 (crossOne 3 (Finsupp.single σ 1) z) +
      crossOne 2 (Finsupp.single σ 1) (chainBoundary 2 z) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) 3 z -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) 3 z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add]; rw [add_sub_add_comm, ← hc, ← hd]; abel
  | single τ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add, ← smul_sub, chainBoundary_crossOne_single_three]

end Manifold
