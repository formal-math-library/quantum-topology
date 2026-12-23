/-
The prism formula for smooth singular chains in every dimension and periods under homotopies.
-/
import Canon.Lemmas.Geometry.Manifold.ChainHomotopy
import Canon.Lemmas.Geometry.Manifold.ChainStokesTop
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Manifold.CechDeRham.Coboundary

/-!
# The prism of a smooth homotopy

The product of a one-simplex with a chain satisfies `∂(σ × z) + σ × ∂z = σ₁ × z - σ₀ × z` in every
dimension: tested by a functional, it is the homotopy formula of the prism of cochains on tuples
of vertices.  So the images of a cycle by the ends of a smooth homotopy differ by a boundary and
closed forms have equal integrals over them.

## Main results

* `Manifold.chainBoundary_crossOne`: the boundary of the product.
* `Manifold.exists_chainBoundary_eq_of_homotopy`: homotopic images of a cycle differ by a boundary.
* `Manifold.chainIntegral_pushChain_eq_of_homotopy`: closed forms have equal periods on them.
-/

open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace CechDeRham

variable {A B : Type*}

/-- The prism as an alternating sum over the place where the tuple passes to the second map. -/
theorem prism_eq_sum (f g : B → A) {n : ℕ} (c : (Fin (n + 1) → A) → ℝ) (a : Fin n → B) :
    prism f g n c a = ∑ j : Fin n, (-1) ^ (j : ℕ) * c fun i =>
      if i ≤ j.castSucc then f (a (j.predAbove i)) else g (a (j.predAbove i)) := by
  induction n with
  | zero => simp [prism]
  | succ n ih =>
    rw [prism, ih, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp only [Fin.val_zero, pow_zero, one_mul]
      congr 1
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · rw [if_neg (by simp [Fin.succ_ne_zero])]
        refine Fin.cases ?_ (fun l => ?_) i <;> simp [Fin.tail]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Fin.val_succ, pow_succ, mul_neg_one, neg_mul]
      congr 3
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp
      · simp [Fin.succ_le_succ_iff, Fin.tail, Fin.castSucc_succ]

end CechDeRham

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type v} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {K : ModelWithCorners ℝ E'' H''} {X : Type w} [TopologicalSpace X] [ChartedSpace H'' X]

open SmoothSimplex

/-- The boundary formula `∂(σ × τ) + σ × ∂τ = σ₁ × τ - σ₀ × τ` for a simplex `τ` of any positive
dimension, with `σ₀` and `σ₁` the ends of `σ`. -/
theorem chainBoundary_crossOne_single [IsManifold I ∞ M] [IsManifold J ∞ N] (k : ℕ)
    (σ : SmoothSimplex I M 1) (τ : SmoothSimplex J N (k + 1)) :
    chainBoundary (k + 1) (crossOne (k + 1) (Finsupp.single σ 1) (Finsupp.single τ 1)) +
      crossOne k (Finsupp.single σ 1) (chainBoundary k (Finsupp.single τ 1)) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) (k + 1) (Finsupp.single τ 1) -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) (k + 1) (Finsupp.single τ 1) := by
  classical
  rw [pushChain_single, pushChain_single, ← const_prod, ← const_prod]
  conv_rhs => rw [← τ.comap_id]
  rw [← comap_const_fun, ← comap_const_fun]
  ext s
  apply Int.cast_injective (α := ℝ)
  let c : (Fin (k + 2) → Fin 2 × Fin (k + 2)) → ℝ := fun w =>
    ((Finsupp.single ((σ.comap (Prod.fst ∘ w)).prod (τ.comap (Prod.snd ∘ w))) (1 : ℤ) s : ℤ) : ℝ)
  let f : Fin (k + 2) → Fin 2 × Fin (k + 2) := fun v => (0, v)
  let g : Fin (k + 2) → Fin 2 × Fin (k + 2) := fun v => (1, v)
  have hpair : ∀ {m : ℕ} (a : Fin m → Fin (k + 2)) (j : Fin m) (i : Fin (m + 1)),
      (if i ≤ j.castSucc then f (a (j.predAbove i)) else g (a (j.predAbove i))) =
        (if i ≤ j.castSucc then 0 else 1, a (j.predAbove i)) := fun a j i => by
    split <;> rfl
  have h := CechDeRham.coboundary_prism f g c id
  simp only [CechDeRham.coboundary, CechDeRham.prism_eq_sum, hpair] at h
  simp only [crossOne_single, chainBoundary_single, map_sum, map_smul, prod_comap, comap_comap,
    one_mul, one_smul, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Finsupp.coe_finsetSum,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Int.cast_add,
    Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [add_comm]
  exact h

/-- The boundary of the product of a one-simplex with a chain of positive dimension. -/
theorem chainBoundary_crossOne [IsManifold I ∞ M] [IsManifold J ∞ N] (k : ℕ)
    (σ : SmoothSimplex I M 1) (z : SmoothSimplex J N (k + 1) →₀ ℤ) :
    chainBoundary (k + 1) (crossOne (k + 1) (Finsupp.single σ 1) z) +
      crossOne k (Finsupp.single σ 1) (chainBoundary k z) =
    pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 1), y))
        (contMDiff_const.prodMk contMDiff_id) (k + 1) z -
      pushChain (J := I.prod J) (f := fun y => (σ.1 (stdSimplex.vertex 0), y))
        (contMDiff_const.prodMk contMDiff_id) (k + 1) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add]; rw [add_sub_add_comm, ← hc, ← hd]; abel
  | single τ n =>
    rw [← mul_one n, ← smul_eq_mul, ← Finsupp.smul_single]
    simp only [map_smul, ← smul_add, ← smul_sub, chainBoundary_crossOne_single]

/-- **Homotopy invariance of cycles**: the images of a cycle by the ends of a smooth homotopy
differ by a boundary. -/
theorem exists_chainBoundary_eq_of_homotopy [IsManifold J ∞ N] [IsManifold K ∞ X]
    {G : ℝ × N → X} (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) K ∞ G) {f₀ f₁ : N → X}
    (hf₀ : ContMDiff J K ∞ f₀) (hf₁ : ContMDiff J K ∞ f₁) (h₀ : ∀ y, G (0, y) = f₀ y)
    (h₁ : ∀ y, G (1, y) = f₁ y) {k : ℕ} {z : SmoothSimplex J N (k + 1) →₀ ℤ}
    (hz : chainBoundary k z = 0) :
    ∃ B : SmoothSimplex K X (k + 2) →₀ ℤ,
      chainBoundary (k + 1) B = pushChain hf₁ (k + 1) z - pushChain hf₀ (k + 1) z := by
  refine ⟨pushChain hG (k + 2) (crossOne (k + 1) (Finsupp.single unitPath 1) z), ?_⟩
  have h := chainBoundary_crossOne k unitPath z
  rw [hz, map_zero, add_zero] at h
  rw [chainBoundary_pushChain hG, h, map_sub, pushChain_pushChain, pushChain_pushChain]
  congr 1
  · exact pushChain_congr _ hf₁ (fun y => by simp [unitPath_vertex_one, h₁]) _ z
  · exact pushChain_congr _ hf₀ (fun y => by simp [unitPath_vertex_zero, h₀]) _ z

/-- A closed form has equal integrals over the images of a cycle by homotopic maps. -/
theorem chainIntegral_pushChain_eq_of_homotopy [IsManifold J ∞ N] [IsManifold K ∞ X]
    {G : ℝ × N → X} (hG : ContMDiff (𝓘(ℝ, ℝ).prod J) K ∞ G) {f₀ f₁ : N → X}
    (hf₀ : ContMDiff J K ∞ f₀) (hf₁ : ContMDiff J K ∞ f₁) (h₀ : ∀ y, G (0, y) = f₀ y)
    (h₁ : ∀ y, G (1, y) = f₁ y) {k : ℕ}
    {η : (x : X) → TangentSpace K x [⋀^Fin (k + 1)]→L[ℝ] ℝ} (hη : IsSmoothForm K η)
    (hd : extDeriv K η = 0) {z : SmoothSimplex J N (k + 1) →₀ ℤ} (hz : chainBoundary k z = 0) :
    chainIntegral K η (pushChain hf₁ (k + 1) z) = chainIntegral K η (pushChain hf₀ (k + 1) z) := by
  obtain ⟨B, hB⟩ := exists_chainBoundary_eq_of_homotopy hG hf₀ hf₁ h₀ h₁ hz
  have h := chainIntegral_chainBoundary_eq_zero_of_closed hη hd B
  rw [hB, map_sub, sub_eq_zero] at h
  exact h

end Manifold
