/-
The cup product pairing of cocycles on a two-cycle.
-/
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Goldman.Symplectic.RelatorPrimitive
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Analysis.RCLike.Basic

/-!
# The pairing of cocycles on a two-cycle

For an invariant symmetric form `B` the cup product of two cocycles of a representation is a
two-cocycle, so on a two-cycle it is skew, kills coboundaries and does not change under
conjugation; on a chain that evaluates two-cocycles as a non-zero multiple of the relator chain of
a surface group only coboundaries are in its radical.

## Main results

* `Goldman.cupSum_swap`, `Goldman.cupSum_congr_coboundary`: skewness and descent to cohomology.
* `Goldman.cupSum_conj`: invariance under conjugation.
* `Goldman.exists_coboundary_of_forall_cupSum_eq_zero`: the radical.
-/

open LieGroup.ChartCalculus
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
  {π : Type*} [Group π]

/-- The cup product of two cochains in the Lie algebra twisted by `φ`, paired by `B` and evaluated
on the chain `c`. -/
def cupSum (B : E →L[𝕜] E →L[𝕜] 𝕜) (φ : π →* G) (c : π × π →₀ ℤ) (u v : π → E) : 𝕜 :=
  ∑ ab ∈ c.support, (c ab : 𝕜) * B (u ab.1) (chartAd 𝓘(𝕜, E) (φ ab.1) (v ab.2))

variable {B : E →L[𝕜] E →L[𝕜] 𝕜} {φ : π →* G} {c : π × π →₀ ℤ} {u u' v v' : π → E}

/-- The cup sum is additive in the first cochain. -/
theorem cupSum_add_left : cupSum B φ c (u + u') v = cupSum B φ c u v + cupSum B φ c u' v := by
  simp [cupSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The cup sum is homogeneous in the first cochain. -/
theorem cupSum_smul_left (t : 𝕜) : cupSum B φ c (t • u) v = t * cupSum B φ c u v := by
  simp only [cupSum, Pi.smul_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ab _ => mul_left_comm _ _ _

/-- The cup sum is additive in the second cochain. -/
theorem cupSum_add_right : cupSum B φ c u (v + v') = cupSum B φ c u v + cupSum B φ c u v' := by
  simp [cupSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The cup sum is homogeneous in the second cochain. -/
theorem cupSum_smul_right (t : 𝕜) : cupSum B φ c u (t • v) = t * cupSum B φ c u v := by
  simp only [cupSum, Pi.smul_apply, map_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ab _ => mul_left_comm _ _ _

variable [LieGroup 𝓘(𝕜, E) ∞ G]

/-- Conjugating the representation and the cochains does not change the cup sum. -/
theorem cupSum_conj
    (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
    (k : G) (c : π × π →₀ ℤ) (u v : π → E) :
    cupSum B ((MulAut.conj k).toMonoidHom.comp φ) c (fun γ => chartAd 𝓘(𝕜, E) k (u γ))
        (fun γ => chartAd 𝓘(𝕜, E) k (v γ)) = cupSum B φ c u v := by
  refine Finset.sum_congr rfl fun ab _ => ?_
  have hk : ∀ x : E, chartAd 𝓘(𝕜, E) k⁻¹ (chartAd 𝓘(𝕜, E) k x) = x := fun x => by
    have h := chartAd_apply_inv 𝓘(𝕜, E) k⁻¹ x
    rwa [inv_inv] at h
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, chartAd_mul,
    ContinuousLinearMap.comp_apply, hk, hB]

variable (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(𝕜, E) k a) (chartAd 𝓘(𝕜, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a)
  (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ a) (u b))
  (hv : ∀ a b, v (a * b) = v a + chartAd 𝓘(𝕜, E) (φ a) (v b))

omit [LieGroup 𝓘(𝕜, E) ∞ G] in
include hu in
/-- A cocycle vanishes at `1`. -/
theorem adCocycle_one : u 1 = 0 := by
  have h := hu 1 1
  rw [one_mul, map_one, chartAd_one] at h
  exact left_eq_add.1 h

include hB hu hv in
/-- The cup product of two cocycles is a two-cocycle. -/
theorem cup_cocycle (a b d : π) :
    B (u b) (chartAd 𝓘(𝕜, E) (φ b) (v d)) + B (u a) (chartAd 𝓘(𝕜, E) (φ a) (v (b * d))) =
      B (u (a * b)) (chartAd 𝓘(𝕜, E) (φ (a * b)) (v d)) +
        B (u a) (chartAd 𝓘(𝕜, E) (φ a) (v b)) := by
  simp only [hu a b, hv b d, map_mul, chartAd_mul, ContinuousLinearMap.comp_apply, map_add,
    add_apply, hB]
  ring

variable (hcyc : ∀ h : π → 𝕜,
  ∑ ab ∈ c.support, (c ab : 𝕜) * (h ab.1 + h ab.2 - h (ab.1 * ab.2)) = 0)

omit [LieGroup 𝓘(𝕜, E) ∞ G] in
include hB hsym hu hv hcyc in
/-- On a cycle the cup sum of cocycles is skew. -/
theorem cupSum_swap : cupSum B φ c u v = -cupSum B φ c v u := by
  rw [eq_neg_iff_add_eq_zero, cupSum, cupSum, ← Finset.sum_add_distrib, ← neg_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun ab _ => ?_) (hcyc fun γ => B (u γ) (v γ))
  simp only [hu ab.1 ab.2, hv ab.1 ab.2, map_add, add_apply, hB]
  rw [hsym (chartAd 𝓘(𝕜, E) (φ ab.1) (u ab.2)) (v ab.1)]
  ring

omit [LieGroup 𝓘(𝕜, E) ∞ G] in
include hB hv hcyc in
/-- On a cycle a coboundary pairs to zero with every cocycle. -/
theorem cupSum_coboundary_left (X : E) :
    cupSum B φ c (fun γ => chartAd 𝓘(𝕜, E) (φ γ) X - X) v = 0 := by
  refine Eq.trans (Finset.sum_congr rfl fun ab _ => ?_) (hcyc fun γ => B X (v γ))
  simp only [hv ab.1 ab.2, map_add, map_sub, sub_apply, hB]
  ring

include hB hsym hcyc in
/-- On a cycle the cup sum of cocycles only depends on their classes. -/
theorem cupSum_congr_coboundary (hu : ∀ a b, u (a * b) = u a + chartAd 𝓘(𝕜, E) (φ a) (u b))
    (hv : ∀ a b, v (a * b) = v a + chartAd 𝓘(𝕜, E) (φ a) (v b)) {X Y : E}
    (hu' : ∀ γ, u' γ = u γ + (chartAd 𝓘(𝕜, E) (φ γ) X - X))
    (hv' : ∀ γ, v' γ = v γ + (chartAd 𝓘(𝕜, E) (φ γ) Y - Y)) :
    cupSum B φ c u' v' = cupSum B φ c u v := by
  have hcob : ∀ (Z : E) a b, chartAd 𝓘(𝕜, E) (φ (a * b)) Z - Z = chartAd 𝓘(𝕜, E) (φ a) Z - Z +
      chartAd 𝓘(𝕜, E) (φ a) (chartAd 𝓘(𝕜, E) (φ b) Z - Z) := fun Z a b => by
    simp only [map_mul, chartAd_mul, ContinuousLinearMap.comp_apply, map_sub]
    abel
  have e1 : u' = u + fun γ => chartAd 𝓘(𝕜, E) (φ γ) X - X := funext hu'
  have e2 : v' = v + fun γ => chartAd 𝓘(𝕜, E) (φ γ) Y - Y := funext hv'
  have h0 := cupSum_coboundary_left (v := fun γ => chartAd 𝓘(𝕜, E) (φ γ) Y - Y) hB (hcob Y) hcyc X
  rw [e1, e2, cupSum_add_left, cupSum_add_right, cupSum_add_right,
    cupSum_coboundary_left hB hv hcyc X, h0,
    cupSum_swap (v := fun γ => chartAd 𝓘(𝕜, E) (φ γ) Y - Y) hB hsym hu (hcob Y) hcyc,
        cupSum_coboundary_left hB hu hcyc Y]
  ring

variable {g : ℕ} (e : π ≃* SurfaceGroup g) {r : 𝕜} (hr : r ≠ 0)
  (hval : ∀ f : π → π → 𝕜, (∀ a b d, f b d + f a (b * d) = f (a * b) d + f a b) → f 1 1 = 0 →
    ∑ ab ∈ c.support, (c ab : 𝕜) * f ab.1 ab.2 =
      r * handleSum (surfaceA g) (surfaceB g) fun a b => f (e.symm a) (e.symm b))

include hB hsym hu hr hval in
/-- A cocycle that pairs to zero with all cocycles is a coboundary. -/
theorem exists_coboundary_of_forall_cupSum_eq_zero [FiniteDimensional 𝕜 E]
    (hnd : ∀ a, (∀ b, B a b = 0) → a = 0)
    (h : ∀ v : π → E, (∀ a b, v (a * b) = v a + chartAd 𝓘(𝕜, E) (φ a) (v b)) →
      cupSum B φ c u v = 0) :
    ∃ X : E, ∀ γ, u γ = chartAd 𝓘(𝕜, E) (φ γ) X - X := by
  let ρ : Representation 𝕜 (SurfaceGroup g) E :=
    { toFun := fun w => (chartAd 𝓘(𝕜, E) (φ (e.symm w))).toLinearMap
      map_one' := by ext z; simp [chartAd_one]
      map_mul' := fun a b => by ext z; simp [chartAd_mul] }
  let Bl : LinearMap.BilinForm 𝕜 E :=
    LinearMap.mk₂ 𝕜 (fun a b => B a b) (by simp) (by simp) (by simp) (by simp)
  have hn : Bl.Nondegenerate :=
    ⟨hnd, fun b hb => hnd b fun a => (hsym b a).trans (hb a)⟩
  obtain ⟨X, hX⟩ := exists_coboundary_of_forall_cup_eq_zero (ρ := ρ) (B := Bl)
    (fun w a b => hB _ a b) hn hsym (u := fun w => u (e.symm w))
    (fun a b => by rw [map_mul, hu]; rfl) fun v' hv' => by
      have hv : ∀ a b, v' (e (a * b)) = v' (e a) + chartAd 𝓘(𝕜, E) (φ a) (v' (e b)) := fun a b => by
        rw [map_mul, hv']
        simp [ρ]
      have h1 := hval _ (cup_cocycle (v := fun γ => v' (e γ)) hB hu hv) (by simp [adCocycle_one hu])
      have h0 : cupSum B φ c u (fun γ => v' (e γ)) = 0 := h _ hv
      rw [cupSum] at h0
      rw [h0] at h1
      have h2 := (mul_eq_zero.1 h1.symm).resolve_left hr
      simpa [Bl, ρ] using h2
  exact ⟨X, fun γ => by simpa [ρ] using hX (e γ)⟩

end Goldman
