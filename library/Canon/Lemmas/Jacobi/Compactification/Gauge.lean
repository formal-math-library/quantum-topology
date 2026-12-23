/-
Tuples of vectors scaled by one coordinate of one difference.
-/
import Canon.Lemmas.Jacobi.Compactification.Direction
import Canon.Lemmas.Jacobi.Convergence.Form

/-!
# Gauges and relative configurations

The points of a set of vertices relative to an anchor are scaled by one signed coordinate of one
difference to the anchor.  Each vertex is confined to a coordinate subspace; the normalised tuples
of all subsets of such configurations are the relative directions.

## Main definitions

* `Jacobi.Compactification.gauge`: the scaled differences to the anchor.
* `Jacobi.Compactification.Adapted`: a configuration in the coordinate subspaces.
* `Jacobi.Compactification.relativeDirections`: the directions of its subsets.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Jacobi.Compactification

open Convergence (Space)

variable {ι : Type} {κ : ι → Finset (Fin 3)} {A B : Finset ι} {a b : ι}

/-- The signed coordinate that scales. -/
def gaugeScale (top : ι) (face : Fin 3) (σ : ℝ) (a : ι) (x : ι → Space) : ℝ :=
  σ * (x top - x a) face

/-- The differences to the anchor, scaled. -/
def gauge (top : ι) (face : Fin 3) (σ : ℝ) (a : ι) (x : ι → Space) : ι → Space :=
  fun i => (gaugeScale top face σ a x)⁻¹ • (x i - x a)

theorem gauge_anchor (top : ι) (face : Fin 3) (σ : ℝ) (a : ι) (x : ι → Space) :
    gauge top face σ a x a = 0 := by simp [gauge]

/-- The gauge only depends on the differences up to a factor. -/
theorem gauge_eq_of_sub {top i : ι} {face : Fin 3} {σ : ℝ} {x y : ι → Space} {r : ℝ} (hr : r ≠ 0)
    (ht : x top - x a = r • (y top - y a)) (hi : x i - x a = r • (y i - y a)) :
    gauge top face σ a x i = gauge top face σ a y i := by
  simp only [gauge, gaugeScale, ht, hi, smul_smul, PiLp.smul_apply, smul_eq_mul]
  congr 1
  field_simp

theorem gauge_of_normal {top i : ι} {face : Fin 3} {σ : ℝ} {x : ι → Space} (ha : x a = 0)
    (h : σ * x top face = 1) : gauge top face σ a x i = x i := by
  simp [gauge, gaugeScale, ha, h]

theorem gauge_top_face {top : ι} {face : Fin 3} {σ : ℝ} {x : ι → Space} (hσ : σ * σ = 1)
    (h : gaugeScale top face σ a x ≠ 0) : gauge top face σ a x top face = σ := by
  simp only [gauge, gaugeScale, PiLp.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, not_or] at h ⊢
  rw [mul_inv, mul_assoc, inv_mul_cancel₀ h.2, mul_one]
  exact inv_eq_of_mul_eq_one_left hσ

/-- A configuration relative to the anchor, each vertex in its coordinate subspace. -/
structure Adapted (κ : ι → Finset (Fin 3)) (A : Finset ι) (a : ι) (y : ι → Space) : Prop where
  /-- The anchor is at the origin. -/
  anchor : y a = 0
  /-- The points are distinct. -/
  injOn : InjOn y A
  /-- Each point lies in its subspace. -/
  support : ∀ i ∈ A, ∀ k, k ∉ κ i → y i k = 0

/-- The directions of the subsets of at least two vertices of the adapted configurations. -/
def relativeDirections (κ : ι → Finset (Fin 3)) (A : Finset ι) (a : ι) :
    Set (Finset ι → ι → Space) :=
  {d | ∃ y, Adapted κ A a y ∧ ∀ C ⊆ A, 2 ≤ C.card → d C = direction C y}

theorem Adapted.exists_ne {y : ι → Space} (hy : Adapted κ A a y) {C : Finset ι} (hC : C ⊆ A)
    (h2 : 2 ≤ C.card) : ∃ i ∈ C, ∃ j ∈ C, y i ≠ y j := by
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 h2
  exact ⟨i, hi, j, hj, fun e => hij (hy.injOn (hC hi) (hC hj) e)⟩

/-- The relative directions restrict to the subsets. -/
theorem relativeDirections_mono (hBA : B ⊆ A) (hb : b ∈ B) (hmin : ∀ i ∈ B, κ b ⊆ κ i) :
    relativeDirections κ A a ⊆ relativeDirections κ B b := by
  rintro d ⟨y, hy, hd⟩
  refine ⟨fun i => y i - y b, ⟨sub_self _, fun i hi j hj e => hy.injOn (hBA hi) (hBA hj)
    (sub_left_inj.1 e), fun i hi k hk => ?_⟩, fun C hC h2 => ?_⟩
  · rw [PiLp.sub_apply, hy.support i (hBA hi) k hk,
      hy.support b (hBA hb) k fun h => hk (hmin i hi h), sub_zero]
  · rw [hd C (hC.trans hBA) h2]
    exact (direction_eq_of_sub one_pos fun i _ j _ => by simp).symm

variable [Fintype ι]

/-- The components which the relative directions vanish at. -/
theorem closure_relativeDirections_apply (ha : a ∈ A) {d : Finset ι → ι → Space}
    (hd : d ∈ closure (relativeDirections κ A a)) (h2 : 2 ≤ A.card) :
    IsNormalised A (d A) ∧ ∀ i ∈ A, ∀ k, k ∉ κ i → (d A i - d A a) k = 0 := by
  have hcl : IsClosed ({d : Finset ι → ι → Space | IsNormalised A (d A)} ∩
      {d | ∀ i ∈ A, ∀ k, k ∉ κ i → (d A i - d A a) k = 0}) := by
    have hn : IsClosed ((fun d : Finset ι → ι → Space => d A) ⁻¹' {d | IsNormalised A d}) :=
      (isClosed_isNormalised (F := Space) A).preimage (continuous_apply A)
    refine IsClosed.inter hn ?_
    simp only [ofPred_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun k =>
      isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
    have happ : ∀ l, Continuous fun d : Finset ι → ι → Space => d A l := fun l =>
      (continuous_apply l).comp (continuous_apply A)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp ((happ i).sub (happ a))
  refine closure_minimal ?_ hcl hd
  rintro d ⟨y, hy, hd⟩
  refine ⟨?_, fun i hi k hk => ?_⟩
  · rw [mem_ofPred_eq, hd A subset_rfl h2]
    exact isNormalised_direction (hy.exists_ne subset_rfl h2)
  · rw [hd A subset_rfl h2, direction_sub hi ha, hy.anchor, sub_zero, PiLp.smul_apply,
      hy.support i hi k hk, smul_zero]

end Jacobi.Compactification
