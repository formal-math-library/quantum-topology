/-
The splitting given by the limits of the singular vectors in the two directions of a flow line.
-/
import Canon.Lemmas.FurtherNotions.Anosov.Transversality

/-!
# The splitting of a representation with singular value gaps

The limits of the first singular vectors in the two directions of a flow line split the space.  The
projections of the splitting are continuous, constant along the flow and carried to each other by
the matrices.

## Main definitions

* `FurtherNotions.Anosov.GappedFlow.split p x`: the projection to the first summand, of dimension `p`.

## Main results

* `FurtherNotions.Anosov.GappedFlow.split_mul_split_of_le`
* `FurtherNotions.Anosov.GappedFlow.split_hol`
* `FurtherNotions.Anosov.GappedFlow.continuous_split`
-/

open Matrix Module FockGoncharov Filter Topology
open scoped Matrix.Norms.L2Operator MatrixGroups

namespace FurtherNotions.Anosov

theorem ext_toEuclideanLin {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (h : ∀ v, toEuclideanLin A v = toEuclideanLin B v) : A = B :=
  toEuclideanLin.injective (LinearMap.ext h)

/-- Two orthogonal projections without common vector, of complementary ranks, have an invertible
sum. -/
theorem isUnit_add_of_transverse {m p k : ℕ} (h : k + p = m) {E F : Matrix (Fin m) (Fin m) ℝ}
    (hE : star E = E) (hE' : E * E = E) (hF : star F = F) (hF' : F * F = F) (htE : E.trace = p)
    (htF : F.trace = k)
    (hEF : ∀ v, toEuclideanLin E v = v → toEuclideanLin F v = v → v = 0) : IsUnit (E + F) := by
  have hsymm : ∀ P : Matrix (Fin m) (Fin m) ℝ, star P = P → ∀ u v,
      inner ℝ (toEuclideanLin P u) v = inner ℝ u (toEuclideanLin P v) := fun P hP u v => by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← star_eq_conjTranspose, hP]
  have htop : LinearMap.range (toEuclideanLin E) ⊔ LinearMap.range (toEuclideanLin F) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (toEuclideanLin E))
      (LinearMap.range (toEuclideanLin F))
    have h2 : LinearMap.range (toEuclideanLin E) ⊓ LinearMap.range (toEuclideanLin F) = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro _ ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
      refine hEF _ (by rw [← toEuclideanLin_mul_apply, hE']) ?_
      rw [← hv, ← toEuclideanLin_mul_apply, hF']
    rw [h2, finrank_bot, finrank_range_toEuclideanLin hE' htE,
      finrank_range_toEuclideanLin hF' htF] at h1
    rw [finrank_euclideanSpace_fin]
    omega
  rw [← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero (Matrix.mulVecLin (E + F))).2 fun v hv => ?_
  set v' : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
  have hv' : toEuclideanLin E v' + toEuclideanLin F v' = 0 := by
    rw [← LinearMap.add_apply, ← map_add]
    exact congrArg (WithLp.toLp 2) hv
  have h1 : toEuclideanLin E v' = 0 := by
    refine hEF _ (by rw [← toEuclideanLin_mul_apply, hE']) ?_
    rw [eq_neg_of_add_eq_zero_left hv', map_neg, ← toEuclideanLin_mul_apply, hF']
  have h2 : toEuclideanLin F v' = 0 := by rwa [h1, zero_add] at hv'
  have h3 : v' ∈ (LinearMap.range (toEuclideanLin E) ⊔ LinearMap.range (toEuclideanLin F))ᗮ := by
    rw [← Submodule.inf_orthogonal]
    constructor
    · rintro _ ⟨u, rfl⟩
      rw [hsymm E hE, h1, inner_zero_right]
    · rintro _ ⟨u, rfl⟩
      rw [hsymm F hF, h2, inner_zero_right]
  rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at h3
  exact congrArg WithLp.ofLp h3

namespace GappedFlow

variable {Γ X : Type*} [Group Γ] [TopologicalSpace X] {m : ℕ} (D : GappedFlow Γ X m)

/-- The sum of the projections to the limits in the two directions, in complementary dimensions. -/
noncomputable def sumProj (p : ℕ) (x : X) : Matrix (Fin m) (Fin m) ℝ :=
  D.limProj p x + D.rev.limProj (m - p) x

theorem isUnit_sumProj {p : ℕ} (hp : p ≤ m) (x : X) : IsUnit (D.sumProj p x) :=
  isUnit_add_of_transverse (by omega) (D.star_limProj p x) (D.limProj_mul_limProj le_rfl x)
    (D.rev.star_limProj _ _) (D.rev.limProj_mul_limProj le_rfl _) (D.trace_limProj hp x)
    (D.rev.trace_limProj (Nat.sub_le m p) _) fun _ => D.eq_zero_of_limProj (by omega) x

/-- The projection to the limit in the direction of the flow along the one in the opposite
direction. -/
noncomputable def split (p : ℕ) (x : X) : Matrix (Fin m) (Fin m) ℝ :=
  D.limProj p x * (D.sumProj p x)⁻¹

theorem limProj_mul_split (p : ℕ) (x : X) : D.limProj p x * D.split p x = D.split p x := by
  rw [split, ← mul_assoc, D.limProj_mul_limProj le_rfl]

theorem sumProj_mul_inv {p : ℕ} (hp : p ≤ m) (x : X) : D.sumProj p x * (D.sumProj p x)⁻¹ = 1 :=
  mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (D.isUnit_sumProj hp x))

theorem inv_mul_sumProj {p : ℕ} (hp : p ≤ m) (x : X) : (D.sumProj p x)⁻¹ * D.sumProj p x = 1 :=
  nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (D.isUnit_sumProj hp x))

theorem one_sub_split {p : ℕ} (hp : p ≤ m) (x : X) :
    1 - D.split p x = D.rev.limProj (m - p) x * (D.sumProj p x)⁻¹ := by
  rw [sub_eq_iff_eq_add, split, ← add_mul, add_comm, ← D.sumProj_mul_inv hp x]
  rfl

/-- The projection is the only matrix that fixes the one limit and kills the other. -/
theorem eq_split {p : ℕ} (hp : p ≤ m) (x : X) {M : Matrix (Fin m) (Fin m) ℝ}
    (h1 : M * D.limProj p x = D.limProj p x) (h2 : M * D.rev.limProj (m - p) x = 0) :
    M = D.split p x := by
  have h : M * D.sumProj p x = D.limProj p x := by rw [sumProj, mul_add, h1, h2, add_zero]
  rw [split, ← h, mul_assoc, D.sumProj_mul_inv hp, mul_one]

theorem split_mul_limProj_rev {p : ℕ} (hp : p ≤ m) (x : X) :
    D.split p x * D.rev.limProj (m - p) x = 0 := by
  refine ext_toEuclideanLin fun v => ?_
  set E := D.limProj p x
  set F := D.rev.limProj (m - p) x
  set u := toEuclideanLin ((D.sumProj p x)⁻¹ * F) v
  have hu : toEuclideanLin E u + toEuclideanLin F u = toEuclideanLin F v := by
    rw [← LinearMap.add_apply, ← map_add, ← toEuclideanLin_mul_apply, ← mul_assoc]
    congr 2
    exact (congrArg (· * F) (D.sumProj_mul_inv hp x)).trans (one_mul F)
  have hEE : E * E = E := D.limProj_mul_limProj le_rfl x
  have hFF : F * F = F := D.rev.limProj_mul_limProj le_rfl _
  have h0 : toEuclideanLin E u = 0 := by
    refine D.eq_zero_of_limProj (p := p) (k := m - p) (by omega) x
      (by rw [← toEuclideanLin_mul_apply, hEE]) ?_
    rw [eq_sub_of_add_eq hu, map_sub, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hFF]
  rw [split, mul_assoc, toEuclideanLin_mul_apply, h0, map_zero, LinearMap.zero_apply]

theorem split_mul_limProj {p : ℕ} (hp : p ≤ m) (x : X) :
    D.split p x * D.limProj p x = D.limProj p x := by
  have h : D.split p x * D.sumProj p x = D.limProj p x := by
    rw [split, mul_assoc, D.inv_mul_sumProj hp, mul_one]
  rwa [sumProj, mul_add, D.split_mul_limProj_rev hp, add_zero] at h

theorem trace_split {p : ℕ} (hp : p ≤ m) (x : X) : (D.split p x).trace = p := by
  rw [← D.limProj_mul_split, trace_mul_comm, D.split_mul_limProj hp, D.trace_limProj hp]

theorem split_mul_split_of_le {p q : ℕ} (h : p ≤ q) (hq : q ≤ m) (x : X) :
    D.split q x * D.split p x = D.split p x ∧ D.split p x * D.split q x = D.split p x := by
  constructor
  · rw [← D.limProj_mul_split p, ← D.limProj_mul_limProj h, ← mul_assoc, ← mul_assoc,
      D.split_mul_limProj hq]
  · have h1 : D.split p x * (1 - D.split q x) = 0 := by
      rw [D.one_sub_split hq, ← D.rev.limProj_mul_limProj (Nat.sub_le_sub_left h m), ← mul_assoc,
        ← mul_assoc, D.split_mul_limProj_rev (h.trans hq), zero_mul, zero_mul]
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at h1

theorem split_zero (x : X) : D.split 0 x = 0 := by rw [split, limProj_zero, zero_mul]

theorem split_self (x : X) : D.split m x = 1 :=
  (D.eq_split le_rfl x (one_mul _) (by rw [Nat.sub_self, limProj_zero, mul_zero])).symm

theorem split_flow (p : ℕ) (s : ℝ) (x : X) : D.split p (D.flow s x) = D.split p x := by
  rw [split, sumProj, limProj_flow, limProj_rev_flow, split, sumProj]

theorem limProj_rev_rev (p : ℕ) (x : X) : D.rev.rev.limProj p x = D.limProj p x := by
  refine tendsto_nhds_unique (D.rev.rev.tendsto_topProj_code p x)
    (D.tendsto_topProj p tendsto_natCast_atTop_atTop fun n => ?_)
  have h := D.rev.rev.code_mem x n
  rwa [show D.rev.rev.flow n x = D.flow n x from congrArg (D.flow · x) (neg_neg _)] at h

theorem split_rev {p : ℕ} (hp : p ≤ m) (x : X) : D.rev.split (m - p) x = 1 - D.split p x := by
  refine (D.rev.eq_split (Nat.sub_le m p) _ ?_ ?_).symm
  · rw [sub_mul, one_mul, D.split_mul_limProj_rev hp, sub_zero]
  · rw [limProj_rev_rev, Nat.sub_sub_self hp, sub_mul, one_mul, D.split_mul_limProj hp, sub_self]

/-- A map that reverses the flow and keeps the translates of the core reverses the splitting. -/
theorem split_of_reversing {f : X → X} (hf : ∀ t x, D.flow t (f x) = f (D.flow (-t) x))
    (hD : ∀ γ, ∀ x ∈ D.tile γ, f x ∈ D.tile γ) {p : ℕ} (hp : p ≤ m) (x : X) :
    D.split (m - p) (f x) = 1 - D.split p x := by
  have h1 : ∀ q, D.limProj q (f x) = D.rev.limProj q x := fun q => by
    refine tendsto_nhds_unique (D.tendsto_topProj q tendsto_natCast_atTop_atTop fun n => ?_)
      (D.rev.tendsto_topProj_code q x)
    rw [hf]
    exact hD _ _ (D.rev.code_mem x n)
  have h2 : ∀ q, D.rev.limProj q (f x) = D.limProj q x := fun q => by
    refine tendsto_nhds_unique (D.rev.tendsto_topProj q tendsto_natCast_atTop_atTop fun n => ?_)
      (D.tendsto_topProj_code q x)
    show D.flow (-n) (f x) ∈ D.tile _
    rw [hf, neg_neg]
    exact hD _ _ (D.code_mem x n)
  have h3 := D.split_rev hp x
  rw [split, sumProj, limProj_rev_rev] at h3
  rw [split, sumProj, h1, h2, h3]

/-- The projections are carried to each other by the matrices. -/
theorem split_hol {p : ℕ} (hp : p ≤ m) (δ : Γ) (x : X) :
    D.split p (D.hol δ x) = (D.mat δ).val * D.split p x * (D.mat δ)⁻¹.val := by
  have h : (D.mat δ)⁻¹.val * D.split p (D.hol δ x) * (D.mat δ).val = D.split p x := by
    have h1 : ∀ (D : GappedFlow Γ X m) q, D.limProj q (D.hol δ x) * ((D.mat δ).val *
        D.limProj q x) = (D.mat δ).val * D.limProj q x := fun D q => by
      have := D.one_sub_limProj_mul q δ x
      rwa [sub_mul, one_mul, sub_eq_zero, eq_comm] at this
    have h2 : D.rev.limProj (m - p) (D.hol δ x) * ((D.mat δ).val * D.rev.limProj (m - p) x) =
        (D.mat δ).val * D.rev.limProj (m - p) x := h1 D.rev (m - p)
    refine D.eq_split hp x ?_ ?_
    · rw [mul_assoc, mul_assoc, ← h1 D p, ← mul_assoc (D.split p _), D.split_mul_limProj hp, h1,
        ← mul_assoc, Units.inv_mul, one_mul]
    · rw [mul_assoc, mul_assoc, ← h2, ← mul_assoc (D.split p _), D.split_mul_limProj_rev hp,
        zero_mul, mul_zero]
  rw [← h, mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one, ← mul_assoc, Units.mul_inv,
    one_mul]

theorem continuous_split {p : ℕ} (hp : p ≤ m) : Continuous (D.split p) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : Continuous (D.sumProj p) := (D.continuous_limProj p).add (D.rev.continuous_limProj _)
  obtain ⟨u, hu⟩ := D.isUnit_sumProj hp x
  have h2 := NormedRing.inverse_continuousAt u
  rw [hu] at h2
  refine (D.continuous_limProj p).continuousAt.mul ((h2.comp h1.continuousAt).congr
    (Eventually.of_forall fun y => ?_))
  exact (nonsing_inv_eq_ringInverse _).symm

end GappedFlow

end FurtherNotions.Anosov
