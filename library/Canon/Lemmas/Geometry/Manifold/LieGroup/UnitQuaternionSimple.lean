/-
The group of unit quaternions has no connected normal subgroup besides the trivial ones.
-/
import Canon.Lemmas.Gauge.SeifertRigid.UnitQuaternion
import Canon.Lemmas.Manifold.Parallelizable
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Simplicity of the group of unit quaternions

Unit quaternions with equal real parts are conjugate, so a normal subgroup with connected image of
the real part contains a neighbourhood of `1`.

## Main results

* `Quaternion.exists_conj_eq`: unit quaternions with equal real parts are conjugate.
* `Quaternion.eq_bot_or_eq_top_of_normal`: a closed connected normal subgroup of the unit
  quaternions is trivial or everything.
-/

open Metric Quaternion

noncomputable section

attribute [local instance] Manifold.finrank_real_quaternion_fact

namespace Quaternion

/-- Quaternions with equal real part and equal norm are conjugate by a nonzero quaternion. -/
theorem exists_mul_eq_mul_of_re_eq {p q : ℍ} (hre : p.re = q.re) (hn : normSq p = normSq q) :
    ∃ g : ℍ, g ≠ 0 ∧ g * p = q * g := by
  rw [normSq_def', normSq_def', hre] at hn
  obtain ⟨h, r0, r1, r2, r3⟩ : ∃ h : ℍ, h.re = 0 ∧ h.imI = p.imI + q.imI ∧
      h.imJ = p.imJ + q.imJ ∧ h.imK = p.imK + q.imK :=
    ⟨⟨0, p.imI + q.imI, p.imJ + q.imJ, p.imK + q.imK⟩, rfl, rfl, rfl, rfl⟩
  by_cases h0 : h = 0
  · obtain ⟨u, v, w, h1, h2⟩ := exists_unit_orthogonal p.imI p.imJ p.imK
    obtain ⟨g, g0, g1, g2, g3⟩ : ∃ g : ℍ, g.re = 0 ∧ g.imI = u ∧ g.imJ = v ∧ g.imK = w :=
      ⟨⟨0, u, v, w⟩, rfl, rfl, rfl, rfl⟩
    simp only [h0, imI_zero, imJ_zero, imK_zero] at r1 r2 r3
    refine ⟨g, fun e => ?_, ?_⟩
    · simp [e] at g1 g2 g3
      norm_num [← g1, ← g2, ← g3] at h1
    · rw [eq_comm, ← eq_neg_iff_add_eq_zero] at r1 r2 r3
      apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, hre, g0, g1, g2, g3,
        r1, r2, r3] at h2 ⊢
      all_goals linarith
  · refine ⟨h, h0, ?_⟩
    apply Quaternion.ext <;> simp [re_mul, imI_mul, imJ_mul, imK_mul, hre, r0, r1, r2, r3]
    all_goals linarith

/-- Unit quaternions with equal real parts are conjugate in the group of unit quaternions. -/
theorem exists_conj_eq {p q : sphere (0 : ℍ) 1} (h : (p : ℍ).re = (q : ℍ).re) :
    ∃ g : sphere (0 : ℍ) 1, g * p * g⁻¹ = q := by
  obtain ⟨g, hg, he⟩ := exists_mul_eq_mul_of_re_eq h
    (by simp [normSq_eq_norm_mul_self, norm_eq_of_mem_sphere])
  refine ⟨⟨‖g‖⁻¹ • g, by simp [norm_smul, hg]⟩, mul_inv_eq_iff_eq_mul.2 (Subtype.ext ?_)⟩
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_mul, smul_mul_assoc, mul_smul_comm, he]

/-- A closed connected normal subgroup of the group of unit quaternions is trivial or everything. -/
theorem eq_bot_or_eq_top_of_normal [IsTopologicalGroup (sphere (0 : ℍ) 1)]
    (N : Subgroup (sphere (0 : ℍ) 1)) (hN : N.Normal) (hcl : IsClosed (N : Set (sphere (0 : ℍ) 1)))
    (hc : IsConnected (N : Set (sphere (0 : ℍ) 1))) : N = ⊥ ∨ N = ⊤ := by
  by_cases hx : ∀ x ∈ N, (x : ℍ).re = 1
  · refine Or.inl ((Subgroup.eq_bot_iff_forall N).2 fun x hxN => Subtype.ext ?_)
    have h1 : normSq (x : ℍ) = 1 := by simp [normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    rw [normSq_def', hx x hxN] at h1
    apply Quaternion.ext
    · simp [hx x hxN]
    all_goals
      simp only [Metric.unitSphere.coe_one, imI_one, imJ_one, imK_one]
      nlinarith [sq_nonneg (x : ℍ).imI, sq_nonneg (x : ℍ).imJ, sq_nonneg (x : ℍ).imK]
  push Not at hx
  obtain ⟨x, hxN, hx1⟩ := hx
  refine Or.inr ?_
  have hle : ∀ y : sphere (0 : ℍ) 1, (y : ℍ).re ≤ 1 := fun y => by
    have h1 : normSq (y : ℍ) = 1 := by simp [normSq_eq_norm_mul_self, norm_eq_of_mem_sphere]
    rw [normSq_def'] at h1
    nlinarith [sq_nonneg (y : ℍ).imI, sq_nonneg (y : ℍ).imJ, sq_nonneg (y : ℍ).imK,
      sq_nonneg ((y : ℍ).re - 1)]
  have hlt : (x : ℍ).re < 1 := lt_of_le_of_ne (hle x) hx1
  have hcont : Continuous fun y : sphere (0 : ℍ) 1 => (y : ℍ).re :=
    Quaternion.continuous_re.comp continuous_subtype_val
  have hint : Set.Icc (x : ℍ).re 1 ⊆ (fun y : sphere (0 : ℍ) 1 => (y : ℍ).re) '' N :=
    (hc.isPreconnected.image _ hcont.continuousOn).Icc_subset ⟨x, hxN, rfl⟩
      ⟨1, N.one_mem, by simp⟩
  have hsub : {y : sphere (0 : ℍ) 1 | (x : ℍ).re < (y : ℍ).re} ⊆ N := fun y hy => by
    obtain ⟨y', hy', he⟩ := hint ⟨le_of_lt hy, hle y⟩
    obtain ⟨g, rfl⟩ := exists_conj_eq he
    exact hN.conj_mem y' hy' g
  have ho : IsOpen (N : Set (sphere (0 : ℍ) 1)) :=
    N.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((isOpen_lt continuous_const hcont).mem_nhds (by simpa using hlt)) hsub)
  have : ConnectedSpace (sphere (0 : ℍ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_sphere (by
      rw [Quaternion.rank_eq_four]; norm_num) 0 zero_le_one)
  exact SetLike.coe_injective ((IsClopen.eq_univ ⟨hcl, ho⟩ ⟨1, N.one_mem⟩).trans
    Subgroup.coe_top.symm)

end Quaternion
