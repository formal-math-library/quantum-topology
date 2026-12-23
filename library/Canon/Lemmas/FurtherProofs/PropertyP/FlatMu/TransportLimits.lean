/-
Transport functions of connections which converge modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.TransportFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit

/-!
# Limits of transport functions

If connections converge modulo gauge transformations, then so do the values of transport functions,
up to unit quaternions which are the same for all functions.  So the values at nearby connections
and points are linearly independent if those of the limit are.

## Main results

* `FurtherProofs.PropertyP.ConvergesOn.eventually_norm_sub_le`: the values of transport functions.
* `FurtherProofs.PropertyP.ConvergesOn.eventually_linearIndependent`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {x₀ y : M} {B : ι → M → ℍ[ℝ]} {ν : Type*} {l : Filter ν} {A : ν → ι → M → ℍ[ℝ]}
  {x : ν → M} {κ : Type*} [Finite κ] {s : κ → (ι → M → ℍ[ℝ]) → M → ℍ[ℝ]}

/-- **The values of transport functions converge** up to unit quaternions which do not depend on the
function. -/
theorem ConvergesOn.eventually_norm_sub_le (h : ConvergesOn e q l A B univ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n))
    (hB : IsConnection I q B) (hs : ∀ k, IsTransportFunction e q x₀ (s k))
    (hx : Tendsto x l (𝓝 y)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in l, ∃ a b : ℍ[ℝ], ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      ∀ k, ‖s k (A n) (x n) - a * s k B y * b‖ ≤ ε := by
  have := Fintype.ofFinite κ
  choose m _ γ w hw hsw using hs
  -- the paths to the limit
  let J := {p : Σ k, m k // w p.1 p.2 y ≠ 0}
  set D : ℝ := ∑ k, ∑ i, |w k i y|
  have hD : 0 ≤ D := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  have h1 := h.eventually_norm_holonomy_sub_le he isOpen_univ ht.norm_eq_one hA hB
    (γ := fun p : J => γ p.1.1 p.1.2) hx (fun p => ⟨(hw p.1.1).tsupport_subset p.1.2
      (subset_tsupport _ p.2), fun _ _ => mem_univ _⟩) (ε := ε / (2 * (D + 1))) (by positivity)
  have h2 : ∀ᶠ n in l, ∀ k, ∑ i, |w k i (x n) - w k i y| ≤ ε / 2 := eventually_all.2 fun k => by
    have h3 : Tendsto (fun n => ∑ i, |w k i (x n) - w k i y|) l (𝓝 (∑ i, |w k i y - w k i y|)) :=
      tendsto_finsetSum _ fun i _ => ((((hw k).contMDiff i).continuous.continuousAt.tendsto.comp
        hx).sub_const _).abs
    exact h3.eventually_le_const (by simpa using half_pos hε)
  filter_upwards [h1, h2] with n ⟨a, b, ha, hb, h3⟩ h4
  refine ⟨a, b, ha, hb, fun k => ?_⟩
  rw [hsw k _ (hA n), hsw k _ hB, transportSum, transportSum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  have h5 : ∀ i, ‖w k i (x n) • (γ k i).holonomy q (A n) (x n) -
      a * w k i y • (γ k i).holonomy q B y * b‖ ≤
        |w k i (x n) - w k i y| + |w k i y| * (ε / (2 * (D + 1))) := fun i => by
    have h6 : w k i (x n) • (γ k i).holonomy q (A n) (x n) -
        a * w k i y • (γ k i).holonomy q B y * b =
          (w k i (x n) - w k i y) • (γ k i).holonomy q (A n) (x n) +
            w k i y • ((γ k i).holonomy q (A n) (x n) - a * (γ k i).holonomy q B y * b) := by
      rw [mul_smul_comm, smul_mul_assoc]
      module
    rw [h6]
    refine norm_add_le_of_le ?_ ?_
    · rw [norm_smul, PathSystem.norm_holonomy (ht.norm_eq_one _) fun i => (hA n i).2.1, mul_one,
        Real.norm_eq_abs]
    · rw [norm_smul, Real.norm_eq_abs]
      by_cases hk : w k i y = 0
      · simp [hk]
      · exact mul_le_mul_of_nonneg_left (h3 ⟨⟨k, i⟩, hk⟩) (abs_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => h5 i).trans ?_)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  have h6 : ∑ i, |w k i y| ≤ D := Finset.single_le_sum (f := fun k => ∑ i, |w k i y|)
    (fun k _ => Finset.sum_nonneg fun i _ => abs_nonneg _) (Finset.mem_univ k)
  have h7 : (∑ i, |w k i y|) * (ε / (2 * (D + 1))) ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_right (h6.trans (le_add_of_nonneg_right zero_le_one))
      (by positivity)).trans_eq ?_
    field_simp
  linarith [h4 k]

/-- **Linearly independent values** of transport functions at nearby connections. -/
theorem ConvergesOn.eventually_linearIndependent (h : ConvergesOn e q l A B univ)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n))
    (hB : IsConnection I q B) (hs : ∀ k, IsTransportFunction e q x₀ (s k))
    (hx : Tendsto x l (𝓝 y)) (hli : LinearIndependent ℝ fun k => s k B y) :
    ∀ᶠ n in l, LinearIndependent ℝ fun k => s k (A n) (x n) := by
  have := Fintype.ofFinite κ
  obtain ⟨ε, hε, hε'⟩ := Metric.mem_nhds_iff.1 (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  filter_upwards [h.eventually_norm_sub_le he ht hA hB hs hx (half_pos hε)]
    with n ⟨a, b, ha, hb, h1⟩
  have ha0 : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
  have hb0 : b ≠ 0 := norm_ne_zero_iff.1 (by simp [hb])
  have h2 : (fun k => a⁻¹ * s k (A n) (x n) * b⁻¹) ∈ {v : κ → ℍ[ℝ] | LinearIndependent ℝ v} := by
    refine hε' (mem_ball_iff_norm.2 (((pi_norm_le_iff_of_nonneg (half_pos hε).le).2
      fun k => ?_).trans_lt (half_lt_self hε)))
    have h3 : a⁻¹ * s k (A n) (x n) * b⁻¹ - s k B y =
        a⁻¹ * (s k (A n) (x n) - a * s k B y * b) * b⁻¹ := by
      simp only [mul_sub, sub_mul, mul_assoc, inv_mul_cancel_left₀ ha0, mul_inv_cancel₀ hb0,
        mul_one]
    rw [Pi.sub_apply, h3, norm_mul, norm_mul, norm_inv, norm_inv, ha, hb, inv_one, one_mul, mul_one]
    exact h1 k
  exact .of_comp (LinearMap.mulLeftRight ℝ (a⁻¹, b⁻¹)) h2

end FurtherProofs.PropertyP
