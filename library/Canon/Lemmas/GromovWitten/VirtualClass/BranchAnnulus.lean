/-
Stable maps without branch points on a circle.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPolynomial
import Canon.Lemmas.GromovWitten.VirtualClass.BranchRegion
import Canon.Lemmas.GromovWitten.VirtualClass.VertexCompact

/-!
# Stable maps without branch points on a circle

The stable maps that are unramified over a compact part of the plane are an open set.  A compact set
of maps that are unramified over the circle `|z| = 1` is so over a ring.  The vectors of a vertex
chart with branch points in a closed disc are compact.

## Main results

* `GromovWitten.FixedMaps.StableMap.Moduli.isOpen_setOf_forall_notMem_branchPoints`
* `GromovWitten.FixedMaps.StableMap.Moduli.exists_ring_of_isCompact`
* `GromovWitten.VertexChart.isCompact_setOf_norm_branch_le`
-/

open Filter Metric OnePoint Polynomial Set Topology

noncomputable section

namespace GromovWitten

namespace FixedMaps.StableMap.Moduli

variable {g d : ℕ}

/-- **The maps that are unramified over a compact part of the plane** are an open set. -/
theorem isOpen_setOf_forall_notMem_branchPoints (hd : 0 < d) {A : Set ℂ} (hA : IsCompact A) :
    IsOpen {m : Moduli g 0 d | ∀ z ∈ A, (z : OnePoint ℂ) ∉ m.branchPoints} := by
  have hr : 2 * g + 2 * d - 2 + 2 = 2 * g + 2 * d := by omega
  refine isOpen_of_coeffs hd hr (S := {a | ∀ z ∈ A, ∑ j, a.1 j * z ^ (j : ℕ) ≠ 0}) ?_
    (fun s b hb z hz => ?_) fun m hm => forall₂_congr fun z _ => not_congr ?_
  · refine isOpen_iff_eventually.2 fun a ha => hA.eventually_forall_of_forall_eventually fun z hz =>
      ContinuousAt.eventually_ne (Continuous.continuousAt ?_) (ha z hz)
    exact continuous_finsetSum _ fun j _ => (((continuous_apply j).comp continuous_subtype_val).comp
      continuous_fst).mul (continuous_snd.pow _)
  · simpa [NonzeroForm.smul_val, Units.smul_def, mul_assoc, ← Finset.mul_sum] using hb z hz
  · rw [coe_mem_iff_eval, eval_eq_sum_range' (Nat.lt_succ_of_le
      ((natDegree_rootPolynomial_le _).trans_eq hm)), Finset.sum_range]
    rfl

/-- A compact set of maps that are unramified over the circle `|z| = 1` is so **over a ring**. -/
theorem exists_ring_of_isCompact (hd : 0 < d) {K : Set (Moduli g 0 d)} (hK : IsCompact K)
    (h : ∀ m ∈ K, ∀ z : ℂ, ‖z‖ = 1 → (z : OnePoint ℂ) ∉ m.branchPoints) :
    ∃ r < 1, ∀ m ∈ K, ∀ z : ℂ, (z : OnePoint ℂ) ∈ m.branchPoints → ‖z‖ < r ∨ ‖z⁻¹‖ < r := by
  let U (r : Ioo (0 : ℝ) 1) : Set (Moduli g 0 d) :=
    {m | ∀ z ∈ closedBall (0 : ℂ) r⁻¹ \ ball 0 r, (z : OnePoint ℂ) ∉ m.branchPoints}
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num⟩⟩
  have hcov : K ⊆ ⋃ r, U r := fun m hm => by
    have h1 : ∀ b ∈ {b | b ∈ m.branchPoints}, ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ z : ℂ, z = b →
        z ∉ closedBall (0 : ℂ) r⁻¹ \ ball 0 r := fun b hb => by
      induction b using OnePoint.rec with
      | infty => exact .of_forall fun r z hz => (OnePoint.coe_ne_infty z hz).elim
      | coe w =>
        rcases lt_or_gt_of_ne fun hw => h m hm w hw hb with hw | hw
        · filter_upwards [Ioo_mem_nhdsLT hw] with r hr z hz hz'
          obtain rfl := OnePoint.coe_injective hz
          exact hz'.2 (mem_ball_zero_iff.2 hr.1)
        · filter_upwards [Ioo_mem_nhdsLT (inv_lt_one_of_one_lt₀ hw)] with r hr z hz hz'
          obtain rfl := OnePoint.coe_injective hz
          have h0 := one_pos.trans hw
          exact (mem_closedBall_zero_iff.1 hz'.1).not_gt
            ((inv_lt_comm₀ ((inv_pos.2 h0).trans hr.1) h0).2 hr.1)
    obtain ⟨r, hr, hr'⟩ := (((eventually_all_finite m.branchPoints.finite_toSet).2 h1).and
      (Ioo_mem_nhdsLT one_pos)).exists
    exact mem_iUnion.2 ⟨⟨r, hr'⟩, fun z hz hz' => hr z hz' z rfl hz⟩
  obtain ⟨r, hr⟩ := hK.elim_directed_cover U (fun r => isOpen_setOf_forall_notMem_branchPoints hd
    ((isCompact_closedBall _ _).diff isOpen_ball)) hcov
    (directed_of_isDirected_le fun r s hrs m hm z hz => hm z (sdiff_subset_sdiff
      (closedBall_subset_closedBall (inv_anti₀ r.2.1 hrs)) (ball_subset_ball hrs) hz))
  refine ⟨r, r.2.2, fun m hm z hz => ?_⟩
  by_contra! hz'
  refine hr hm z ⟨mem_closedBall_zero_iff.2 ?_, fun h => ?_⟩ hz
  · have h0 : 0 < ‖z‖ := r.2.1.trans_le hz'.1
    rw [norm_inv] at hz'
    exact (le_inv_comm₀ r.2.1 h0).1 hz'.2
  · exact hz'.1.not_gt (mem_ball_zero_iff.1 h)

end FixedMaps.StableMap.Moduli

namespace VertexChart

variable {g n m r : ℕ} (X : VertexChart g n m r)

/-- **The vectors with branch points in a closed disc** are compact. -/
theorem isCompact_setOf_norm_branch_le (hm : 0 < m) (R : ℝ) :
    IsCompact {x ∈ X.zeros | ∀ b ∈ X.branch x, ‖b‖ ≤ R} := by
  obtain ⟨K, -, hK, h⟩ := X.exists_isCompact hm R
  refine hK.of_isClosed_subset ?_ fun x hx => h x hx.1 hx.2
  have hc (z : ℂ) : ContinuousOn (fun x => ((X.branch x).map fun b => z - b).prod) X.zeros := by
    refine ContinuousOn.congr (f := fun x => ∑ l ∈ Finset.range (r + 1),
      rootCoeff (X.branch x) l * z ^ (r - l)) (continuousOn_finsetSum _ fun l _ => ContinuousOn.mul
        (fun x hx => tendsto_rootCoeff fun l _ _ => X.continuousOn_powerSum l x hx)
          continuousOn_const) fun x hx => ?_
    have h1 := congrArg (eval z) (prod_X_sub_C_eq_sum_rootCoeff (X.branch x))
    rw [X.card_branch x hx] at h1
    simpa [eval_multiset_prod, eval_finsetSum] using h1
  have h1 : {x ∈ X.zeros | ∀ b ∈ X.branch x, ‖b‖ ≤ R} = ⋂ z : {z : ℂ // R < ‖z‖},
      {x ∈ X.zeros | (‖z.1‖ - R) ^ r ≤ ‖((X.branch x).map fun b => z.1 - b).prod‖} := by
    ext x
    rw [mem_iInter]
    refine ⟨fun hx z => ⟨hx.1, ?_⟩, fun hx => ⟨(hx ⟨(|R| + 1 : ℝ), ?_⟩).1, fun b hb => ?_⟩⟩
    · calc (‖z.1‖ - R) ^ r = ((X.branch x).map fun _ => ‖z.1‖ - R).prod := by
            rw [Multiset.map_const', Multiset.prod_replicate, X.card_branch x hx.1]
        _ ≤ ((X.branch x).map fun b => ‖z.1 - b‖).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => (sub_pos.2 z.2).le) fun b hb =>
            (sub_le_sub_left (hx.2 b hb) _).trans (norm_sub_norm_le _ _)
        _ = _ := ((map_multiset_prod (normHom (α := ℂ)) _).trans (by simp)).symm
    · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact (le_abs_self R).trans_lt (lt_add_one _)
    · by_contra! hR
      have h2 := (hx ⟨b, hR⟩).2
      rw [Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨b, hb, sub_self b⟩), norm_zero] at h2
      exact h2.not_gt (pow_pos (sub_pos.2 hR) r)
  rw [h1]
  exact isClosed_iInter fun z =>
    (hc z).norm.preimage_isClosed_of_isClosed (X.isClosed_zeros hm) isClosed_Ici

end VertexChart

end GromovWitten
