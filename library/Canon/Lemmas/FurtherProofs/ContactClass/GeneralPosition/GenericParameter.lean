/-
For most values of a parameter the zeros of a function of one variable are simple.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Generic values of a parameter

A family of functions of one variable has only simple zeros for most values of the parameter, if
the parameter moves the double zeros: the exceptional values have dimension at most one half.

## Main definitions

* `ContactClass.IsThinAt`: near a point few values of the parameter occur in a set.

## Main results

* `ContactClass.isThinAt_double_zeros`: few values of the parameter have double zeros.
* `ContactClass.frequently_forall_notMem`: over a compact set most values avoid a thin set.
-/

open Set Function Filter Metric Module
open scoped ContDiff Topology ENNReal NNReal

namespace ContactClass

variable {B B' : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- Near the point `p` the first coordinates of the set have dimension at most one half. -/
def IsThinAt (B : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∃ U ∈ 𝓝 p, dimH (Prod.fst '' (B ∩ U)) ≤ 1 / 2

/-- Parts of thin sets are thin. -/
theorem IsThinAt.mono (h : IsThinAt B p) (hB : ∀ᶠ x in 𝓝 p, x ∈ B' → x ∈ B) : IsThinAt B' p := by
  obtain ⟨U, hU, h⟩ := h
  refine ⟨_, inter_mem hB hU, (dimH_mono (image_mono ?_)).trans h⟩
  exact fun x hx => ⟨hx.2.1 hx.1, hx.2.2⟩

/-- The union of two thin sets is thin. -/
theorem IsThinAt.union (h : IsThinAt B p) (h' : IsThinAt B' p) : IsThinAt (B ∪ B') p := by
  obtain ⟨U, hU, h⟩ := h
  obtain ⟨U', hU', h'⟩ := h'
  refine ⟨_, inter_mem hU hU', (dimH_mono ?_).trans ((dimH_union _ _).le.trans (max_le h h'))⟩
  rw [← image_union]
  exact image_mono fun x hx => hx.1.imp (fun h => ⟨h, hx.2.1⟩) fun h => ⟨h, hx.2.2⟩

/-- Isolated points are thin. -/
theorem isThinAt_of_eventually_notMem (h : ∀ᶠ x in 𝓝[≠] p, x ∉ B) : IsThinAt B p :=
  ⟨_, eventually_nhdsWithin_iff.1 h, (dimH_mono (image_mono fun x hx => show x ∈ ({p} : Set _) from
    not_not.1 fun h => hx.2 h hx.1)).trans (by simp)⟩

/-- **Simple zeros.**  If the parameter moves the double zeros of a family of functions, then near
each point only few values of the parameter have double zeros. -/
theorem isThinAt_double_zeros (hg : ContDiffAt ℝ 2 g p)
    (h : g p = 0 → fderiv ℝ g p (0, 1) = 0 → fderiv ℝ g p (1, 0) ≠ 0) :
    IsThinAt {x | g x = 0 ∧ fderiv ℝ g x (0, 1) = 0} p := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) p := hg.fderiv_right (by norm_num)
  have hc : ∀ v, ContinuousAt (fun x => fderiv ℝ g x v) p := fun v =>
    hd.continuousAt.clm_apply continuousAt_const
  by_cases h0 : g p = 0 ∧ fderiv ℝ g p (0, 1) = 0
  swap
  · refine isThinAt_of_eventually_notMem (eventually_nhdsWithin_of_eventually_nhds ?_)
    rw [not_and_or] at h0
    rcases h0 with h0 | h0
    · filter_upwards [hg.continuousAt.eventually_ne h0] with x hx h1 using hx h1.1
    · filter_upwards [(hc _).eventually_ne h0] with x hx h1 using hx h1.2
  set c := |fderiv ℝ g p (1, 0)| with hcdef
  have hc0 : 0 < c := abs_pos.2 (h h0.1 h0.2)
  obtain ⟨K, V, hV, hK⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hV (inter_mem
    ((hg.eventually (by simp)).mono fun x hx => hx.differentiableAt (by norm_num))
    ((hc (1, 0)).abs.eventually_const_lt (show c / 2 < |fderiv ℝ g p (1, 0)| by linarith))))
  set ρ := min r (c / (16 * (K + 1))) with hρdef
  have hK0 : (0 : ℝ) ≤ K := K.coe_nonneg
  have hK1 : (0 : ℝ) < K + 1 := by positivity
  have hρ : 0 < ρ := lt_min hr (by positivity)
  have hsub : ball p ρ ⊆ ball p r := ball_subset_ball (min_le_left _ _)
  set A := {x ∈ ball p ρ | g x = 0 ∧ fderiv ℝ g x (0, 1) = 0} with hA
  have key : ∀ x ∈ A, ∀ y ∈ A, |y.1 - x.1| ≤ 4 * K / c * |y.2 - x.2| ^ 2 := fun x hx y hy => by
    have hseg : segment ℝ x y ⊆ ball p r := (convex_ball p r).segment_subset (hsub hx.1) (hsub hy.1)
    have h1 := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' (φ := fderiv ℝ g x)
      (C := K * ‖y - x‖) (fun z hz => (hball (hseg hz)).2.1) (fun z hz => ?_)
      (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    swap
    · refine (hK.norm_sub_le (hball (hseg hz)).1 (hball (hseg (left_mem_segment ℝ x y))).1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ hK0
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
      rw [show a • x + b • y - x = b • (y - x) by
        rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel, norm_smul,
        Real.norm_of_nonneg hb]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have h2 : fderiv ℝ g x (y - x) = (y.1 - x.1) * fderiv ℝ g x (1, 0) := by
      rw [show y - x = (y.1 - x.1) • ((1, 0) : ℝ × ℝ) + (y.2 - x.2) • ((0, 1) : ℝ × ℝ) by
        ext <;> simp, map_add, map_smul, map_smul, hx.2.2]
      simp
    rw [hx.2.1, hy.2.1, h2, sub_zero, zero_sub, norm_neg, Real.norm_eq_abs, abs_mul] at h1
    have h3 : c / 2 < |fderiv ℝ g x (1, 0)| := (hball (hsub hx.1)).2.2
    have h4 : ‖y - x‖ * ‖y - x‖ ≤ |y.1 - x.1| * |y.1 - x.1| + |y.2 - x.2| * |y.2 - x.2| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
      rcases max_choice |y.1 - x.1| |y.2 - x.2| with e | e <;> rw [e] <;>
        nlinarith [abs_nonneg (y.1 - x.1), abs_nonneg (y.2 - x.2)]
    have h5 : |y.1 - x.1| ≤ 2 * (c / (16 * (K + 1))) := by
      have h6 := (norm_fst_le (y - x)).trans_lt ((dist_eq_norm y x).symm.trans_lt
        ((dist_triangle_right y x p).trans_lt (add_lt_add hy.1 hx.1)))
      have h7 := min_le_right r (c / (16 * (K + 1)))
      rw [Real.norm_eq_abs] at h6
      exact h6.le.trans (by linarith)
    have h8 : K * |y.1 - x.1| ≤ c / 8 := by
      have h9 : (K : ℝ) * (2 * (c / (16 * (K + 1)))) ≤ c / 8 := by
        rw [show (K : ℝ) * (2 * (c / (16 * (K + 1)))) = K / (K + 1) * (c / 8) by field_simp; ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hK1).2 (by linarith))
      exact (mul_le_mul_of_nonneg_left h5 hK0).trans h9
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0]
    have h10 := abs_nonneg (y.1 - x.1)
    linarith [mul_le_mul_of_nonneg_right h8 h10, mul_le_mul_of_nonneg_left h4 hK0,
      mul_le_mul_of_nonneg_left h3.le h10, mul_nonneg hK0 (sq_nonneg |y.2 - x.2|)]
  refine ⟨ball p ρ, ball_mem_nhds p hρ, ?_⟩
  let σ : ℝ → ℝ := fun u => (invFunOn Prod.snd A u).1
  have hσ : ∀ x ∈ A, σ x.2 = x.1 := fun x hx => by
    have h1 := key x hx _ (invFunOn_mem (f := Prod.snd) ⟨x, hx, rfl⟩)
    rw [invFunOn_eq (f := Prod.snd) ⟨x, hx, rfl⟩, sub_self, abs_zero, zero_pow two_ne_zero,
      mul_zero] at h1
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h1)
  have himage : Prod.fst '' ({x | g x = 0 ∧ fderiv ℝ g x (0, 1) = 0} ∩ ball p ρ) =
      σ '' (Prod.snd '' A) := by
    rw [image_image, inter_comm]
    exact image_congr fun x hx => (hσ x hx).symm
  have hH : HolderOnWith (Real.toNNReal (4 * K / c)) 2 σ (Prod.snd '' A) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hσ x hx, hσ y hy, edist_comm x.1, edist_comm x.2, edist_dist, edist_dist, Real.dist_eq,
      Real.dist_eq, NNReal.coe_ofNat, ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact (ENNReal.ofReal_le_ofReal (key x hx y hy)).trans_eq (ENNReal.ofReal_mul (by positivity))
  rw [himage]
  refine (hH.dimH_image_le two_pos).trans (ENNReal.div_le_div_right ?_ _)
  exact (dimH_mono (subset_univ _)).trans Real.dimH_univ.le

/-- The first two derivatives in the direction of the second variable. -/
theorem eventually_deriv_eq (hg : ContDiffAt ℝ 2 g p) :
    ∀ᶠ x in 𝓝 p, deriv (fun u => g (x.1, u)) x.2 = fderiv ℝ g x (0, 1) ∧
      deriv (deriv fun u => g (x.1, u)) x.2 = fderiv ℝ (fun y => fderiv ℝ g y (0, 1)) x (0, 1) := by
  have h1 : ∀ {f : ℝ × ℝ → ℝ} {x : ℝ × ℝ}, DifferentiableAt ℝ f x →
      deriv (fun u => f (x.1, u)) x.2 = fderiv ℝ f x (0, 1) := fun {f x} hf =>
    (hf.hasFDerivAt.comp (f := fun u => (x.1, u)) x.2
      (hasFDerivAt_prodMk_right x.1 x.2)).hasDerivAt.deriv
  filter_upwards [(hg.eventually (by simp)).eventually_nhds] with x hx
  refine ⟨h1 (hx.self_of_nhds.differentiableAt (by simp)), ?_⟩
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ g) x := hx.self_of_nhds.fderiv_right (by norm_num)
  rw [← h1 ((h2.differentiableAt (by simp)).clm_apply (differentiableAt_const _))]
  refine EventuallyEq.deriv_eq ?_
  filter_upwards [(by fun_prop : ContinuousAt (fun u => (x.1, u)) x.2).eventually hx] with u hu
  exact h1 (hu.differentiableAt (by simp))

/-- Near a point that is not critical there are no critical points. -/
theorem eventually_deriv_ne_zero (hg : ContDiffAt ℝ 2 g p)
    (h : deriv (fun u => g (p.1, u)) p.2 ≠ 0) :
    ∀ᶠ x in 𝓝 p, deriv (fun u => g (x.1, u)) x.2 ≠ 0 := by
  have h1 := eventually_deriv_eq hg
  have h2 : ContinuousAt (fun x => fderiv ℝ g x (0, 1)) p :=
    (hg.fderiv_right (m := 1) (by norm_num)).continuousAt.clm_apply continuousAt_const
  filter_upwards [h1, h2.eventually_ne (h1.self_of_nhds.1 ▸ h)] with x hx hx'
  exact hx.1.trans_ne hx'

/-- If the parameter moves a zero, then a given point is not a zero for small values of the
parameter. -/
theorem eventually_fst_ne_zero {t : ℝ} (hg : DifferentiableAt ℝ g (0, t))
    (h : g (0, t) = 0 → fderiv ℝ g (0, t) (1, 0) ≠ 0) : ∀ᶠ s in 𝓝[≠] (0 : ℝ), g (s, t) ≠ 0 := by
  have h1 := (hg.hasFDerivAt.comp (0 : ℝ) (hasFDerivAt_prodMk_left (0 : ℝ) t)).hasDerivAt
  by_cases h0 : g (0, t) = 0
  · exact HasDerivAt.eventually_ne h1 (h h0)
  · exact eventually_nhdsWithin_of_eventually_nhds (h1.continuousAt.eventually_ne h0)

/-- **Simple critical points.**  If the parameter moves the critical points of a family of
functions, then for most values of the parameter they are simple, and a given point is not
critical. -/
theorem isThinAt_double_critical {t : ℝ} (hg : ContDiffAt ℝ ∞ g (0, t))
    (h : fderiv ℝ g (0, t) (0, 1) = 0 → fderiv ℝ (fun x => fderiv ℝ g x (0, 1)) (0, t) (1, 0) ≠ 0) :
    IsThinAt {x | deriv (fun u => g (x.1, u)) x.2 = 0 ∧ deriv (deriv fun u => g (x.1, u)) x.2 = 0}
      (0, t) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℝ), deriv (fun u => g (s, u)) t ≠ 0 := by
  have hd : ContDiffAt ℝ ∞ (fun x => fderiv ℝ g x (0, 1)) (0, t) :=
    (hg.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiffAt_const
  have hev := eventually_deriv_eq (contDiffAt_infty.1 hg 2)
  refine ⟨(isThinAt_double_zeros (contDiffAt_infty.1 hd 2) fun h0 _ => h h0).mono ?_, ?_⟩
  · filter_upwards [hev] with x hx h0 using ⟨hx.1 ▸ h0.1, hx.2 ▸ h0.2⟩
  · filter_upwards [eventually_fst_ne_zero (hd.differentiableAt (by simp)) h,
      eventually_nhdsWithin_of_eventually_nhds
        ((by fun_prop : ContinuousAt (fun s : ℝ => (s, t)) 0).eventually hev)] with s hs hs' using
      hs'.1.trans_ne hs

/-- On a compact set there are finitely many critical points if all are simple. -/
theorem finite_deriv_eq_zero {f : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hf : ∀ t ∈ K, ContDiffAt ℝ 2 f t) (h : ∀ t ∈ K, deriv f t = 0 → deriv (deriv f) t ≠ 0) :
    {t ∈ K | deriv f t = 0}.Finite := by
  by_contra hinf
  obtain ⟨t, ht, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK (sep_subset _ _)
  refine accPt_iff_frequently_nhdsNE.1 hacc ?_
  have hd : ContDiffAt ℝ 1 (fun x => fderiv ℝ f x 1) t :=
    ((hf t ht).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  simp only [fderiv_apply_one_eq_deriv] at hd
  suffices h1 : ∀ᶠ u in 𝓝[≠] t, deriv f u ≠ 0 from h1.mono fun u hu hu' => hu hu'.2
  by_cases h0 : deriv f t = 0
  · exact (hd.differentiableAt (by simp)).hasDerivAt.eventually_ne (h t ht h0)
  · exact eventually_nhdsWithin_of_eventually_nhds (hd.continuousAt.eventually_ne h0)

/-- Over a compact set most values of the parameter avoid finitely many sets that are thin near each
point. -/
theorem frequently_forall_notMem {κ : Type*} [Finite κ] {B : κ → Set (ℝ × ℝ)} {K : Set ℝ}
    (hK : IsCompact K) (h : ∀ k, ∀ t ∈ K, IsThinAt (B k) (0, t)) :
    ∃ᶠ s in 𝓝[≠] (0 : ℝ), ∀ k, ∀ t ∈ K, (s, t) ∉ B k := by
  have hS : ∀ k, ∃ S : Set ℝ, dimH S ≤ 1 / 2 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, (s, t) ∈ B k → s ∈ S := fun k => by
    refine hK.induction_on (p := fun K => ∃ S : Set ℝ, dimH S ≤ 1 / 2 ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ t ∈ K, (s, t) ∈ B k → s ∈ S) ⟨∅, by simp, by simp⟩ ?_ ?_ ?_
    · rintro K K' hKK ⟨S, hS, hSB⟩
      exact ⟨S, hS, hSB.mono fun s hs t ht => hs t (hKK ht)⟩
    · rintro K K' ⟨S, hS, hSB⟩ ⟨S', hS', hSB'⟩
      refine ⟨S ∪ S', (dimH_union S S').le.trans (max_le hS hS'), ?_⟩
      filter_upwards [hSB, hSB'] with s hs hs' t ht hB
      exact ht.imp (fun ht => hs t ht hB) fun ht => hs' t ht hB
    · intro t ht
      obtain ⟨U, hU, hUB⟩ := h k t ht
      obtain ⟨V, hV, V', hV', hVV⟩ := mem_nhds_prod_iff.1 hU
      exact ⟨V', mem_nhdsWithin_of_mem_nhds hV', _, hUB, eventually_of_mem hV fun s hs u hu hB =>
        ⟨_, ⟨hB, hVV ⟨hs, hu⟩⟩, rfl⟩⟩
  choose S hS hSB using hS
  have hd : Dense ((⋃ k, S k) ∪ {0})ᶜ := dense_compl_of_dimH_lt_finrank (by
    rw [dimH_union, dimH_singleton, dimH_iUnion, finrank_self]
    exact (max_le (iSup_le hS) (by simp)).trans_lt (by norm_num))
  have hf : ∃ᶠ s in 𝓝 (0 : ℝ), s ∉ (⋃ k, S k) ∪ {0} := mem_closure_iff_frequently.1 (hd 0)
  rw [frequently_nhdsWithin_iff]
  exact (hf.and_eventually (eventually_all.2 hSB)).mono fun s hs =>
    ⟨fun k t ht hB => hs.1 (Or.inl (mem_iUnion.2 ⟨k, hs.2 k t ht hB⟩)), fun h0 => hs.1 (Or.inr h0)⟩

end ContactClass
