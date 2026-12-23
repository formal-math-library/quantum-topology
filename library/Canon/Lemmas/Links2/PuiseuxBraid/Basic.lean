import Canon.Lemmas.ConfigurationSpace.Covering
import Canon.Lemmas.Links2.ClosedGeometricBraid.Word
import Canon.Published2.Puiseux.Braid

/-!
# Existence and uniqueness of the braid of a system of Puiseux roots

* `Published2.Puiseux.RootSystem.exists_hasBraid`: the roots over a small circle are a closed braid,
  and its conjugacy class of braids does not depend on the circle. Its permutation is the inverse of
  the monodromy.
* `Published2.Puiseux.RootSystem.hasBraid_one`: roots that start at different points have the
  trivial braid.
* `Published2.Puiseux.RootSystem.HasBraid.iff_isConj`: the braids of the system are one conjugacy
  class.
-/

open Filter Topology Published2.ClosedGeometricBraid
open scoped unitInterval ContDiff

namespace Published2.Puiseux.RootSystem

variable {m : ℕ} (S : RootSystem m)

private theorem exists_radius : ∃ R > 0, ∀ t : ℂ, ‖t‖ < R →
    (∀ i, AnalyticAt ℂ (S.root i) t) ∧ (t ≠ 0 → Function.Injective fun i ↦ S.root i t) ∧
      ∀ i, S.root i (Complex.exp (2 * Real.pi / S.denominator * Complex.I) * t) =
        S.root (S.monodromy i) t := by
  have h1 : ∀ᶠ t in 𝓝 0, ∀ i, AnalyticAt ℂ (S.root i) t :=
    eventually_all.2 fun i ↦ (S.analyticAt_root i).eventually_analyticAt
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), t ≠ 0 → ∀ i j, i ≠ j → S.root i t ≠ S.root j t := by
    refine eventually_nhdsWithin_iff.1 (eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_)
    by_cases hij : i = j
    · exact .of_forall fun _ h ↦ absurd hij h
    · filter_upwards [S.eventually_ne hij] with t ht _ using ht
  obtain ⟨R, hR, h⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and (eventually_all.2 S.root_monodromy)))
  refine ⟨R, hR, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h (by rwa [dist_zero_right] : dist t 0 < R)
  exact ⟨h1, fun h0 i j hij ↦ by_contra fun hne ↦ h2 h0 i j hne hij, h3⟩

/-- The strands over the circle `|x| = r ^ N`. -/
private noncomputable def strand (r : ℝ) (i : Fin m) (θ : ℝ) : ℂ :=
  S.root i (r * Complex.exp (θ / S.denominator * Complex.I))

private theorem norm_mul_exp (r θ : ℝ) : ‖(r * Complex.exp (θ / S.denominator * Complex.I) : ℂ)‖ = |r| := by
  have h := Complex.norm_exp_ofReal_mul_I (θ / S.denominator)
  push_cast at h
  rw [norm_mul, h, mul_one, Complex.norm_real, Real.norm_eq_abs]

variable {S} in
private theorem strand_injective {R : ℝ}
    (hR : ∀ t : ℂ, ‖t‖ < R → t ≠ 0 → Function.Injective fun i ↦ S.root i t) {r : ℝ} (h0 : 0 < r) (hr : r < R) (θ : ℝ) : Function.Injective fun i ↦ S.strand r i θ :=
  hR _ (by rwa [norm_mul_exp, abs_of_pos h0]) (norm_pos_iff.1 (by rwa [norm_mul_exp, abs_of_pos h0]))

variable {S} in
private theorem strand_add_two_pi {R : ℝ} (hR : ∀ t : ℂ, ‖t‖ < R → ∀ i, S.root i (Complex.exp
      (2 * Real.pi / S.denominator * Complex.I) * t) = S.root (S.monodromy i) t)
    {r : ℝ} (h0 : 0 ≤ r) (hr : r < R) (i : Fin m) (θ : ℝ) :
    S.strand r i (θ + 2 * Real.pi) = S.strand r (S.monodromy i) θ := by
  rw [strand, strand, ← hR _ (by rwa [norm_mul_exp, abs_of_nonneg h0]), mul_left_comm, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The roots have a braid, and its permutation is the inverse of the monodromy, up to conjugacy. -/
theorem exists_hasBraid : ∃ β, S.HasBraid β ∧ IsConj S.monodromy (Braid.BraidGroup.toPerm m β)⁻¹ := by
  obtain ⟨R, hR, h⟩ := S.exists_radius
  have hi := fun r => strand_injective (S := S) (R := R) (fun t ht ↦ (h t ht).2.1) (r := r)
  have hp := fun r => strand_add_two_pi (S := S) (R := R) (fun t ht ↦ (h t ht).2.2) (r := r)
  let B : Published3.ClosedBraid m :=
    { perm := S.monodromy
      strand := S.strand (R / 2)
      contDiff_strand i := contDiff_iff_contDiffAt.2 fun θ ↦ by
        refine ContDiffAt.comp (g := S.root i) θ (((h _ ?_).1 i).contDiffAt.restrict_scalars ℝ)
          (contDiff_const.mul ((Complex.ofRealCLM.contDiff.div_const _).mul contDiff_const).cexp).contDiffAt
        exact (S.norm_mul_exp (R / 2) θ).trans_lt (by rw [abs_of_pos (half_pos hR)]; exact half_lt_self hR)
      injective_strand := hi _ (half_pos hR) (half_lt_self hR)
      strand_add_two_pi := hp _ (half_pos hR).le (half_lt_self hR) }
  obtain ⟨f, w, hf, -, hw⟩ := exists_word B
  refine ⟨Braid.BraidGroup.mk m (FreeGroup.mk w), ?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    have hu (u : I) : 0 < (1 - (u : ℝ)) * (R / 2) + u * r ∧ (1 - (u : ℝ)) * (R / 2) + u * r < R :=
      convex_Ioo 0 R ⟨half_pos hR, half_lt_self hR⟩ hr (sub_nonneg.2 u.2.2) u.2.1 (sub_add_cancel _ _)
    have key := Represents.of_deformation (π := S.monodromy) (β := Braid.BraidGroup.mk m (FreeGroup.mk w))
      (Y := fun u i θ ↦ S.strand ((1 - (u : ℝ)) * (R / 2) + u * r) i θ) (fun i ↦ ?_)
      (fun u ↦ hi _ (hu u).1 (hu u).2) (fun u ↦ hp _ (hu u).1.le (hu u).2) (by simpa using hw)
    · simpa using! key
    · have hc : ContinuousOn (S.root i) (Metric.ball 0 R) := fun t ht ↦
        ((h t (by simpa using ht)).1 i).continuousAt.continuousWithinAt
      refine hc.comp_continuous (by fun_prop) fun p ↦ ?_
      rw [mem_ball_zero_iff, norm_mul_exp, abs_of_pos (hu p.1).1]
      exact (hu p.1).2
  · rw [← Braid.strandPerm_eq_toPerm_inv, ← hf]
    exact isConj_iff.2 ⟨f, rfl⟩

variable {S} in
/-- Roots that start at different points have the trivial braid. -/
theorem hasBraid_one (h : Function.Injective fun i ↦ S.root i 0) : S.HasBraid 1 := by
  obtain ⟨R, hR, hS⟩ := S.exists_radius
  have hi (t : ℂ) (ht : ‖t‖ < R) : Function.Injective fun i ↦ S.root i t := by
    rcases eq_or_ne t 0 with rfl | h0
    exacts [h, (hS t ht).2.1 h0]
  have hσ (i : Fin m) : S.monodromy i = i := h (by simpa using ((hS 0 (by simpa using hR)).2.2 i).symm)
  have h0 : Represents (fun i _ ↦ S.root i 0) 1 := by
    obtain ⟨e, he, -⟩ := exists_isHalfTwistIso m
    have := UnorderedConfigurationSpace.pathConnectedSpace_complex m
    refine ⟨e, ContinuousMap.const _ (UnorderedConfigurationSpace.mk ⟨_, h⟩), he, ?_, fun θ ↦ ⟨h, rfl⟩⟩
    rw [map_one]
    exact (FundamentalGroup.representsLoop_const_iff _).2 ⟨PathConnectedSpace.joined _ _, rfl⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hu (u : I) (θ : ℝ) : ‖((u * r : ℝ) * Complex.exp (θ / S.denominator * Complex.I) : ℂ)‖ < R := by
    rw [norm_mul_exp, abs_of_nonneg (mul_nonneg u.2.1 hr.1.le)]
    exact (mul_le_of_le_one_left hr.1.le u.2.2).trans_lt hr.2
  have key := Represents.of_deformation (π := 1) (β := 1)
    (Y := fun u i θ ↦ S.strand (u * r) i θ) (fun i ↦ ?_)
    (fun u θ ↦ hi _ (hu u θ)) (fun u i θ ↦ ?_) (by simpa [strand] using! h0)
  · simpa using! key
  · have hc : ContinuousOn (S.root i) (Metric.ball 0 R) := fun t ht ↦
      ((hS t (by simpa using ht)).1 i).continuousAt.continuousWithinAt
    exact hc.comp_continuous (by fun_prop) fun p ↦ mem_ball_zero_iff.2 (hu p.1 p.2)
  · have hlt : u * r < R := (mul_le_of_le_one_left hr.1.le u.2.2).trans_lt hr.2
    rw [strand_add_two_pi (fun t ht ↦ (hS t ht).2.2) (mul_nonneg u.2.1 hr.1.le) hlt, hσ]
    rfl

variable {S} in
/-- The braids of a system of roots are one conjugacy class. -/
theorem HasBraid.iff_isConj {β β' : Braid.BraidGroup m} (h : S.HasBraid β) :
    S.HasBraid β' ↔ IsConj β β' := by
  refine ⟨fun h' ↦ ?_, fun h' ↦ h.mono fun r hr ↦ hr.iff_isConj.2 h'⟩
  obtain ⟨r, h1, h2⟩ := (h.and h').exists
  exact h1.iff_isConj.1 h2

end Published2.Puiseux.RootSystem
