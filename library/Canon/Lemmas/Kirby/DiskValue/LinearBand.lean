/-
Bands that are linear across near some times.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Linear bands

A periodic band `a (t, u)`, `0 ≤ u ≤ 1`, that is linear in `u` near some times is changed outside
`0 ≤ u ≤ 1` so that it is linear for all `u` near these times.

## Main results

* `Kirby.DiskValue.exists_periodic_bump`: periodic bump functions.
* `Kirby.DiskValue.exists_linear_band`: the statement above.
-/

open Function Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace Kirby.DiskValue

/-- **Periodic bump functions**: a smooth function of the period `T` which is one near one closed
periodic set and vanishes on another. -/
theorem exists_periodic_bump {T : ℝ} (hT : 0 < T) {S F : Set ℝ} (hS : IsClosed S)
    (hF : IsClosed F) (hST : Periodic (· ∈ S) T) (hFT : Periodic (· ∈ F) T) (h : Disjoint S F) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ Periodic χ T ∧ (∀ t ∈ S, ∀ᶠ s in 𝓝 t, χ s = 1) ∧
      ∀ t ∈ F, χ t = 0 := by
  let e (t : ℝ) : ℂ := Complex.exp ((2 * Real.pi / T * t : ℝ) * Complex.I)
  have he : ContDiff ℝ ∞ e :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
  have heT : Periodic e T := fun t => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
    have h : 2 * Real.pi / T * (t + T) = 2 * Real.pi / T * t + 2 * Real.pi := by field_simp
    rw [h]
    push_cast
    ring
  have heq {s t : ℝ} (h : e s = e t) : ∃ n : ℤ, s = t + n * T := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
    refine ⟨n, ?_⟩
    have h1 : 2 * Real.pi / T * s = 2 * Real.pi / T * t + n * (2 * Real.pi) := by
      have h2 := congrArg Complex.im hn
      simpa using h2
    field_simp at h1
    linarith
  have hcl {A : Set ℝ} (hA : IsClosed A) (hAT : Periodic (· ∈ A) T) : IsClosed (e '' A) := by
    have h1 : e '' A = e '' (A ∩ Icc 0 T) := by
      refine (image_mono inter_subset_left).antisymm' ?_
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, h2⟩ := heT.exists_mem_Ico₀ hT t
      obtain ⟨n, rfl⟩ := heq h2
      refine ⟨s, ⟨?_, Ico_subset_Icc_self hs⟩, h2.symm⟩
      exact (hAT.int_mul n s).mp ht
    rw [h1]
    exact ((isCompact_Icc.inter_left hA).image he.continuous).isClosed
  have hd : Disjoint (e '' F) (e '' S) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h1⟩
    obtain ⟨n, rfl⟩ := heq h1
    exact disjoint_left.1 h ((hST.int_mul n s).mp ht) hs
  obtain ⟨f, hf0, hf1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    (hcl hF hFT) (hcl hS hST) hd
  refine ⟨f ∘ e, f.contMDiff.contDiff.comp he, fun t => congrArg f (heT t), fun t ht => ?_,
    fun t ht => ?_⟩
  · exact he.continuous.continuousAt.eventually (eventually_nhdsSet_iff_forall.1 hf1 _ ⟨t, ht, rfl⟩)
  · exact (eventually_nhdsSet_iff_forall.1 hf0 _ ⟨t, ht, rfl⟩).self_of_nhds

/-- **Linear bands**: a periodic band that is linear between its sides near some times is changed
outside, so that it is linear near these times. -/
theorem exists_linear_band {a : ℝ × ℝ → ℝ × ℝ × ℝ} (ha : ContDiff ℝ ∞ a) {T : ℝ} (hT : 0 < T)
    (hper : ∀ t u, a (t + T, u) = a (t, u)) {S : Set ℝ} (hS : IsClosed S)
    (hST : ∀ t, t + T ∈ S ↔ t ∈ S) (hlin : ∀ t ∈ S, ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (0 : ℝ) 1,
      a (s, u) = a (s, 0) + u • fderiv ℝ a (s, 0) (0, 1)) :
    ∃ a' : ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ a' ∧ (∀ t u, a' (t + T, u) = a' (t, u)) ∧
      (∀ t, ∀ u ∈ Icc (0 : ℝ) 1, a' (t, u) = a (t, u)) ∧
      (∀ t, ∀ u ∈ Icc (0 : ℝ) 1, fderiv ℝ a' (t, u) = fderiv ℝ a (t, u)) ∧
      ∀ t ∈ S, ∀ᶠ s in 𝓝 t, ∀ u, a' (s, u) = a (s, 0) + u • fderiv ℝ a (s, 0) (0, 1) := by
  let l (p : ℝ × ℝ) : ℝ × ℝ × ℝ := a (p.1, 0) + p.2 • fderiv ℝ a (p.1, 0) (0, 1)
  have hl : ContDiff ℝ ∞ l := by
    have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, (0 : ℝ)) := contDiff_fst.prodMk contDiff_const
    exact (ha.comp h).add (contDiff_snd.smul
      (((ha.fderiv_right (m := ∞) le_rfl).comp h).clm_apply contDiff_const))
  have hlT (t u) : l (t + T, u) = l (t, u) := by
    have h : (fun p : ℝ × ℝ => a (p + (T, 0))) = a := by
      ext1 ⟨s, v⟩
      rw [Prod.mk_add_mk, add_zero, hper]
    have h1 : fderiv ℝ a (t + T, 0) = fderiv ℝ a (t, 0) := by
      conv_rhs => rw [← h]
      rw [fderiv_comp_add_right]
      simp
    simp only [l, hper, h1]
  let U : Set ℝ := {t | ∀ᶠ s in 𝓝 t, ∀ u ∈ Icc (0 : ℝ) 1, a (s, u) = l (s, u)}
  have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
  have hUT : Periodic (· ∈ Uᶜ) T := fun t => by
    refine congrArg Not (propext ?_)
    show (∀ᶠ s in 𝓝 (t + T), _) ↔ ∀ᶠ s in 𝓝 t, _
    rw [← map_add_right_nhds, eventually_map]
    simp only [hper, hlT]
  obtain ⟨χ, hχ, hχT, h1, h0⟩ := exists_periodic_bump hT hS hU.isClosed_compl
    (fun t => propext (hST t)) hUT (disjoint_compl_right.mono_left hlin)
  let g (p : ℝ × ℝ) : ℝ × ℝ × ℝ := χ p.1 • (l p - a p)
  have hg : ContDiff ℝ ∞ g := (hχ.comp contDiff_fst).smul (hl.sub ha)
  have hg0 : ∀ t, ∀ u ∈ Icc (0 : ℝ) 1, g (t, u) = 0 := fun t u hu => by
    by_cases ht : t ∈ U
    · simp only [g, (ht : ∀ᶠ s in 𝓝 t, _).self_of_nhds u hu, sub_self, smul_zero]
    · simp only [g, h0 t ht, zero_smul]
  refine ⟨fun p => a p + g p, ha.add hg, fun t u => by simp only [g, hper, hlT, hχT t],
    fun t u hu => by simp only [hg0 t u hu, add_zero], fun t u hu => ?_, fun t ht => ?_⟩
  · have h2 : UniqueDiffWithinAt ℝ (univ ×ˢ Icc (0 : ℝ) 1) (t, u) :=
      (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)) _ ⟨mem_univ _, hu⟩
    have h3 : fderiv ℝ g (t, u) = 0 :=
      h2.eq ((hg.differentiable (by simp)) _).hasFDerivAt.hasFDerivWithinAt
        ((hasFDerivWithinAt_const 0 _ _).congr (fun p hp => hg0 p.1 p.2 hp.2) (hg0 t u hu))
    rw [fderiv_fun_add ((ha.differentiable (by simp)) _) ((hg.differentiable (by simp)) _), h3,
      add_zero]
  · filter_upwards [h1 t ht] with s hs u
    simp only [g, hs, one_smul, add_sub_cancel, l]

end Kirby.DiskValue

end
