/-
Coordinates on a torus with handles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.HandledTorusMaps
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Coordinates on a torus with handles

The coordinates of the torus are changed so that they are constant where the handles are, and so
extend over these.

## Main results

* `MonopoleKnot.exists_pinch`: maps of the torus to the circle that extend over the handles.
* `MonopoleKnot.exists_coordinates`: the coordinates.
-/

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

attribute [local instance] finrank_real_complex_fact'

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {h : ℕ} {N s t : Set (Circle × Circle)} {J : Circle × Circle → F}

/-- **Maps of a torus with handles.**  A map of the torus to the circle is changed so that it is
minus one where the handles are. -/
theorem exists_pinch (hJ : IsHandledTorus h N J) (hs : IsClosed s) (ht : IsClosed t)
    (hst : Disjoint s t) (hN : N ⊆ s) {v : Circle × Circle → Circle}
    (hv : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ v) (hv1 : ∀ p, (v p : ℂ) = -1 → p ∈ s ∪ t) :
    ∃ x : F → Circle, ContMDiff (𝓡 2) (𝓡 1) ∞ x ∧ (∀ᶠ p in 𝓝ˢ t, (x (J p) : ℂ) = -v p) ∧
      (∀ p ∈ s \ N, (x (J p) : ℂ) = -1) ∧
      (∀ p ∉ N, 0 ≤ (v p : ℂ).re → (x (J p) : ℂ).re ≤ 0) ∧
      (∀ p ∉ N, x (J p) = 1 → (v p : ℂ) = -1) ∧ ∀ y ∉ J '' Nᶜ, (x y : ℂ) = -1 := by
  obtain ⟨m, hms, hmt, hm⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    ((𝓡 1).prod (𝓡 1)) (n := ⊤) hs ht hst
  have hvc : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ fun p => (v p : ℂ) :=
    contMDiff_coe_sphere.comp hv
  have hvv (p) : Complex.exp ((v p : ℂ).arg * .I) = v p := by
    rw [← Circle.coe_exp, Circle.exp_arg]
  let f (p : Circle × Circle) : ℂ := -Complex.exp ((m p * (v p : ℂ).arg : ℝ) * .I)
  have hf0 (p) (h : m p = 0) : f p = -1 := by simp [f, h]
  have hf1 (p) (h : m p = 1) : f p = -v p := by simp only [f, h, one_mul, hvv]
  have hf : ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f := fun p => by
    by_cases h1 : (v p : ℂ) = -1
    · obtain h2 | h2 := hv1 p h1
      · refine (contMDiffAt_const (c := (-1 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [hms.filter_mono (nhds_le_nhdsSet h2)] with q hq using hf0 q hq
      · refine (contDiff_neg.contMDiff.comp hvc p).congr_of_eventuallyEq ?_
        filter_upwards [hmt.filter_mono (nhds_le_nhdsSet h2)] with q hq using hf1 q hq
    · have h2 : (v p : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.2 ⟨fun h2 => h1 (by
        rw [← hvv, h2, Complex.exp_pi_mul_I]), Circle.coe_ne_zero _⟩
      have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => -Complex.exp ((q.1 * q.2.arg : ℝ) * .I))
          (m p, (v p : ℂ)) := by
        have h4 : ContDiffAt ℝ ∞ Complex.arg (v p : ℂ) := by
          have h4 : ContDiffAt ℝ ∞ (fun w => (Complex.log w).im) (v p : ℂ) :=
            Complex.imCLM.contDiff.contDiffAt.comp _
              ((Complex.contDiffAt_log h2).restrict_scalars ℝ)
          simpa only [Complex.log_im] using h4
        exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (contDiffAt_fst.mul
          (ContDiffAt.comp (g := Complex.arg) (m p, (v p : ℂ)) h4 contDiffAt_snd))).mul
            contDiffAt_const).cexp.neg
      exact ContMDiffAt.comp (f := fun q => (m q, (v q : ℂ))) p h3.contMDiffAt
        (m.contMDiff.prodMk_space hvc).contMDiffAt
  obtain ⟨e, he, hn, heJ, he1⟩ := hJ.exists_extend hf (fun p => by
    rw [norm_neg, Complex.norm_exp_ofReal_mul_I]) ((hms.filter_mono (nhdsSet_mono hN)).mono hf0)
  have hr (p) : |m p * (v p : ℂ).arg| ≤ |(v p : ℂ).arg| := by
    rw [abs_mul, abs_of_nonneg (hm p).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hm p).2
  refine ⟨fun y => ⟨e y, mem_sphere_zero_iff_norm.2 (hn y)⟩, he.codRestrict_sphere _, ?_,
    fun p hp => (heJ p hp.2).trans (hf0 p (hms.self_of_nhdsSet _ hp.1)), fun p hp h1 => ?_,
    fun p hp h1 => ?_, he1⟩
  · filter_upwards [hmt, (hs.isOpen_compl.mem_nhdsSet.2 (subset_compl_iff_disjoint_left.2 hst))]
      with p hp hps using (heJ p fun h => hps (hN h)).trans (hf1 p hp)
  · refine (congrArg Complex.re (heJ p hp)).trans_le ?_
    rw [Complex.neg_re, Complex.exp_ofReal_mul_I_re, neg_nonpos]
    have h2 := (hr p).trans (Complex.abs_arg_le_pi_div_two_iff.2 h1)
    exact Real.cos_nonneg_of_mem_Icc (abs_le.1 h2)
  · have h2 : f p = 1 := (heJ p hp).symm.trans (Circle.coe_eq_one.2 h1)
    have h3 : |m p * (v p : ℂ).arg| = Real.pi := by
      refine Real.injOn_cos ⟨abs_nonneg _, (hr p).trans (Complex.abs_arg_le_pi _)⟩
        ⟨Real.pi_pos.le, le_rfl⟩ ?_
      rw [Real.cos_abs, Real.cos_pi, ← Complex.exp_ofReal_mul_I_re, ← neg_eq_iff_eq_neg,
        ← Complex.neg_re]
      exact congrArg Complex.re h2
    have h4 : (v p : ℂ).arg = Real.pi := ((abs_eq Real.pi_pos.le).1 (le_antisymm
      (Complex.abs_arg_le_pi _) (h3 ▸ hr p))).resolve_right (Complex.neg_pi_lt_arg _).ne'
    rw [← hvv, h4, Complex.exp_pi_mul_I]

/-- The coordinates of a torus with handles: the first one, collapsed where the handles are; the
second one, five times as fast next to `1` and folded into half a circle; and one that turns only
next to `i`. -/
theorem exists_coordinates (hJ : IsHandledTorus h N J) : ∃ x w a : F → Circle,
    (ContMDiff (𝓡 2) (𝓡 1) ∞ x ∧ (∀ p : Circle × Circle, 0 ≤ (p.2 : ℂ).re + (p.2 : ℂ).im →
      x (J p) = p.1) ∧ (∀ p ∉ N, x (J p) = p.1 ∨ (p.1 : ℂ).re ≤ 0 ∧ (x (J p) : ℂ).re ≤ 0) ∧
      ∀ y ∉ J '' Nᶜ, (x y : ℂ) = -1) ∧
    (ContMDiff (𝓡 2) (𝓡 1) ∞ w ∧ (∀ y, (w y : ℂ).re ≤ 0) ∧
      ∀ z : Circle, ∀ᶠ p in 𝓝 (z, (1 : Circle)), (w (J p) : ℂ) = -(p.2 : ℂ) ^ 5) ∧
    ContMDiff (𝓡 2) (𝓡 1) ∞ a ∧ (∀ p ∉ N, (p.2 : ℂ).im ≤ 1 / 2 → a (J p) = 1) ∧
      (∀ y, (a y : ℂ) = -1 → ∃ z, y = J (z, Circle.exp (Real.pi / 2))) ∧
      ∀ z : Circle, ∀ᶠ p in 𝓝 (z, Circle.exp (Real.pi / 2)), (a (J p) : ℂ) = Complex.I * p.2 := by
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : Circle × Circle => p.1 := contMDiff_fst
  have hsnd : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ fun p : Circle × Circle => p.2 := contMDiff_snd
  have hπ (z : Circle) : ((Circle.exp Real.pi * z : Circle) : ℂ) = -z := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have hi (z : Circle) : ((Circle.exp (Real.pi / 2) * z : Circle) : ℂ) = Complex.I * z := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  have hi1 : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by simp
  obtain ⟨x, hx, hx1, -, hx2, -, hx3⟩ := exists_pinch hJ (s := N)
    (t := {p | 0 ≤ (p.1 : ℂ).re} ∪ {p | 0 ≤ (p.2 : ℂ).re + (p.2 : ℂ).im}) hJ.isClosed
    ((isClosed_le continuous_const (by fun_prop)).union
      (isClosed_le continuous_const (by fun_prop)))
    (disjoint_left.2 fun p hp => by
      have := hJ.neg p hp
      rintro (h1 | h1) <;> rw [mem_ofPred_eq] at h1 <;> linarith) subset_rfl
    (v := fun p => Circle.exp Real.pi * p.1) (contMDiff_const.mul hfst) fun p hp => by
      rw [hπ, neg_inj] at hp
      exact .inr (.inl (by rw [mem_ofPred_eq, hp]; exact zero_le_one))
  obtain ⟨w, hw, hw1, hw2, hw3, -, hw4⟩ := exists_pinch hJ (s := N ∪ {p | ((p.2 : ℂ) ^ 5).re ≤ 0})
    (t := {p | p.2 = 1}) (hJ.isClosed.union (isClosed_le (by fun_prop) continuous_const))
    (isClosed_eq continuous_snd continuous_const) (disjoint_left.2 fun p hp (h1 : p.2 = 1) => by
      obtain hp | hp := hp
      · have := (hJ.neg p hp).2
        rw [h1] at this
        norm_num at this
      · rw [mem_ofPred_eq, h1] at hp
        norm_num at hp) subset_union_left (v := fun p => p.2 ^ 5) (hsnd.pow 5) fun p hp => by
      refine .inl (.inr ?_)
      rw [mem_ofPred_eq, ← Circle.coe_pow, hp]
      norm_num
  obtain ⟨e, he, he1, he2, -, he3, he4⟩ := exists_pinch hJ (s := {p | (p.2 : ℂ).im ≤ 1 / 2})
    (t := {p | p.2 = Circle.exp (Real.pi / 2)}) (isClosed_le (by fun_prop) continuous_const)
    (isClosed_eq continuous_snd continuous_const) (disjoint_left.2 fun p hp h1 => by
      rw [mem_ofPred_eq, h1, hi1] at hp
      norm_num at hp) (fun p hp => by
        have := (hJ.neg p hp).2.2
        exact this.le.trans (by norm_num)) (v := fun p => Circle.exp (Real.pi / 2) * p.2)
      (contMDiff_const.mul hsnd) fun p hp => .inr (Circle.ext (by
        rw [hi] at hp
        rw [hi1]
        linear_combination -Complex.I * hp + (p.2 : ℂ) * Complex.I_sq))
  refine ⟨x, w, fun y => Circle.exp Real.pi * e y, ⟨hx, fun p hp => ?_, fun p hp => ?_, hx3⟩,
    ⟨hw, fun y => ?_, fun z => ?_⟩, contMDiff_const.mul he, fun p hp hp1 => ?_, fun y hy => ?_,
    fun z => ?_⟩
  · refine Circle.ext ((hx1.self_of_nhdsSet p (.inr hp)).trans ?_)
    rw [hπ, neg_neg]
  · obtain h1 | h1 := le_or_gt 0 (p.1 : ℂ).re
    · refine .inl (Circle.ext ((hx1.self_of_nhdsSet p (.inl h1)).trans ?_))
      rw [hπ, neg_neg]
    · exact .inr ⟨h1.le, hx2 p hp (by rw [hπ, Complex.neg_re]; linarith)⟩
  · by_cases hy : y ∈ J '' Nᶜ
    · obtain ⟨p, hp, rfl⟩ := hy
      obtain h1 | h1 := le_or_gt ((p.2 : ℂ) ^ 5).re 0
      · rw [hw2 p ⟨.inr h1, hp⟩]
        norm_num
      · exact hw3 p hp (by rw [Circle.coe_pow]; exact h1.le)
    · rw [hw4 y hy]
      norm_num
  · have h1 : (z, 1) ∈ {p : Circle × Circle | p.2 = 1} := rfl
    filter_upwards [hw1.filter_mono (nhds_le_nhdsSet h1)] with p hp
    rw [hp, Circle.coe_pow]
  · refine Circle.ext ?_
    rw [hπ, he2 p ⟨hp1, hp⟩, neg_neg, Circle.coe_one]
  · rw [hπ, neg_inj, Circle.coe_eq_one] at hy
    by_cases hy' : y ∈ J '' Nᶜ
    · obtain ⟨p, hp, rfl⟩ := hy'
      have h1 := he3 p hp hy
      rw [hi] at h1
      exact ⟨p.1, congrArg J (Prod.ext rfl (Circle.ext (by
        rw [hi1]
        linear_combination -Complex.I * h1 + (p.2 : ℂ) * Complex.I_sq)))⟩
    · have h1 := he4 y hy'
      rw [hy, Circle.coe_one] at h1
      norm_num at h1
  · have h1 : (z, Circle.exp (Real.pi / 2)) ∈
        {p : Circle × Circle | p.2 = Circle.exp (Real.pi / 2)} := rfl
    filter_upwards [he1.filter_mono (nhds_le_nhdsSet h1)] with p hp
    rw [hπ, hp, hi, neg_neg]

end FurtherProofs.MonopoleKnot
