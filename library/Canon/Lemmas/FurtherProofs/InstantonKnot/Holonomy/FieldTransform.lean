/-
The gradient of a function of holonomies and approximate gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Defect
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Field
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily

/-!
# Fields along loops and gauge transformations

A section `f` that carries a connection to another up to the defect `∇f + A f - f B` intertwines
their transports along a loop, and the gradients of an invariant function of the holonomies, up to
the integrals of the defect over the loops.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.enorm_mul_transport_sub_le`: transports.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_mul_holonomy_sub_le`: holonomies.
* `FurtherProofs.InstantonKnot.LoopSystem.enorm_mul_field_sub_le`: gradients.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n} {F : QuaternionBundle T} {ι : Type}
  (S : LoopSystem F ι) (j : ι) {A B : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : N → ℍ[ℝ]}
  {t : ℝ} {y : Plane}

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
/-- The times and parameters that are used lie in the domain of the gauges. -/
theorem mem_domain (ht : t ∈ Icc (-S.width) (4 * Real.pi + S.width)) (hy : y ∈ S.core) :
    (t, y) ∈ S.domain :=
  S.tsupport_bump (subset_tsupport _ (by simp [S.bump_eq_one ht hy]))

/-- **Transports and approximate gauge transformations.** -/
theorem enorm_mul_transport_sub_le (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : F.IsSmooth f) {C : ℝ≥0}
    (hC : ∀ p, ‖S.form j (F.defect A B f) p‖ₑ ≤ C * ‖F.defect A B f (S.loop j p)‖ₑ)
    (ht : t ∈ Icc 0 (4 * Real.pi + S.width)) (hy : y ∈ S.core) :
    ‖(S.gauge j).turn (t, y) (f (S.loop j (t, y))) *
        PropertyP.transport (fun s => S.form j B (s, y)) t -
      PropertyP.transport (fun s => S.form j A (s, y)) t *
        (S.gauge j).turn (0, y) (f (S.loop j (0, y)))‖ₑ ≤
      C * ∫⁻ s in Icc 0 t, ‖F.defect A B f (S.loop j (s, y))‖ₑ := by
  have hmem {s : ℝ} (hs : s ∈ Icc 0 t) : s ∈ Icc (-S.width) (4 * Real.pi + S.width) :=
    ⟨(neg_nonpos.2 S.width_pos.le).trans hs.1, hs.2.trans ht.2⟩
  set φ : ℝ → ℍ[ℝ] := fun s => (S.gauge j).turn (s, y) (f (S.loop j (s, y))) with hφ
  have hform {s : ℝ} (hs : s ∈ Icc 0 t) (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
      S.form j a (s, y) = (S.gauge j).along a (s, y) := by
    rw [form, S.bump_eq_one (hmem hs) hy, one_smul]
  have hd {s : ℝ} (hs : s ∈ Icc 0 t) : HasDerivAt φ (S.form j (F.gradient f) (s, y)) s := by
    rw [hform hs]
    exact (S.gauge j).hasDerivAt_turn hf (S.mem_domain (hmem hs) hy)
  have hg : F.forms.IsSmooth (F.gradient f) := F.isSmooth_gradient hf
  have hc1 (a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (ha : F.forms.IsSmooth a) :
      Continuous fun s => S.form j a (s, y) :=
    (S.contDiff_form_const j ha).continuous.comp (Continuous.prodMk_left y)
  set g : ℝ → ℍ[ℝ] := fun s =>
    S.form j (F.gradient f) (s, y) + S.form j A (s, y) * φ s - φ s * S.form j B (s, y) with hg'
  have hgc : ContinuousOn g (Icc 0 t) := by
    have hφc : ContinuousOn φ (Icc 0 t) := fun s hs => (hd hs).continuousAt.continuousWithinAt
    exact ((hc1 _ hg).continuousOn.add ((hc1 A hA.1).continuousOn.mul hφc)).sub
      (hφc.mul (hc1 B hB.1).continuousOn)
  have hge {s : ℝ} (hs : s ∈ Icc 0 t) : ‖g s‖ₑ ≤ C * ‖F.defect A B f (S.loop j (s, y))‖ₑ := by
    have h1 : g s = S.form j (F.defect A B f) (s, y) := by
      simp only [hg', hform hs, LoopGauge.along_apply, hφ, Finset.sum_mul, Finset.mul_sum,
        smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
        ← smul_add, ← smul_sub, ← (S.gauge j).turn_mul, ← map_add, ← map_sub]
      rfl
    rw [h1]
    exact hC _
  have h0 {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : t * s ∈ Icc 0 t :=
    ⟨mul_nonneg ht.1 hs.1, mul_le_of_le_one_right ht.1 hs.2⟩
  have hpath {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.IsConnection a) :
      PropertyP.IsImaginaryPath fun s => t • S.form j a (t * s, y) :=
    ⟨((hc1 a ha.1).comp (continuous_const.mul continuous_id)).const_smul t, fun s => by
      rw [Quaternion.re_smul, S.re_form j ha.2, smul_zero]⟩
  have h1 := (hpath hA).norm_mul_transport_sub_le (hpath hB) (f := fun s => φ (t * s))
    (f' := fun s => t • S.form j (F.gradient f) (t * s, y))
    (fun s hs => ((hd (h0 hs)).scomp s ((hasDerivAt_id s).const_mul t)).congr_deriv
      (by rw [mul_one]))
    (((hc1 _ hg).comp (continuous_const.mul continuous_id)).const_smul t).continuousOn
  have h2 {a : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (ha : F.IsConnection a) :
      PropertyP.transport (fun s => t • S.form j a (t * s, y)) 1 =
        PropertyP.transport (fun s => S.form j a (s, y)) t :=
    (PathSpace.transport_comp_mul (S.isImaginaryPath_form j ha y) t 1).trans (by rw [mul_one])
  have h3 : PropertyP.pathSize (fun s => t • S.form j (F.gradient f) (t * s, y) +
      t • S.form j A (t * s, y) * φ (t * s) - φ (t * s) * t • S.form j B (t * s, y)) =
        ∫ s in Ioc 0 t, ‖g s‖ := by
    have h4 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := fun s => ‖g s‖) t
    rw [mul_zero, mul_one, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le ht.1] at h4
    rw [← h4]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hg', smul_mul_assoc, mul_smul_comm, ← smul_add, ← smul_sub, norm_smul,
      Real.norm_of_nonneg ht.1]
  rw [h2 hA, h2 hB, h3, mul_one, mul_zero] at h1
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ofReal_integral_norm_eq_lintegral_enorm
    ((hgc.integrableOn_Icc).mono_set Ioc_subset_Icc_self),
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  exact (lintegral_mono_set Ioc_subset_Icc_self).trans
    (setLIntegral_mono' measurableSet_Icc fun s hs => hge hs)

/-- The holonomies of a connection are unit quaternions. -/
theorem norm_holonomy (hA : F.IsConnection A) (hy : y ∈ S.core) : ‖S.holonomy A y j‖ = 1 := by
  rw [holonomy, norm_mul, S.norm_monodromy j hy, one_mul]
  exact (S.isImaginaryPath_form j hA y).norm_transport _

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
variable {j} in
/-- A section in the gauges at the end of a loop. -/
theorem mul_turn_eq (hy : y ∈ S.core) (k : ι) :
    S.monodromy j y * (S.gauge j).turn (2 * Real.pi, y) (f (S.loop j (2 * Real.pi, y))) =
      (S.gauge k).turn (0, y) (f (S.loop k (0, y))) * S.monodromy j y := by
  have h0 : (0 : ℝ) ∈ Icc (-S.width) S.width := ⟨neg_nonpos.2 S.width_pos.le, S.width_pos.le⟩
  have h1 := S.turn_add j (t := 0) (f (S.loop j (0, y)))
    ⟨h0.1, by linarith [Real.pi_pos, S.width_pos]⟩ hy
  have h2 := S.loop_add j 0 y
  rw [zero_add] at h1 h2
  have h3 : S.monodromy j y * star (S.monodromy j y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, S.norm_monodromy j hy]
    simp
  rw [h2, h1, ← mul_assoc, ← mul_assoc, h3, one_mul, S.turn_eq j k h0 hy, S.loop_eq j k h0 hy]

/-- **Holonomies and approximate gauge transformations.** -/
theorem enorm_mul_holonomy_sub_le (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : F.IsSmooth f) {C : ℝ≥0}
    (hC : ∀ p, ‖S.form j (F.defect A B f) p‖ₑ ≤ C * ‖F.defect A B f (S.loop j p)‖ₑ) (k : ι)
    (hy : y ∈ S.core) : ‖(S.gauge k).turn (0, y) (f (S.loop k (0, y))) * S.holonomy B y j -
      S.holonomy A y j * (S.gauge k).turn (0, y) (f (S.loop k (0, y)))‖ₑ ≤
        C * ∫⁻ s in Icc 0 (2 * Real.pi), ‖F.defect A B f (S.loop j (s, y))‖ₑ := by
  refine le_trans (le_of_eq ?_) (S.enorm_mul_transport_sub_le j hA hB hf hC (t := 2 * Real.pi)
    ⟨by positivity, by linarith [Real.pi_pos, S.width_pos]⟩ hy)
  have h0 : (0 : ℝ) ∈ Icc (-S.width) S.width := ⟨neg_nonpos.2 S.width_pos.le, S.width_pos.le⟩
  rw [S.turn_eq k j h0 hy, S.loop_eq k j h0 hy, holonomy, holonomy, ← mul_assoc,
    ← S.mul_turn_eq hy j, mul_assoc, mul_assoc, ← mul_sub, enorm_mul,
    ← ofReal_norm (S.monodromy j y), S.norm_monodromy j hy, ENNReal.ofReal_one, one_mul]

variable [Fintype ι] [DecidableEq ι]

/-- **Gradients and approximate gauge transformations**, if the weights of the function `h` which
are carried on by unit quaternions satisfy an estimate with the constant `M`. -/
theorem enorm_mul_field_sub_le {h : (ι → ℍ[ℝ]) → ℝ} {k : ι} {M : ℝ≥0}
    (hM : ∀ (φ φ' z z' : ℍ[ℝ]) (x x' : ι → ℍ[ℝ]), ‖z‖ = 1 → ‖z'‖ = 1 → (∀ j, ‖x j‖ = 1) →
      (∀ j, ‖x' j‖ = 1) →
        ‖φ' * (z * holonomyWeight h k x * star z) - z' * holonomyWeight h k x' * star z' * φ'‖ ≤
          M * (‖φ' * z - z' * φ‖ + ∑ j, ‖φ * x j - x' j * φ‖))
    (hA : F.IsConnection A) (hB : F.IsConnection B) (hf : F.IsSmooth f) {C : ℝ≥0}
    (hC : ∀ j p, ‖S.form j (F.defect A B f) p‖ₑ ≤ C * ‖F.defect A B f (S.loop j p)‖ₑ)
    (ht : t ∈ Icc 0 (4 * Real.pi + S.width)) (hy : y ∈ S.core) :
    ‖(S.gauge k).turn (t, y) (f (S.loop k (t, y))) * S.field h k B (t, y) -
      S.field h k A (t, y) * (S.gauge k).turn (t, y) (f (S.loop k (t, y)))‖ₑ ≤
        (M * (1 + Fintype.card ι) * C : ℝ≥0) * ∑ j, ∫⁻ s in Icc 0 (4 * Real.pi + S.width),
          ‖F.defect A B f (S.loop j (s, y))‖ₑ := by
  rw [S.field_eq k hA, S.field_eq k hB]
  have h1 := hM ((S.gauge k).turn (0, y) (f (S.loop k (0, y))))
    ((S.gauge k).turn (t, y) (f (S.loop k (t, y))))
    _ _ _ _ ((S.isImaginaryPath_form k hB y).norm_transport t)
    ((S.isImaginaryPath_form k hA y).norm_transport t) (fun j => S.norm_holonomy j hB hy)
    (fun j => S.norm_holonomy j hA hy)
  set c : ℝ := 4 * Real.pi + S.width
  set R : ℝ≥0∞ := ∑ j, ∫⁻ s in Icc 0 c, ‖F.defect A B f (S.loop j (s, y))‖ₑ
  have h2 (j : ι) {s : ℝ} (hs : s ≤ c) : C * ∫⁻ s in Icc 0 s, ‖F.defect A B f (S.loop j (s, y))‖ₑ ≤
      C * R :=
    mul_le_mul_right ((lintegral_mono_set (Icc_subset_Icc_right hs)).trans (Finset.single_le_sum
      (f := fun j => ∫⁻ s in Icc 0 c, ‖F.defect A B f (S.loop j (s, y))‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ j))) _
  have hπ : 2 * Real.pi ≤ c := by
    linarith [Real.pi_pos, S.width_pos]
  have h3 (j : ι) := (S.enorm_mul_holonomy_sub_le j hA hB hf (hC j) k hy).trans (h2 j hπ)
  have h4 := (S.enorm_mul_transport_sub_le k hA hB hf (hC k) ht hy).trans (h2 k ht.2)
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul M.coe_nonneg, ENNReal.ofReal_add (norm_nonneg _)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _),
    ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  simp only [ofReal_norm]
  refine (mul_le_mul_right (add_le_add h4 (Finset.sum_le_sum fun j _ => h3 j)) _).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_coe_nnreal]
  push_cast
  ring

end FurtherProofs.InstantonKnot.LoopSystem
