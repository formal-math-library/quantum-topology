/-
Primitives of one-forms off a thin set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.MeanValue
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.CircleStabilizer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Sections

/-!
# Primitives off a thin set

Let a smooth one-form `b` on a Riemannian manifold, with values in a bundle of quaternion algebras,
be the covariant derivative of an imaginary section `f` off a thin set.  The inverse `p` of `1 - f`
is bounded, and its covariant derivative is `p b p`.  So its derivatives of all orders are bounded,
and it extends to a smooth section.  This section has no zeros, so `f` extends too.

## Main result

* `FurtherProofs.InstantonKnot.IsThin.exists_isSmooth_of_gradient_eq`: the extension.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {n : ℕ}
  {T : MetricFrame I M n} {S : Set M}

/-- The derivatives of products of sections off a closed set. -/
private theorem IsParallelPairing.exists_orderSize_le_of_notMem {V V' V'' : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
    [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup V'']
    [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V''] {F : MetricBundle T V}
    {F' : MetricBundle T V'} {F'' : MetricBundle T V''} {B : V →ₗ[ℝ] V' →ₗ[ℝ] V''}
    (hB : IsParallelPairing F F' F'' B) (hS : IsClosed S) {f : M → V} {g : M → V'}
    (hf : ∀ x ∉ S, F.IsSmoothAt f x) (hg : ∀ x ∉ S, F'.IsSmoothAt g x) {m : ℕ} {K : Set M}
    (h1 : ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize m f x ≤ C)
    (h2 : ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F'.orderSize m g x ≤ C) :
    ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F''.orderSize m (fun y => B (f y) (g y)) x ≤ C := by
  obtain ⟨P, hP⟩ := h1
  obtain ⟨Q, hQ⟩ := h2
  obtain ⟨C, hC⟩ := hB.exists_orderSize_le m
  refine ⟨C * P * Q, fun x hxK hx => ?_⟩
  have hx' : {x} ⊆ Sᶜ := singleton_subset_iff.2 hx
  obtain ⟨v, hv, hvf⟩ :=
    MetricBundle.exists_isSmooth_eventuallyEq isClosed_singleton hS.isOpen_compl hx' hf
  obtain ⟨w, hw, hwg⟩ :=
    MetricBundle.exists_isSmooth_eventuallyEq isClosed_singleton hS.isOpen_compl hx' hg
  replace hvf := hvf x rfl
  replace hwg := hwg x rfl
  have h3 := hC v w hv hw x 1 P Q le_rfl (fun i hi => ?_) fun i hi => ?_
  · rw [one_pow, mul_one] at h3
    push_cast
    refine le_of_eq_of_le (MetricBundle.orderSize_congr_of_eventuallyEq m ?_) h3
    filter_upwards [hvf, hwg] with y hy hy'
    rw [hy, hy']
  · rw [one_pow, mul_one, MetricBundle.orderSize_congr_of_eventuallyEq i hvf]
    exact (MetricBundle.orderSize_le_orderSize hi).trans (hP x hxK hx)
  · rw [one_pow, mul_one, MetricBundle.orderSize_congr_of_eventuallyEq i hwg]
    exact (MetricBundle.orderSize_le_orderSize hi).trans (hQ x hxK hx)

variable {F : QuaternionBundle T} {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {p : M → ℍ[ℝ]}

/-- A bounded section `p` off a closed set with the covariant derivative `p b p` has bounded
derivatives. -/
private theorem exists_orderSize_le_of_deriv (hS : IsClosed S) (hb : F.forms.IsSmooth b)
    (hp : ∀ x ∉ S, F.IsSmoothAt p x) (h1 : ∀ x ∉ S, ‖p x‖ ≤ 1)
    (hd : ∀ i, ∀ x ∉ S, F.deriv i p x = p x * (b x i * p x)) {K : Set M} (hK : IsCompact K)
    (m : ℕ) : ∃ C : ℝ≥0, ∀ x ∈ K, x ∉ S → F.orderSize m p x ≤ C := by
  induction m with
  | zero =>
    refine ⟨1, fun x _ hx => ?_⟩
    rw [MetricBundle.orderSize_zero]
    exact enorm_le_coe.2 (h1 x hx)
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := hb.exists_orderSize_le_of_isCompact hK m
    have h2 := F.isParallelPairing_mul.flip.forms.exists_orderSize_le_of_notMem hS hp
      (fun x _ => hb.isSmoothAt x) ih ⟨Q, fun x hx _ => hQ x hx⟩
    obtain ⟨C, hC⟩ := F.isParallelPairing_mul.forms.exists_orderSize_le_of_notMem hS hp
      (fun x hx => F.isParallelPairing_mul.flip.forms.isSmoothAt (hp x hx) (hb.isSmoothAt x)) ih h2
    refine ⟨1 + C, fun x hxK hx => ?_⟩
    rw [MetricBundle.orderSize_succ]
    push_cast
    refine add_le_add (enorm_le_coe.2 (h1 x hx)) (le_of_eq_of_le
      (MetricBundle.orderSize_congr_of_eventuallyEq m ?_) (hC x hxK hx))
    filter_upwards [hS.isOpen_compl.mem_nhds hx] with y hy
    exact PiLp.ext fun i => hd i y hy

variable [I.Boundaryless]

omit [T2Space M] [SigmaCompactSpace M] in
/-- A section `p` with the covariant derivative `p b p` and real parts which are not negative has no
zeros, if it has none on a dense set: the derivatives of `(p + ε)⁻¹` are bounded by `b`. -/
private theorem ne_zero_of_deriv (hb : F.forms.IsSmooth b) (hp : F.IsSmooth p)
    (h0 : ∀ x, 0 ≤ (p x).re) (hd : ∀ i x, F.deriv i p x = p x * (b x i * p x))
    (hD : Dense {x | p x ≠ 0}) (x : M) : p x ≠ 0 := by
  intro hx
  obtain ⟨U, hUb, hU, hxU⟩ := eventually_nhds_iff.1
    (hb.continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖b x‖)))
  obtain ⟨V, hV, C, hC, h⟩ := T.exists_nhds_abs_sub_le hU hxU
  obtain ⟨y, hy, hyV⟩ := hD.inter_nhds_nonempty hV
  set B := ‖b x‖ + 1
  have key (ε : ℝ) (hε : 0 < ε) : ε⁻¹ ≤ ‖p y‖⁻¹ + C * B := by
    have h1 (z : M) : ‖p z‖ ≤ ‖p z + ε • 1‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      have h2 : inner ℝ (p z) (ε • 1 : ℍ[ℝ]) = ε * (p z).re := by simp [Quaternion.inner_def]
      rw [norm_add_sq_real, h2]
      linarith [mul_nonneg hε.le (h0 z), sq_nonneg ‖(ε • 1 : ℍ[ℝ])‖]
    have h2 (z : M) : p z + ε • 1 ≠ 0 := fun h => by
      have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h
      have h4 := h0 z
      simp at h3
      linarith
    have h3 (z : M) := (hp.isSmoothAt z).add
      ((QuaternionBundle.isSmooth_one (Q := F).const_smul ε).isSmoothAt z)
    set s : M → ℍ[ℝ] := fun z => (p z + ε • 1)⁻¹
    have hs (z : M) : F.IsSmoothAt s z := QuaternionBundle.isSmoothAt_inv (h3 z) (h2 z)
    have hsd (i : Fin n) (z : M) : ‖F.deriv i s z‖ ≤ ‖b z i‖ := by
      have h4 : F.deriv i (fun z => p z + ε • 1) z = p z * (b z i * p z) := by
        have h5 := QuaternionBundle.isSmooth_one (Q := F)
        refine (MetricBundle.deriv_add (hp.isDiffAt z) ((h5.const_smul ε).isDiffAt z)).trans ?_
        rw [hd, MetricBundle.deriv_const_smul (h5.isDiffAt z), QuaternionBundle.deriv_one,
          smul_zero, add_zero]
      have h5 : ‖s z‖ * ‖p z‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_mul_le_one_of_le₀ (h1 z) (norm_nonneg _)
      rw [QuaternionBundle.deriv_inv (h3 z) (h2 z) i, h4, norm_neg, norm_mul, norm_mul, norm_mul,
        norm_mul]
      calc ‖s z‖ * (‖p z‖ * (‖b z i‖ * ‖p z‖)) * ‖s z‖
        _ = ‖b z i‖ * (‖s z‖ * ‖p z‖) ^ 2 := by ring
        _ ≤ ‖b z i‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (by positivity) h5)
    have h3 := h (fun z => innerₗ ℍ[ℝ] 1 (s z)) B (fun z hz =>
      ⟨F.isParallel_re.isDiffAt (hs z).isDiffAt, ?_⟩) x (mem_of_mem_nhds hV) y hyV
    · have h4 : innerₗ ℍ[ℝ] 1 (s x) = ε⁻¹ := by
        have h5 : s x = ε⁻¹ • 1 := by simp [s, hx, smul_inv₀]
        rw [h5]
        simp
      have h5 : innerₗ ℍ[ℝ] 1 (s y) ≤ ‖p y‖⁻¹ := by
        refine (real_inner_le_norm (1 : ℍ[ℝ]) _).trans ?_
        rw [norm_one, one_mul, norm_inv]
        exact inv_anti₀ (norm_pos_iff.2 hy) (h1 y)
      rw [h4] at h3
      linarith [le_abs_self (ε⁻¹ - innerₗ ℍ[ℝ] 1 (s y))]
    · refine le_trans ?_ (hUb z hz).le
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
      refine (congrArg norm (F.isParallel_re.deriv (hs z).isDiffAt i)).trans_le ?_
      refine (abs_real_inner_le_norm (1 : ℍ[ℝ]) _).trans ?_
      rw [norm_one, one_mul]
      exact hsd i z
  have h6 := key (‖p y‖⁻¹ + C * B + 1)⁻¹ (by positivity)
  rw [inv_inv] at h6
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Primitives off a thin set** of smooth one-forms extend over it. -/
theorem IsThin.exists_isSmooth_of_gradient_eq (hS : IsThin T S) (hb : F.forms.IsSmooth b)
    {f : M → ℍ[ℝ]} (hf : ∀ x ∉ S, F.IsSmoothAt f x) (h0 : ∀ x ∉ S, (f x).re = 0)
    (hd : ∀ x ∉ S, F.gradient f x = b x) : ∃ g, F.IsSmooth g ∧ ∀ x ∉ S, g x = f x := by
  have h1 (x : M) (hx : x ∉ S) : (1 - f x).re = 1 := by simp [h0 x hx]
  have h2 (x : M) (hx : x ∉ S) : 1 - f x ≠ 0 := fun h => by simpa [h] using h1 x hx
  have h3 (x : M) (hx : x ∉ S) : F.IsSmoothAt (fun y => 1 - f y) x :=
    ((QuaternionBundle.isSmooth_one.isSmoothAt x).add (.smul (contMDiffAt_const (c := -1))
      (hf x hx))).congr_of_eventuallyEq (.of_forall fun y => by simp [sub_eq_add_neg])
  set p : M → ℍ[ℝ] := fun x => (1 - f x)⁻¹
  have hp (x : M) (hx : x ∉ S) : F.IsSmoothAt p x :=
    QuaternionBundle.isSmoothAt_inv (h3 x hx) (h2 x hx)
  have hp1 (x : M) (hx : x ∉ S) : ‖p x‖ ≤ 1 := by
    rw [norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    simpa [Quaternion.inner_def, h0 x hx] using real_inner_le_norm 1 (1 - f x)
  have hp0 (x : M) (hx : x ∉ S) : 0 ≤ (p x).re := by
    change 0 ≤ ((Quaternion.normSq (1 - f x))⁻¹ • star (1 - f x)).re
    rw [Quaternion.re_smul, Quaternion.re_star, h1 x hx, smul_eq_mul, mul_one]
    exact inv_nonneg.2 Quaternion.normSq_nonneg
  have hpd (i : Fin n) (x : M) (hx : x ∉ S) : F.deriv i p x = p x * (b x i * p x) := by
    rw [QuaternionBundle.deriv_inv (h3 x hx) (h2 x hx),
      MetricBundle.deriv_sub (QuaternionBundle.isSmooth_one.isDiffAt x) (hf x hx).isDiffAt,
      QuaternionBundle.deriv_one, ← hd x hx]
    simp [p, mul_assoc]
  -- the inverse extends, and the extension has the same properties
  obtain ⟨q, hq, hqp⟩ := hS.exists_isSmooth_of_orderSize hp fun m K hK =>
    exists_orderSize_le_of_deriv hS.isClosed hb hp hp1 hpd hK m
  have hq0 (x : M) : 0 ≤ (q x).re := by
    have h4 : Continuous fun x => (q x).re := by
      simpa [Quaternion.inner_def] using
        (MetricBundle.isSmooth_trivial.1 (F.isParallel_re.isSmooth hq)).continuous
    exact (isClosed_le continuous_const h4).closure_subset_iff.2 (fun y hy =>
      (congrArg (fun a : ℍ[ℝ] => 0 ≤ a.re) (hqp y hy)).mpr (hp0 y hy)) (hS.dense_compl x)
  have hqd (i : Fin n) (x : M) : F.deriv i q x = q x * (b x i * q x) := by
    refine congrArg (· i) (MetricBundle.eqOn_of_ae_eq isOpen_univ
      (fun x _ => (MetricBundle.isSmooth_gradient hq).isSmoothAt x)
      (fun x _ => (F.isParallelPairing_mul.forms.isSmooth hq
        (F.isParallelPairing_mul.flip.forms.isSmooth hq hb)).isSmoothAt x)
      ((MeasureTheory.measure_eq_zero_iff_ae_notMem.1 hS.measure_eq_zero).mono
        fun x hx _ => PiLp.ext fun i => ?_) (mem_univ x))
    refine (MetricBundle.deriv_congr_of_eventuallyEq (eventually_of_mem
      (hS.isClosed.isOpen_compl.mem_nhds hx) hqp) i).trans ((hpd i x hx).trans ?_)
    rw [← hqp x hx]
    rfl
  have hne := ne_zero_of_deriv hb hq hq0 hqd (hS.dense_compl.mono fun x hx =>
    (hqp x hx).trans_ne (inv_ne_zero (h2 x hx)))
  refine ⟨fun x => 1 - (q x)⁻¹, QuaternionBundle.isSmooth_one.sub (MetricBundle.isSmooth_iff.2
    fun x => QuaternionBundle.isSmoothAt_inv (hq.isSmoothAt x) (hne x)), fun x hx => ?_⟩
  simp only [hqp x hx, p, inv_inv, sub_sub_cancel]

end FurtherProofs.InstantonKnot
