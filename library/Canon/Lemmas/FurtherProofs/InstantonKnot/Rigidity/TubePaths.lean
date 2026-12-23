/-
Connections along the circles of a flat tube as smooth families of paths.
-/
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.LinePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.ReadAlongMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.TermVariation

/-!
# Forms along the circles of a tube

The components of a one-form along the circles parallel to the axis of a flat tube are a smooth
family of paths over the coordinates of the tube, after multiplication with a function which is one
on a shell.  The derivatives of the family are bounded by the integrals of the covariant derivatives
of the form over the circles.

## Main definitions

* `FurtherProofs.InstantonKnot.IsShellWeight`: the functions which are one on a shell.
* `FurtherProofs.InstantonKnot.FlatTube.average`: the integral of a function over a circle.
* `FurtherProofs.InstantonKnot.FlatTube.path`: the paths of a one-form.
* `FurtherProofs.InstantonKnot.FlatTube.state`: the place in the slice and the path of a
  connection.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_enorm_iteratedFDeriv_path_le`,
  `FurtherProofs.InstantonKnot.FlatTube.exists_enorm_iteratedFDeriv_state_le`: the derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A smooth function of the place in the slices which is one on the shell and vanishes outside a
compact part of the tube. -/
structure IsShellWeight (σ ρ R : ℝ) (χ : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ χ
  eq_one {y : EuclideanSpace ℝ (Fin 3)} : R / 2 ≤ ‖y‖ → ‖y‖ ≤ R → χ y = 1
  exists_isCompact : ∃ C : Set (EuclideanSpace ℝ (Fin 3)), IsCompact C ∧
    (∀ y ∈ C, σ < ‖y‖ ∧ ‖y‖ < ρ) ∧ ∀ y ∉ C, χ y = 0

theorem exists_isShellWeight {σ ρ R : ℝ} (hσ : σ < R / 2) (hR : R < ρ) :
    ∃ χ, IsShellWeight σ ρ R χ := by
  have h1 : IsCompact {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
    (isCompact_closedBall 0 R).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun y hy => mem_closedBall_zero_iff.2 hy.2
  obtain ⟨χ, C, hχ, hC, hCW, h1, h0⟩ := exists_cutoff_of_isCompact h1
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm
      continuous_const)) (W := {y | σ < ‖y‖} ∩ {y | ‖y‖ < ρ}) fun y hy =>
        ⟨hσ.trans_le hy.1, hy.2.trans_lt hR⟩
  exact ⟨χ, hχ, fun h h' => h1 _ ⟨h, h'⟩, C, hC, hCW, h0⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {ℓ c σ ρ R : ℝ}
  {χ : EuclideanSpace ℝ (Fin 3) → ℝ}

namespace FlatTube

variable (U : FlatTube T ℓ c σ ρ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {v : ℝ × EuclideanSpace ℝ (Fin 3)}

/-- A function in the coordinates of the tube, with a weight. -/
def pull (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (q : M → W) (v : ℝ × EuclideanSpace ℝ (Fin 3)) : W :=
  χ v.2 • q (U.map v)

theorem contDiff_pull (hχ : IsShellWeight σ ρ R χ) {q : M → W}
    (hq : ContMDiffOn I 𝓘(ℝ, W) ∞ q (T.source U.gauge)) : ContDiff ℝ ∞ (U.pull χ q) := by
  obtain ⟨C, hC, hCd, h0⟩ := hχ.exists_isCompact
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  by_cases hv : v.2 ∈ C
  · have hv' : v ∈ tubeDomain σ ρ := hCd _ hv
    exact (hχ.contDiff.comp contDiff_snd).contDiffAt.smul (((hq.contMDiffAt
      ((T.isOpen_source _).mem_nhds (U.map_mem hv'))).comp v (U.contMDiffAt_map hv')).contDiffAt)
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hv] with w hw
    rw [pull, h0 _ hw, zero_smul]

theorem pull_add_period (hχ : IsShellWeight σ ρ R χ) (q : M → W) (n : ℤ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : U.pull χ q (v + (n * ℓ, 0)) = U.pull χ q v := by
  obtain ⟨C, -, hCd, h0⟩ := hχ.exists_isCompact
  rw [show v + (n * ℓ, 0) = (v.1 + n * ℓ, v.2) from Prod.ext rfl (add_zero _), pull, pull]
  by_cases hv : v.2 ∈ C
  · rw [U.map_add_period (hCd _ hv)]
  · rw [h0 _ hv, zero_smul, zero_smul]

/-- The derivatives are periodic. -/
theorem iteratedFDeriv_pull_add_period (hχ : IsShellWeight σ ρ R χ) (q : M → W) (m : ℕ) (n : ℤ)
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    iteratedFDeriv ℝ m (U.pull χ q) (v + (n * ℓ, 0)) = iteratedFDeriv ℝ m (U.pull χ q) v := by
  rw [← iteratedFDeriv_comp_add_right]
  simp only [U.pull_add_period hχ]

/-- The integral of a function over a circle. -/
def average (f : M → ℝ≥0∞) (y : EuclideanSpace ℝ (Fin 3)) : ℝ≥0∞ :=
  ∫⁻ s in Ico 0 ℓ, f (U.map (s, y))

/-- The integral over a circle, from any first coordinate. -/
theorem lintegral_map_add (hℓ : 0 < ℓ) (hv : v ∈ tubeDomain σ ρ) (f : M → ℝ≥0∞) :
    ∫⁻ s in Icc 0 ℓ, f (U.map (v.1 + s, v.2)) = U.average f v.2 :=
  lintegral_periodic_add hℓ (g := fun s => f (U.map (s, v.2))) (fun s => by
    simpa using congrArg f (U.map_add_period (v := (s, v.2)) hv 1)) v.1

/-- A point with the first coordinate in one period. -/
theorem exists_add_period_mem (hℓ : 0 < ℓ) (t : ℝ) : ∃ n : ℤ, t + n * ℓ ∈ Icc 0 ℓ := by
  have h := toIcoMod_mem_Ico hℓ 0 t
  refine ⟨-toIcoDiv hℓ 0 t, ?_⟩
  rw [zero_add] at h
  have h1 : t + (-toIcoDiv hℓ 0 t : ℤ) * ℓ = toIcoMod hℓ 0 t := by
    rw [toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h1]
  exact Ico_subset_Icc_self h

variable [CompleteSpace E] [FiniteDimensional ℝ E] {F : QuaternionBundle T}

variable (F) in
/-- The component of a one-form along the circles. -/
def component (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  c • F.forms.read U.gauge a x 0

variable (F) in
/-- The component of the connection zero along the circles. -/
def baseComponent (x : M) : ℍ[ℝ] :=
  c • ∑ j, T.turn U.gauge x 0 j • F.potential U.gauge j x

/-- **The derivatives of the component along the circles** are bounded by covariant derivatives. -/
theorem exists_enorm_iteratedFDeriv_component_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hσ : σ < R / 2) (hR : R < ρ) (m : ℕ) : ∃ C : ℝ≥0, ∀ a, F.forms.IsSmooth a →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (U.pull χ (U.component F a)) v‖ₑ ≤
          C * F.forms.orderSize m a (U.map v) := by
  have h1 : IsCompact {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} :=
    (isCompact_closedBall 0 R).of_isClosed_subset ((isClosed_le continuous_const
      continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        fun y hy => mem_closedBall_zero_iff.2 hy.2
  have hK : Icc 0 ℓ ×ˢ {y : EuclideanSpace ℝ (Fin 3) | R / 2 ≤ ‖y‖ ∧ ‖y‖ ≤ R} ⊆
      tubeDomain σ ρ := fun v hv => ⟨hσ.trans_le hv.2.1, hv.2.2.trans_lt hR⟩
  obtain ⟨C, hC⟩ := F.forms.exists_enorm_iteratedFDeriv_read_le_of_isOpen (k := U.gauge)
    (isOpen_tubeDomain σ ρ) U.contMDiffOn_map (fun v hv => U.map_mem hv)
    ((isCompact_Icc (a := 0) (b := ℓ)).prod h1) hK m
  obtain ⟨D, hD⟩ := exists_enorm_iteratedFDeriv_clm_apply_le (isOpen_tubeDomain σ ρ)
    (Φ := fun v => (χ v.2 * c) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0)
    (((hχ.contDiff.comp contDiff_snd).mul contDiff_const).smul contDiff_const).contDiffOn
    ((isCompact_Icc (a := 0) (b := ℓ)).prod h1) hK m
  refine ⟨D * C, fun a ha v hv hv' i hi => ?_⟩
  obtain ⟨n, hn⟩ := exists_add_period_mem hℓ v.1
  have hvd : v ∈ tubeDomain σ ρ := ⟨hσ.trans_le hv, hv'.trans_lt hR⟩
  have hz : v + (n * ℓ, 0) = (v.1 + n * ℓ, v.2) := Prod.ext rfl (add_zero _)
  have h2 := hD (fun v => F.forms.read U.gauge a (U.map v)) (fun v hv =>
    ((ha.contMDiffAt (U.map_mem hv)).comp v (U.contMDiffAt_map hv)).contDiffAt.contDiffWithinAt)
    (v.1 + n * ℓ, v.2) ⟨hn, hv, hv'⟩ _ (hC a ha (v.1 + n * ℓ, v.2) ⟨hn, hv, hv'⟩) i hi
  have h3 : U.pull χ (U.component F a) = fun v => ((χ v.2 * c) •
      PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0) (F.forms.read U.gauge a (U.map v)) :=
    funext fun v => smul_smul _ _ _
  rw [← U.iteratedFDeriv_pull_add_period hχ _ i n, hz, ENNReal.coe_mul, mul_assoc,
    ← U.map_add_period hvd n, h3]
  exact h2

omit [FiniteDimensional ℝ E] in
theorem contMDiffOn_component {a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (ha : F.forms.IsSmooth a) :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (U.component F a) (T.source U.gauge) :=
  (c • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) 0).contMDiff.comp_contMDiffOn (ha U.gauge)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem contMDiffOn_baseComponent :
    ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (U.baseComponent F) (T.source U.gauge) :=
  (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn
    (F.contMDiffOn_potential U.gauge 0)

variable (F) in
/-- The values of a one-form along the circles, as paths. -/
def path (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) :
    ℝ × EuclideanSpace ℝ (Fin 3) → PathSpace :=
  linePath ℓ (U.pull χ (U.component F a))

variable (F) in
/-- The place in the slice and the values of a connection along the circle. -/
def state (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ])
    (v : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) × PathSpace :=
  (v.2, linePath ℓ (U.pull χ (U.baseComponent F)) v + U.path F χ A v)

omit [FiniteDimensional ℝ E] in
theorem contDiff_path (hχ : IsShellWeight σ ρ R χ) {a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) : ContDiff ℝ ∞ (U.path F χ a) :=
  contDiff_linePath (U.contDiff_pull hχ (U.contMDiffOn_component ha))

omit [FiniteDimensional ℝ E] in
theorem contDiff_state (hχ : IsShellWeight σ ρ R χ) {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) : ContDiff ℝ ∞ (U.state F χ A) :=
  contDiff_snd.prodMk ((contDiff_linePath (U.contDiff_pull hχ U.contMDiffOn_baseComponent)).add
    (U.contDiff_path hχ hA))

/-- **The derivatives of the paths of a one-form.** -/
theorem exists_enorm_iteratedFDeriv_path_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hσ : σ < R / 2) (hR : R < ρ) (m : ℕ) : ∃ C : ℝ≥0, ∀ a, F.forms.IsSmooth a →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R →
        ‖iteratedFDeriv ℝ m (U.path F χ a) v‖ₑ ≤ C * U.average (F.forms.orderSize m a) v.2 := by
  obtain ⟨C, hC⟩ := U.exists_enorm_iteratedFDeriv_component_le (F := F) hχ hℓ hσ hR m
  refine ⟨C, fun a ha v hv hv' => ?_⟩
  refine (enorm_iteratedFDeriv_linePath_le hℓ (U.contDiff_pull hχ (U.contMDiffOn_component ha))
    m v).trans ((lintegral_mono fun s => hC a ha (v.1 + s, v.2) hv hv' m le_rfl).trans_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    U.lintegral_map_add hℓ ⟨hσ.trans_le hv, hv'.trans_lt hR⟩]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
variable (F) in
/-- The derivatives of the paths of the connection zero. -/
theorem exists_enorm_iteratedFDeriv_basePath_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), ‖v.2‖ ≤ R →
      ‖iteratedFDeriv ℝ m (linePath ℓ (U.pull χ (U.baseComponent F))) v‖ₑ ≤ C := by
  have hg := U.contDiff_pull hχ (U.contMDiffOn_baseComponent (F := F))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := 0) (b := ℓ)).prod (isCompact_closedBall
    (0 : EuclideanSpace ℝ (Fin 3)) R)).exists_bound_of_continuousOn
      (hg.continuous_iteratedFDeriv (m := m) (mod_cast le_top)).continuousOn
  refine ⟨C.toNNReal * ℓ.toNNReal, fun v hv => ?_⟩
  refine (enorm_iteratedFDeriv_linePath_le hℓ hg m v).trans
    ((lintegral_mono (g := fun _ => (C.toNNReal : ℝ≥0∞)) fun s => ?_).trans_eq ?_)
  · obtain ⟨n, hn⟩ := exists_add_period_mem hℓ (v.1 + s)
    have h1 := hC (v.1 + s + n * ℓ, v.2) ⟨hn, mem_closedBall_zero_iff.2 hv⟩
    have hz : (v.1 + s, v.2) + (n * ℓ, 0) = (v.1 + s + n * ℓ, v.2) := Prod.ext rfl (add_zero _)
    rw [← hz, U.iteratedFDeriv_pull_add_period hχ] at h1
    exact enorm_le_coe.2 (NNReal.coe_le_coe.1 (h1.trans (Real.le_coe_toNNReal C)))
  · rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.coe_mul]
    rfl

/-- **The derivatives of the values of a connection.** -/
theorem exists_enorm_iteratedFDeriv_state_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ)
    (hσ : σ < R / 2) (hR : R < ρ) (m : ℕ) : ∃ C : ℝ≥0, ∀ A, F.forms.IsSmooth A →
      ∀ v : ℝ × EuclideanSpace ℝ (Fin 3), R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ∀ K : ℝ≥0, 1 ≤ K →
        (∀ i, 1 ≤ i → i ≤ m → U.average (F.forms.orderSize i A) v.2 ≤ K ^ i) →
          ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i (U.state F χ A) v‖ₑ ≤ (C * K : ℝ≥0) ^ i := by
  choose B hB using U.exists_enorm_iteratedFDeriv_basePath_le F (R := R) hχ hℓ
  choose D hD using U.exists_enorm_iteratedFDeriv_path_le (F := F) hχ hℓ hσ hR
  let L : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × PathSpace :=
    .inl ℝ (EuclideanSpace ℝ (Fin 3)) PathSpace ∘L .snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))
  let J : PathSpace →L[ℝ] EuclideanSpace ℝ (Fin 3) × PathSpace := .inr ℝ _ _
  refine ⟨1 + ‖L‖₊ + ∑ i ∈ Finset.range (m + 1), ‖J‖₊ * (B i + D i),
    fun A hA v hv hv' K hK h i hi hi' => ?_⟩
  have h1 : ContDiff ℝ i (linePath ℓ (U.pull χ (U.baseComponent F))) :=
    (contDiff_linePath (U.contDiff_pull hχ U.contMDiffOn_baseComponent)).of_le (mod_cast le_top)
  have h2 : ContDiff ℝ i (U.path F χ A) := (U.contDiff_path hχ hA).of_le (mod_cast le_top)
  have h3 : U.state F χ A = fun v => L v +
      J (linePath ℓ (U.pull χ (U.baseComponent F)) v + U.path F χ A v) :=
    funext fun v => Prod.ext (add_zero _).symm (zero_add _).symm
  have hK' : (1 : ℝ≥0∞) ≤ K ^ i := one_le_pow₀ (ENNReal.one_le_coe_iff.2 hK)
  rw [h3]
  refine (enorm_iteratedFDeriv_add_le L.contDiff (J.contDiff.comp (h1.add h2)) v).trans ?_
  refine (add_le_add (b := ‖L‖₊ * (K : ℝ≥0∞) ^ i) (d := ‖J‖₊ * (B i + D i) * (K : ℝ≥0∞) ^ i)
    ?_ ?_).trans ?_
  · exact (ENNReal.coe_le_coe.2 (norm_iteratedFDeriv_clm_le L hi _)).trans
      (le_mul_of_one_le_right' hK')
  · refine (enorm_iteratedFDeriv_comp_left_le J (h1.add h2) v).trans ?_
    rw [mul_assoc, add_mul]
    refine mul_le_mul' le_rfl ((enorm_iteratedFDeriv_add_le h1 h2 v).trans (add_le_add ?_ ?_))
    · exact (hB i v hv').trans (le_mul_of_one_le_right' hK')
    · exact (hD i A hA v hv hv').trans (mul_le_mul' le_rfl (h i hi hi'))
  · rw [← add_mul, ENNReal.coe_mul, mul_pow]
    refine mul_le_mul' ?_ le_rfl
    rw [← ENNReal.coe_add, ← ENNReal.coe_mul, ← ENNReal.coe_add, ← ENNReal.coe_pow,
      ENNReal.coe_le_coe]
    refine le_trans ?_ (le_self_pow₀ (le_self_add.trans le_self_add)
      (Nat.one_le_iff_ne_zero.1 hi))
    exact add_le_add le_add_self (Finset.single_le_sum (f := fun i => ‖J‖₊ * (B i + D i))
      (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hi')))

omit [FiniteDimensional ℝ E] in
theorem path_add (hχ : IsShellWeight σ ρ R χ) {a b : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (ha : F.forms.IsSmooth a) (hb : F.forms.IsSmooth b) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    U.path F χ (a + b) v = U.path F χ a v + U.path F χ b v := by
  rw [path, path, path, ← linePath_fun_add
    (U.contDiff_pull hχ (U.contMDiffOn_component ha)).continuous
    (U.contDiff_pull hχ (U.contMDiffOn_component hb)).continuous]
  refine congrFun (congrArg (linePath ℓ) (funext fun v => ?_)) v
  simp [pull, component, MetricBundle.read]

omit [FiniteDimensional ℝ E] in
theorem path_smul (hχ : IsShellWeight σ ρ R χ) {a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (t : ℝ)
    (ha : F.forms.IsSmooth a) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    U.path F χ (t • a) v = t • U.path F χ a v := by
  rw [path, path, ← linePath_fun_smul t
    (U.contDiff_pull hχ (U.contMDiffOn_component ha)).continuous]
  refine congrFun (congrArg (linePath ℓ) (funext fun v => ?_)) v
  simp [pull, component, MetricBundle.read, smul_comm t]

omit [FiniteDimensional ℝ E] in
theorem state_add (hχ : IsShellWeight σ ρ R χ) {A a : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]}
    (hA : F.forms.IsSmooth A) (ha : F.forms.IsSmooth a) (v : ℝ × EuclideanSpace ℝ (Fin 3)) :
    U.state F χ (A + a) v = U.state F χ A v + (0, U.path F χ a v) := by
  rw [state, state, U.path_add hχ hA ha, ← add_assoc]
  exact Prod.ext (add_zero _).symm rfl

/-- The size of the paths of a one-form. -/
theorem exists_enorm_path_le (hχ : IsShellWeight σ ρ R χ) (hℓ : 0 < ℓ) (hσ : σ < R / 2)
    (hR : R < ρ) : ∃ C : ℝ≥0, ∀ a, F.forms.IsSmooth a → ∀ v : ℝ × EuclideanSpace ℝ (Fin 3),
      R / 2 ≤ ‖v.2‖ → ‖v.2‖ ≤ R → ‖((0 : EuclideanSpace ℝ (Fin 3)), U.path F χ a v)‖ₑ ≤
        C * U.average (fun x => ‖a x‖ₑ) v.2 := by
  obtain ⟨C, hC⟩ := U.exists_enorm_iteratedFDeriv_path_le (F := F) hχ hℓ hσ hR 0
  refine ⟨C, fun a ha v hv hv' => le_trans (le_of_eq ?_) (hC a ha v hv hv')⟩
  rw [← ofReal_norm, ← ofReal_norm, norm_iteratedFDeriv_zero, Prod.norm_def, norm_zero,
    max_eq_right (norm_nonneg _)]

end FlatTube

end FurtherProofs.InstantonKnot
