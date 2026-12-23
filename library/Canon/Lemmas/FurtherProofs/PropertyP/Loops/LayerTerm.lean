/-
The gradient of the holonomy round the loops of a layer.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.SliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathSpread
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Majorant
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Perturbation

/-!
# The term of a layer of loops

The average of minus the real part of the holonomy over the loops of a layer is an invariant
function of the connections.  Its gradient at a point is the imaginary part of the holonomy round
the loop through the point, times the weight, in the direction of the loop.

## Main definitions

* `FurtherProofs.PropertyP.LoopLayer.sliceTerm`: the gradient as a term of the equation of
  critical points.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {e : Fin 3 → (x : N) → TangentSpace I x} {G : Type*} [Group G] [MulAction G N]
  {he : IsLocalFrameOn I E ∞ e univ} {q : G → ℍ[ℝ]}

namespace LoopLayer

variable (L : LoopLayer he q)

/-- The gradient. -/
def term (A : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (x : N) : ℍ[ℝ] :=
  if i = L.direction then L.weight x • (L.holonomy A x).im else 0

/-- The derivative of the gradient. -/
def termDeriv (A a : Fin 3 → N → ℍ[ℝ]) (i : Fin 3) (x : N) : ℍ[ℝ] :=
  if i = L.direction then L.weight x • (L.holonomyDeriv A a x).im else 0

theorem weight_eq_zero {x : N} (hx : x ∉ L.region) : L.weight x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (L.tsupport_weight_subset h)

/-- A function which is smooth on the layer, times the weight. -/
theorem contMDiff_weight_smul {F : ℝ × N → ℍ[ℝ]} (hF : ∀ z : ℝ × N, z.2 ∈ L.region →
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ F z) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => L.weight z.2 • F z := fun z => by
  by_cases hz : z.2 ∈ L.region
  · exact (L.contMDiff_weight.comp contMDiff_snd z).smul (hF z hz)
  · have h1 : L.weight =ᶠ[𝓝 z.2] 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun h => hz (L.tsupport_weight_subset h)
    refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto z).eventually h1] with y hy
    rw [hy, Pi.zero_apply, zero_smul]

variable {L} {A a : ℝ → Fin 3 → N → ℍ[ℝ]}

theorem contMDiffAt_along (hA : IsConnectionPath I q A) {z : ℝ × N} (hz : z.2 ∈ L.region) (s : ℝ) :
    ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun p : (ℝ × N) × ℝ => L.along (A p.1.1) p.1.2 p.2) (z, s) := by
  have h1 : ContMDiffAt ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) I ∞
      (fun p : (ℝ × N) × ℝ => L.flow p.2 p.1.2) (z, s) :=
    (L.contMDiffAt_flow s hz).comp_of_eq
      (contMDiffAt_snd.prodMk (contMDiffAt_snd.comp (z, s) contMDiffAt_fst)) rfl
  have h2 := (hA.contMDiff L.direction).contMDiffAt.comp (z, s)
    ((contMDiffAt_fst.comp (z, s) contMDiffAt_fst).prodMk h1)
  exact (L.speed • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.contMDiffAt.comp (z, s) h2

theorem eventually_isImaginaryPath_along (hA : IsConnectionPath I q A) {z : ℝ × N}
    (hz : z.2 ∈ L.region) : ∀ᶠ y in 𝓝 z, IsImaginaryPath (L.along (A y.1) y.2) := by
  filter_upwards [(continuous_snd.tendsto z).eventually (L.isOpen_region.mem_nhds hz)] with y hy
    using isImaginaryPath_along (hA.isConnection y.1) hy

theorem contMDiffAt_holonomy [BoundarylessManifold I N] (hA : IsConnectionPath I q A) {z : ℝ × N}
    (hz : z.2 ∈ L.region) : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : ℝ × N => L.holonomy (A z.1) z.2) z :=
  contMDiffAt_transport (eventually_isImaginaryPath_along hA hz) fun s _ =>
    contMDiffAt_along hA hz s

theorem contMDiffAt_holonomyDeriv [BoundarylessManifold I N] (hA : IsConnectionPath I q A)
    (ha : IsConnectionPath I q a) {z : ℝ × N} (hz : z.2 ∈ L.region) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z : ℝ × N => L.holonomyDeriv (A z.1) (a z.1) z.2) z :=
  contMDiffAt_transportDeriv (eventually_isImaginaryPath_along hA hz)
    (eventually_isImaginaryPath_along ha hz) (fun s _ => contMDiffAt_along hA hz s) fun s _ =>
      contMDiffAt_along ha hz s

/-- The derivative of the holonomy along a path of connections. -/
theorem hasDerivAt_holonomy (hA : IsConnectionPath I q A) {x : N} (hx : x ∈ L.region) (t : ℝ) :
    HasDerivAt (fun s => L.holonomy (A s) x)
      (L.holonomyDeriv (A t) (fun j y => deriv (fun s => A s j y) t) x) t := by
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => L.along (A p.1) x p.2) (t, s) := fun s _ => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × ℝ => ((p.1, x), p.2)) (t, s) :=
      (contDiff_fst.contMDiff.contMDiffAt.prodMk contMDiffAt_const).prodMk
        contDiff_snd.contMDiff.contMDiffAt
    exact ((contMDiffAt_along hA (z := (t, x)) hx s).comp (t, s) h2).contDiffAt.of_le
      (m := 1) (by simp)
  have h3 : ∀ᶠ s in 𝓝 t, IsImaginaryPath (L.along (A s) x) :=
    Eventually.of_forall fun s => isImaginaryPath_along (hA.isConnection s) hx
  have h4 : DifferentiableAt ℝ (fun s => L.holonomy (A s) x) t :=
    (contDiffAt_transport 1 h3 h1).differentiableAt (by simp)
  refine h4.hasDerivAt.congr_deriv ?_
  rw [← fderiv_apply_one_eq_deriv]
  refine (fderiv_transport h3 h1 1).trans ?_
  refine congrArg (transportDeriv (L.along (A t) x)) (funext fun s => ?_)
  have h5 : DifferentiableAt ℝ (fun r => A r L.direction (L.flow s x)) t :=
    ((hA.contMDiff L.direction).comp (contMDiff_id.prodMk contMDiff_const)).contDiff.contDiffAt
      |>.differentiableAt (by simp)
  rw [fderiv_apply_one_eq_deriv]
  exact deriv_const_smul L.speed h5

/-- A function with the values of the holonomy, times the weight, as a path of connections. -/
private theorem isConnectionPath_weight_smul (hq : ∀ g, q g ≠ 0) {F : ℝ → N → ℍ[ℝ]}
    (hF : ∀ z : ℝ × N, z.2 ∈ L.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : ℝ × N => F z.1 z.2) z)
    (hF' : ∀ t x g, x ∈ L.region → F t (g • x) = q g * F t x * (q g)⁻¹) :
    IsConnectionPath I q fun t (i : Fin 3) x =>
      if i = L.direction then L.weight x • (F t x).im else 0 := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun z : ℝ × N =>
      L.weight z.2 • (F z.1 z.2).im := L.contMDiff_weight_smul fun z hz =>
    imaginaryPart.contMDiff.contMDiffAt.comp z (hF z hz)
  refine ⟨fun t i => ?_, fun i => ?_⟩
  · by_cases hi : i = L.direction
    · simp only [hi, if_true]
      refine ⟨h1.comp (contMDiff_const.prodMk contMDiff_id), fun x => by simp, fun g x => ?_⟩
      beta_reduce
      by_cases hx : x ∈ L.region
      · rw [L.weight_smul, hF' t x g hx, im_conj (hq g), mul_smul_comm, smul_mul_assoc]
      · rw [L.weight_smul, L.weight_eq_zero hx, zero_smul, zero_smul, mul_zero, zero_mul]
    · simp only [hi, if_false]
      exact ⟨contMDiff_const, fun x => rfl, fun g x => by simp⟩
  · by_cases hi : i = L.direction
    · simpa only [hi, if_true] using h1
    · simpa only [hi, if_false] using contMDiff_const

omit [TopologicalSpace N] in
/-- The size of a form in the direction of the loops. -/
private theorem formSize_ite (k : Fin 3) (F : N → ℍ[ℝ]) (x : N) :
    formSize (fun i x => if i = k then F x else 0) x = ‖F x‖ₑ := by
  rw [formSize, Finset.sum_eq_single k (fun i _ hi => by simp [hi]) (by simp), if_pos rfl]

variable (L) in
theorem exists_enorm_weight_le [CompactSpace N] : ∃ W : ℝ≥0, ∀ x, ‖L.weight x‖ₑ ≤ W := by
  obtain ⟨W, hW⟩ := isCompact_univ.exists_bound_of_continuousOn
    L.contMDiff_weight.continuous.continuousOn
  refine ⟨W.toNNReal, fun x => ?_⟩
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hW x (mem_univ x))

variable (L) in
/-- The size of a function, times the weight. -/
private theorem enorm_weight_smul_le {W : ℝ≥0} (hW : ∀ x, ‖L.weight x‖ₑ ≤ W) {x : N} {v : ℍ[ℝ]}
    {C : ℝ≥0∞} (hv : x ∈ L.region → ‖v‖ₑ ≤ C) : ‖L.weight x • v‖ₑ ≤ W * C := by
  by_cases hx : x ∈ L.region
  · rw [enorm_smul]
    exact mul_le_mul' (hW x) (hv hx)
  · rw [L.weight_eq_zero hx, zero_smul, enorm_zero]
    exact zero_le

private theorem enorm_im_le (v : ℍ[ℝ]) : ‖v.im‖ₑ ≤ ‖v‖ₑ :=
  enorm_le_iff_norm_le.2 (norm_im_le v)

variable (L) [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

omit [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
private theorem sum_inner_termDeriv {A a b : Fin 3 → N → ℍ[ℝ]} (hb : IsConnection I q b) (x : N) :
    ∑ i, ⟪L.termDeriv A a i x, b i x⟫ = L.weight x * ⟪L.holonomyDeriv A a x, b L.direction x⟫ := by
  rw [Finset.sum_eq_single L.direction (fun i _ hi => by simp [termDeriv, hi]) (by simp), termDeriv,
    if_pos rfl, real_inner_smul_left]
  refine congrArg _ ?_
  rw [Quaternion.inner_def, Quaternion.inner_def]
  simp [(hb L.direction).2.1 x]

omit [CompactSpace N] [BoundarylessManifold I N] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace N] [BorelSpace N] in
/-- The derivative of the gradient has symmetric means over the loops. -/
private theorem integral_loop (hq : ∀ g, q g ≠ 0) {A a b : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (ha : IsConnection I q a) (hb : IsConnection I q b) {x : N}
    (hx : x ∈ L.region) : ∫ s in (0 : ℝ)..1, L.weight (L.flow s x) *
      (⟪L.holonomyDeriv A a (L.flow s x), b L.direction (L.flow s x)⟫ -
        ⟪L.holonomyDeriv A b (L.flow s x), a L.direction (L.flow s x)⟫) = 0 := by
  rcases eq_or_ne L.speed 0 with h0 | h0
  · have h1 : ∀ (a : Fin 3 → N → ℍ[ℝ]) y, L.holonomyDeriv A a y = 0 := fun a y => by
      have h2 : L.along a y = (0 : ℝ) • L.along a y := by
        ext1 s
        simp [along, h0]
      rw [holonomyDeriv, h2, transportDeriv_smul, zero_smul]
    simp only [h1, inner_zero_left, sub_zero, mul_zero, intervalIntegral.integral_zero]
  · have hpA := isImaginaryPath_along hA hx
    have h := hpA.integral_inner_transportDeriv_sub (periodic_along hq hA hx)
      (isImaginaryPath_along ha hx) (periodic_along hq ha hx) (isImaginaryPath_along hb hx)
      (periodic_along hq hb hx)
    have h1 : ∀ s, L.weight (L.flow s x) *
        (⟪L.holonomyDeriv A a (L.flow s x), b L.direction (L.flow s x)⟫ -
          ⟪L.holonomyDeriv A b (L.flow s x), a L.direction (L.flow s x)⟫) =
        L.weight x * L.speed⁻¹ * (⟪transportDeriv (fun r => L.along A x (s + r))
          (fun r => L.along a x (s + r)), L.along b x s⟫ - ⟪L.along a x s,
            transportDeriv (fun r => L.along A x (s + r)) (fun r => L.along b x (s + r))⟫) :=
      fun s => by
        have h2 : ∀ c : Fin 3 → N → ℍ[ℝ],
            c L.direction (L.flow s x) = L.speed⁻¹ • L.along c x s := fun c => by
          rw [along, smul_smul, inv_mul_cancel₀ h0, one_smul]
        rw [L.weight_flow s hx, holonomyDeriv, holonomyDeriv, along_flow hx, along_flow hx,
          along_flow hx, h2 a, h2 b, real_inner_smul_right, real_inner_smul_right,
          real_inner_comm _ (L.along a x s)]
        ring
    simp only [h1]
    rw [intervalIntegral.integral_const_mul, h, mul_zero]

/-- The derivative of the gradient is symmetric. -/
private theorem integral_inner_termDeriv (ht : IsTwist e q) {A a b : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (ha : IsConnection I q a) (hb : IsConnection I q b) :
    ∫ x, ∑ i, ⟪L.termDeriv A a i x, b i x⟫ ∂frameVolume e =
      ∫ x, ∑ i, ⟪a i x, L.termDeriv A b i x⟫ ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hs : ∀ {a b : Fin 3 → N → ℍ[ℝ]}, IsConnection I q a → IsConnection I q b →
      Integrable (fun x => ∑ i, ⟪L.termDeriv A a i x, b i x⟫) (frameVolume e) := by
    intro a b ha hb
    have h : ∀ i, Continuous (L.termDeriv A a i) := fun i =>
      ((isConnectionPath_weight_smul ht.ne_zero (fun z hz => contMDiffAt_holonomyDeriv hA.path
        ha.path hz) fun t x g hx => holonomyDeriv_smul_point ht.ne_zero hA ha hx g
          ).isConnection 0 i).1.continuous
    exact (continuous_finsetSum _ fun i _ => (h i).inner (hb i).1.continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [real_inner_comm _ (a _ _)]
  rw [← sub_eq_zero, ← integral_sub (hs ha hb) (hs hb ha)]
  have h1 : ∀ x, ∑ i, ⟪L.termDeriv A a i x, b i x⟫ - ∑ i, ⟪L.termDeriv A b i x, a i x⟫ =
      L.weight x * (⟪L.holonomyDeriv A a x, b L.direction x⟫ -
        ⟪L.holonomyDeriv A b x, a L.direction x⟫) := fun x => by
    rw [L.sum_inner_termDeriv hb, L.sum_inner_termDeriv ha, mul_sub]
  refine L.integral_eq_zero ((hs ha hb).sub (hs hb ha)) (fun x hx => ?_) fun x hx => ?_
  · rw [h1, L.weight_eq_zero hx, zero_mul]
  · simp only [h1]
    exact L.integral_loop ht.ne_zero hA ha hb hx

omit [CompactSpace N] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace N] [BorelSpace N] in
/-- The gradient is orthogonal to the infinitesimal gauge transformations. -/
private theorem covDivergence_term (ht : IsTwist e q) {A : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (x : N) : covDivergence he A (L.term A) x = 0 := by
  have h0 : ∀ i ≠ L.direction, L.term A i = fun _ => 0 := fun i hi => funext fun y => if_neg hi
  rw [covDivergence, Finset.sum_eq_single L.direction (fun i _ hi => by
    rw [h0 i hi, frameDeriv_fun_const]
    simp [Ring.lie_def]) (by simp)]
  have hF : L.term A L.direction = fun y => L.weight y • (L.holonomy A y).im :=
    funext fun y => if_pos rfl
  have hFs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (L.term A L.direction) :=
    ((isConnectionPath_weight_smul ht.ne_zero (fun z hz => contMDiffAt_holonomy hA.path hz)
      fun t x g hx => holonomy_smul_point ht.ne_zero hA hx g).isConnection 0 _).1
  rw [hF] at hFs ⊢
  by_cases hx : x ∈ L.region
  · rcases eq_or_ne L.speed 0 with hs | hs
    · have h1 : ∀ y, (L.holonomy A y).im = 0 := fun y => by
        have h2 : L.along A y = 0 := funext fun s => by simp [along, hs]
        have h3 := IsImaginaryPath.zero.eq_transport_mul (u := fun _ => 1)
          (fun s => by simpa using hasDerivAt_const s (1 : ℍ[ℝ])) 1
        rw [mul_one] at h3
        rw [holonomy, h2, ← h3, Quaternion.im_one]
      simp only [h1, smul_zero]
      rw [frameDeriv_fun_const]
      simp [Ring.lie_def]
    · have hb := isImaginaryPath_along hA hx
      have h1 := L.hasDerivAt_comp_flow hx 0 (hFs.mdifferentiable (by simp) _)
      have h2 := (L.weight x • imaginaryPart).hasFDerivAt.comp_hasDerivAt 0
        (hb.hasDerivAt_transport_comp_add (periodic_along ht.ne_zero hA hx) 0)
      have h3 : (fun s => L.weight (L.flow s x) • (L.holonomy A (L.flow s x)).im) =
          (L.weight x • imaginaryPart) ∘ fun s => transport (fun r => L.along A x (s + r)) 1 :=
        funext fun s => by
          rw [L.weight_flow s hx, holonomy, along_flow hx]
          rfl
      rw [h3] at h1
      have h4 := h1.unique h2
      have h5 : ∀ h b : ℍ[ℝ], imaginaryPart (h * b - b * h) + (b * h.im - h.im * b) = 0 :=
        fun h b => by ext <;> simp <;> ring
      simp only [zero_add, L.flow_zero hx] at h4
      rw [L.frameDivergence_eq_zero hx, zero_smul, add_zero]
      refine (smul_eq_zero.1 ?_).resolve_left hs
      have h6 : L.speed • ⁅A L.direction x, L.weight x • (L.holonomy A x).im⁆ = L.weight x •
          (L.along A x 0 * (L.holonomy A x).im - (L.holonomy A x).im * L.along A x 0) := by
        simp only [along, L.flow_zero hx, Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc,
          smul_comm L.speed]
      rw [smul_add, h4, h6]
      exact (smul_add (L.weight x) _ _).symm.trans
        ((congrArg _ (h5 (L.holonomy A x) (L.along A x 0))).trans (smul_zero _))
  · have h1 : (fun y => L.weight y • (L.holonomy A y).im) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hx (L.tsupport_weight_subset h)]
        with y hy
      rw [hy, Pi.zero_apply, zero_smul]
    have h2 : frameDeriv e L.direction (fun y => L.weight y • (L.holonomy A y).im) x = 0 := by
      rw [frameDeriv, h1.mfderiv_eq]
      exact frameDeriv_fun_const e L.direction (0 : ℍ[ℝ]) x
    rw [h2]
    simp [L.weight_eq_zero hx, Ring.lie_def]

/-- **The term of a layer.** -/
def sliceTerm (ht : IsTwist e q) : SliceTerm he q where
  toFun := L.term
  deriv := L.termDeriv
  majorant := ((L.exists_enorm_weight_le.choose + 3) * ‖L.speed‖₊) • L.majorant
  bound := L.exists_enorm_weight_le.choose
  isConnectionPath hA := isConnectionPath_weight_smul ht.ne_zero
    (fun z hz => contMDiffAt_holonomy hA hz) fun t x g hx =>
      holonomy_smul_point ht.ne_zero (hA.isConnection t) hx g
  isConnectionPath_deriv hA ha := isConnectionPath_weight_smul ht.ne_zero
    (fun z hz => contMDiffAt_holonomyDeriv hA ha hz) fun t x g hx =>
      holonomyDeriv_smul_point ht.ne_zero (hA.isConnection t) (ha.isConnection t) hx g
  hasDerivAt t i x hA := by
    by_cases hi : i = L.direction
    · simp only [term, termDeriv, hi, if_true]
      by_cases hx : x ∈ L.region
      · exact (L.weight x • imaginaryPart).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_holonomy hA hx t)
      · simp only [L.weight_eq_zero hx, zero_smul]
        exact hasDerivAt_const t _
    · simp only [term, termDeriv, hi, if_false]
      exact hasDerivAt_const t _
  deriv_add hA ha hb := by
    ext1 i
    ext1 x
    by_cases hi : i = L.direction
    · simp only [termDeriv, hi, if_true, Pi.add_apply]
      by_cases hx : x ∈ L.region
      · rw [holonomyDeriv_add hA ha hb hx, ← smul_add]
        exact congrArg _ (map_add imaginaryPart _ _)
      · simp only [L.weight_eq_zero hx, zero_smul, add_zero]
    · simp only [termDeriv, hi, if_false, Pi.add_apply, add_zero]
  deriv_smul c hA ha := by
    ext1 i
    ext1 x
    by_cases hi : i = L.direction
    · simp only [termDeriv, hi, if_true, Pi.smul_apply, holonomyDeriv_smul]
      rw [smul_comm c]
      exact congrArg _ (map_smul imaginaryPart _ _)
    · simp only [termDeriv, hi, if_false, Pi.smul_apply, smul_zero]
  formSize_le x hA := by
    refine (formSize_ite L.direction (fun x => L.weight x • (L.holonomy _ x).im) x).trans_le ?_
    refine (L.enorm_weight_smul_le L.exists_enorm_weight_le.choose_spec (C := 1) fun hx =>
      (enorm_im_le _).trans ?_).trans_eq (mul_one _)
    rw [← ofReal_norm, holonomy, (isImaginaryPath_along hA hx).norm_transport, ENNReal.ofReal_one]
  formSize_deriv_le {A a} x hA ha := by
    refine (formSize_ite L.direction (fun x => L.weight x • (L.holonomyDeriv A a x).im) x).trans_le
      ((L.enorm_weight_smul_le L.exists_enorm_weight_le.choose_spec fun hx =>
        (enorm_im_le _).trans (enorm_holonomyDeriv_le hA ha hx)).trans ?_)
    rw [Majorant.smul_toFun, ENNReal.coe_mul, mul_assoc, ENNReal.coe_add]
    exact mul_le_mul' le_self_add le_rfl
  formSize_deriv_sub_le {A a b} x hA ha hb := by
    have h : L.termDeriv (A + b) a - L.termDeriv A a = fun i x => if i = L.direction then
        L.weight x • (L.holonomyDeriv (A + b) a x - L.holonomyDeriv A a x).im else 0 := by
      ext1 i
      ext1 x
      by_cases hi : i = L.direction
      · simp only [Pi.sub_apply, termDeriv, hi, if_true, ← smul_sub]
        exact congrArg _ (map_sub imaginaryPart _ _).symm
      · simp only [Pi.sub_apply, termDeriv, hi, if_false, sub_zero]
    rw [h, formSize_ite L.direction]
    refine (L.enorm_weight_smul_le L.exists_enorm_weight_le.choose_spec fun hx =>
      (enorm_im_le _).trans (enorm_holonomyDeriv_add_sub_le hA ha hb hx)).trans ?_
    set W := L.exists_enorm_weight_le.choose
    calc (W : ℝ≥0∞) * (3 * (‖L.speed‖ₑ * L.sweep (formSize b) x) *
          (‖L.speed‖ₑ * L.sweep (formSize a) x))
        = W * ‖L.speed‖ₑ * L.sweep (formSize b) x *
          (3 * ‖L.speed‖ₑ * L.sweep (formSize a) x) := by ring
      _ ≤ _ := by
        rw [Majorant.smul_toFun, Majorant.smul_toFun, ENNReal.coe_mul, ENNReal.coe_add]
        exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
          (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
  formSize_mul_sub_le {A B f} x hA hB hf hft := by
    have h : (fun i y => f y * L.term B i y - L.term A i y * f y) = fun i x =>
        if i = L.direction then L.weight x • (f x * (L.holonomy B x).im -
          (L.holonomy A x).im * f x) else 0 := by
      ext1 i
      ext1 x
      by_cases hi : i = L.direction
      · simp only [term, hi, if_true, smul_sub, mul_smul_comm, smul_mul_assoc]
      · simp only [term, hi, if_false, mul_zero, zero_mul, sub_zero]
    rw [h, formSize_ite L.direction]
    refine (L.enorm_weight_smul_le L.exists_enorm_weight_le.choose_spec fun hx =>
      (enorm_le_iff_norm_le.2 (norm_mul_im_sub_le _ _ _)).trans
        (enorm_mul_holonomy_sub_le ht.ne_zero hA hB hf hft hx)).trans ?_
    rw [Majorant.smul_toFun, ENNReal.coe_mul, mul_assoc, ENNReal.coe_add]
    exact mul_le_mul' le_self_add le_rfl
  integral_inner_deriv hA ha hb := L.integral_inner_termDeriv ht hA ha hb
  covDivergence_eq_zero x hA := L.covDivergence_term ht hA x

end LoopLayer

end FurtherProofs.PropertyP
