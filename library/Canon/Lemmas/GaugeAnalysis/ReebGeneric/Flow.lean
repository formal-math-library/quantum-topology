/-
The Reeb flows of the conformal changes of a contact form.
-/
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.FlowFamily
import Canon.Lemmas.GaugeAnalysis.ReebGeneric.Model

/-!
# Reeb flows in a contact model

The flows of the fields `C.field G` preserve the submanifold, the form `exp G • form` and its
differential, and they depend smoothly on finitely many parameters in `G` and continuously, with
all derivatives, on `G`.

## Main results

* `GaugeAnalysis.ReebGeneric.ContactModel.flow_mem`.
* `GaugeAnalysis.ReebGeneric.ContactModel.scaled_flow`.
* `GaugeAnalysis.ReebGeneric.ContactModel.variation_flow`.
* `GaugeAnalysis.ReebGeneric.ContactModel.hasJets_sliceFlow`.
-/

open Set Filter Topology Function LipschitzFlow SmoothFlow
open scoped ContDiff InnerProductSpace NNReal

noncomputable section

namespace GaugeAnalysis.ReebGeneric.ContactModel

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (C : ContactModel E) (G : SmoothFun E) {z : E}

theorem hasCompactSupport_field : HasCompactSupport (C.field G) :=
  HasCompactSupport.intro C.isCompact_tsupport_cutoff fun _ hz => C.field_eq_zero G hz

/-- The flow of the Reeb field of `exp G • form`. -/
def flow : ℝ → E → E :=
  (exists_contDiff_flow (C.contDiff_field G.smooth) (C.hasCompactSupport_field G)).choose

theorem contDiff_flow : ContDiff ℝ ∞ fun p : ℝ × E => C.flow G p.1 p.2 :=
  (exists_contDiff_flow (C.contDiff_field G.smooth)
    (C.hasCompactSupport_field G)).choose_spec.1

theorem flow_zero (z : E) : C.flow G 0 z = z :=
  (exists_contDiff_flow (C.contDiff_field G.smooth)
    (C.hasCompactSupport_field G)).choose_spec.2.1 z

theorem hasDerivAt_flow (t : ℝ) (z : E) :
    HasDerivAt (fun s => C.flow G s z) (C.field G (C.flow G t z)) t :=
  (exists_contDiff_flow (C.contDiff_field G.smooth)
    (C.hasCompactSupport_field G)).choose_spec.2.2.1 t z

theorem flow_add (s t : ℝ) (z : E) : C.flow G (s + t) z = C.flow G s (C.flow G t z) :=
  (exists_contDiff_flow (C.contDiff_field G.smooth)
    (C.hasCompactSupport_field G)).choose_spec.2.2.2.1 s t z

theorem flow_neg_flow (t : ℝ) (z : E) : C.flow G (-t) (C.flow G t z) = z := by
  rw [← C.flow_add, neg_add_cancel, C.flow_zero]

theorem contDiff_flow_time (t : ℝ) : ContDiff ℝ ∞ (C.flow G t) :=
  (C.contDiff_flow G).comp (contDiff_const.prodMk contDiff_id)

theorem continuous_flow_orbit (z : E) : Continuous fun t => C.flow G t z :=
  continuous_iff_continuousAt.2 fun t => (C.hasDerivAt_flow G t z).continuousAt

/-- The derivative of the time `t` map. -/
def flowDeriv (t : ℝ) (z : E) : E →L[ℝ] E := fderiv ℝ (C.flow G t) z

theorem hasFDerivAt_flow (t : ℝ) (z : E) : HasFDerivAt (C.flow G t) (C.flowDeriv G t z) z :=
  ((C.contDiff_flow_time G t).differentiable (by simp) z).hasFDerivAt

theorem flowDeriv_zero (z : E) : C.flowDeriv G 0 z = ContinuousLinearMap.id ℝ E := by
  rw [flowDeriv, show C.flow G 0 = id from funext (C.flow_zero G), fderiv_id]

theorem flowDeriv_add (s t : ℝ) (z : E) :
    C.flowDeriv G (s + t) z = (C.flowDeriv G s (C.flow G t z)).comp (C.flowDeriv G t z) := by
  rw [flowDeriv, show C.flow G (s + t) = C.flow G s ∘ C.flow G t from funext (C.flow_add G s t)]
  exact ((C.hasFDerivAt_flow G s _).comp z (C.hasFDerivAt_flow G t z)).fderiv

theorem flowDeriv_neg_apply (t : ℝ) (z v : E) :
    C.flowDeriv G (-t) (C.flow G t z) (C.flowDeriv G t z v) = v := by
  rw [← ContinuousLinearMap.comp_apply, ← C.flowDeriv_add, neg_add_cancel, C.flowDeriv_zero]
  rfl

theorem hasDerivAt_flowDeriv (t : ℝ) (z v : E) :
    HasDerivAt (fun s => C.flowDeriv G s z v)
      (fderiv ℝ (C.field G) (C.flow G t z) (C.flowDeriv G t z v)) t :=
  hasDerivAt_fderiv_flow ((C.contDiff_field G.smooth).differentiable (by simp))
    (C.contDiff_flow G) (C.hasDerivAt_flow G) t z v

/-- The flow carries the field to itself. -/
theorem flowDeriv_field (t : ℝ) (z : E) :
    C.flowDeriv G t z (C.field G z) = C.field G (C.flow G t z) := by
  have h1 : HasDerivAt (fun s => C.flow G t (C.flow G s z))
      (C.flowDeriv G t z (C.field G z)) 0 := by
    have h := C.hasDerivAt_flow G 0 z
    rw [C.flow_zero] at h
    have hf := C.hasFDerivAt_flow G t z
    rw [← C.flow_zero G z] at hf
    exact hf.comp_hasDerivAt 0 h |>.congr_deriv (by rw [C.flow_zero])
  have h2 : HasDerivAt (fun s => C.flow G (t + s) z) (C.field G (C.flow G t z)) 0 := by
    have h := (C.hasDerivAt_flow G (t + 0) z).comp_const_add t 0
    rwa [add_zero] at h
  exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    (C.flow_add G t s z).symm))

/-! ### Invariance of the submanifold -/

/-- A flow line of a tangent field which starts on the submanifold stays on it for small times. -/
theorem eventually_flow_mem (hz : z ∈ C.carrier) : ∀ᶠ t in 𝓝 0, C.flow G t z ∈ C.carrier := by
  set f : E → E := fun y => C.field G y - C.P y (C.field G y) with hf
  have hfs : ContDiff ℝ ∞ f := (C.contDiff_field G.smooth).sub
    (C.contDiff_P.clm_apply (C.contDiff_field G.smooth))
  have hf0 : ∀ y ∈ C.carrier, f y = 0 := fun y hy => by
    rw [hf]; exact sub_eq_zero.2 (C.tangent_field G hy).symm
  obtain ⟨K, U, hU, hlip⟩ :=
    ((hfs.contDiffAt (x := z)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  set w : ℝ → E := fun t => C.flow G t z - C.proj (C.flow G t z) with hw
  have hwd : ∀ t, HasDerivAt w (f (C.flow G t z)) t := fun t =>
    (C.hasDerivAt_flow G t z).sub
      ((C.hasFDerivAt_proj _).comp_hasDerivAt t (C.hasDerivAt_flow G t z))
  have hw0 : w 0 = 0 := by simp [hw, C.flow_zero, C.proj_eq z hz]
  have hlim : Tendsto (fun t => C.flow G t z) (𝓝 0) (𝓝 z) := by
    have h := (C.continuous_flow_orbit G z).tendsto 0
    rwa [C.flow_zero] at h
  have hlim' : Tendsto (fun t => C.proj (C.flow G t z)) (𝓝 0) (𝓝 z) := by
    have h := (C.contDiff_proj.continuous.tendsto z).comp hlim
    rwa [C.proj_eq z hz] at h
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hlim.eventually (C.mem_nhd_nhds hz)).and ((hlim.eventually hU).and (hlim'.eventually hU)))
  have hest : ∀ t ∈ Metric.ball (0 : ℝ) δ, ‖f (C.flow G t z)‖ ≤ K * ‖w t‖ := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hball t ht
    have h := hlip.norm_sub_le h2 h3
    rwa [hf0 _ (C.proj_mem _ h1), sub_zero] at h
  refine Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun t ht => ?_⟩
  have ht' : |t| < δ := by simpa [Real.dist_eq] using ht
  have hsmall : ∀ s : ℝ, |s| ≤ |t| → s ∈ Metric.ball (0 : ℝ) δ := fun s hs => by
    simpa [Real.dist_eq] using lt_of_le_of_lt hs ht'
  have hc : Continuous w := continuous_iff_continuousAt.2 fun s => (hwd s).continuousAt
  have hwt : w t = 0 := by
    rcases le_or_gt 0 t with h0 | h0
    · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right hc.continuousOn
        (fun s _ => (hwd s).hasDerivWithinAt) hw0
        (fun s hs => hest s (hsmall s (by
          rw [abs_of_nonneg hs.1, abs_of_nonneg h0]; exact hs.2.le))) t ⟨h0, le_rfl⟩
    · have hd : ∀ s, HasDerivAt (fun s => w (-s)) (-f (C.flow G (-s) z)) s := fun s => by
        have h := (hwd (-s)).scomp s (hasDerivAt_neg s)
        simpa [Function.comp_def] using h
      have h := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (a := (0 : ℝ)) (b := -t) (hc.comp continuous_neg).continuousOn
        (fun s _ => (hd s).hasDerivWithinAt) (by simpa using hw0)
        (fun s hs => by
          rw [norm_neg]
          exact hest (-s) (hsmall _ (by
            rw [abs_neg, abs_of_nonneg hs.1, abs_of_neg h0]; exact hs.2.le)))
        (-t) ⟨by linarith, le_rfl⟩
      simpa using h
  rw [sub_eq_zero.1 hwt]
  exact C.proj_mem _ (hball t ht).1

/-- The flow preserves the submanifold. -/
theorem flow_mem (hz : z ∈ C.carrier) (t : ℝ) : C.flow G t z ∈ C.carrier := by
  have hcl : IsClosed {s : ℝ | C.flow G s z ∈ C.carrier} :=
    C.isCompact_carrier.isClosed.preimage (C.continuous_flow_orbit G z)
  have hop : IsOpen {s : ℝ | C.flow G s z ∈ C.carrier} := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    have h := C.eventually_flow_mem G hs
    have h' : Tendsto (fun u : ℝ => u - s) (𝓝 s) (𝓝 0) := by
      simpa using (continuous_sub_right s).tendsto s
    filter_upwards [h'.eventually h] with u hu
    rw [← C.flow_add, sub_add_cancel] at hu
    exact hu
  have h : {s : ℝ | C.flow G s z ∈ C.carrier} = univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by rw [mem_ofPred_eq, C.flow_zero]; exact hz⟩
  exact eq_univ_iff_forall.1 h t

/-- The flow preserves tangency. -/
theorem tangent_flow (hz : z ∈ C.carrier) {v : E} (hv : C.Tangent z v) (t : ℝ) :
    C.Tangent (C.flow G t z) (C.flowDeriv G t z v) := by
  have h1 : (C.proj ∘ (C.flow G t ∘ C.proj)) =ᶠ[𝓝 z] (C.flow G t ∘ C.proj) :=
    eventually_of_mem (C.mem_nhd_nhds hz) fun y hy =>
      C.proj_eq _ (C.flow_mem G (C.proj_mem y hy) t)
  have hf : HasFDerivAt (C.flow G t ∘ C.proj) ((C.flowDeriv G t z).comp (C.P z)) z := by
    have h := C.hasFDerivAt_flow G t (C.proj z)
    rw [C.proj_eq z hz] at h
    exact HasFDerivAt.comp z (by rw [C.proj_eq z hz]; exact h) (C.hasFDerivAt_proj z)
  have h2 := (C.hasFDerivAt_proj ((C.flow G t ∘ C.proj) z)).comp z hf
  rw [comp_apply, C.proj_eq z hz] at h2
  have h3 := DFunLike.congr_fun ((h2.congr_of_eventuallyEq h1.symm).unique hf) v
  simp only [ContinuousLinearMap.comp_apply, show C.P z v = v from hv] at h3
  exact h3

/-! ### Invariance of the form -/

omit [FiniteDimensional ℝ E] in
theorem contDiff_scaled : ContDiff ℝ ∞ (C.scaled G) :=
  G.smooth.exp.smul C.contDiff_form

/-- The derivative of the pairing of the form with the field along tangent vectors vanishes. -/
theorem fderiv_scaled_field (hz : z ∈ C.carrier) {u : E} (hu : C.Tangent z u) :
    fderiv ℝ (C.scaled G) z u (C.field G z) +
      C.scaled G z (fderiv ℝ (C.field G) z u) = 0 := by
  have hs := ((C.contDiff_scaled G).differentiable (by simp) z).hasFDerivAt
  have hW := ((C.contDiff_field G.smooth).differentiable (by simp) z).hasFDerivAt
  have h := hs.clm_apply hW
  have hc : (fun y => C.scaled G y (C.field G y)) ∘ C.proj =ᶠ[𝓝 z] fun _ => (1 : ℝ) :=
    eventually_of_mem (C.mem_nhd_nhds hz) fun y hy => C.scaled_field G (C.proj_mem y hy)
  rw [← C.proj_eq z hz] at h
  have h2 := h.comp z (C.hasFDerivAt_proj z)
  have h3 := DFunLike.congr_fun ((h2.congr_of_eventuallyEq hc.symm).unique
    (hasFDerivAt_const 1 z)) u
  simp only [ContinuousLinearMap.comp_apply, show C.P z u = u from hu, C.proj_eq z hz,
    add_apply, zero_apply, ContinuousLinearMap.flip_apply] at h3
  linarith

/-- The Reeb flow preserves its form. -/
theorem scaled_flow (hz : z ∈ C.carrier) {v : E} (hv : C.Tangent z v) (t : ℝ) :
    C.scaled G (C.flow G t z) (C.flowDeriv G t z v) = C.scaled G z v := by
  have hs := fun y => ((C.contDiff_scaled G).differentiable (by simp) y).hasFDerivAt
  have hd : ∀ s, HasDerivAt (fun s => C.scaled G (C.flow G s z) (C.flowDeriv G s z v)) 0 s := by
    intro s
    have h := ((hs _).comp_hasDerivAt s (C.hasDerivAt_flow G s z)).clm_apply
      (C.hasDerivAt_flowDeriv G s z v)
    refine h.congr_deriv ?_
    set y := C.flow G s z
    set u := C.flowDeriv G s z v
    have hy : y ∈ C.carrier := C.flow_mem G hz s
    have hu : C.Tangent y u := C.tangent_flow G hz hv s
    have h1 := C.formDeriv_scaled_field G.smooth hy hu
    have h2 := C.fderiv_scaled_field G hy hu
    simp only [formDeriv] at h1
    simp only [comp_apply]
    linarith
  have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  rw [h, C.flow_zero, C.flowDeriv_zero]
  rfl

/-- The Reeb flow preserves the differential of its form. -/
theorem formDeriv_scaled_flow (hz : z ∈ C.carrier) {u v : E} (hu : C.Tangent z u)
    (hv : C.Tangent z v) (t : ℝ) :
    formDeriv (C.scaled G) (C.flow G t z) (C.flowDeriv G t z u) (C.flowDeriv G t z v) =
      formDeriv (C.scaled G) z u v := by
  have hd : ∀ y, fderiv ℝ (C.flow G t ∘ C.proj) y =
      (C.flowDeriv G t (C.proj y)).comp (C.P y) := fun y =>
    ((C.hasFDerivAt_flow G t _).comp y (C.hasFDerivAt_proj y)).fderiv
  have he : pullback (C.flow G t ∘ C.proj) (C.scaled G) =ᶠ[𝓝 z] pullback C.proj (C.scaled G) := by
    refine eventually_of_mem (C.mem_nhd_nhds hz) fun y hy => ?_
    ext w
    simp only [pullback, hd, ContinuousLinearMap.comp_apply, comp_apply]
    refine C.scaled_flow G (C.proj_mem y hy) ?_ t
    -- the image of the derivative of the retraction is tangent
    have h1 : C.proj ∘ C.proj =ᶠ[𝓝 y] C.proj :=
      eventually_of_mem (C.isOpen_nhd.mem_nhds hy) fun x hx => C.proj_eq _ (C.proj_mem x hx)
    have h2 := (C.hasFDerivAt_proj (C.proj y)).comp y (C.hasFDerivAt_proj y)
    exact DFunLike.congr_fun ((h2.congr_of_eventuallyEq h1.symm).unique (C.hasFDerivAt_proj y)) w
  have h := Filter.EventuallyEq.formDeriv_eq he u v
  have hS : Differentiable ℝ (C.scaled G) := (C.contDiff_scaled G).differentiable (by simp)
  rw [formDeriv_pullback ((C.contDiff_flow_time G t).comp C.contDiff_proj).contDiffAt (hS _),
    formDeriv_pullback C.contDiff_proj.contDiffAt (hS _)] at h
  simpa [hd, C.proj_eq z hz, show C.P z u = u from hu, show C.P z v = v from hv,
    show fderiv ℝ C.proj z = C.P z from rfl] using h

/-- The variation fields are carried to each other by the flow. -/
theorem variation_flow (hz : z ∈ C.carrier) {H : E → ℝ} (hH : Differentiable ℝ H) (t : ℝ) :
    C.variation G H (C.flow G t z) =
      C.flowDeriv G t z (C.variation G (H ∘ C.flow G t) z) := by
  set y := C.flow G t z
  have hy : y ∈ C.carrier := C.flow_mem G hz t
  set x := C.variation G (H ∘ C.flow G t) z with hx
  have hxt : C.Tangent z x := C.tangent_variation G _ hz
  refine sub_eq_zero.1 (C.eq_zero_of_annihilates (c := fderiv ℝ (H ∘ C.flow G t) z (C.field G z) -
      fderiv ℝ H y (C.field G y)) G.smooth hy
    (C.tangent_sub (C.tangent_variation G H hy) (C.tangent_flow G hz hxt t)) ?_ fun v hv => ?_)
  · rw [map_sub, C.scaled_variation G H hy, C.scaled_flow G hz hxt, hx, C.scaled_variation G _ hz]
    simp [y]
  · set v₀ := C.flowDeriv G (-t) y v with hv₀def
    have hv₀ : C.Tangent z v₀ := by
      have h := C.tangent_flow G hy hv (-t)
      rwa [C.flow_neg_flow] at h
    have hvv : C.flowDeriv G t z v₀ = v := by
      have h := C.flowDeriv_neg_apply G (-t) y v
      rwa [neg_neg, C.flow_neg_flow] at h
    have h1 := C.formDeriv_scaled_variation (H := H) G.smooth hy hv
    have h2 := C.formDeriv_scaled_variation (H := H ∘ C.flow G t) G.smooth hz hv₀
    have h3 := C.formDeriv_scaled_flow G hz hxt hv₀ t
    rw [hvv, hx, h2] at h3
    have hfd : HasFDerivAt (H ∘ C.flow G t) ((fderiv ℝ H y).comp (C.flowDeriv G t z)) z :=
      HasFDerivAt.comp z (hH y).hasFDerivAt (C.hasFDerivAt_flow G t z)
    have hch : fderiv ℝ (H ∘ C.flow G t) z v₀ = fderiv ℝ H y v := by
      rw [hfd.fderiv, ContinuousLinearMap.comp_apply, hvv]
    have h4 : C.scaled G z v₀ = C.scaled G y v := by rw [← C.scaled_flow G hz hv₀ t, hvv]
    rw [hch, h4] at h3
    simp only [formDeriv, map_sub, sub_apply] at h1 h3 ⊢
    linarith

/-! ### Periods -/

/-- The times at which the flow brings a point back. -/
def periods (z : E) : AddSubgroup ℝ where
  carrier := {t | C.flow G t z = z}
  zero_mem' := C.flow_zero G z
  add_mem' {s t} (hs : C.flow G s z = z) (ht : C.flow G t z = z) := by
    show C.flow G (s + t) z = z
    rw [C.flow_add, ht, hs]
  neg_mem' {s} (hs : C.flow G s z = z) := by
    show C.flow G (-s) z = z
    conv_lhs => rw [← hs]
    exact C.flow_neg_flow G s z

theorem field_ne_zero (hz : z ∈ C.carrier) : C.field G z ≠ 0 := fun h => by
  have := C.scaled_field G hz
  rw [h, map_zero] at this
  exact zero_ne_one this

/-- A periodic point has a least positive period, of which every period is a multiple. -/
theorem exists_least_period (hz : z ∈ C.carrier) {T : ℝ} (hT : 0 < T)
    (hp : C.flow G T z = z) : ∃ T₀ > 0, C.flow G T₀ z = z ∧
      (∀ s ∈ Ioo 0 T₀, C.flow G s z ≠ z) ∧ ∃ k : ℕ, T = k * T₀ := by
  have hnd : ¬Dense (C.periods G z : Set ℝ) := fun hd => by
    have hcl : IsClosed (C.periods G z : Set ℝ) :=
      isClosed_eq (C.continuous_flow_orbit G z) continuous_const
    have hall : ∀ t, C.flow G t z = z := fun t => by
      have ht : t ∈ closure (C.periods G z : Set ℝ) := hd t
      rwa [hcl.closure_eq] at ht
    refine C.field_ne_zero G hz ?_
    have h := C.hasDerivAt_flow G 0 z
    rw [C.flow_zero] at h
    exact h.unique ((hasDerivAt_const (0 : ℝ) z).congr_of_eventuallyEq
      (Eventually.of_forall hall))
  obtain ⟨a, ha⟩ := (AddSubgroup.dense_or_cyclic (C.periods G z)).resolve_left hnd
  have hmem : ∀ t, C.flow G t z = z ↔ ∃ k : ℤ, k • a = t := fun t => by
    rw [← AddSubgroup.mem_closure_singleton, ← ha]; rfl
  obtain ⟨k, hk⟩ := (hmem T).1 hp
  have ha0 : a ≠ 0 := fun h => by simp [h] at hk; linarith
  refine ⟨|a|, abs_pos.2 ha0, ?_, fun s hs hsz => ?_, k.natAbs, ?_⟩
  · rcases abs_choice a with e | e
    · exact (hmem _).2 ⟨1, by simp [e]⟩
    · exact (hmem _).2 ⟨-1, by simp [e]⟩
  · obtain ⟨j, rfl⟩ := (hmem s).1 hsz
    obtain ⟨h1, h2⟩ := hs
    have hj : j ≠ 0 := fun h => by simp [h] at h1
    have h3 : |a| ≤ |j • a| := by
      rw [zsmul_eq_mul, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg a) (by exact_mod_cast Int.one_le_abs hj)
    rw [abs_of_pos h1] at h3
    linarith
  · rw [Nat.cast_natAbs, Int.cast_abs, ← abs_mul, ← zsmul_eq_mul, hk, abs_of_pos hT]

theorem flowDeriv_nat_mul {T : ℝ} (hp : C.flow G T z = z) (k : ℕ) :
    C.flowDeriv G (k * T) z = (C.flowDeriv G T z) ^ k := by
  induction k with
  | zero => simp [C.flowDeriv_zero]; rfl
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, C.flowDeriv_add, hp, ih, pow_succ]
    rfl

/-! ### Dependence on the function -/

variable {m : ℕ} (H : Fin m → SmoothFun E)

/-- The flows of the forms `exp (G + ∑ cᵢ Hᵢ) • form`, as a function of point, parameters and
time. -/
def sliceFlow (G : SmoothFun E) (q : E × (Fin m → ℝ) × ℝ) : E :=
  C.flow (G.slice H q.2.1) q.2.2 q.1

variable {G} in
/-- The sliced flows are smooth, with derivatives continuous in the function as well. -/
theorem hasJets_sliceFlow (n : ℕ) : HasJets n (C.sliceFlow H) ∧
    ContDiff ℝ ∞ (C.sliceFlow H G) := by
  -- cut-off versions, which are time-one maps
  have key : ∀ r : ℝ, 0 < r → ∀ G : SmoothFun E, ∀ n, ∃ g : SmoothFun E →
      E × (Fin m → ℝ) × ℝ → E, HasJets n g ∧ ContDiff ℝ ∞ (g G) ∧
      ∀ G, EqOn (C.sliceFlow H G) (g G) {q | ‖q.2.1‖ < r ∧ |q.2.2| < r} := by
    intro r hr G₁ n
    let β : ContDiffBump (0 : Fin m → ℝ) := ⟨r, r + 1, hr, lt_add_one r⟩
    let ψ : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hr, lt_add_one r⟩
    let Q := E × (Fin m → ℝ) × ℝ
    let speed : Q → ℝ := fun q => β q.2.1 * (q.2.2 * ψ q.2.2)
    let v : SmoothFun E → Q → Q := fun G q => (speed q • C.field (G.slice H q.2.1) q.1, 0)
    have hspeed : ContDiff ℝ ∞ speed :=
      (β.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
        ((contDiff_snd.comp contDiff_snd).mul (ψ.contDiff.comp (contDiff_snd.comp contDiff_snd)))
    -- the field as a fixed smooth expression in the jets of `G`
    let g : Q × ℝ × (E →L[ℝ] ℝ) → Q := fun w =>
      let l : E →L[ℝ] ℝ := w.2.2 + ∑ i, w.1.2.1 i • fderiv ℝ (H i) w.1.1
      (speed w.1 • Real.exp (-(w.2.1 + ∑ i, w.1.2.1 i * H i w.1.1)) •
        (C.base w.1.1 + C.sharp w.1.1 l - l (C.base w.1.1) • C.base w.1.1), 0)
    have hg : ContDiff ℝ ∞ g := by
      have hz : ContDiff ℝ ∞ fun w : Q × ℝ × (E →L[ℝ] ℝ) => w.1.1 :=
        contDiff_fst.comp contDiff_fst
      have hci : ∀ i, ContDiff ℝ ∞ fun w : Q × ℝ × (E →L[ℝ] ℝ) => w.1.2.1 i := fun i =>
        (contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp (contDiff_snd.comp contDiff_fst))
      have hl : ContDiff ℝ ∞ fun w : Q × ℝ × (E →L[ℝ] ℝ) =>
          w.2.2 + ∑ i, w.1.2.1 i • fderiv ℝ (H i) w.1.1 :=
        (contDiff_snd.comp contDiff_snd).add (ContDiff.sum fun i _ =>
          (hci i).smul (((H i).smooth.fderiv_right (by simp)).comp hz))
      have hb := C.contDiff_base.comp hz
      refine ContDiff.prodMk ((hspeed.comp contDiff_fst).smul ?_) contDiff_const
      exact ((contDiff_fst.comp contDiff_snd).add
        (ContDiff.sum fun i _ => (hci i).mul ((H i).smooth.comp hz))).neg.exp.smul
        ((hb.add ((C.contDiff_sharp.comp hz).clm_apply hl)).sub ((hl.clm_apply hb).smul hb))
    have hv : ∀ G, v G = fun q => g (q, G q.1, fderiv ℝ (G : E → ℝ) q.1) := by
      intro G
      funext q
      have hsl : fderiv ℝ (G.slice H q.2.1 : E → ℝ) q.1 =
          fderiv ℝ (G : E → ℝ) q.1 + ∑ i, q.2.1 i • fderiv ℝ (H i) q.1 := by
        have h : HasFDerivAt (fun x => G x + ∑ i, q.2.1 i * H i x)
            (fderiv ℝ (G : E → ℝ) q.1 + ∑ i, q.2.1 i • fderiv ℝ (H i) q.1) q.1 :=
          (G.smooth.differentiable (by simp) q.1).hasFDerivAt.add (HasFDerivAt.fun_sum fun i _ =>
            ((H i).smooth.differentiable (by simp) q.1).hasFDerivAt.const_mul (q.2.1 i))
        exact h.fderiv
      simp only [v, g, ContactModel.field, hsl, SmoothFun.slice_apply]
    have hvs : ∀ G, ContDiff ℝ ∞ (v G) := fun G => by
      rw [hv]
      exact hg.comp (contDiff_id.prodMk ((G.smooth.comp contDiff_fst).prodMk
        ((G.smooth.fderiv_right (by simp)).comp contDiff_fst)))
    have hvj : HasJets n v := by
      rw [show v = fun (G : SmoothFun E) q => g (q, G q.1, fderiv ℝ (G : E → ℝ) q.1) from funext hv]
      exact ((HasJets.of_const contDiff_id).prodMk
        (((SmoothFun.hasJets_coe n).innerCLM (ContinuousLinearMap.fst ℝ E _)).prodMk
          ((SmoothFun.hasJets_coe (n + 1)).fderiv.innerCLM
            (ContinuousLinearMap.fst ℝ E _)))).smoothComp hg
    let K₀ : Set Q := tsupport C.cutoff ×ˢ (tsupport β ×ˢ tsupport ψ)
    have hK₀ : IsCompact K₀ :=
      C.isCompact_tsupport_cutoff.prod (β.hasCompactSupport.prod ψ.hasCompactSupport)
    have hvK : ∀ G, ∀ q ∉ K₀, v G q = 0 := fun G q hq => by
      change ¬(q ∈ tsupport C.cutoff ×ˢ (tsupport β ×ˢ tsupport ψ)) at hq
      rw [mem_prod, mem_prod, not_and_or, not_and_or] at hq
      rcases hq with h | h | h
      · exact Prod.ext (by simp [v, C.field_eq_zero _ h]) rfl
      · exact Prod.ext (by simp [v, speed, image_eq_zero_of_notMem_tsupport h]) rfl
      · exact Prod.ext (by simp [v, speed, image_eq_zero_of_notMem_tsupport h]) rfl
    let Θ : SmoothFun E → ℝ → Q → Q := fun G s q =>
      (C.flow (G.slice H q.2.1) (s * speed q) q.1, q.2)
    have hΘ0 : ∀ G q, Θ G 0 q = q := fun G q => by simp [Θ, C.flow_zero]
    have hΘ : ∀ G q, IsSol (fun _ => v G) fun s => Θ G s q := fun G q s =>
      (isSol_comp_mul (fun t => C.hasDerivAt_flow (G.slice H q.2.1) t q.1) (speed q) s).prodMk
        (hasDerivAt_const s q.2)
    have hj := (hasJets_flow_one n hvs hvj hK₀ hvK hΘ0 hΘ).outerCLM
      (ContinuousLinearMap.fst ℝ E ((Fin m → ℝ) × ℝ))
    refine ⟨_, hj, contDiff_fst.comp (contDiff_flow_one (hvs G₁)
      (HasCompactSupport.intro hK₀ (hvK G₁)) (hΘ0 G₁) (hΘ G₁)), fun G q hq => ?_⟩
    have h1 : β q.2.1 = 1 := β.one_of_mem_closedBall (by simpa using hq.1.le)
    have h2 : ψ q.2.2 = 1 := ψ.one_of_mem_closedBall (by simpa using hq.2.le)
    simp [sliceFlow, Θ, speed, h1, h2]
    rfl
  have hopen : ∀ r : ℝ, IsOpen {q : E × (Fin m → ℝ) × ℝ | ‖q.2.1‖ < r ∧ |q.2.2| < r} := fun r =>
    (isOpen_lt (f := fun q : E × (Fin m → ℝ) × ℝ => ‖q.2.1‖) (by fun_prop) continuous_const).inter
      (isOpen_lt (f := fun q : E × (Fin m → ℝ) × ℝ => |q.2.2|) (by fun_prop) continuous_const)
  constructor
  · refine HasJets.of_locally_point fun q => ?_
    obtain ⟨g, hg, -, he⟩ := key (‖q.2.1‖ + |q.2.2| + 1) (by positivity) G n
    exact ⟨_, hopen _, ⟨by linarith [abs_nonneg q.2.2], by linarith [norm_nonneg q.2.1]⟩, g, hg, he⟩
  · refine contDiff_iff_contDiffAt.2 fun q => ?_
    obtain ⟨g, -, hg, he⟩ := key (‖q.2.1‖ + |q.2.2| + 1) (by positivity) G 0
    exact hg.contDiffAt.congr_of_eventuallyEq ((he G).eventuallyEq_of_mem ((hopen _).mem_nhds
      ⟨by linarith [abs_nonneg q.2.2], by linarith [norm_nonneg q.2.1]⟩))

end GaugeAnalysis.ReebGeneric.ContactModel
