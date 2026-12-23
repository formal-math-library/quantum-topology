/-
The closed curves of a cylinder function form a system of loops.
-/
import Canon.Lemmas.InstantonFloer.Holonomy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopPeriod
import Canon.Lemmas.FurtherProofs.SingularForms.Loops
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Curves

/-!
# Systems of loops of closed curves

Closed curves over the complement of a link which agree near their base form a system of loops with
explicit data, and its holonomies are those of the singular connections.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.exists_isStandard`: the system of loops.
* `FurtherProofs.InstantonKnot.LoopSystem.IsStandard.holonomy_eq`: its holonomies.
* `FurtherProofs.InstantonKnot.LoopSystem.IsStandard.hasSize`: its size.
-/

open scoped Manifold ContDiff Quaternion NNReal Topology
open SingularInstanton Manifold Filter Set Metric
open FurtherProofs.InstantonKnot.Official (timeBump timeBump_eq_one tsupport_mul_subset)

noncomputable section

namespace SingularInstanton

variable {b b' : Form} {c c' : ℝ → ℍ[ℝ]} {t : ℝ}

theorem alongCurve_add : alongCurve (b + b') c t = alongCurve b c t + alongCurve b' c t := by
  simp only [alongCurve, Pi.add_apply, smul_add]
  abel

theorem re_alongCurve (h : ∀ a, (b a (c t)).re = 0) : (alongCurve b c t).re = 0 := by
  simp [alongCurve, h]

theorem alongCurve_congr_of_eventuallyEq (h : c =ᶠ[𝓝 t] c') :
    alongCurve b c t = alongCurve b c' t := by
  simp only [alongCurve, h.eq_of_nhds, h.deriv_eq]

theorem alongCurve_add_const (s : ℝ) :
    alongCurve b c (t + s) = alongCurve b (fun t => c (t + s)) t := by
  simp only [alongCurve, deriv_comp_add_const]

end SingularInstanton

namespace FurtherProofs.InstantonKnot

section Cut

variable {r : ℝ} {y : Plane}

private theorem discCut_denom_pos (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < (1 - r / 2) ^ 2 - (1 - r) ^ 2 := by
  nlinarith

theorem contDiff_discCut (r : ℝ) : ContDiff ℝ ∞ (discCut r) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _)

theorem discCut_eq_one (hr : 0 < r) (hr1 : r ≤ 1) (hy : ‖y‖ ≤ 1 - r) : discCut r y = 1 := by
  refine Real.smoothTransition.one_of_one_le ((one_le_div (discCut_denom_pos hr hr1)).2 ?_)
  gcongr

theorem discCut_eq_zero (hr : 0 < r) (hr1 : r ≤ 1) (hy : 1 - r / 2 ≤ ‖y‖) : discCut r y = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_
    (discCut_denom_pos hr hr1).le)
  have : 0 ≤ 1 - r / 2 := by linarith
  exact sub_nonpos.2 (by gcongr)

theorem tsupport_discCut_subset (hr : 0 < r) (hr1 : r ≤ 1) :
    tsupport (discCut r) ⊆ closedBall 0 (1 - r / 2) :=
  closure_minimal (fun _ hy => mem_closedBall_zero_iff.2 (le_of_not_ge fun h =>
    hy (discCut_eq_zero hr hr1 h))) isClosed_closedBall

theorem hasCompactSupport_discCut (hr : 0 < r) (hr1 : r ≤ 1) : HasCompactSupport (discCut r) :=
  (isCompact_closedBall 0 (1 - r / 2)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_discCut_subset hr hr1)

end Cut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {l : ℕ} {q : Fin l → ℝ → Plane → ℍ[ℝ]} {r : ℝ}

/-- **The system of loops** of closed curves which agree near their base. -/
theorem IsReading.exists_isStandard (h : IsReading V G A₀ R F p) (hi : InjOn p (p ⁻¹' V))
    (hV : V ⊆ range p) (hA : ∀ a, SmoothOn (A₀ a) V) (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0)
    (hq : ∀ j, ContDiff ℝ ∞ fun z : ℝ × Plane => q j z.1 z.2)
    (hp : ∀ j y, Function.Periodic (fun t => q j t y) (2 * Real.pi))
    (hqV : ∀ j t y, ‖y‖ ≤ 1 → q j t y ∈ V ∧ Function.Injective
      (fderiv ℝ (fun z : ℝ × Plane => q j z.1 z.2) (t, y))) (hr : 0 < r) (hr1 : r ≤ 1)
    (he : ∀ j k t y, |t| ≤ r → ‖y‖ ≤ 1 → q j t y = q k t y) :
    ∃ S : LoopSystem F (Fin l), S.IsStandard V A₀ p r ∧
      ∀ j t y, ‖y‖ ≤ 1 → p (S.loop j (t, y)) = q j t y := by
  have hV1 : ∀ x ∈ V, ‖x‖ = 1 := fun x hx => by
    obtain ⟨y, rfl⟩ := hV hx
    exact h.norm_eq_one y
  choose Q hQ hQV hQp hQq using fun j => exists_extension_solidTorus h.isOpen hV1 (hq j)
    (fun t y => hp j y t) fun z hz => (hqV j z.1 z.2 hz).1
  choose c hc hcQ using fun j => h.exists_lift hi hV (hQ j) (hQV j)
  have hcV (j) (z) : p (c j z) ∈ V := hcQ j z ▸ hQV j z
  set α : Fin l → ℝ × Plane → ℍ[ℝ] := fun j z => alongCurve A₀ (fun t => p (c j (t, z.2))) z.1
  have hα (j) : ContDiff ℝ ∞ (α j) := h.contDiff_alongCurve hA (q := fun z => p (c j z))
    (contMDiff_iff_contDiff.1 (h.contMDiff.comp (hc j))) fun z => ⟨hcV j z, c j z, rfl⟩
  have hα0 (j) (z) : (α j z).re = 0 := re_alongCurve fun a => h0 a _ (hcV j z)
  set u : Fin l → ℝ × Plane → ℍ[ℝ] := fun j z =>
    PropertyP.transport (fun s => α j (s, z.2)) z.1
  have hu (j) : ContDiff ℝ ∞ (u j) := PathSpace.contDiff_transport (hα j) (hα0 j)
  have hαi (j) (y) : PropertyP.IsImaginaryPath fun s => α j (s, y) :=
    ⟨(hα j).continuous.comp (Continuous.prodMk_left y), fun s => hα0 j _⟩
  have hn (j) (z) : ‖u j z‖ = 1 := (hαi j z.2).norm_transport z.1
  have hd (j) (z : ℝ × Plane) : HasDerivAt (fun t => u j (t, z.2)) (-(α j z * u j z)) z.1 :=
    PropertyP.hasDerivAt_transport (hαi j z.2).continuous z.1
  -- the loops, and the solutions, after one period
  have hper (j t y) : c j (t + 2 * Real.pi, y) = c j (t, y) :=
    hi (hcV j _) (hcV j _) (by rw [hcQ, hcQ, hQp])
  have hαp (j t y) : α j (t + 2 * Real.pi, y) = α j (t, y) := by
    show alongCurve A₀ (fun s => p (c j (s, y))) (t + 2 * Real.pi) =
      alongCurve A₀ (fun s => p (c j (s, y))) t
    rw [alongCurve_add_const]
    simp only [hper]
  have hu2 (j t y) : u j (t + 2 * Real.pi, y) = u j (t, y) * u j (2 * Real.pi, y) := by
    have h1 (s : ℝ) : HasDerivAt (fun s => u j (s + 2 * Real.pi, y))
        (-(α j (s, y) * u j (s + 2 * Real.pi, y))) s := by
      rw [← hαp]
      exact (hd j (s + 2 * Real.pi, y)).comp_add_const s (2 * Real.pi)
    have h2 := (hαi j y).eq_transport_mul h1 t
    rwa [zero_add] at h2
  -- the loops near the base
  have hbase (j k t y) (ht : |t| ≤ r) (hy : ‖y‖ ≤ 1) : c j (t, y) = c k (t, y) :=
    hi (hcV j _) (hcV k _) (by
      rw [hcQ, hcQ, (hQq j (t, y) hy).1, (hQq k (t, y) hy).1, he j k t y ht hy])
  have hαb (j k t y) (ht : |t| < r) (hy : ‖y‖ ≤ 1) : α j (t, y) = α k (t, y) := by
    have h1 : (fun s => p (c j (s, y))) =ᶠ[𝓝 t] fun s => p (c k (s, y)) := by
      filter_upwards [continuous_abs.continuousAt.eventually (Iio_mem_nhds ht)] with s hs
      exact congrArg p (hbase j k s y (le_of_lt hs) hy)
    exact alongCurve_congr_of_eventuallyEq (b := A₀) h1
  have hub (j k t y) (ht : |t| ≤ r / 2) (hy : ‖y‖ ≤ 1) : u j (t, y) = u k (t, y) := by
    have h1 := (hαi k y).eq_transport_mul_of_mem (u := fun s => u j (s, y)) (convex_Icc _ _)
      (s := Icc (-(r / 2)) (r / 2)) ⟨by linarith, by linarith⟩ (fun s hs => by
        rw [← hαb j k s y ((abs_le.2 hs).trans_lt (by linarith)) hy]
        exact hd j (s, y)) (abs_le.1 ht)
    rwa [show u j (0, y) = 1 from PropertyP.transport_zero (hαi j y).continuous, mul_one] at h1
  have hχ {y : Plane} (hy : y ∈ closedBall (0 : Plane) (1 - r)) : discCut r y = 1 :=
    discCut_eq_one hr hr1 (mem_closedBall_zero_iff.1 hy)
  have hlt {y : Plane} (hy : y ∈ closedBall (0 : Plane) (1 - r)) : ‖y‖ < 1 :=
    (mem_closedBall_zero_iff.1 hy).trans_lt (by linarith)
  have hπ := Real.two_le_pi
  let S : LoopSystem F (Fin l) :=
    { loop := c
      contMDiff_loop := hc
      injective_mfderiv := fun j z hz => by
        have h1 := mfderiv_comp (I := 𝓘(ℝ, ℝ × Plane)) (I' := I) (I'' := 𝓘(ℝ, ℍ[ℝ])) z
          (h.contMDiff.mdifferentiableAt (x := c j z) (by simp))
          ((hc j).mdifferentiableAt (by simp))
        rw [show p ∘ c j = Q j from funext (hcQ j), mfderiv_eq_fderiv, (hQq j z hz).2] at h1
        have h2 := (hqV j z.1 z.2 hz).2
        rw [h1] at h2
        exact Function.Injective.of_comp h2
      loop_add := hper
      domain := univ
      isOpen_domain := isOpen_univ
      gauge := fun j => h.loopGauge (hc j) (hcV j) (hα0 j) (hu j) (hn j) (hd j)
      core := closedBall 0 (1 - r)
      norm_lt := hlt
      width := r / 2
      width_pos := half_pos hr
      width_le := by linarith
      bump := fun z => timeBump z.1 * discCut r z.2
      contDiff_bump := (timeBump.contDiff.comp contDiff_fst).mul
        ((contDiff_discCut r).comp contDiff_snd)
      hasCompactSupport_bump := (timeBump.hasCompactSupport.prod
        (hasCompactSupport_discCut hr hr1)).of_isClosed_subset (isClosed_tsupport _)
          (tsupport_mul_subset _ _)
      tsupport_bump := subset_univ _
      bump_eq_one := fun {t y} ht hy => by
        rw [hχ hy, mul_one]
        exact timeBump_eq_one ⟨by linarith [ht.1], by linarith [ht.2]⟩
      monodromy := fun j y => discCut r y • u j (2 * Real.pi, y)
      contDiff_monodromy := fun j => (contDiff_discCut r).smul
        ((hu j).comp (contDiff_const.prodMk contDiff_id))
      hasCompactSupport_monodromy := fun j => (hasCompactSupport_discCut hr hr1).smul_right
      norm_monodromy := fun j y hy => by rw [hχ hy, one_smul, hn]
      turn_add := fun j t y v ht hy => by
        show star (u j (t + 2 * Real.pi, y)) * v * star (star (u j (t + 2 * Real.pi, y))) =
          star (discCut r y • u j (2 * Real.pi, y)) * (star (u j (t, y)) * v *
            star (star (u j (t, y)))) * (discCut r y • u j (2 * Real.pi, y))
        rw [hχ hy, one_smul, hu2, star_mul]
        simp only [star_star, star_mul, mul_assoc]
      loop_eq := fun j k t y ht hy => hbase j k t y ((abs_le.2 ht).trans (half_le_self hr.le))
        (hlt hy).le
      turn_eq := fun j k t y ht hy => LinearIsometryEquiv.ext fun v => by
        show star (u j (t, y)) * v * star (star (u j (t, y))) =
          star (u k (t, y)) * v * star (star (u k (t, y)))
        rw [hub j k t y (abs_le.2 ht) (hlt hy).le] }
  refine ⟨S, ⟨hcV, rfl, fun j z v => ?_, rfl, rfl, fun z => rfl, fun j y => rfl⟩,
    fun j t y hy => (hcQ j (t, y)).trans (hQq j (t, y) hy).1⟩
  show star (u j z) * v * star (star (u j z)) = star (u j z) * v * u j z
  rw [star_star]

namespace LoopSystem.IsStandard

variable {S : LoopSystem F (Fin l)} (hS : S.IsStandard V A₀ p r)
  (hq : ∀ j t y, ‖y‖ ≤ 1 → p (S.loop j (t, y)) = q j t y)
include hS hq

omit [I.Boundaryless] in
/-- **The holonomies** of the system are those of the singular connections. -/
theorem holonomy_eq (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (hr : 0 < r) {a : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {b : Form} (hb : ∀ i, SmoothOn (b i) V) (hb0 : ∀ i, ∀ x ∈ V, (b i x).re = 0)
    (ha : ∀ x, p x ∈ V → a x = readForm R p b x) {y : Plane} (hy : y ∈ S.core) (j : Fin l) :
    S.holonomy a y j = holonomyAround (A₀ + b) fun t => q j t y := by
  have hy' : ‖y‖ ≤ 1 - r := mem_closedBall_zero_iff.1 (hS.core_eq ▸ hy)
  have hχ : discCut r y = 1 := discCut_eq_one hr (by linarith [norm_nonneg y]) hy'
  have hc := S.contMDiff_loop j
  have hcV := hS.mem j
  have hs {b : Form} (hb : ∀ i, SmoothOn (b i) V) (hb0 : ∀ i, ∀ x ∈ V, (b i x).re = 0) :
      PropertyP.IsImaginaryPath (alongCurve b fun t => p (S.loop j (t, y))) := by
    have h1 := h.contDiff_alongCurve hb (q := fun z => p (S.loop j z))
      (contMDiff_iff_contDiff.1 (h.contMDiff.comp hc)) fun z => ⟨hcV z, S.loop j z, rfl⟩
    have h2 := h1.continuous.comp (Continuous.prodMk_left y)
    exact ⟨h2, fun s => re_alongCurve fun a => hb0 a _ (hcV _)⟩
  set α : ℝ → ℍ[ℝ] := alongCurve A₀ fun t => p (S.loop j (t, y))
  set β : ℝ → ℍ[ℝ] := alongCurve b fun t => p (S.loop j (t, y))
  have hα := hs hA h0
  have hβ := hs hb hb0
  have hD := hα.dress hβ
  have h3 : (fun s => S.form j a (s, y)) = fun s => timeBump s • PropertyP.dressed α β s :=
    funext fun s => by
      show S.bump (s, y) • (S.gauge j).turn (s, y)
        (T.value (a (S.loop j (s, y))) (S.loop j (s, y)) (velocity I (S.loop j) (s, y))) = _
      rw [hS.turn_eq, hS.bump_eq, hχ, mul_one, ha _ (hcV _), h.value_readForm hc (hcV _)]
      rfl
  have h4 : Continuous fun s => S.form j a (s, y) := by
    rw [h3]
    exact timeBump.continuous.smul hD.continuous
  have h5 := hD.eq_transport_mul_of_mem (u := PropertyP.transport fun s => S.form j a (s, y))
    (convex_Icc _ _) (left_mem_Icc.2 Real.two_pi_pos.le) (fun s hs => by
      have h6 := PropertyP.hasDerivAt_transport h4 s
      rwa [congrFun h3 s, timeBump_eq_one ⟨by linarith [hs.1, Real.pi_pos],
        by linarith [hs.2, Real.pi_pos]⟩, one_smul] at h6) (right_mem_Icc.2 Real.two_pi_pos.le)
  rw [PropertyP.transport_zero h4, mul_one] at h5
  have h7 := (hα.add hβ).continuous
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (h7.continuousOn
    (s := Icc 0 (2 * Real.pi)))
  have h8 (t : ℝ) : alongCurve (A₀ + b) (fun t => p (S.loop j (t, y))) t = (α + β) t :=
    alongCurve_add
  have h9 : (fun t => q j t y) = fun t => p (S.loop j (t, y)) :=
    funext fun t => (hq j t y (hy'.trans (by linarith))).symm
  rw [h9, holonomyAround_eq_of_solution (K := K) (fun t ht => by
    rw [h8]
    exact hK t (Ico_subset_Icc_self ht)) (PropertyP.transport_zero h7) fun t => by
      rw [h8, neg_mul]
      exact PropertyP.hasDerivAt_transport h7 t, hα.transport_add hβ (2 * Real.pi), ← h5]
  show S.monodromy j y * _ = _
  rw [hS.monodromy_eq, hχ, one_smul]

omit [I.Boundaryless] in
/-- **The size** of the system is that of the data of the cylinder function. -/
theorem hasSize {f : (Fin l → ℍ[ℝ]) → ℝ} {μ : Plane → ℝ} {m : ℕ} {s : ℝ≥0} (hs : 1 ≤ s)
    (hr : r ≤ 1) (hsr : 1 ≤ s * r) (h : IsCylinderSize G A₀ q f μ m s) :
    S.HasSize V G A₀ p m s := by
  have h1 (j) {z : ℝ × Plane} (hz : ‖z.2‖ < 1) :
      (fun z => p (S.loop j z)) =ᶠ[𝓝 z] fun z => q j z.1 z.2 := by
    filter_upwards [continuous_snd.norm.continuousAt.eventually (Iio_mem_nhds hz)] with w hw
    exact hq j w.1 w.2 (le_of_lt hw)
  exact
    { one_le := hs
      exists_isStandard := ⟨r, hS, hr, hsr⟩
      curve := fun j k hk z hz => (congrArg norm (((h1 j hz).fun_comp fun x =>
        (x, fun a => A₀ a x, fun a b => G x a b)).iteratedFDeriv ℝ k).eq_of_nhds).trans_le
          (h.curve j k hk z hz)
      norm_le := fun j z v hz => by
        rw [(h1 j hz).fderiv_eq]
        exact h.norm_le j z v hz
      one_le_det := fun j z hz => by
        rw [(h1 j hz).eq_of_nhds]
        exact h.one_le_det j z.1 z.2 hz }

end LoopSystem.IsStandard

end FurtherProofs.InstantonKnot
