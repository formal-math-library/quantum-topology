/-
Two functions on the square torus that a translation inverts.
-/
import Canon.Lemmas.FurtherTheory.TorusRoot.Function
import Canon.Lemmas.StatementNotions.EynardOrantin.Plane

/-!
# The functions `m²` and `ℓ` on the square torus

On `ℂ / (ℤ + iℤ)` let `x` be the multiple of `℘ - ℘ (1 / 2)` that the translation by `1 / 2`
inverts, and `1 / ℓ` its translate by `i / 4`.  Then `u = (log x) / 2` is ramified at `i / 2` and
`(1 + i) / 2`.

## Main definitions

* `FurtherTheory.TorusRoot.x`, `FurtherTheory.TorusRoot.ℓ`: the two functions.
* `FurtherTheory.TorusRoot.ramification`: the ramification points.
* `FurtherTheory.TorusRoot.translation`: the translation.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Manifold ContDiff

namespace FurtherTheory.TorusRoot

open TopologicalRecursion.SquareTorusCurve Manifold Manifold.SquareTorus EynardOrantin.Torus
open SquareTorus

attribute [local instance] riemannSurface

/-- The constant has a square root. -/
theorem exists_scale : ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∉ periods.lattice → z + 1 / 2 ∉ periods.lattice →
    shiftedP (z + 1 / 2) * shiftedP z = c ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_product
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq K two_pos
  refine ⟨c, fun h0 => hK ?_, fun z hz hz' => (h z hz hz').trans hc.symm⟩
  rw [← hc, h0, zero_pow two_ne_zero]

/-- A square root of the constant. -/
def scale : ℂ := exists_scale.choose

/-- It is not zero. -/
theorem scale_ne_zero : scale ≠ 0 := exists_scale.choose_spec.1

open Classical in
/-- The function `m²`, a multiple of `℘ - ℘ (1 / 2)`. -/
def x (q : SquareTorus) : ℂ :=
  if q = 0 then 0 else shiftedP (lift q) / scale

/-- The function `ℓ`, whose inverse is a translate of `m²`. -/
def ℓ (q : SquareTorus) : ℂ := (x (q - proj (Complex.I / 4)))⁻¹

/-- The values of `m²` off its pole. -/
theorem x_proj {z : ℂ} (hz : z ∉ periods.lattice) : x (proj z) = shiftedP z / scale := by
  rw [x, if_neg fun h => hz (mem_lattice_iff.2 h)]
  congr 1
  exact (periodic_of_proj_eq (f := shiftedP) (fun w l => shiftedP_add l.2 w)
    (proj_lift (proj z))).symm

/-- The value at the pole. -/
theorem x_zero : x 0 = 0 := if_pos rfl

/-- The translation by `1 / 2` inverts `m²`. -/
theorem x_add_half (q : SquareTorus) : x (q + proj (1 / 2)) = (x q)⁻¹ := by
  obtain ⟨z, rfl⟩ : ∃ z, proj z = q := ⟨_, proj_lift q⟩
  rw [← proj_add]
  by_cases h : z ∈ periods.lattice
  · have h1 : z + 1 / 2 ∉ periods.lattice := fun h' => half_notMem (by
      convert sub_mem h' h using 1
      ring)
    rw [mem_lattice_iff.1 h, x_zero, inv_zero, x_proj h1, (shiftedP_eq_zero_iff h1).2 (by
      convert add_mem h one_mem using 1
      ring), zero_div]
  by_cases h' : z + 1 / 2 ∈ periods.lattice
  · rw [mem_lattice_iff.1 h', x_zero, x_proj h, (shiftedP_eq_zero_iff h).2 h', zero_div, inv_zero]
  · have h1 := exists_scale.choose_spec.2 z h h'
    have h2 := scale_ne_zero
    have h3 : shiftedP z ≠ 0 := fun h0 => h' ((shiftedP_eq_zero_iff h).1 h0)
    rw [x_proj h, x_proj h', inv_div, div_eq_div_iff h2 h3, h1]
    exact sq _

/-- The derivative of `℘ - ℘ (1 / 2)`. -/
theorem deriv_shiftedP : deriv shiftedP = periods.derivWeierstrassP := by
  rw [← periods.deriv_weierstrassP]
  exact funext fun z => deriv_sub_const _

/-- A function on the torus has the logarithmic derivative of its lift to the plane. -/
theorem dlog_proj (f : SquareTorus → ℂ) (z : ℂ) : dlog f (proj z) = logDeriv (f ∘ proj) z := by
  have h1 : (extChartAt 𝓘(ℂ) (proj z)).symm = proj := by
    funext w
    simp [chartAt_symm]
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_point (proj z)).symm
  have h2 : f ∘ proj = fun w => (f ∘ proj) (w + ((a : ℂ) + b * Complex.I)) :=
    funext fun w => congrArg f (proj_add_int w a b).symm
  rw [dlog, h1]
  show logDeriv (f ∘ proj) (point (proj z)) = _
  nth_rw 2 [h2]
  rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const, he]

/-- The logarithmic derivative of `m²`. -/
theorem dlog_x (z : ℂ) : dlog x (proj z) = logDeriv shiftedP z := by
  rw [dlog_proj]
  by_cases h : z ∈ periods.lattice
  · rw [logDeriv_apply, logDeriv_apply, Function.comp_apply, mem_lattice_iff.1 h, x_zero, div_zero,
      deriv_shiftedP, periods.derivWeierstrassP_coe ⟨_, h⟩, zero_div]
  · have h3 : x ∘ proj =ᶠ[𝓝 z] fun w => shiftedP w / scale := by
      filter_upwards [periods.isClosed_lattice.isOpen_compl.mem_nhds h] with w hw
      exact x_proj hw
    rw [logDeriv_apply, logDeriv_apply, h3.deriv_eq, h3.self_of_nhds, deriv_div_const]
    exact div_div_div_cancel_right₀ scale_ne_zero _ _

/-- The projection of a difference. -/
theorem proj_sub (z w : ℂ) : proj (z - w) = proj z - proj w := by
  rw [eq_sub_iff_add_eq, ← proj_add, sub_add_cancel]

/-- The values of `ℓ` are the inverses of those of `m²` at the translate. -/
theorem ℓ_proj (z : ℂ) : ℓ (proj z) = (x (proj (z - Complex.I / 4)))⁻¹ := by
  rw [ℓ, proj_sub]

/-- They are also values of `m²`. -/
theorem ℓ_proj_eq_x (z : ℂ) : ℓ (proj z) = x (proj (z - Complex.I / 4 + 1 / 2)) := by
  rw [ℓ_proj, ← x_add_half, ← proj_add]

/-- The logarithmic derivative is meromorphic. -/
theorem meromorphic_logDeriv (z : ℂ) : MeromorphicAt (logDeriv shiftedP) z := by
  have h : MeromorphicAt shiftedP z := (periods.meromorphic_weierstrassP z).sub (.const _ z)
  exact h.deriv.div h

/-- Off the poles and zeros of `m²` its logarithmic derivative is analytic. -/
theorem analyticAt_logDeriv {z : ℂ} (hz : z ∉ periods.lattice) (hz' : z + 1 / 2 ∉ periods.lattice) :
    AnalyticAt ℂ (logDeriv shiftedP) z :=
  (analyticAt_shiftedP hz).deriv.div (analyticAt_shiftedP hz) fun h =>
    hz' ((shiftedP_eq_zero_iff hz).1 h)

/-- Off these it vanishes at the points of order two only. -/
theorem logDeriv_eq_zero_iff {z : ℂ} (hz : z ∉ periods.lattice)
    (hz' : z + 1 / 2 ∉ periods.lattice) :
    logDeriv shiftedP z = 0 ↔ z + z ∈ periods.lattice := by
  rw [logDeriv_apply, deriv_shiftedP, div_eq_zero_iff, or_iff_left fun h =>
    hz' ((shiftedP_eq_zero_iff hz).1 h), periods.derivWeierstrassP_eq_zero_iff hz]

open Classical in
/-- The two points of order two at which `u` is ramified. -/
def ramification : Finset SquareTorus := halfPeriods.erase (proj (1 / 2))

/-- They are no poles and no zeros of `m²`. -/
theorem mem_ramification {z : ℂ} : proj z ∈ ramification ↔
    z ∉ periods.lattice ∧ z + 1 / 2 ∉ periods.lattice ∧ z + z ∈ periods.lattice := by
  have h : proj z = proj (1 / 2) ↔ z + 1 / 2 ∈ periods.lattice := by
    rw [← sub_eq_zero, ← proj_sub, ← mem_lattice_iff]
    constructor <;> intro h
    · convert add_mem h one_mem using 1
      ring
    · convert sub_mem h one_mem using 1
      ring
  classical
  rw [ramification, Finset.mem_erase, mem_halfPeriods, Ne, h]
  tauto

/-- At its poles `m²` has order `-2`. -/
theorem meromorphicOrderAt_of_mem {z : ℂ} (hz : z ∈ periods.lattice) :
    meromorphicOrderAt shiftedP z = -2 := by
  rw [← periods.order_weierstrassP z hz, show shiftedP = periods.weierstrassP +
    fun _ => -periods.weierstrassP (1 / 2) from funext fun w => sub_eq_add_neg _ _]
  refine meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ z) ?_
  rw [periods.order_weierstrassP z hz]
  exact lt_of_lt_of_le (by decide) analyticAt_const.meromorphicOrderAt_nonneg

/-- The order of the logarithmic derivative is positive at the ramification points only. -/
theorem meromorphicOrderAt_pos {z : ℂ} :
    0 < meromorphicOrderAt (fun w => logDeriv shiftedP w / 2) z ↔ proj z ∈ ramification := by
  have h2 : meromorphicOrderAt (fun w => logDeriv shiftedP w / 2) z =
      meromorphicOrderAt (logDeriv shiftedP) z := by
    rw [show (fun w => logDeriv shiftedP w / 2) = logDeriv shiftedP * fun _ => (2 : ℂ)⁻¹ from
      funext fun w => div_eq_mul_inv _ _, meromorphicOrderAt_mul (meromorphic_logDeriv z)
        (MeromorphicAt.const _ z), (analyticAt_const (v := (2 : ℂ)⁻¹)).meromorphicOrderAt_eq,
      analyticAt_const.analyticOrderAt_eq_zero.2 (by norm_num)]
    simp
  have hm : MeromorphicAt shiftedP z := (periods.meromorphic_weierstrassP z).sub (.const _ z)
  have hne : meromorphicOrderAt shiftedP z ≠ ⊤ := fun h => by
    rw [meromorphicOrderAt_eq_top_iff] at h
    obtain ⟨w, h0, h1, h2⟩ := (h.and ((FloerAnalysis.PairFunction.eventually_notMem_lattice z).and
      (FloerAnalysis.PairFunction.eventually_add_notMem_lattice z (1 / 2)))).exists
    exact h2 ((shiftedP_eq_zero_iff h1).1 h0)
  rw [h2, mem_ramification]
  by_cases h0 : meromorphicOrderAt shiftedP z = 0
  · have h1 : z ∉ periods.lattice := fun h => by
      rw [meromorphicOrderAt_of_mem h] at h0
      exact absurd h0 (by decide)
    have h3 : z + 1 / 2 ∉ periods.lattice := fun h => by
      refine (EynardOrantin.meromorphicOrderAt_pos_iff (analyticAt_shiftedP h1)).2
        ((shiftedP_eq_zero_iff h1).2 h) |>.ne' h0
    rw [EynardOrantin.meromorphicOrderAt_pos_iff (analyticAt_logDeriv h1 h3),
      logDeriv_eq_zero_iff h1 h3]
    exact ⟨fun h => ⟨h1, h3, h⟩, fun h => h.2.2⟩
  · rw [meromorphicOrderAt_logDeriv_eq_neg_one hm h0 hne]
    refine iff_of_false (by decide) fun h => h0 ?_
    rw [(analyticAt_shiftedP h.1).meromorphicOrderAt_eq,
      (analyticAt_shiftedP h.1).analyticOrderAt_eq_zero.2 fun h' =>
        h.2.1 ((shiftedP_eq_zero_iff h.1).1 h')]
    rfl

/-- The differential of `u` in the charts of the torus. -/
theorem chartCoeff_dlog_x (q : SquareTorus) :
    chartCoeff (fun p => dlog x p / 2) q = fun z => logDeriv shiftedP z / 2 := by
  rw [chartCoeff_torus]
  exact funext fun z => congrArg (· / 2) (dlog_x z)


/-- Half a period is none. -/
theorem I_div_two_notMem : (Complex.I / 2 : ℂ) ∉ periods.lattice :=
  periods.ω₂_div_two_notMem_lattice

/-- At a ramification point `ℓ` has neither a zero nor a pole. -/
theorem sub_notMem {z : ℂ} (hz : z + z ∈ periods.lattice) :
    z - Complex.I / 4 ∉ periods.lattice ∧ z - Complex.I / 4 + 1 / 2 ∉ periods.lattice := by
  have h : (z - Complex.I / 4) + (z - Complex.I / 4) ∉ periods.lattice := fun h =>
    I_div_two_notMem (by
      convert sub_mem hz h using 1
      ring)
  refine ⟨fun h' => h (add_mem h' h'), fun h' => h ?_⟩
  convert sub_mem (add_mem h' h') one_mem using 1
  ring

/-- The reflection at a ramification point exchanges the sheets of `u`. -/
theorem isDeckInvolution {z : ℂ} (hz : proj z ∈ ramification) :
    IsDeckInvolution (fun w => logDeriv shiftedP w / 2) z fun w => 2 * z - w := by
  obtain ⟨h1, h2, h3⟩ := mem_ramification.1 hz
  have h4 : shiftedP z ≠ 0 := fun h => h2 ((shiftedP_eq_zero_iff h1).1 h)
  refine ⟨by ring, by fun_prop, by simp, Eventually.of_forall fun w => ?_,
    (analyticAt_logDeriv h1 h2).div_const, ?_, ?_⟩
  · have h5 : 2 * z - w = -w + (z + z) := by ring
    have h6 : deriv (fun w => 2 * z - w) w = -1 := by simp
    show logDeriv shiftedP (2 * z - w) / 2 * _ = logDeriv shiftedP w / 2
    rw [h6, h5, logDeriv_apply, logDeriv_apply, deriv_shiftedP, shiftedP_add h3, shiftedP_neg,
      periods.derivWeierstrassP_add_coe (-w) ⟨_, h3⟩, periods.derivWeierstrassP_neg]
    ring
  · show logDeriv shiftedP z / 2 = 0
    rw [(logDeriv_eq_zero_iff h1 h2).2 h3, zero_div]
  · have h5 : logDeriv shiftedP = fun w => periods.derivWeierstrassP w / shiftedP w := by
      rw [logDeriv, deriv_shiftedP]
      rfl
    have h6 : periods.derivWeierstrassP z = 0 := (periods.derivWeierstrassP_eq_zero_iff h1).2 h3
    rw [h5, deriv_div_const, deriv_fun_div
      (periods.analyticOnNhd_derivWeierstrassP z h1).differentiableAt
      (analyticAt_shiftedP h1).differentiableAt h4, h6, zero_mul, sub_zero]
    exact div_ne_zero (div_ne_zero (mul_ne_zero
      (FloerAnalysis.PairFunction.deriv_derivWeierstrassP_ne_zero h1 h3) h4) (pow_ne_zero 2 h4))
      two_ne_zero

/-- The function `m²` is meromorphic. -/
theorem meromorphicAt_x (z : ℂ) : MeromorphicAt (x ∘ proj) z := by
  refine ((periods.meromorphic_weierstrassP z).sub
    (.const (periods.weierstrassP (1 / 2)) z)).div (.const scale z) |>.congr ?_
  filter_upwards [FloerAnalysis.PairFunction.eventually_notMem_lattice z] with w hw
  exact (x_proj hw).symm

/-- Where `m²` and `ℓ` both agree, the points do, up to finitely many. -/
theorem exists_finite_injOn :
    ∃ s : Set SquareTorus, s.Finite ∧ InjOn (fun q => (x q, ℓ q)) sᶜ := by
  refine ⟨{0, proj (Complex.I / 4), proj (Complex.I / 4 + 1 / 2)} ∪ halfPeriods,
    (toFinite _).union halfPeriods.finite_toSet, ?_⟩
  have hne : ∀ q ∈ ({0, proj (Complex.I / 4), proj (Complex.I / 4 + 1 / 2)} ∪ halfPeriods :
      Set SquareTorus)ᶜ, ∃ z, proj z = q ∧ z ∉ periods.lattice ∧ z + z ∉ periods.lattice ∧
        z - Complex.I / 4 ∉ periods.lattice := by
    intro q hq
    obtain ⟨z, rfl⟩ : ∃ z, proj z = q := ⟨_, proj_lift q⟩
    simp only [mem_compl_iff, mem_union, mem_insert_iff, mem_singleton_iff, Finset.mem_coe,
      mem_halfPeriods, not_or, ← mem_lattice_iff, not_and] at hq
    refine ⟨z, rfl, hq.1.1, hq.2 hq.1.1, fun h => hq.1.2.1 ?_⟩
    rwa [mem_lattice_iff, proj_sub, sub_eq_zero] at h
  rintro p hp q hq h
  obtain ⟨z, rfl, hz, hzz, hz'⟩ := hne p hp
  obtain ⟨w, rfl, hw, -, hw'⟩ := hne q hq
  have hP : ∀ {z w : ℂ}, z ∉ periods.lattice → w ∉ periods.lattice → x (proj z) = x (proj w) →
      w - z ∈ periods.lattice ∨ w + z ∈ periods.lattice := fun {z w} hz hw h => by
    rw [x_proj hz, x_proj hw, div_left_inj' scale_ne_zero, shiftedP, shiftedP, sub_left_inj] at h
    exact (periods.weierstrassP_eq_iff hz hw).1 h
  have hx := hP hz hw (congrArg Prod.fst h)
  have hl := hP hz' hw' (by simpa only [ℓ_proj, inv_inj] using congrArg Prod.snd h)
  rw [sub_sub_sub_cancel_right] at hl
  rw [eq_comm, ← sub_eq_zero, ← proj_sub, ← mem_lattice_iff]
  rcases hx with hx | hx
  · exact hx
  rcases hl with hl | hl
  · exact hl
  · refine absurd ?_ I_div_two_notMem
    convert sub_mem hx hl using 1
    ring

/-- The functions are meromorphic. -/
theorem meromorphic (q : SquareTorus) :
    MeromorphicAt (x ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) ∧
      MeromorphicAt (ℓ ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) := by
  have h1 : (extChartAt 𝓘(ℂ) q).symm = proj := by
    funext w
    simp [chartAt_symm]
  rw [h1]
  refine ⟨meromorphicAt_x _, ?_⟩
  rw [show ℓ ∘ proj = (x ∘ proj) ∘ fun z => z - Complex.I / 4 + 1 / 2 from funext ℓ_proj_eq_x]
  exact (meromorphicAt_x _).comp_analyticAt (g := fun z => z - Complex.I / 4 + 1 / 2)
    (by fun_prop)

/-- The ramification points are the zeros of `du`. -/
theorem mem_ramification_iff (q : SquareTorus) : q ∈ ramification ↔
    0 < meromorphicOrderAt (chartCoeff (fun p => dlog x p / 2) q) (extChartAt 𝓘(ℂ) q q) := by
  rw [chartCoeff_dlog_x]
  show _ ↔ 0 < meromorphicOrderAt _ (point q)
  rw [meromorphicOrderAt_pos, proj_point]

/-- In the charts the local involutions are reflections. -/
theorem isDeckInvolution_reflection {q : SquareTorus} (hq : q ∈ ramification) :
    IsDeckInvolution (chartCoeff (fun p => dlog x p / 2) q) (extChartAt 𝓘(ℂ) q q)
      fun z => 2 * point q - z := by
  rw [chartCoeff_dlog_x]
  exact isDeckInvolution (z := point q) (by rwa [proj_point])

/-- At the ramification points `ℓ` has neither a zero nor a pole. -/
theorem regular {q : SquareTorus} (hq : q ∈ ramification) :
    AnalyticAt ℂ (ℓ ∘ (extChartAt 𝓘(ℂ) q).symm) (extChartAt 𝓘(ℂ) q q) ∧ ℓ q ≠ 0 := by
  have h1 : (extChartAt 𝓘(ℂ) q).symm = proj := by
    funext w
    simp [chartAt_symm]
  rw [← proj_point q] at hq
  obtain ⟨h2, h3⟩ := sub_notMem (mem_ramification.1 hq).2.2
  have h4 := analyticAt_shiftedP h2
  have h5 : shiftedP (point q - Complex.I / 4) / scale ≠ 0 :=
    div_ne_zero (fun h => h3 ((shiftedP_eq_zero_iff h2).1 h)) scale_ne_zero
  have h6 : ℓ ∘ proj =ᶠ[𝓝 (point q)] fun w => (shiftedP (w - Complex.I / 4) / scale)⁻¹ := by
    have h7 : Tendsto (fun w => w - Complex.I / 4) (𝓝 (point q)) (𝓝 (point q - Complex.I / 4)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h7 (periods.isClosed_lattice.isOpen_compl.mem_nhds h2)] with w hw
    rw [Function.comp_apply, ℓ_proj, x_proj hw]
  rw [h1, ← proj_point q, show ℓ (proj (point q)) = _ from h6.self_of_nhds, proj_point]
  refine ⟨AnalyticAt.congr ?_ h6.symm, inv_ne_zero h5⟩
  exact ((AnalyticAt.comp (g := shiftedP) (f := fun w => w - Complex.I / 4) h4
    (by fun_prop)).div_const).inv h5

/-- At the ramification points the differential of `v` is not zero. -/
theorem dlog_ℓ_ne_zero {q : SquareTorus} (hq : q ∈ ramification) : dlog ℓ q ≠ 0 := by
  rw [← proj_point q] at hq ⊢
  have h0 := (mem_ramification.1 hq).2.2
  obtain ⟨h1, h2⟩ := sub_notMem h0
  have h3 : ℓ ∘ proj = fun w => (x ∘ proj) (w + (1 / 2 - Complex.I / 4)) := funext fun w => by
    rw [Function.comp_apply, ℓ_proj_eq_x, Function.comp_apply, add_comm_sub]
  have h4 : point q + (1 / 2 - Complex.I / 4) = point q - Complex.I / 4 + 1 / 2 := by ring
  rw [dlog_proj, h3, logDeriv_apply, deriv_comp_add_const, ← logDeriv_apply, ← dlog_proj, dlog_x,
    h4, Ne, logDeriv_eq_zero_iff h2 fun h => h1 (by
      convert sub_mem h one_mem using 1
      ring)]
  refine fun h => I_div_two_notMem ?_
  convert sub_mem (add_mem h0 one_mem) h using 1
  ring

/-- The translation by `1 / 2`. -/
def translation (q : SquareTorus) : SquareTorus := q + proj (1 / 2)

/-- The translation in the plane. -/
theorem translation_proj (z : ℂ) : translation (proj z) = proj (z + 1 / 2) := (proj_add _ _).symm

/-- The charts are inverse to the projection up to a period. -/
theorem exists_chartAt_proj (z : ℂ) :
    ∃ l : ℂ, chartAt ℂ (proj z) ∘ proj =ᶠ[𝓝 z] fun w => w + l := by
  set q := proj z
  obtain ⟨a, b, he⟩ := exists_int_of_proj_eq (z := z) (proj_chartAt_self q).symm
  have htarget : chartAt ℂ q q ∈ (isLocalHomeomorph_proj.localInverseAt (lift q)).target := by
    have := (chartAt ℂ q).map_source (mem_chart_source ℂ q)
    simpa [chartAt_eq] using this
  have key := isLocalHomeomorph_proj.localInverseAt_comp_eventuallyEq (x := z)
    (φ := fun w => w + ((a : ℂ) + b * Complex.I)) (continuous_id.add continuous_const).continuousAt
    he.symm (Eventually.of_forall fun w => proj_add_int w a b) htarget
  refine ⟨(a : ℂ) + b * Complex.I, ?_⟩
  filter_upwards [key] with w hw
  simpa [chartAt_eq] using hw

/-- The translation is holomorphic. -/
theorem contMDiff_translation : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω translation := fun q => by
  have : ContinuousAdd SquareTorus :=
    inferInstanceAs (ContinuousAdd (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)))
  refine contMDiffAt_iff.2 ⟨(continuous_add_const _).continuousAt,
    ContDiffAt.contDiffWithinAt ?_⟩
  have h1 : (extChartAt 𝓘(ℂ) q).symm = proj := by
    funext w
    simp [chartAt_symm]
  have h2 : translation q = proj (point q + 1 / 2) := by rw [← translation_proj, proj_point]
  obtain ⟨l, hl⟩ := exists_chartAt_proj (point q + 1 / 2)
  have h3 : (extChartAt 𝓘(ℂ) (translation q) : SquareTorus → ℂ) = chartAt ℂ (translation q) := by
    funext w
    simp
  rw [h1, h3, h2]
  have h4 : ContDiffAt ℂ ω (fun w => w + 1 / 2 + l) (point q) := by fun_prop
  refine h4.congr_of_eventuallyEq ?_
  have h5 : Tendsto (fun w => w + 1 / 2) (𝓝 (point q)) (𝓝 (point q + 1 / 2)) :=
    Continuous.tendsto (by fun_prop) _
  filter_upwards [h5.eventually hl] with w hw
  rw [Function.comp_apply, Function.comp_apply, translation_proj]
  exact hw

end FurtherTheory.TorusRoot

end
