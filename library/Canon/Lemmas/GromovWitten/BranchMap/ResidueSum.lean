/-
The residue theorem for a power of a function times a difference of logarithmic derivatives.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Power sums of critical values by residues

Let `f` and `f₀` be meromorphic functions on a compact Riemann surface.  The form
`f ^ m (d log df - d log df₀)` has residues that add up to zero.  At a point that is no pole of `f`
the residue is the difference of the orders of `df` and `df₀`, times the value of `f ^ m`.  So the
power sums of the critical values of `f` are given by its values at the critical points and poles
of the auxiliary function `f₀` and by residues at the poles of `f`.

## Main results

* `GromovWitten.sum_residue_eq_zero`: the residue theorem, on a union of components.
* `GromovWitten.finsum_ramification_mul_pow`: the power sums on a component.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

open StableMappingClass.Moduli TopologicalRecursion

/-- The residue of `g d log h`. -/
theorem residue_mul_logDeriv {g h : ℂ → ℂ} {c : ℂ} {k : ℤ} (hg : AnalyticAt ℂ g c)
    (hh : MeromorphicAt h c) (hk : meromorphicOrderAt h c = k) :
    residue (fun z => g z * logDeriv h z) c = k * g c := by
  obtain ⟨u, hu, hu0, he⟩ := (meromorphicOrderAt_eq_int_iff hh).1 hk
  have hl : ∀ᶠ z in 𝓝[≠] c, g z * logDeriv h z =
      k * (g z / (z - c)) + g z * (deriv u z / u z) := by
    filter_upwards [(eventually_eventually_nhdsWithin (s := {c}ᶜ)).2 he, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hu.eventually_analyticAt,
      nhdsWithin_le_nhds (hu.continuousAt.eventually_ne hu0)] with z hz (hzc : z ≠ c) hzu hz0
    have hz' : h =ᶠ[𝓝 z] fun z => (z - c) ^ k * u z := by
      rwa [(isOpen_compl_singleton.mem_nhds hzc : {c}ᶜ ∈ 𝓝 z) |> nhdsWithin_eq_nhds.2] at hz
    rw [(logDeriv_congr_nhds hz').eq_of_nhds, logDeriv_mul (f := fun z => (z - c) ^ k) z
      (zpow_ne_zero _ (sub_ne_zero.2 hzc)) hz0
      ((differentiableAt_id.sub_const c).zpow (Or.inl (sub_ne_zero.2 hzc)))
      hzu.differentiableAt, logDeriv_fun_zpow (by fun_prop)]
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
    ring
  have ha : AnalyticAt ℂ (fun z => g z * (deriv u z / u z)) c := hg.mul (hu.deriv.div hu hu0)
  have hm : MeromorphicAt (fun z => g z / (z - c)) c :=
    hg.meromorphicAt.div (analyticAt_id.sub analyticAt_const).meromorphicAt
  rw [residue_congr hl, residue_add (f := fun z => (k : ℂ) * (g z / (z - c)))
    ((MeromorphicAt.const _ _).mul hm) ha.meromorphicAt, residue_eq_zero_of_analyticAt ha,
    residue_const_mul hm, residue_div_sub hg, add_zero]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- **The residue theorem** on a union of components: a form holomorphic off finitely many points
has residues of sum zero. -/
theorem sum_residue_eq_zero {N : Set X} (hN : IsClopen N) (P : Finset X)
    {θ : atlas ℂ X → ℂ → ℂ} (hPN : ∀ x ∈ P, x ∈ N)
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ N → e.1.symm z ∉ P →
      AnalyticAt ℂ (θ e) z)
    (hθm : ∀ x ∈ P, MeromorphicAt (θ (chartMem x)) (chartAt ℂ x x))
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∈ N →
      e'.1.symm z ∉ P →
        θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    ∑ x ∈ P, residue (θ (chartMem x)) (chartAt ℂ x x) = 0 := by
  classical
  set η : atlas ℂ X → ℂ → ℂ := fun e z => if e.1.symm z ∈ N then θ e z else 0
  have hη : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ N → η e =ᶠ[𝓝 z] θ e :=
    fun e z hz hzN => by
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds (hN.isOpen.mem_nhds hzN)]
        with w hw using if_pos hw
  have hη' : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ N → η e =ᶠ[𝓝 z] fun _ => 0 :=
    fun e z hz hzN => by
      filter_upwards [(e.1.continuousAt_symm hz).preimage_mem_nhds
        (hN.compl.isOpen.mem_nhds hzN)] with w hw using if_neg hw
  have h0 := sum_circleIntegral_eq_zero (θ := η) P (fun e z hz hzP => by
    by_cases hzN : e.1.symm z ∈ N
    · exact (hθ e z hz hzN hzP).congr (hη e z hz hzN).symm
    · exact analyticAt_const.congr (hη' e z hz hzN).symm) fun e e' z hz hzP => by
    have he : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    simp only [η, he]
    split_ifs with hzN
    · exact hθt e e' z hz hzN hzP
    · rw [zero_mul]
  have hc : ∀ x ∈ P, HasCircleResidue (η (chartMem x)) (chartAt ℂ x x)
      (residue (θ (chartMem x)) (chartAt ℂ x x)) := fun x hx => by
    refine (hasCircleResidue_residue (hθm x hx)).congr (nhdsWithin_le_nhds (hη (chartMem x) _
      (mem_chart_target ℂ x) ?_))
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact hPN x hx
  obtain ⟨r, hr, hr'⟩ := (h0.and ((Finset.eventually_all P).2 hc)).exists
  rw [Finset.sum_congr rfl fun x hx => (hr' x hx).2, ← Finset.mul_sum] at hr
  exact (mul_eq_zero.1 hr).resolve_left Complex.two_pi_I_ne_zero

/-- The logarithmic derivative of the derivative of `f` in a chart, minus that of `f₀`: the
coefficient of `d log (df / df₀)`. -/
def logRatio (f f₀ : X → ℂ) (e : atlas ℂ X) (z : ℂ) : ℂ :=
  logDeriv (deriv (f ∘ e.1.symm)) z - logDeriv (deriv (f₀ ∘ e.1.symm)) z

/-- The logarithmic derivative of a derivative under a change of the variable. -/
theorem logDeriv_deriv_comp {h τ : ℂ → ℂ} {z : ℂ} (hh : AnalyticAt ℂ h (τ z))
    (hh0 : deriv h (τ z) ≠ 0) (hτ : AnalyticAt ℂ τ z) (hτ0 : deriv τ z ≠ 0) :
    logDeriv (deriv (h ∘ τ)) z =
      logDeriv (deriv h) (τ z) * deriv τ z + logDeriv (deriv τ) z := by
  have hev : deriv (h ∘ τ) =ᶠ[𝓝 z] fun y => (deriv h ∘ τ) y * deriv τ y := by
    filter_upwards [hτ.eventually_analyticAt, hτ.continuousAt.eventually hh.eventually_analyticAt]
      with y hτy hhy
    exact deriv_comp _ hhy.differentiableAt hτy.differentiableAt
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_mul (f := deriv h ∘ τ) z hh0 hτ0
    (hh.deriv.differentiableAt.comp z hτ.differentiableAt) hτ.deriv.differentiableAt,
    logDeriv_comp hh.deriv.differentiableAt hτ.differentiableAt]

omit [CompactSpace X] in
/-- Where the differentials of `f` and `f₀` are holomorphic and not zero, the coefficients of
`d log (df / df₀)` transform as a form. -/
theorem logRatio_transition {f f₀ : X → ℂ} (e e' : atlas ℂ X) {z : ℂ}
    (hz : z ∈ (e'.1.symm.trans e.1).source)
    (hf : AnalyticAt ℂ (f ∘ e.1.symm) ((e'.1.symm.trans e.1) z))
    (hf0 : deriv (f ∘ e.1.symm) ((e'.1.symm.trans e.1) z) ≠ 0)
    (hf₀ : AnalyticAt ℂ (f₀ ∘ e.1.symm) ((e'.1.symm.trans e.1) z))
    (hf₀0 : deriv (f₀ ∘ e.1.symm) ((e'.1.symm.trans e.1) z) ≠ 0) :
    logRatio f f₀ e' z =
      logRatio f f₀ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
  have hτ : AnalyticAt ℂ (e'.1.symm.trans e.1) z := (differentiableOn_transition e e').analyticAt
    ((e'.1.symm.trans e.1).open_source.mem_nhds hz)
  have hτ' := deriv_transition_ne_zero e e' hz
  have hloc : ∀ h : X → ℂ, h ∘ e'.1.symm =ᶠ[𝓝 z] (h ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) :=
    fun h => by
      filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with w hw
      simp only [Function.comp_apply, symm_transition e e' hw]
  rw [logRatio, logRatio, (logDeriv_congr_nhds (hloc f).deriv).eq_of_nhds,
    (logDeriv_congr_nhds (hloc f₀).deriv).eq_of_nhds, logDeriv_deriv_comp hf hf0 hτ hτ',
    logDeriv_deriv_comp hf₀ hf₀0 hτ hτ']
  ring

section

variable {f : X → ℂ} {P : Finset X} (hhol : ∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x)
  (hneg : ∀ p ∈ P, RiemannSurface.order f p < 0)
include hhol

omit [CompactSpace X] in
/-- Off the poles the function is analytic in every chart. -/
theorem analyticAt_comp_symm_of_notMem (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target)
    (hP : e.1.symm z ∉ P) : AnalyticAt ℂ (f ∘ e.1.symm) z :=
  StableMappingClass.Moduli.analyticAt_comp_symm e hz (eventually_of_mem
    (P.finite_toSet.isClosed.isOpen_compl.mem_nhds hP) fun y hy => hhol y hy)

include hneg

omit [CompactSpace X] in
/-- Where the increment has order one the derivative is not zero, in every chart. -/
theorem deriv_comp_symm_ne_zero (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target)
    (hP : e.1.symm z ∉ P)
    (h : RiemannSurface.order (fun y => f y - f (e.1.symm z)) (e.1.symm z) = 1) :
    deriv (f ∘ e.1.symm) z ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, x = e.1.symm z := ⟨_, rfl⟩
  rw [← hx] at hP h
  have h0 : formOrder (fun e : atlas ℂ X => deriv (f ∘ e.1.symm)) x = 0 := by
    have h1 := formOrder_deriv_add_one hhol hneg x
    rw [h] at h1
    generalize formOrder (fun e : atlas ℂ X => deriv (f ∘ e.1.symm)) x = k at h1 ⊢
    cases k with
    | top => simp at h1
    | coe k =>
      have h2 : k + 1 = 1 := by exact_mod_cast h1
      exact_mod_cast (by omega : k = 0)
  have ha := (analyticAt_comp_symm_of_notMem hhol (chartMem x) (mem_chart_target ℂ x)
    (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).deriv
  have hne : deriv (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := by
    refine ha.analyticOrderAt_eq_zero.1 ?_
    rw [formOrder, ha.meromorphicOrderAt_eq] at h0
    generalize analyticOrderAt (deriv (f ∘ (chartMem x).1.symm)) (chartAt ℂ x x) = k at h0 ⊢
    cases k with
    | top => simp at h0
    | coe k => simpa using h0
  have hz' : z ∈ (e.1.symm.trans (chartMem x).1).source := by simp [hz, ← hx]
  have ht := (isMeromorphicFamily_deriv (meromorphicOn_of_finset hhol hneg)).transform
    (chartMem x) e z hz'
  have hτ : (e.1.symm.trans (chartMem x).1) z = chartAt ℂ x x := by simp [← hx]
  simp only [hτ] at ht
  rw [ht]
  exact mul_ne_zero hne (deriv_transition_ne_zero (chartMem x) e hz')

omit [CompactSpace X] in
/-- At a point that is no pole of `f` the residue is the difference of the orders of the
differentials times the value of the power. -/
theorem residue_pow_mul_logRatio {f₀ : X → ℂ} {P₀ : Finset X}
    (hhol₀ : ∀ x ∉ P₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x)
    (hneg₀ : ∀ p ∈ P₀, RiemannSurface.order f₀ p < 0) {x : X} (hx : x ∉ P)
    (h : RiemannSurface.order (fun y => f y - f x) x ≠ ⊤)
    (h₀ : RiemannSurface.order (fun y => f₀ y - f₀ x) x ≠ ⊤) (m : ℕ) :
    residue (fun z => f ((chartAt ℂ x).symm z) ^ m * logRatio f f₀ (chartMem x) z)
      (chartAt ℂ x x) =
        ((ramification f x : ℂ) - StableMappingClass.Moduli.ramification f₀ x) * f x ^ m := by
  have hg : AnalyticAt ℂ (fun z => f ((chartAt ℂ x).symm z) ^ m) (chartAt ℂ x x) :=
    (analyticAt_comp_symm_of_notMem hhol (chartMem x) (mem_chart_target ℂ x)
      (by rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).pow m
  have key : ∀ {h : X → ℂ} {T : Finset X}, (∀ x ∉ T, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h x) →
      (∀ p ∈ T, RiemannSurface.order h p < 0) → RiemannSurface.order (fun y => h y - h x) x ≠ ⊤ →
      MeromorphicAt (fun z => f ((chartAt ℂ x).symm z) ^ m *
        logDeriv (deriv (h ∘ (chartAt ℂ x).symm)) z) (chartAt ℂ x x) ∧
        residue (fun z => f ((chartAt ℂ x).symm z) ^ m *
          logDeriv (deriv (h ∘ (chartAt ℂ x).symm)) z) (chartAt ℂ x x) =
            (StableMappingClass.Moduli.ramification h x : ℂ) * f x ^ m := by
    intro h T hh hh' hne
    have hm : MeromorphicAt (deriv (h ∘ (chartAt ℂ x).symm)) (chartAt ℂ x x) :=
      MeromorphicAt.deriv (meromorphicOn_of_finset hh hh' x trivial)
    refine ⟨hg.meromorphicAt.mul (hm.deriv.div hm), ?_⟩
    rw [residue_mul_logDeriv hg hm (k := StableMappingClass.Moduli.ramification h x),
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    have h1 := formOrder_deriv_add_one hh hh' x
    rw [StableMappingClass.Moduli.ramification, ← h1]
    rw [← h1] at hne
    change formOrder (fun e : atlas ℂ X => deriv (h ∘ e.1.symm)) x = _
    generalize formOrder (fun e : atlas ℂ X => deriv (h ∘ e.1.symm)) x = k at hne ⊢
    cases k with
    | top => simp at hne
    | coe k => norm_cast; simp
  obtain ⟨hm, hr⟩ := key hhol hneg h
  obtain ⟨hm₀, hr₀⟩ := key hhol₀ hneg₀ h₀
  have hram : (StableMappingClass.Moduli.ramification f x : ℂ) = ramification f x := by
    rw [StableMappingClass.Moduli.ramification, order_sub_untop₀_sub_one hhol hx h]
    simp
  simp only [logRatio, mul_sub]
  rw [residue_sub hm hm₀, hr, hr₀, hram]
  ring

open scoped Classical in
/-- **The power sums of the critical values on a component**, by the critical points and poles of an
auxiliary function and residues at the poles. -/
theorem finsum_ramification_mul_pow {f₀ : X → ℂ} {P₀ : Finset X}
    (hhol₀ : ∀ x ∉ P₀, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f₀ x)
    (hneg₀ : ∀ p ∈ P₀, RiemannSurface.order f₀ p < 0) {x₀ : X}
    (h : RiemannSurface.order (fun y => f y - f x₀) x₀ ≠ ⊤)
    (h₀ : RiemannSurface.order (fun y => f₀ y - f₀ x₀) x₀ ≠ ⊤)
    (hP : ∀ p ∈ P, StableMappingClass.Moduli.ramification f₀ p = 0) (m : ℕ) :
    ∑ᶠ x ∈ connectedComponent x₀, (ramification f x : ℂ) * f x ^ m =
      ∑ᶠ x ∈ connectedComponent x₀, (StableMappingClass.Moduli.ramification f₀ x : ℂ) * f x ^ m -
        ∑ p ∈ P with p ∈ connectedComponent x₀,
          residue (fun z => f ((chartAt ℂ p).symm z) ^ m * logRatio f f₀ (chartMem p) z)
            (chartAt ℂ p p) := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  set K := connectedComponent x₀
  have hK : IsClopen K := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hfin := finite_order_sub_ne_one hhol hneg h
  have hfin₀ := finite_order_sub_ne_one hhol₀ hneg₀ h₀
  have hne : ∀ x ∈ K, RiemannSurface.order (fun y => f y - f x) x ≠ ⊤ := fun x hx =>
    order_sub_ne_top_of_mem hhol hneg h hx
  have hne₀ : ∀ x ∈ K, RiemannSurface.order (fun y => f₀ y - f₀ x) x ≠ ⊤ := fun x hx =>
    order_sub_ne_top_of_mem hhol₀ hneg₀ h₀ hx
  set S := hfin.toFinset ∪ hfin₀.toFinset ∪ P.filter (· ∈ K) with hS
  have hSK : ∀ x ∈ S, x ∈ K := fun x hx => by
    simp only [hS, Finset.mem_union, hfin.mem_toFinset, hfin₀.mem_toFinset, mem_ofPred_eq,
      Finset.mem_filter] at hx
    tauto
  -- the points off `S` are good
  have hgood : ∀ x ∈ K, x ∉ S → (x ∉ P ∧ RiemannSurface.order (fun y => f y - f x) x = 1) ∧
      x ∉ P₀ ∧ RiemannSurface.order (fun y => f₀ y - f₀ x) x = 1 := by
    intro x hx hxS
    simp only [hS, Finset.mem_union, hfin.mem_toFinset, hfin₀.mem_toFinset, mem_ofPred_eq,
      Finset.mem_filter, not_or, not_and, not_not] at hxS
    refine ⟨⟨fun hp => hxS.2 hp hx, hxS.1.1 hx⟩, fun hp => ?_, hxS.1.2 hx⟩
    have h1 := hxS.1.2 hx
    rw [order_sub_apply_of_neg (hneg₀ x hp)] at h1
    have h2 := hneg₀ x hp
    rw [h1] at h2
    exact absurd h2 (by decide)
  have hsum := sum_residue_eq_zero hK S (θ := fun e z => f (e.1.symm z) ^ m * logRatio f f₀ e z) hSK
    (fun e z hz hzK hzS => ?_) (fun x hx => ?_) (fun e e' z hz hzK hzS => ?_)
  · have hres : ∀ x ∈ S, residue (fun z => f ((chartAt ℂ x).symm z) ^ m *
        logRatio f f₀ (chartMem x) z) (chartAt ℂ x x) =
          ((ramification f x : ℂ) * f x ^ m -
            StableMappingClass.Moduli.ramification f₀ x * f x ^ m) +
            if x ∈ P then residue (fun z => f ((chartAt ℂ x).symm z) ^ m *
              logRatio f f₀ (chartMem x) z) (chartAt ℂ x x) else 0 := fun x hx => by
      by_cases hxP : x ∈ P
      · rw [if_pos hxP, hP x hxP, ramification_eq_zero (hneg x hxP)]
        simp
      · rw [if_neg hxP, residue_pow_mul_logRatio hhol hneg hhol₀ hneg₀ hxP (hne x (hSK x hx))
          (hne₀ x (hSK x hx))]
        ring
    simp only at hsum
    rw [Finset.sum_congr rfl hres, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_filter] at hsum
    have hf : S.filter (· ∈ P) = P.filter (· ∈ K) := by
      ext x
      simp only [Finset.mem_filter]
      exact ⟨fun hx => ⟨hx.2, hSK x hx.1⟩, fun hx =>
        ⟨Finset.mem_union_right _ (Finset.mem_filter.2 hx), hx.1⟩⟩
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := S) _ ?_,
      finsum_mem_eq_sum_of_inter_support_eq (t := S) _ ?_, ← hf]
    · linear_combination hsum
    · ext x
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
      refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hSK x hx.1, hx.2⟩⟩
      by_contra hxS
      have h1 := (hgood x hx.1 hxS).2.2
      exact hx.2 (by simp [StableMappingClass.Moduli.ramification, h1])
    · ext x
      simp only [mem_inter_iff, Function.mem_support, Finset.mem_coe]
      refine ⟨fun hx => ⟨?_, hx.2⟩, fun hx => ⟨hSK x hx.1, hx.2⟩⟩
      by_contra hxS
      have h1 := (hgood x hx.1 hxS).1.2
      exact hx.2 (by simp [ramification, h1])
  · obtain ⟨⟨hp, h1⟩, hp₀, h1₀⟩ := hgood _ hzK hzS
    have ha := analyticAt_comp_symm_of_notMem hhol e hz hp
    have ha₀ := analyticAt_comp_symm_of_notMem hhol₀ e hz hp₀
    exact (ha.pow m).mul ((ha.deriv.deriv.div ha.deriv
      (deriv_comp_symm_ne_zero hhol hneg e hz hp h1)).sub (ha₀.deriv.deriv.div ha₀.deriv
      (deriv_comp_symm_ne_zero hhol₀ hneg₀ e hz hp₀ h1₀)))
  · have hm : MeromorphicAt (f ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      meromorphicOn_of_finset hhol hneg x trivial
    have hm₀ : MeromorphicAt (f₀ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
      meromorphicOn_of_finset hhol₀ hneg₀ x trivial
    exact (hm.pow m).mul ((hm.deriv.deriv.div hm.deriv).sub (hm₀.deriv.deriv.div hm₀.deriv))
  · obtain ⟨⟨hp, h1⟩, hp₀, h1₀⟩ := hgood _ hzK hzS
    have he : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    have hz' : (e'.1.symm.trans e.1) z ∈ e.1.target := by
      refine e.1.map_source ?_
      have := hz
      simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] at this
      exact this.2
    rw [he, logRatio_transition e e' hz
      (analyticAt_comp_symm_of_notMem hhol e hz' (he.symm ▸ hp))
      (deriv_comp_symm_ne_zero hhol hneg e hz' (he.symm ▸ hp) (he.symm ▸ h1))
      (analyticAt_comp_symm_of_notMem hhol₀ e hz' (he.symm ▸ hp₀))
      (deriv_comp_symm_ne_zero hhol₀ hneg₀ e hz' (he.symm ▸ hp₀) (he.symm ▸ h1₀)), mul_assoc]

end

end GromovWitten
