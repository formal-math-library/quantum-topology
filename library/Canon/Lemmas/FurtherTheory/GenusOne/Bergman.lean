/-
The Bergman kernel of a Riemann surface of genus one.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.Curves
import Canon.Lemmas.FloerAnalysis.MINUS.PairCoordinate

/-!
# The Bergman kernel in genus one

On the quotient of the plane by a lattice each normalised Bergman kernel is
`(℘ (z - w) + C) dz dw` with a constant `C`.

## Main results

* `FurtherTheory.GenusOne.exists_analyticAt_doublePole`: a double pole in two coordinates.
* `FurtherTheory.GenusOne.exists_bergman_eq`: the kernel.
-/

noncomputable section

open Filter Set TopologicalRecursion StableMappingClass.Moduli PeriodPair
open FloerAnalysis.PairFunction
open scoped Topology Manifold

namespace FurtherTheory.GenusOne

/-- The double poles `df(x) df(z) / (f(x) - f(z))²` of all coordinates `f` agree up to a function
without pole. -/
theorem exists_analyticAt_doublePole {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x)
    (h0 : deriv f x ≠ 0) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝[≠] x,
      1 / (f z - f x) ^ 2 * deriv f z * deriv f x = 1 / (z - x) ^ 2 + g z := by
  obtain ⟨g, hg, -, h1⟩ := exists_inv_eq_pole_add (hf.sub analyticAt_const) (sub_self (f x))
    (hf.differentiableAt.hasDerivAt.sub_const _) h0
  refine ⟨fun z => -deriv g z * deriv f x, (hg.deriv.neg.mul analyticAt_const), ?_⟩
  have h2 : ∀ᶠ z in 𝓝[≠] x, f z ≠ f x := hf.differentiableAt.hasDerivAt.eventually_ne h0
  filter_upwards [h2, eventually_eventually_nhdsWithin.2 h1, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds hf.eventually_analyticAt,
    mem_nhdsWithin_of_mem_nhds hg.eventually_analyticAt] with z hz h3 hzx hfz hgz
  rw [isOpen_compl_singleton.nhdsWithin_eq hzx] at h3
  have hzx0 : z - x ≠ 0 := sub_ne_zero.2 hzx
  have hfx0 : f z - f x ≠ 0 := sub_ne_zero.2 hz
  have e1 := (hfz.differentiableAt.hasDerivAt.sub_const (f x)).fun_inv hfx0
  have e2 := ((((hasDerivAt_id' z).sub_const x).const_mul (deriv f x)).fun_inv
    (mul_ne_zero h0 hzx0)).fun_add hgz.differentiableAt.hasDerivAt
  have e3 := e1.unique (e2.congr_of_eventuallyEq h3)
  have e4 : deriv g z = deriv f x / (deriv f x * (z - x)) ^ 2 - deriv f z / (f z - f x) ^ 2 := by
    linear_combination -e3
  rw [e4]
  field_simp
  ring

/-- The periods of the map are a lattice. -/
theorem exists_periodPair {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {τ : ℂ} {p : ℂ → X}
    (h : IsTorusMap τ p) (hτ : τ.im ≠ 0) :
    ∃ L : PeriodPair, ∀ z w, p z = p w ↔ w - z ∈ L.lattice := by
  have hind : LinearIndependent ℝ ![(1 : ℂ), τ] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have h2 : t * τ.im = 0 := by simpa using congrArg Complex.im hst
    obtain rfl : t = 0 := (mul_eq_zero.1 h2).resolve_right hτ
    exact ⟨by simpa using hst, rfl⟩
  refine ⟨⟨1, τ, hind⟩, fun z w => ?_⟩
  rw [h.eq_iff, PeriodPair.mem_lattice]
  simp [eq_comm]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {τ : ℂ} {p : ℂ → X} {g : ℕ} {A B : Fin g → ℝ → X} {hAB : IsMarking A B}
  {K : X → X → ℂ} {L : PeriodPair}

/-- In the coordinate of the plane the kernel is analytic off its pole. -/
theorem analyticAt_bergman (h : IsTorusMap τ p) (hL : ∀ z w, p z = p w ↔ w - z ∈ L.lattice)
    (hK : IsNormalised hAB K) {w x : ℂ} (hx : p x ≠ p w) :
    AnalyticAt ℂ (fun z => K (p w) (p z) * speed p z * speed p w - ℘[L] (z - w)) x :=
  ((analyticAt_mul_speed h (hK.analyticAt (p x) (p w) hx)).fun_mul analyticAt_const).fun_sub
    (AnalyticAt.comp (g := ℘[L]) (f := fun z => z - w) (L.analyticOnNhd_weierstrassP _
      fun hm => hx ((hL w x).2 hm).symm) (by fun_prop))

/-- In the coordinate of the plane the kernel differs from `℘` by a function without poles. -/
theorem exists_analyticAt_bergman (h : IsTorusMap τ p) (hL : ∀ z w, p z = p w ↔ w - z ∈ L.lattice)
    (hK : IsNormalised hAB K) (w x : ℂ) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧
      (fun z => K (p w) (p z) * speed p z * speed p w - ℘[L] (z - w)) =ᶠ[𝓝[≠] x] g := by
  by_cases hx : p x = p w
  · set f := chartAt ℂ (p x) ∘ p
    have hf : AnalyticAt ℂ f x := analyticAt_chart_comp h x
    have hf' : deriv f x ≠ 0 := speed_ne_zero h x
    obtain ⟨g₀, hg₀, h₀⟩ := hK.diagonal (p x)
    obtain ⟨g₁, hg₁, h₁⟩ := exists_analyticAt_doublePole hf hf'
    have hP : AnalyticAt ℂ (fun z => ℘[L - (0 : ℂ)] (z - x)) x :=
      AnalyticAt.comp (g := ℘[L - (0 : ℂ)]) (f := fun z => z - x)
        (by rw [sub_self]; exact L.analyticAt_weierstrassPExcept 0) (by fun_prop)
    refine ⟨fun z => g₀ (f z) * deriv f z * deriv f x + g₁ z - ℘[L - (0 : ℂ)] (z - x),
      (((AnalyticAt.comp (g := g₀) (f := f) hg₀ hf).fun_mul hf.deriv).fun_mul
        analyticAt_const |>.fun_add hg₁).fun_sub hP, ?_⟩
    have ht : Tendsto f (𝓝[≠] x) (𝓝[≠] (f x)) := hf.differentiableAt.hasDerivAt.tendsto_nhdsNE hf'
    filter_upwards [ht.eventually h₀, h₁,
      mem_nhdsWithin_of_mem_nhds (eventually_mul_speed_eq h (K (p x)) x)] with z hz₀ hz₁ hz
    have hw : ℘[L] (z - w) = ℘[L] (z - x) := by
      have := L.weierstrassP_add_coe (z - x) ⟨x - w, (hL w x).1 hx.symm⟩
      rw [← this]
      congr 1
      show z - w = z - x + (x - w)
      ring
    have hx0 := L.weierstrassPExcept_add 0 (z - x)
    simp only [Submodule.coe_zero, sub_zero] at hx0
    have hz₀' : chartCoeff (K (p x)) (p x) (chartAt ℂ (p x) (p z)) =
      1 / (f z - f x) ^ 2 + g₀ (f z) := hz₀
    rw [← hx, hz, hw, ← speed_eq_of_eq h hx, ← hx0, hz₀', show speed p x = deriv f x from rfl,
      add_mul, add_mul, hz₁]
    ring
  · exact ⟨_, analyticAt_bergman h hL hK hx, .rfl⟩

/-- In the coordinate of the plane the kernel is `℘ (z - w) + C`. -/
theorem exists_bergman_eq (h : IsTorusMap τ p) (hL : ∀ z w, p z = p w ↔ w - z ∈ L.lattice)
    (hK : IsNormalised hAB K) : ∃ C, ∀ z w, p z ≠ p w →
      K (p w) (p z) * speed p z * speed p w = ℘[L] (z - w) + C := by
  have hper : ∀ w x, ∀ l ∈ L.lattice,
      K (p w) (p (x + l)) * speed p (x + l) * speed p w - ℘[L] (x + l - w) =
        K (p w) (p x) * speed p x * speed p w - ℘[L] (x - w) := fun w x l hl => by
    have h1 : p (x + l) = p x := ((hL x (x + l)).2 (by rwa [add_sub_cancel_left])).symm
    rw [h1, speed_eq_of_eq h h1, add_sub_right_comm, L.weierstrassP_add_coe _ ⟨l, hl⟩]
  choose C hC using fun w => exists_eq_of_periodic_of_extends (hper w)
    (exists_analyticAt_bergman h hL hK w)
  have key : ∀ z w, p z ≠ p w →
      K (p w) (p z) * speed p z * speed p w - ℘[L] (z - w) = C w := fun z w hzw =>
    hC w z _ (analyticAt_bergman h hL hK hzw) .rfl
  have hsymm : ∀ z w, p z ≠ p w → C z = C w := fun z w hzw => by
    rw [← key z w hzw, ← key w z hzw.symm, hK.symm, ← L.weierstrassP_neg (w - z), neg_sub]
    ring
  refine ⟨C 0, fun z w hzw => ?_⟩
  obtain ⟨u, hu, huw⟩ := ((eventually_notMem_lattice (L := L) 0).and
    (eventually_add_notMem_lattice 0 (-w))).exists
  have h1 : C u = C w := hsymm u w fun he => huw ((hL w u).1 he.symm)
  have h2 : C u = C 0 := hsymm u 0 fun he => hu (by simpa using (hL 0 u).1 he.symm)
  rw [← h2, h1, ← key z w hzw, add_sub_cancel]

end FurtherTheory.GenusOne

end
