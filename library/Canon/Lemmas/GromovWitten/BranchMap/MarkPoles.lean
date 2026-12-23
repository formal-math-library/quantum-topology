/-
The poles of a function on a stable curve with given polar parts.
-/
import Canon.Lemmas.GromovWitten.BranchMap.Basic
import Canon.Lemmas.GromovWitten.Functions.Basic

/-!
# The poles of a function with given polar parts

A function on a stable curve with the polar parts `Q i (u i / z i)`, for monic polynomials `Q i` and
coordinates `z i` at the marks, has a pole of the order of `Q i` at each mark with `u i ≠ 0` and no
other poles.

## Main results

* `GromovWitten.order_polarPart`, `GromovWitten.IsPolarFunction.hasMarkPoles`.
-/

open Set Filter Topology Polynomial
open StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace GromovWitten

/-- The order of a monic polynomial in `u / z` at a zero of order one of `z`. -/
theorem order_polarPart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    {Q : ℂ[X]} (hQ : Q.Monic) {u : ℂ} (hu : u ≠ 0) {z : X → ℂ} {p : X}
    (hz : RiemannSurface.order z p = 1) :
    RiemannSurface.order (polarPart Q u z) p = ((-(Q.natDegree : ℤ) : ℤ) : WithTop ℤ) := by
  set c := chartAt ℂ p p
  set ζ := z ∘ (chartAt ℂ p).symm with hζ
  have hζ1 : meromorphicOrderAt ζ c = 1 := hz
  have hmer : MeromorphicAt ζ c := meromorphicAt_of_meromorphicOrderAt_ne_zero (by simp [hζ1])
  have h0 : Tendsto ζ (𝓝[≠] c) (𝓝 0) :=
    (tendsto_zero_iff_meromorphicOrderAt_pos hmer).2 (by simp [hζ1])
  have hne : ∀ᶠ w in 𝓝[≠] c, ζ w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hmer).1 (by simp [hζ1])
  have hdiv : meromorphicOrderAt ((fun _ => u⁻¹) * ζ) c = 1 := by
    rw [meromorphicOrderAt_mul_of_ne_zero analyticAt_const (inv_ne_zero hu), hζ1]
  have hdmer : MeromorphicAt ((fun _ => u⁻¹) * ζ) c := (MeromorphicAt.const _ _).mul hmer
  have heq : polarPart Q u z ∘ (chartAt ℂ p).symm =ᶠ[𝓝[≠] c]
      (fun w => Q.reverse.eval (u⁻¹ * ζ w)) * ((fun _ => u⁻¹) * ζ) ^ (-(Q.natDegree : ℤ)) := by
    filter_upwards [hne] with w hw
    have hx : u / ζ w ≠ 0 := div_ne_zero hu hw
    let := invertibleOfNonzero hx
    have h := eval₂_reverse_mul_pow (RingHom.id ℂ) (u / ζ w) Q
    rw [invOf_eq_inv, inv_div] at h
    show Q.eval (u / z ((chartAt ℂ p).symm w)) =
      Q.reverse.eval (u⁻¹ * ζ w) * (u⁻¹ * ζ w) ^ (-(Q.natDegree : ℤ))
    rw [show z ((chartAt ℂ p).symm w) = ζ w from rfl, zpow_neg, zpow_natCast, ← inv_pow, mul_inv,
      inv_inv, ← div_eq_mul_inv u, mul_comm u⁻¹, ← div_eq_mul_inv]
    exact h.symm
  have hrmer : MeromorphicAt (fun w => Q.reverse.eval (u⁻¹ * ζ w)) c := by
    simp only [eval_eq_sum_range]
    exact MeromorphicAt.fun_sum fun j _ => (MeromorphicAt.const _ _).mul (hdmer.pow j)
  have hrev : meromorphicOrderAt (fun w => Q.reverse.eval (u⁻¹ * ζ w)) c = 0 := by
    refine (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero hrmer).1 ⟨1, one_ne_zero, ?_⟩
    have h1 : Tendsto (fun w => u⁻¹ * ζ w) (𝓝[≠] c) (𝓝 0) := by simpa using h0.const_mul u⁻¹
    have h2 := (Q.reverse.continuous.tendsto 0).comp h1
    rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse, hQ.leadingCoeff] at h2
  show meromorphicOrderAt _ c = _
  rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hrmer (hdmer.zpow _), hrev,
    meromorphicOrderAt_zpow hdmer, hdiv, zero_add, mul_one]

variable {g n : ℕ}

/-- The functions with the polar parts `Q i (u i / z i)` have their poles at the marks with
`u i ≠ 0`. -/
theorem IsPolarFunction.hasMarkPoles {C : StableNodalCurve g n} {Q : Fin n → ℂ[X]} {u : Fin n → ℂ}
    {z : Fin n → C.carrier → ℂ} {f : C.carrier → ℂ}
    (h : IsPolarFunction C (fun i => polarPart (Q i) (u i) (z i)) f)
    (hQ : ∀ i, (Q i).Monic ∧ 0 < (Q i).natDegree)
    (hz : ∀ i, RiemannSurface.order (z i) (C.mark i) = 1) :
    HasMarkPoles C (fun i => (Q i).natDegree) u f where
  pos i := (hQ i).2
  node_eq := h.node_eq
  mdifferentiableAt x hx := by
    by_cases hm : ∃ i, C.mark i = x
    · obtain ⟨i, rfl⟩ := hm
      have hi : u i = 0 := by
        by_contra hi
        exact hx i hi rfl
      refine ((h.sub i).add (mdifferentiableAt_const (c := (Q i).eval 0))).congr_of_eventuallyEq
        (Eventually.of_forall fun y => ?_)
      simp [polarPart, hi]
    · exact h.mdifferentiableAt x fun i hi => hm ⟨i, hi⟩
  order_mark i hi := by
    have hR := order_polarPart (hQ i).1 hi (hz i)
    set p := C.mark i
    set φ := chartAt ℂ p
    set R := polarPart (Q i) (u i) (z i)
    have hp : p ∈ φ.source := mem_chart_source ℂ p
    have hsymm := φ.continuousAt_symm (φ.map_source hp)
    have hRmer : MeromorphicAt (R ∘ φ.symm) (φ p) := by
      refine meromorphicAt_of_meromorphicOrderAt_ne_zero (ne_of_eq_of_ne hR ?_)
      have := (hQ i).2
      exact_mod_cast (by omega : -((Q i).natDegree : ℤ) ≠ 0)
    -- the difference is holomorphic at the mark
    have hmarks : ∀ᶠ y in 𝓝 p, y ≠ p → ∀ j, C.mark j ≠ y := by
      have := ((finite_range C.mark).subset (sdiff_subset (t := {p}))).isClosed.isOpen_compl
      filter_upwards [this.mem_nhds (show p ∈ (range C.mark \ {p})ᶜ from fun h => h.2 rfl)]
        with y hy hyp
      exact fun j hj => hy ⟨⟨j, hj⟩, hyp⟩
    have hF : ∀ᶠ w in 𝓝[≠] φ p, AnalyticAt ℂ (f ∘ φ.symm) w := by
      have hto : Tendsto φ.symm (𝓝 (φ p)) (𝓝 p) := by
        have := hsymm.tendsto
        rwa [φ.left_inv hp] at this
      filter_upwards [nhdsWithin_le_nhds (hto.eventually hmarks.eventually_nhds),
        nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source hp)), self_mem_nhdsWithin]
        with w hw hwt hwp
      have hne : φ.symm w ≠ p := fun he => hwp (by rw [← he, φ.right_inv hwt]; rfl)
      have := analyticAt_chart (f := f) (x := p) (φ.map_target hwt)
        ((hw.and (eventually_ne_nhds hne)).mono fun y hy => h.mdifferentiableAt y (hy.1 hy.2))
      rwa [φ.right_inv hwt] at this
    have hk : AnalyticAt ℂ ((fun y => f y - R y) ∘ φ.symm) (φ p) := by
      refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
      · filter_upwards [hF, hRmer.eventually_analyticAt] with w hw hw'
        exact hw.differentiableAt.sub hw'.differentiableAt
      · refine ContinuousAt.comp (x := φ p) ?_ hsymm
        rw [φ.left_inv hp]
        exact (h.sub i).continuousAt
    have hadd : f ∘ φ.symm = R ∘ φ.symm + (fun y => f y - R y) ∘ φ.symm := by
      ext w
      simp
    show meromorphicOrderAt (f ∘ φ.symm) (φ p) = _
    rw [hadd, meromorphicOrderAt_add_eq_left_of_lt hk.meromorphicAt, ← hR]
    · rfl
    · refine lt_of_lt_of_le (lt_of_eq_of_lt hR ?_) hk.meromorphicOrderAt_nonneg
      have := (hQ i).2
      exact_mod_cast (by omega : -((Q i).natDegree : ℤ) < 0)

end GromovWitten
