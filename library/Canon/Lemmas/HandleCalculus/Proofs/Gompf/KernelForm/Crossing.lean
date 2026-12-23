/-
The two crossing curves of a handle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.HandleCircles
import Canon.Lemmas.HandleCalculus.Proofs.Gompf.KernelForm.CarriedSystem

/-!
# The two crossing curves of a handle

A torus about the second circle of a handle bounds a solid torus, which the parallels of the first
circle cross.  A step across the solid torus is a map to the circle that is continuous off the
torus.

## Main definitions

* `HandleCalculus.Gompf.circleStep`: a step, as a map to the circle.
* `HandleCalculus.Gompf.crossTorus`: the torus.

## Main results

* `HandleCalculus.Gompf.exists_circleStep`: a map that is a step across a solid torus.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

/-- A step of width `a` from `0` to `1`, as a map to the circle. -/
def circleStep (a s : ℝ) : UnitAddCircle :=
  ((max 0 (min a (s + a / 2)) / a : ℝ) : UnitAddCircle)

/-- The step is constant away from `0`. -/
theorem circleStep_eq_zero {a s : ℝ} (h : a ≤ 2 * |s|) : circleStep a s = 0 := by
  rw [circleStep]
  rcases le_or_gt a 0 with ha | ha
  · rw [max_eq_left ((min_le_left _ _).trans ha), zero_div, AddCircle.coe_zero]
  rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs] at h
    rw [min_eq_left (by linarith), max_eq_right ha.le, div_self ha.ne', AddCircle.coe_period]
  · rw [abs_of_nonpos hs] at h
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), zero_div, AddCircle.coe_zero]

/-- **The passages through a solid torus.**  Let `e` be one to one and open on the open set `O` of
the product of the torus and a vector space.  The points `((1, θ), v)` with `‖v‖ ≤ ρ` form a solid
torus.  Off its boundary there is a continuous map to the circle which is a step across the solid
torus and vanishes off a closed set near it. -/
theorem exists_circleStep {X E : Type*} [TopologicalSpace X] [T2Space X] [NormedAddCommGroup E]
    [ProperSpace E] {e : (Circle × Circle) × E → X} {O : Set ((Circle × Circle) × E)}
    (hO : IsOpen O) (hi : InjOn e O) (he : ∀ p ∈ O, map e (𝓝 p) = 𝓝 (e p)) {ρ : ℝ}
    (hρ : ρ < 2 * Real.pi)
    (hρO : ∀ (s : ℝ) (θ : Circle) (v : E), 2 * |s| ≤ ρ - ‖v‖ → ((Circle.exp s, θ), v) ∈ O) :
    ∃ q : X → UnitAddCircle, (∀ p ∈ O, q (e p) = circleStep (ρ - ‖p.2‖) (Complex.arg p.1.1)) ∧
      (∀ x, (∀ θ v, ‖v‖ = ρ → e ((1, θ), v) ≠ x) → ContinuousAt q x) ∧
      ∃ C, IsClosed C ∧ (∀ x ∉ C, q x = 0) ∧
        ∀ x ∈ C, ∃ s θ v, 2 * |s| ≤ ρ - ‖v‖ ∧ e ((Circle.exp s, θ), v) = x := by
  classical
  let c : (ℝ × Circle) × E → (Circle × Circle) × E := fun p => ((Circle.exp p.1.1, p.1.2), p.2)
  let B : Set ((Circle × Circle) × E) := c '' {p | 2 * |p.1.1| ≤ ρ - ‖p.2‖}
  have hBO : B ⊆ O := by
    rintro _ ⟨p, hp, rfl⟩
    exact hρO _ _ _ hp
  have hB : IsCompact B := by
    refine IsCompact.image ?_ (by fun_prop)
    refine (((isCompact_Icc (a := -ρ) (b := ρ)).prod isCompact_univ).prod
      (isCompact_closedBall (0 : E) ρ)).of_isClosed_subset
        (isClosed_le (by fun_prop) (by fun_prop)) fun p (hp : 2 * |p.1.1| ≤ ρ - ‖p.2‖) => ?_
    have h1 := abs_nonneg p.1.1
    have h2 := norm_nonneg p.2
    exact ⟨⟨abs_le.1 (by linarith), mem_univ _⟩, mem_closedBall_zero_iff.2 (by linarith)⟩
  have hBe : IsClosed (e '' B) := (hB.image_of_continuousOn fun p hp =>
    (show ContinuousAt e p from (he p (hBO hp)).le).continuousWithinAt).isClosed
  let q : X → UnitAddCircle := fun x => if h : ∃ p ∈ O, e p = x then
    circleStep (ρ - ‖h.choose.2‖) (Complex.arg h.choose.1.1) else 0
  have hq : ∀ p ∈ O, q (e p) = circleStep (ρ - ‖p.2‖) (Complex.arg p.1.1) := fun p hp => by
    have h : ∃ p' ∈ O, e p' = e p := ⟨p, hp, rfl⟩
    rw [show q (e p) = _ from dif_pos h, hi h.choose_spec.1 hp h.choose_spec.2]
  have hq0 : ∀ x ∉ e '' B, q x = 0 := fun x hx => by
    by_cases h : ∃ p ∈ O, e p = x
    · obtain ⟨p, hp, rfl⟩ := h
      refine (hq p hp).trans (circleStep_eq_zero (le_of_not_gt fun h => hx ?_))
      exact ⟨p, ⟨((Complex.arg p.1.1, p.1.2), p.2), h.le, by simp [c]⟩, rfl⟩
    · exact dif_neg h
  refine ⟨q, hq, fun x hx => ?_, e '' B, hBe, hq0, ?_⟩
  swap
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, _, _, hp, rfl⟩
  by_cases hxB : x ∈ e '' B
  · obtain ⟨_, ⟨⟨⟨s, θ⟩, v⟩, hp, rfl⟩, rfl⟩ := hxB
    replace hp : 2 * |s| ≤ ρ - ‖v‖ := hp
    have hpO := hρO s θ v hp
    have ha : 0 < ρ - ‖v‖ := by
      refine lt_of_le_of_ne ((by positivity : 0 ≤ 2 * |s|).trans hp) fun h => ?_
      rw [← h] at hp
      obtain rfl : s = 0 := abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg s))
      exact hx θ v (by linarith) (by simp [c])
    have hs : |s| < Real.pi := by linarith [norm_nonneg v]
    have harg : ContinuousAt (fun p : (Circle × Circle) × E => Complex.arg p.1.1)
        ((Circle.exp s, θ), v) := by
      refine (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩)).comp
        (f := fun p : (Circle × Circle) × E => (p.1.1 : ℂ)) (by fun_prop)
      · rw [Circle.arg_exp (by linarith [(abs_lt.1 hs).1]) (abs_lt.1 hs).2.le]
        exact (abs_lt.1 hs).2.ne
      · exact Circle.coe_ne_zero _
    change Tendsto q (𝓝 (e ((Circle.exp s, θ), v))) (𝓝 (q (e ((Circle.exp s, θ), v))))
    rw [← he _ hpO, tendsto_map'_iff, hq _ hpO]
    refine Tendsto.congr' (eventually_of_mem (hO.mem_nhds hpO) fun p hp => (hq p hp).symm) ?_
    have hr : ContinuousAt (fun p : (Circle × Circle) × E => ρ - ‖p.2‖) ((Circle.exp s, θ), v) := by
      fun_prop
    exact (AddCircle.continuous_mk' 1).continuousAt.comp ((continuousAt_const.max
      (hr.min (harg.add (hr.div_const 2)))).div hr ha.ne')
  · exact continuousAt_const.congr (eventually_of_mem (hBe.isOpen_compl.mem_nhds hxB)
      fun x hx => (hq0 x hx).symm)

variable {M : ClosedFour}

/-- The torus about the second circle of a handle. -/
def crossTorus (r : ℝ) (e : HandleModel → M.carrier) : Set M.carrier :=
  range fun p : Circle × Circle => thinCircle r (secondTube e) ((2 : ℝ) • turnVector p.1, p.2)

variable {e : HandleModel → M.carrier} (he : ∀ p ∈ wedge,
    IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e (p, 0))
  (hi : InjOn (fun p => e (p, 0)) wedge)
include he hi

/-- A handle is one to one and open near its circles. -/
theorem exists_isOpen_of_wedge : ∃ O, IsOpen O ∧ InjOn e O ∧ (∀ p ∈ O, map e (𝓝 p) = 𝓝 (e p)) ∧
      ∀ᶠ w : ℝ × EuclideanSpace ℝ (Fin 2) in 𝓝 0, ∀ θ, ((Circle.exp w.1, θ), w.2) ∈ O ∧
        ((θ, 1), w.2) ∈ O := by
  have hK : IsCompact (wedge ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isCompact_wedge.prod isCompact_singleton
  have hd : ∀ p ∈ wedge ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))),
      IsLocalDiffeomorphAt (((𝓡 1).prod (𝓡 1)).prod (𝓡 2)) (𝓡∂ 4) ∞ e p := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩
    obtain rfl : v = 0 := hv
    exact he p hp
  have hi : InjOn e (wedge ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rintro ⟨p, v⟩ ⟨hp, hv⟩ ⟨p', v'⟩ ⟨hp', hv'⟩ h
    obtain rfl : v = 0 := hv
    obtain rfl : v' = 0 := hv'
    exact congrArg (·, 0) (hi hp hp' h)
  obtain ⟨U, hU, hUi⟩ := hi.exists_mem_nhdsSet hK
    (fun p hp => (hd p hp).contMDiffAt.continuousAt) fun p hp => by
      obtain ⟨Φ, hΦ, h⟩ := hd p hp
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ, fun a ha b hb hab =>
        Φ.injOn ha hb ((h ha).symm.trans (hab.trans (h hb)))⟩
  have hm : ∀ᶠ p in 𝓝ˢ (wedge ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2)))),
      map e (𝓝 p) = 𝓝 (e p) := eventually_nhdsSet_iff_forall.2 fun p hp => by
    obtain ⟨Φ, hΦ, h⟩ := hd p hp
    filter_upwards [Φ.open_source.mem_nhds hΦ] with q hq
    exact IsLocalDiffeomorphAt.map_nhds_eq' ⟨Φ, hq, h⟩
  obtain ⟨O, hO, hKO, hOU⟩ := mem_nhdsSet_iff_exists.1 (inter_mem hU hm)
  refine ⟨O, hO, hUi.mono fun p hp => (hOU hp).1, fun p hp => (hOU hp).2, ?_⟩
  have h := isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ × EuclideanSpace ℝ (Fin 2))) (P := fun w θ =>
      ((Circle.exp w.1, θ), w.2) ∈ O ∧ ((θ, 1), w.2) ∈ O) (K := (univ : Set Circle)) fun θ _ => ?_
  · exact h.mono fun w hw θ => hw θ trivial
  · refine ((hO.preimage (f := fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × Circle =>
      ((Circle.exp z.1.1, z.2), z.1.2)) (by fun_prop)).eventually_mem ?_).and
      ((hO.preimage (f := fun z : (ℝ × EuclideanSpace ℝ (Fin 2)) × Circle => ((z.2, 1), z.1.2))
        (by fun_prop)).eventually_mem ?_)
    · exact hKO (show ((Circle.exp 0, θ), (0 : EuclideanSpace ℝ (Fin 2))) ∈ _ from
        ⟨Or.inl Circle.exp_zero, rfl⟩)
    · exact hKO (show ((θ, 1), (0 : EuclideanSpace ℝ (Fin 2))) ∈ _ from ⟨Or.inr rfl, rfl⟩)

end HandleCalculus.Gompf
