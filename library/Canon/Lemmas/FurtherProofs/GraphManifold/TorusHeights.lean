/-
Taut foliations of the product of the torus and the line.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LocalHeights
import Mathlib.Topology.Covering.AddCircle

/-!
# Heights on the torus

A function on the plane that commutes with an action of the lattice on the line gives heights on the
torus, and a family of such functions heights on the product of the torus and the line.

## Main definitions

* `collarHeights F`: the heights on the product of the torus and the line that come from the
  function `F` on the product of the plane and the line.

## Main results

* `isOpenEmbedding_of_strictMono`: a function that is strictly increasing in one coordinate may
  replace it.
* `IsFoliatedAt.map`: foliations go along local homeomorphisms that keep the heights.
* `sameOrder_collarHeights`, `isFoliatedAt_collarHeights`: the heights of a family of functions on
  the plane.
* `IsTorusFunction.isUpCurve`: closed curves on the torus that cross the leaves upwards.
-/

open Topology Set Real

noncomputable section

namespace FurtherProofs.GraphManifold

/-- A continuous function that is strictly increasing in the last coordinate may replace it. -/
theorem isOpenEmbedding_of_strictMono {A : Type*} [TopologicalSpace A] {F : A × ℝ → ℝ}
    (hF : Continuous F) (h : ∀ a, StrictMono fun t => F (a, t)) :
    IsOpenEmbedding fun p : A × ℝ => (p.1, F p) := by
  refine .of_continuous_injective_isOpenMap (by fun_prop) ?_ ?_
  · rintro ⟨a, s⟩ ⟨b, t⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((h a).injective e)
  · refine isOpenMap_iff_nhds_le.2 fun ⟨a, t⟩ U hU => ?_
    obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 (Filter.mem_map.1 hU)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hW
    have h1 : F (a, t - ε / 2) < F (a, t) := h a (by linarith)
    have h2 : F (a, t) < F (a, t + ε / 2) := h a (by linarith)
    have hc : ∀ s, Continuous fun q : A × ℝ => F (q.1, s) := fun s => by fun_prop
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hV,
      (hc _).continuousAt.eventually_lt continuousAt_snd h1,
      continuousAt_snd.eventually_lt (hc _).continuousAt h2] with q hq hq1 hq2
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc (f := fun s => F (q.1, s))
      (show t - ε / 2 ≤ t + ε / 2 by linarith) (by fun_prop) ⟨hq1.le, hq2.le⟩
    have hs2 : ((q.1, s) : A × ℝ) ∈ V ×ˢ W := ⟨hq, hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
    have h3 := hVW hs2
    rw [mem_preimage] at h3
    rwa [show ((q.1, F (q.1, s)) : A × ℝ) = q from Prod.ext rfl hs'] at h3

/-! ### Angles -/

/-- The angle of a point of the circle. -/
theorem exp_angleNear (u v : Circle) : Circle.exp (2 * π * angleNear u v) = v := by
  rw [angleNear, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_add, Circle.exp_arg, Circle.exp_arg,
    mul_div_cancel]

/-- Near a point of the line, the angles of the points of the circle differ from those of the line
by a constant number of turns. -/
theorem exists_angleNear_exp (t : ℝ) : ∃ n : ℤ, ∀ᶠ s in 𝓝 t,
    angleNear (Circle.exp (2 * π * t)) (Circle.exp (2 * π * s)) = s + n := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * t)))
  refine ⟨n, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t one_half_pos] with s hs
  rw [Real.ball_eq_Ioo] at hs
  rw [angleNear, hn, ← Circle.exp_sub, Circle.arg_exp (by nlinarith [hs.1, pi_pos])
    (by nlinarith [hs.2, pi_pos]), div_eq_iff two_pi_pos.ne']
  ring

/-- Near a point of the plane, the angles of the points of the torus differ from the coordinates in
the plane by a lattice point. -/
theorem exists_anglesNear_torusOfAngles (z : Fin 2 → ℝ) : ∃ n : Fin 2 → ℤ, ∀ᶠ w in 𝓝 z,
    anglesNear (torusOfAngles z) (torusOfAngles w) = w + fun i => (n i : ℝ) := by
  obtain ⟨m, hm⟩ := exists_angleNear_exp (z 0)
  obtain ⟨n, hn⟩ := exists_angleNear_exp (z 1)
  refine ⟨![m, n], ?_⟩
  filter_upwards [(continuous_apply 0).continuousAt.eventually hm,
    (continuous_apply 1).continuousAt.eventually hn] with w h0 h1
  ext i
  fin_cases i
  exacts [h0, h1]

/-- Every point of the torus has coordinates. -/
theorem torusOfAngles_anglesNear (x y : Circle × Circle) : torusOfAngles (anglesNear x y) = y :=
  Prod.ext (exp_angleNear _ _) (exp_angleNear _ _)

theorem surjective_torusOfAngles : Function.Surjective torusOfAngles :=
  fun x => ⟨_, torusOfAngles_anglesNear x x⟩

/-- The plane covers the torus. -/
theorem isLocalHomeomorph_torusOfAngles : IsLocalHomeomorph torusOfAngles := by
  have h : IsLocalHomeomorph fun t : ℝ => Circle.exp (2 * π * t) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.comp
      (Homeomorph.mulLeft₀ (2 * π) two_pi_pos.ne').isLocalHomeomorph
  refine .mk _ fun z => ?_
  obtain ⟨e, he, he'⟩ := h (z 0)
  obtain ⟨e₁, he₁, he₁'⟩ := h (z 1)
  refine ⟨Homeomorph.finTwoArrow.toOpenPartialHomeomorph.trans (e.prod e₁), ?_, fun w _ => ?_⟩
  · simp [he, he₁]
  · simp [torusOfAngles, ← he', ← he₁']

/-! ### Heights -/

/-- Foliations go along local homeomorphisms that keep the heights. -/
theorem IsFoliatedAt.map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {H : X → X → ℝ}
    {x : X} (h : IsFoliatedAt H x) (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    {H' : Y → Y → ℝ} (hH : ∀ᶠ y in 𝓝 x, SameOrder y (H' (e y) ∘ e) (H y)) :
    IsFoliatedAt H' (e x) := by
  obtain ⟨φ, hφ, hφH⟩ := h
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 hH
  refine ⟨e.symm.trans (φ.restrOpen U hUo), by simp [hx, hxU, hφ], fun y hy => ?_⟩
  obtain ⟨hy, hy'⟩ : y ∈ e.target ∧ e.symm y ∈ φ.source ∩ U := by simpa using hy
  have h1 := (hφH _ hy'.1).trans (hU _ hy'.2).symm
  rw [e.right_inv hy] at h1
  refine (SameOrder.comp (q := e.symm) (e.continuousAt_symm hy) h1).trans (.of_eventuallyEq ?_)
  filter_upwards [e.open_target.mem_nhds hy] with z hz
  exact congrArg (H' y) (e.right_inv hz)

/-- Coordinates of the product of the plane and the line, the last of which runs in the direction of
the vector `v`. -/
def directionHomeo (v : Fin 2 → ℝ) (hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0) :
    (Fin 2 → ℝ) × ℝ ≃ₜ ℂ × ℝ where
  toFun p := (⟨p.1 0 * v 1 - p.1 1 * v 0, p.2⟩,
    (p.1 0 * v 0 + p.1 1 * v 1) / (v 0 ^ 2 + v 1 ^ 2))
  invFun q := (![q.2 * v 0 + q.1.re * v 1 / (v 0 ^ 2 + v 1 ^ 2),
    q.2 * v 1 - q.1.re * v 0 / (v 0 ^ 2 + v 1 ^ 2)], q.1.im)
  left_inv p := by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  right_inv q := by
    refine Prod.ext (Complex.ext ?_ rfl) ?_
    · simp
      field_simp
      ring
    · simp
      field_simp
      ring
  continuous_toFun := by
    have h : Continuous fun p : (Fin 2 → ℝ) × ℝ => (p.1 0 * v 1 - p.1 1 * v 0, p.2) := by fun_prop
    exact .prodMk (Complex.equivRealProdCLM.symm.continuous.comp h) (by fun_prop)
  continuous_invFun := by
    refine .prodMk (continuous_pi fun i => ?_) (by fun_prop)
    fin_cases i
    · dsimp; fun_prop
    · dsimp; fun_prop

/-- A function on the product of the plane and the line that is strictly increasing in a direction
of the plane is the last coordinate of charts. -/
theorem isFoliatedAt_of_strictMono {F : (Fin 2 → ℝ) × ℝ → ℝ} (hF : Continuous F) {v : Fin 2 → ℝ}
    (h : ∀ z s, StrictMono fun r : ℝ => F (z + r • v, s)) (p : (Fin 2 → ℝ) × ℝ) :
    IsFoliatedAt (fun _ => F) p := by
  have hv : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h0 => by
    have h1 : v = 0 := by
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at h0
      ext i
      fin_cases i
      exacts [pow_eq_zero_iff two_ne_zero |>.1 h0.1, pow_eq_zero_iff two_ne_zero |>.1 h0.2]
    simpa [h1] using h 0 0 one_pos
  let e := directionHomeo v hv
  have he : ∀ c t, e.symm (c, t) = ((e.symm (c, 0)).1 + t • v, c.im) := fun c t => by
    refine Prod.ext (funext fun i => ?_) rfl
    fin_cases i <;> simp [e, directionHomeo] <;> ring
  have hE := isOpenEmbedding_of_strictMono (F := F ∘ e.symm) (hF.comp e.symm.continuous)
    fun c s t hst => by
      simp only [Function.comp_apply, he c s, he c t]
      exact h _ _ hst
  refine ⟨e.toOpenPartialHomeomorph.trans (hE.toOpenPartialHomeomorph _), by simp, fun y _ => ?_⟩
  convert SameOrder.refl y F using 2 with z
  simp

/-- The heights on the product of the torus and the line that come from the function `F` on the
product of the plane and the line. -/
def collarHeights (F : (Fin 2 → ℝ) × ℝ → ℝ) (p q : (Circle × Circle) × ℝ) : ℝ :=
  F (anglesNear p.1 q.1, q.2)

/-- On the product of the plane and the line the heights of `F` have the order of `F`. -/
theorem sameOrder_collarHeights {ρ : Lattice →* (ℝ ≃o ℝ)} {v : Fin 2 → ℤ}
    {F : (Fin 2 → ℝ) × ℝ → ℝ} {p : (Fin 2 → ℝ) × ℝ}
    (h : ∀ᶠ s in 𝓝 p.2, IsTorusFunction ρ v fun z => F (z, s)) :
    SameOrder p (collarHeights F (Prod.map torusOfAngles id p) ∘ Prod.map torusOfAngles id) F := by
  obtain ⟨n, hn⟩ := exists_anglesNear_torusOfAngles p.1
  refine .trans (.of_eventuallyEq ?_) (.of_strictMono (ρ (.ofAdd n)).strictMono p F)
  filter_upwards [continuous_fst.continuousAt.eventually hn,
    continuous_snd.continuousAt.eventually h] with q h1 h2
  exact (congrArg (fun z => F (z, q.2)) h1).trans (h2.map_add q.1 n)

/-- A family of functions on the plane that are increasing in one direction and commute with an
action of the lattice is the last coordinate of charts of the product of the torus and the line. -/
theorem isFoliatedAt_collarHeights {ρ : Lattice →* (ℝ ≃o ℝ)} {v : Fin 2 → ℤ}
    {F : (Fin 2 → ℝ) × ℝ → ℝ} (hF : Continuous F) {p : (Circle × Circle) × ℝ}
    (h : ∀ᶠ s in 𝓝 p.2, IsTorusFunction ρ v fun z => F (z, s)) :
    IsFoliatedAt (collarHeights F) p := by
  obtain ⟨x, r⟩ := p
  obtain ⟨z, rfl⟩ := surjective_torusOfAngles x
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h
  let c : ℝ → ℝ := fun s => max (r - ε / 2) (min s (r + ε / 2))
  have hc : ∀ᶠ s in 𝓝 r, c s = s := by
    filter_upwards [Ioo_mem_nhds (show r - ε / 2 < r by linarith) (show r < r + ε / 2 by linarith)]
      with s hs
    exact (congrArg _ (min_eq_left hs.2.le)).trans (max_eq_right hs.1.le)
  have hc' : ∀ s, dist (c s) r < ε := fun s => by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_left (r - ε / 2) (min s (r + ε / 2))]
    · linarith [max_le (show r - ε / 2 ≤ r + ε / 2 by linarith) (min_le_right s (r + ε / 2))]
  obtain ⟨e, he, he'⟩ := isLocalHomeomorph_torusOfAngles z
  have h1 := isFoliatedAt_of_strictMono (F := fun q => F (q.1, c q.2)) (by fun_prop)
    (fun z s => (hball (hc' s)).strictMono z) (z, r)
  have h2 := h1.map (e.prod (.refl ℝ)) (by simp [he]) (H' := collarHeights F) ?_
  · simpa [← he'] using h2
  · have h3 : ∀ᶠ q in 𝓝 (z, r), (∀ᶠ s in 𝓝 q.2, IsTorusFunction ρ v fun z => F (z, s)) ∧
        ∀ᶠ s in 𝓝 q.2, c s = s :=
      (continuousAt_snd (p := (z, r))).eventually (h.eventually_nhds.and hc.eventually_nhds)
    filter_upwards [h3] with q hq
    have h4 := sameOrder_collarHeights hq.1
    rw [he'] at h4
    refine h4.trans (.of_eventuallyEq ?_)
    filter_upwards [continuous_snd.continuousAt.eventually hq.2] with q' h5
    rw [h5]

/-! ### Closed curves -/

/-- The leaves through the points of a closed curve that crosses the leaves upwards meet it. -/
theorem IsUpCurve.isTautAt {X : Type*} [TopologicalSpace X] {H : X → X → ℝ} {γ : ℝ → X}
    (h : IsUpCurve H γ) {E : Set X} (hE : Disjoint (range γ) E) (t : ℝ) : IsTautAt H E (γ t) := by
  refine ⟨{γ t}, γ, ⟨isPreconnected_singleton, fun x hx => ?_⟩, h, rfl, ⟨t, rfl⟩,
    hE.mono_left (singleton_subset_iff.2 (mem_range_self t)), hE⟩
  rw [mem_singleton_iff.1 hx, nhdsWithin_singleton]
  exact Filter.eventually_pure.2 rfl

/-- The line through the point `z` in the direction of the lattice point `v` is a closed curve on
the torus. -/
theorem periodic_torusOfAngles (z : Fin 2 → ℝ) (v : Fin 2 → ℤ) :
    Function.Periodic (fun t : ℝ => torusOfAngles (z + t • fun i => (v i : ℝ))) 1 := fun t => by
  simp only [torusOfAngles, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨v 0, by ring⟩) (Circle.exp_eq_exp.2 ⟨v 1, by ring⟩)

/-- The heights of a function on the plane increase along closed curves on the torus. -/
theorem IsTorusFunction.isUpCurve {ρ : Lattice →* (ℝ ≃o ℝ)} {v : Fin 2 → ℤ}
    {f : (Fin 2 → ℝ) → ℝ} (hf : IsTorusFunction ρ v f) (z : Fin 2 → ℝ) :
    IsUpCurve (torusHeights f) fun t => torusOfAngles (z + t • fun i => (v i : ℝ)) where
  continuous := isLocalHomeomorph_torusOfAngles.continuous.comp (by fun_prop)
  periodic := periodic_torusOfAngles z v
  sameOrder t := by
    have h1 := (sameOrder_collarHeights (F := fun q => f q.1)
      (p := (z + t • fun i => (v i : ℝ), 0)) (.of_forall fun _ => hf)).comp
      (q := fun t : ℝ => (z + t • fun i => (v i : ℝ), (0 : ℝ))) (x := t) (by fun_prop)
    exact h1.trans (.of_strictMono (hf.strictMono z) t id)

end FurtherProofs.GraphManifold
