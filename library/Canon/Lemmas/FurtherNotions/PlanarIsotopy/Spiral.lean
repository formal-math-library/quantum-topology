/-
Twists of the plane.
-/
import Canon.Lemmas.Analysis.SoftMin
import Canon.Lemmas.IsotopyExtension.Ambient
import Canon.Lemmas.PlanarDomain.Diffeo.Isotopy
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Drawing
import Canon.Lemmas.ShortProofs.TuraevViro.TwistArcs.PlaneTwist
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Twists of the plane

A twist about a point turns the circles about this point by an angle that depends on the radius. It
carries rays to spirals, whose extrema are nondegenerate.

## Main definitions

* `FurtherNotions.PlanarIsotopy.twistAngle`: the angle of a twist.
* `FurtherNotions.PlanarIsotopy.spiral`: the image of a ray under a twist.
* `FurtherNotions.PlanarIsotopy.markAngle`: the angle of a ray.

## Main results

* `FurtherNotions.PlanarIsotopy.isRegularAt_of_map_nhds`: a point at which the height moves is
  regular.
* `FurtherNotions.PlanarIsotopy.isMinAt_of_map_nhds`, `FurtherNotions.PlanarIsotopy.isMaxAt_of_map_nhds`:
  points at which the velocity is horizontal and the acceleration is not.
* `FurtherNotions.PlanarIsotopy.exists_planeTwist`, `FurtherNotions.PlanarIsotopy.exists_twist`: the twist
  is a diffeomorphism, which carries rays to spirals.
-/

open Set Filter Topology ShortProofs.TuraevViroExtended
open scoped ContDiff

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Sets that are locally the image of a curve

A subset `S` of the plane is parametrised near the point `c u` by the smooth curve `c` when the
neighbourhoods of `c u` in `S` are the images of the neighbourhoods of `u`. The velocity and the
acceleration of the curve then tell whether the point is a regular point, a nondegenerate minimum
or a nondegenerate maximum of the height on `S`. -/

section LocalCurve

/-- Near a point where the derivative of `φ` does not vanish, every smooth function is a smooth
function of `φ`. -/
theorem exists_comp_eventuallyEq {φ f : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hf : ContDiff ℝ ∞ f)
    {u : ℝ} (hd : deriv φ u ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ t in 𝓝 u, g (φ t) = f t := by
  obtain ⟨ε, hε, V, hV, ρ, hρ, hinv⟩ :=
    IsotopyExtension.exists_local_inverse_of_deriv_ne_zero hφ hd
  have hmem : φ u ∈ V := (hinv u (by simpa using hε)).1
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV _ hmem
  let χ : ContDiffBump (φ u) := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
  refine ⟨fun y => χ y * f (ρ y), contDiff_iff_contDiffAt.2 fun y => ?_, ?_⟩
  · by_cases hy : y ∈ V
    · exact χ.contDiff.contDiffAt.mul
        (hf.contDiffAt.comp y (hρ.contDiffAt (hV.mem_nhds hy)))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      have hfar : y ∉ Metric.closedBall (φ u) (δ / 2) := fun h =>
        hy (hball ((Metric.closedBall_subset_ball (half_lt_self hδ)) h))
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hfar] with z hz
      rw [χ.zero_of_le_dist (not_le.1 fun h => hz h).le, zero_mul]
  · have h1 : ∀ᶠ t in 𝓝 u, |t - u| < ε := by
      filter_upwards [Metric.ball_mem_nhds u hε] with t ht
      simpa [Real.dist_eq] using ht
    have h2 : ∀ᶠ t in 𝓝 u, φ t ∈ Metric.closedBall (φ u) (δ / 3) :=
      hφ.continuous.continuousAt (Metric.closedBall_mem_nhds _ (by positivity))
    filter_upwards [h1, h2] with t ht ht'
    rw [χ.one_of_mem_closedBall ht', one_mul, (hinv t ht).2]

/-- If the coordinate `φ` moves along the curve `c`, then `S` is near `c u` the set where the
other coordinate `f` is a smooth function of `φ`. -/
theorem exists_graph_of_map_nhds {S : Set ℂ} {c : ℝ → ℂ} {u : ℝ}
    (hS : map c (𝓝 u) = 𝓝[S] (c u)) {φ f : ℂ → ℝ} (hφ : ContDiff ℝ ∞ (φ ∘ c))
    (hf : ContDiff ℝ ∞ (f ∘ c)) (hφc : Continuous φ) (hinj : ∀ z w, φ z = φ w → f z = f w → z = w)
    (hd : deriv (φ ∘ c) u ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ᶠ t in 𝓝 u, g (φ (c t)) = f (c t)) ∧
      ∀ᶠ w in 𝓝 (c u), w ∈ S ↔ f w = g (φ w) := by
  obtain ⟨g, hg, hgc⟩ := exists_comp_eventuallyEq hφ hf hd
  refine ⟨g, hg, hgc, ?_⟩
  have h1 : ∀ᶠ w in 𝓝[S] (c u), f w = g (φ w) := by
    rw [← hS, eventually_map]
    exact hgc.mono fun t ht => ht.symm
  have h2 : ∀ᶠ t in 𝓝 u, c t ∈ S := by
    rw [← eventually_map (m := c) (P := fun w => w ∈ S), hS]
    exact eventually_mem_nhdsWithin
  have h3 : map (φ ∘ c) (𝓝 u) = 𝓝 (φ (c u)) :=
    HasStrictDerivAt.map_nhds_eq (hφ.contDiffAt.hasStrictDerivAt (by simp)) hd
  have h4 : ∀ᶠ y in 𝓝 (φ (c u)), ∃ t, φ (c t) = y ∧ g y = f (c t) ∧ c t ∈ S := by
    rw [← h3, eventually_map]
    filter_upwards [hgc, h2] with t ht ht'
    exact ⟨t, rfl, ht, ht'⟩
  filter_upwards [eventually_nhdsWithin_iff.1 h1, hφc.continuousAt.eventually h4] with w hw hw'
  refine ⟨hw, fun hwg => ?_⟩
  obtain ⟨t, ht, htg, htS⟩ := hw'
  rwa [hinj w (c t) ht.symm (hwg.trans htg)]

/-- **Regular points.** A point at which the height moves along a local parametrisation is
regular. -/
theorem isRegularAt_of_map_nhds {S : Set ℂ} {c : ℝ → ℂ} {u : ℝ} (hc : ContDiff ℝ ∞ c)
    (hS : map c (𝓝 u) = 𝓝[S] (c u)) (hd : (deriv c u).im ≠ 0) : IsRegularAt S (c u) := by
  have hre : ContDiff ℝ ∞ (Complex.re ∘ c) := Complex.reCLM.contDiff.comp hc
  have him : ContDiff ℝ ∞ (Complex.im ∘ c) := Complex.imCLM.contDiff.comp hc
  have h : deriv (Complex.im ∘ c) u = (deriv c u).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hc.differentiable (by simp) u).hasDerivAt).deriv
  obtain ⟨g, hg, -, hgS⟩ := exists_graph_of_map_nhds hS him hre Complex.continuous_im
    (fun z w h1 h2 => Complex.ext h2 h1) (h ▸ hd)
  exact ⟨g, hg, hgS⟩

/-- Where the velocity of a local parametrisation is horizontal, the set is the graph of a smooth
function of the real part, whose second derivative has the sign of the acceleration. -/
theorem exists_graph_of_horizontal {S : Set ℂ} {c : ℝ → ℂ} {u : ℝ} (hc : ContDiff ℝ ∞ c)
    (hS : map c (𝓝 u) = 𝓝[S] (c u)) (hre : (deriv c u).re ≠ 0) (him : (deriv c u).im = 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ deriv g (c u).re = 0 ∧
      deriv (deriv g) (c u).re * (deriv c u).re ^ 2 = (deriv (deriv c) u).im ∧
      ∀ᶠ w in 𝓝 (c u), w ∈ S ↔ w.im = g w.re := by
  have hx : ContDiff ℝ ∞ (Complex.re ∘ c) := Complex.reCLM.contDiff.comp hc
  have hy : ContDiff ℝ ∞ (Complex.im ∘ c) := Complex.imCLM.contDiff.comp hc
  have hc' : ContDiff ℝ ∞ (deriv c) := (contDiff_infty_iff_deriv.1 hc).2
  have dx : ∀ t, HasDerivAt (Complex.re ∘ c) (deriv c t).re t := fun t =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt
  have dy : ∀ t, HasDerivAt (Complex.im ∘ c) (deriv c t).im t := fun t =>
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hc.differentiable (by simp) t).hasDerivAt
  have ddx : HasDerivAt (fun t => (deriv c t).re) (deriv (deriv c) u).re u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hc'.differentiable (by simp) u).hasDerivAt
  have ddy : HasDerivAt (fun t => (deriv c t).im) (deriv (deriv c) u).im u :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hc'.differentiable (by simp) u).hasDerivAt
  obtain ⟨g, hg, hgc, hgS⟩ := exists_graph_of_map_nhds hS hx hy Complex.continuous_re
    (fun z w h1 h2 => Complex.ext h1 h2) ((dx u).deriv ▸ hre)
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have dg : ∀ x, HasDerivAt g (deriv g x) x := fun x => (hg.differentiable (by simp) x).hasDerivAt
  have ddg : ∀ x, HasDerivAt (deriv g) (deriv (deriv g) x) x := fun x =>
    (hg'.differentiable (by simp) x).hasDerivAt
  have e1 : ∀ᶠ t in 𝓝 u, deriv g (c t).re * (deriv c t).re = (deriv c t).im := by
    filter_upwards [eventually_eventually_nhds.2 hgc] with t ht
    exact (((dg _).comp t (dx t)).congr_of_eventuallyEq
      (ht.mono fun r hr => hr.symm)).unique (dy t)
  have e0 : deriv g (c u).re = 0 := by
    have h := e1.self_of_nhds
    rw [him] at h
    exact (mul_eq_zero.1 h).resolve_right hre
  refine ⟨g, hg, e0, ?_, hgS⟩
  have h := (((ddg _).comp u (dx u)).mul ddx).congr_of_eventuallyEq
    (e1.mono fun r hr => hr.symm)
  have h2 := h.unique ddy
  simp only [Function.comp_apply, e0, zero_mul, add_zero] at h2
  rw [← h2]
  ring

/-- **Minima.** A point at which the velocity of a local parametrisation is horizontal and the
acceleration points upwards is a nondegenerate minimum. -/
theorem isMinAt_of_map_nhds {S : Set ℂ} {c : ℝ → ℂ} {u : ℝ} (hc : ContDiff ℝ ∞ c)
    (hS : map c (𝓝 u) = 𝓝[S] (c u)) (hre : (deriv c u).re ≠ 0) (him : (deriv c u).im = 0)
    (h : 0 < (deriv (deriv c) u).im) : IsMinAt S (c u) := by
  obtain ⟨g, hg, h0, h2, hgS⟩ := exists_graph_of_horizontal hc hS hre him
  exact ⟨g, hg, h0, pos_of_mul_pos_left (h2 ▸ h) (sq_nonneg _), hgS⟩

/-- **Maxima.** A point at which the velocity of a local parametrisation is horizontal and the
acceleration points downwards is a nondegenerate maximum. -/
theorem isMaxAt_of_map_nhds {S : Set ℂ} {c : ℝ → ℂ} {u : ℝ} (hc : ContDiff ℝ ∞ c)
    (hS : map c (𝓝 u) = 𝓝[S] (c u)) (hre : (deriv c u).re ≠ 0) (him : (deriv c u).im = 0)
    (h : (deriv (deriv c) u).im < 0) : IsMaxAt S (c u) := by
  obtain ⟨g, hg, h0, h2, hgS⟩ := exists_graph_of_horizontal hc hS hre him
  exact ⟨g, hg, h0, neg_of_mul_neg_left (h2 ▸ h) (sq_nonneg _), hgS⟩

/-- Let `S` be near a point a union of finitely many curves which have the same parameter `r` at
every point. Where only one of them passes, it parametrises `S`. -/
theorem map_nhds_eq_of_family {J : Type*} [Finite J] {S : Set ℂ} {γ : J → ℝ → ℂ} {r : ℂ → ℝ}
    (hγ : ∀ j, Continuous (γ j)) (hrγ : ∀ j u, r (γ j u) = u) {j : J} {u : ℝ}
    (hr : ContinuousAt r (γ j u)) (hne : ∀ i, γ i u = γ j u → i = j)
    (hS : ∀ᶠ w in 𝓝 (γ j u), w ∈ S ↔ ∃ i t, γ i t = w) :
    map (γ j) (𝓝 u) = 𝓝[S] (γ j u) := by
  refine le_antisymm ?_ fun V hV => ?_
  · have h1 : ∀ᶠ t in 𝓝 u, γ j t ∈ S :=
      ((hγ j).continuousAt.eventually hS).mono fun t ht => ht.2 ⟨j, t, rfl⟩
    exact le_inf (hγ j).continuousAt (le_principal_iff.2 h1)
  · have h1 : ∀ᶠ w in 𝓝 (γ j u), ∀ i, γ i (r w) = w → i = j := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i = j
      · exact Eventually.of_forall fun _ _ => hi
      · have h2 : ContinuousAt (fun w => γ i (r w) - w) (γ j u) :=
          ((hγ i).continuousAt.comp hr).sub continuousAt_id
        have h3 : γ i (r (γ j u)) - γ j u ≠ 0 := by
          rw [hrγ]
          exact sub_ne_zero.2 fun h => hi (hne i h)
        filter_upwards [h2.eventually_ne h3] with w hw hw'
        exact absurd (sub_eq_zero.2 hw') hw
    have h4 : ∀ᶠ w in 𝓝 (γ j u), γ j (r w) ∈ V := by
      have h5 : Tendsto r (𝓝 (γ j u)) (𝓝 u) := by simpa only [ContinuousAt, hrγ] using hr
      exact h5.eventually hV
    refine mem_nhdsWithin_iff_eventually.2 ?_
    filter_upwards [hS, h1, h4] with w hw hw1 hw4 hwS
    obtain ⟨i, t, rfl⟩ := hw.1 hwS
    have hij : i = j := hw1 i (by rw [hrγ])
    rwa [hrγ, ← hij] at hw4

/-- Let `S` be, to the left of `z`, a union of finitely many disjoint curves which have the same
parameter `r` at every point. The points on the left of `z` are counted curve by curve. -/
theorem leftCount_eq_sum {J : Type*} [Fintype J] {S : Set ℂ} {γ : J → ℝ → ℂ} {r : ℂ → ℝ}
    (hrγ : ∀ j u, r (γ j u) = u) (hne : ∀ i j u, γ i u = γ j u → i = j) {z : ℂ}
    (hS : ∀ w : ℂ, w.im = z.im → w.re < z.re → (w ∈ S ↔ ∃ j u, γ j u = w))
    (hfin : ∀ j, {u | (γ j u).im = z.im ∧ (γ j u).re < z.re}.Finite) :
    leftCount S z = ∑ j, {u | (γ j u).im = z.im ∧ (γ j u).re < z.re}.ncard := by
  have hinj : ∀ j, Function.Injective (γ j) := fun j a b h => by
    rw [← hrγ j a, h, hrγ]
  have h1 : {w ∈ S | w.im = z.im ∧ w.re < z.re} =
      ⋃ j, γ j '' {u | (γ j u).im = z.im ∧ (γ j u).re < z.re} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, mem_image]
    constructor
    · rintro ⟨hw, him, hre⟩
      obtain ⟨j, u, rfl⟩ := (hS w him hre).1 hw
      exact ⟨j, u, ⟨him, hre⟩, rfl⟩
    · rintro ⟨j, u, ⟨him, hre⟩, rfl⟩
      exact ⟨(hS _ him hre).2 ⟨j, u, rfl⟩, him, hre⟩
  rw [leftCount, h1, ncard_iUnion_of_finite (fun j => (hfin j).image _), finsum_eq_sum_of_fintype]
  · exact Finset.sum_congr rfl fun j _ => ncard_image_of_injective _ (hinj j)
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro - ⟨a, -, rfl⟩ ⟨b, -, hb⟩
    have hab : b = a := by rw [← hrγ j b, hb, hrγ]
    exact hij (hne i j a (hab ▸ hb.symm))

end LocalCurve

/-! ### The angle of a twist

A twist of the plane turns the circle of radius `exp u` about its centre by an angle which grows
from `0` outside to a given total angle inside. Between its two ends, which are rounded, the angle
is a linear function of `u` of slope `-1`, so that a twisted ray is a logarithmic spiral there. -/

section TwistAngle

/-- The angle of a twist with total angle `Ψ` at the distance `exp u` from the centre: it is `0`
where `l + ε ≤ u`, the total angle where `u ≤ l - Ψ - ε`, and `l - u` between the rounded ends. -/
def twistAngle (Ψ ε l u : ℝ) : ℝ :=
  ε * Real.softRamp ((l - u) / ε) - ε * Real.softRamp ((l - u - Ψ) / ε)

variable {Ψ ε l u : ℝ}

/-- The angle of a twist is smooth. -/
theorem contDiff_twistAngle (Ψ ε l : ℝ) : ContDiff ℝ ∞ (twistAngle Ψ ε l) :=
  (contDiff_const.mul (Real.contDiff_softRamp.comp
    ((contDiff_const.sub contDiff_id).div_const _))).sub
  (contDiff_const.mul (Real.contDiff_softRamp.comp
    (((contDiff_const.sub contDiff_id).sub contDiff_const).div_const _)))

/-- A twist does not move the points far from its centre. -/
theorem twistAngle_of_ge (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (h : l + ε ≤ u) : twistAngle Ψ ε l u = 0 := by
  rw [twistAngle, Real.softRamp_of_le (by rw [div_le_iff₀ hε]; linarith),
    Real.softRamp_of_le (by rw [div_le_iff₀ hε]; linarith)]
  ring

/-- Near its centre a twist is the rotation by the total angle. -/
theorem twistAngle_of_le (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (h : u ≤ l - Ψ - ε) :
    twistAngle Ψ ε l u = Ψ := by
  rw [twistAngle, Real.softRamp_of_ge (by rw [le_div_iff₀ hε]; linarith),
    Real.softRamp_of_ge (by rw [le_div_iff₀ hε]; linarith)]
  field_simp
  ring

/-- Between the rounded ends the angle is linear of slope `-1`. -/
theorem twistAngle_of_mem (hε : 0 < ε) (h : l - Ψ + ε ≤ u) (h' : u ≤ l - ε) :
    twistAngle Ψ ε l u = l - u := by
  rw [twistAngle, Real.softRamp_of_ge (by rw [le_div_iff₀ hε]; linarith),
    Real.softRamp_of_le (by rw [div_le_iff₀ hε]; linarith)]
  field_simp
  ring

/-- The slope of the angle of a twist lies between `-1` and `0`, and is `-1` between the rounded
ends. -/
theorem exists_hasDerivAt_twistAngle (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l u : ℝ) :
    ∃ c ∈ Icc (0 : ℝ) 1, HasDerivAt (twistAngle Ψ ε l) (-c) u ∧
      (l - Ψ + ε ≤ u → u ≤ l - ε → c = 1) := by
  refine ⟨Real.softStep ((l - u) / ε) - Real.softStep ((l - u - Ψ) / ε), ⟨?_, ?_⟩, ?_,
    fun h h' => ?_⟩
  · have h : (l - u - Ψ) / ε ≤ (l - u) / ε :=
      div_le_div_of_nonneg_right (sub_le_self _ hΨ) hε.le
    exact sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))
  · have h1 : Real.softStep ((l - u) / ε) ≤ 1 := Real.smoothTransition.le_one _
    have h2 := Real.softStep_nonneg ((l - u - Ψ) / ε)
    linarith
  · have h1 : HasDerivAt (fun u => (l - u) / ε) (-1 / ε) u :=
      ((hasDerivAt_id u).const_sub l).div_const ε
    have h2 : HasDerivAt (fun u => (l - u - Ψ) / ε) (-1 / ε) u :=
      (((hasDerivAt_id u).const_sub l).sub_const Ψ).div_const ε
    have h3 := (((Real.hasDerivAt_softRamp _).comp u h1).const_mul ε).sub
      (((Real.hasDerivAt_softRamp _).comp u h2).const_mul ε)
    refine h3.congr_deriv ?_
    field_simp
    ring
  · rw [Real.softStep_of_ge (by rw [le_div_iff₀ hε]; linarith),
      Real.softStep_of_le (by rw [div_le_iff₀ hε]; linarith), sub_zero]

/-- The angle of a twist decreases with the distance. -/
theorem antitone_twistAngle (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l : ℝ) : Antitone (twistAngle Ψ ε l) :=
  antitone_of_deriv_nonpos ((contDiff_twistAngle Ψ ε l).differentiable (by simp)) fun u => by
    obtain ⟨c, hc, h, -⟩ := exists_hasDerivAt_twistAngle hε hΨ l u
    rw [h.deriv]
    exact neg_nonpos.2 hc.1

/-- The angle of a twist lies between `0` and the total angle. -/
theorem twistAngle_mem (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l u : ℝ) :
    twistAngle Ψ ε l u ∈ Icc 0 Ψ :=
  ⟨(twistAngle_of_ge hε hΨ (le_max_right u (l + ε))).symm.trans_le
      (antitone_twistAngle hε hΨ l (le_max_left _ _)),
    (antitone_twistAngle hε hΨ l (min_le_left _ _)).trans_eq
      (twistAngle_of_le hε hΨ (min_le_right u (l - Ψ - ε)))⟩

end TwistAngle

/-! ### Twisted rays

A twist of the plane about the origin carries the ray of angle `θ` to the curve `spiral α θ`, where
`α` is the angle of the twist. The height moves along this curve except at the points of the
diagonal `re = im`: it increases to the left of the diagonal and decreases to the right of it. -/

section Spiral

/-- The point at distance `exp u` from the origin on the image of the ray of angle `θ` under the
twist with angle `α`. -/
def spiral (α : ℝ → ℝ) (θ u : ℝ) : ℂ :=
  Complex.exp (u + (θ + α u : ℝ) * Complex.I)

variable {α : ℝ → ℝ} {θ u c : ℝ}

/-- The horizontal coordinate on a twisted ray. -/
theorem spiral_re (α : ℝ → ℝ) (θ u : ℝ) :
    (spiral α θ u).re = Real.exp u * Real.cos (θ + α u) := by
  simp [spiral, Complex.exp_re]

/-- The height on a twisted ray. -/
theorem spiral_im (α : ℝ → ℝ) (θ u : ℝ) :
    (spiral α θ u).im = Real.exp u * Real.sin (θ + α u) := by
  simp [spiral, Complex.exp_im]

/-- A twisted ray is smooth. -/
theorem contDiff_spiral (hα : ContDiff ℝ ∞ α) (θ : ℝ) : ContDiff ℝ ∞ (spiral α θ) :=
  Complex.contDiff_exp.comp (Complex.ofRealCLM.contDiff.add
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add hα)).mul contDiff_const))

/-- The velocity along a twisted ray. -/
theorem hasDerivAt_spiral (hα : HasDerivAt α (-c) u) (θ : ℝ) :
    HasDerivAt (spiral α θ) ((1 - c * Complex.I) * spiral α θ u) u := by
  have h1 : HasDerivAt (fun u : ℝ => ((θ + α u : ℝ) : ℂ)) ((-c : ℝ) : ℂ) u :=
    (hα.const_add θ).ofReal_comp
  have h2 := ((Complex.ofRealCLM.hasDerivAt (x := u)).add (h1.mul_const Complex.I)).cexp
  refine h2.congr_deriv ?_
  simp only [Pi.add_apply, Complex.ofRealCLM_apply, spiral, Complex.ofReal_neg, Complex.ofReal_one]
  ring

/-- The slope of the height along a twisted ray. -/
theorem hasDerivAt_spiral_im (hα : HasDerivAt α (-c) u) (θ : ℝ) :
    HasDerivAt (fun u => (spiral α θ u).im) ((spiral α θ u).im - c * (spiral α θ u).re) u := by
  have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_spiral hα θ)
  refine h.congr_deriv ?_
  simp
  ring

/-- Between the angles `π / 4` and `5 π / 4` the sine is larger than the cosine. -/
theorem cos_lt_sin {φ : ℝ} (h : Real.pi / 4 < φ) (h' : φ < 5 * Real.pi / 4) :
    Real.cos φ < Real.sin φ := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi (x := φ - Real.pi / 4) (by linarith) (by linarith)
  rw [Real.sin_sub, Real.cos_pi_div_four, Real.sin_pi_div_four, ← sub_mul] at h1
  exact sub_pos.1 (pos_of_mul_pos_left h1 (by positivity))

/-- Between the angles `5 π / 4` and `9 π / 4` the cosine is larger than the sine. -/
theorem sin_lt_cos {φ : ℝ} (h : 5 * Real.pi / 4 < φ) (h' : φ < 9 * Real.pi / 4) :
    Real.sin φ < Real.cos φ := by
  have h1 := cos_lt_sin (φ := φ - Real.pi) (by linarith) (by linarith)
  rw [Real.cos_sub_pi, Real.sin_sub_pi] at h1
  linarith

section Slope

variable {Ψ ε l : ℝ}

/-- The height increases along a twisted ray to the left of the diagonal. At the rounded ends of
the angle this is only said above the centre. -/
theorem deriv_spiral_im_pos (hε : 0 < ε) (hΨ : 0 ≤ Ψ)
    (hD : (spiral (twistAngle Ψ ε l) θ u).re < (spiral (twistAngle Ψ ε l) θ u).im)
    (h : (l - Ψ + ε ≤ u ∧ u ≤ l - ε) ∨ 0 < (spiral (twistAngle Ψ ε l) θ u).im) :
    0 < deriv (fun u => (spiral (twistAngle Ψ ε l) θ u).im) u := by
  obtain ⟨c, ⟨hc0, hc1⟩, hc, hmid⟩ := exists_hasDerivAt_twistAngle hε hΨ l u
  rw [(hasDerivAt_spiral_im hc θ).deriv]
  rcases h with ⟨h1, h2⟩ | h
  · rw [hmid h1 h2]
    linarith
  · rcases hc1.eq_or_lt with rfl | hc1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 hc1) h, mul_nonneg hc0 (sub_pos.2 hD).le]

/-- The height decreases along a twisted ray to the right of the diagonal. At the rounded ends of
the angle this is only said below the centre. -/
theorem deriv_spiral_im_neg (hε : 0 < ε) (hΨ : 0 ≤ Ψ)
    (hD : (spiral (twistAngle Ψ ε l) θ u).im < (spiral (twistAngle Ψ ε l) θ u).re)
    (h : (l - Ψ + ε ≤ u ∧ u ≤ l - ε) ∨ (spiral (twistAngle Ψ ε l) θ u).im < 0) :
    deriv (fun u => (spiral (twistAngle Ψ ε l) θ u).im) u < 0 := by
  obtain ⟨c, ⟨hc0, hc1⟩, hc, hmid⟩ := exists_hasDerivAt_twistAngle hε hΨ l u
  rw [(hasDerivAt_spiral_im hc θ).deriv]
  rcases h with ⟨h1, h2⟩ | h
  · rw [hmid h1 h2]
    linarith
  · rcases hc1.eq_or_lt with rfl | hc1
    · linarith
    · nlinarith [mul_pos (sub_pos.2 hc1) (neg_pos.2 h), mul_nonneg hc0 (sub_pos.2 hD).le]

end Slope

/-- The linear map of the plane which multiplies the horizontal coordinate by `σ`. -/
def stretch (σ : ℝ) : ℂ →L[ℝ] ℂ :=
  (σ • Complex.reCLM).smulRight (1 : ℂ) + Complex.imCLM.smulRight Complex.I

/-- The horizontal coordinate of a stretched point is multiplied by `σ`. -/
@[simp]
theorem stretch_re (σ : ℝ) (z : ℂ) : (stretch σ z).re = σ * z.re := by
  simp [stretch]

/-- The vertical coordinate of a stretched point stays the same. -/
@[simp]
theorem stretch_im (σ : ℝ) (z : ℂ) : (stretch σ z).im = z.im := by
  simp [stretch]

/-- A ray from `p` after a twist about `p`; for `σ = -1` the picture is reflected in the vertical
line through `p`. -/
def twistedRay (p : ℂ) (σ Ψ ε l θ u : ℝ) : ℂ :=
  p + stretch σ (spiral (twistAngle Ψ ε l) θ u)

section Events

variable {S : Set ℂ} {p : ℂ} {σ Ψ ε l : ℝ}

/-- A twisted ray is smooth. -/
theorem contDiff_twistedRay (p : ℂ) (σ Ψ ε l θ : ℝ) :
    ContDiff ℝ ∞ (twistedRay p σ Ψ ε l θ) :=
  contDiff_const.add ((stretch σ).contDiff.comp (contDiff_spiral (contDiff_twistAngle Ψ ε l) θ))

/-- The velocity along a twisted ray. -/
theorem deriv_twistedRay (p : ℂ) (σ Ψ ε l θ u : ℝ) :
    deriv (twistedRay p σ Ψ ε l θ) u =
      stretch σ (deriv (spiral (twistAngle Ψ ε l) θ) u) := by
  have h := (contDiff_spiral (contDiff_twistAngle Ψ ε l) θ).differentiable (by simp) u
  exact (((stretch σ).hasFDerivAt.comp_hasDerivAt u h.hasDerivAt).const_add p).deriv

/-- A set is regular at the points where the height moves along a twisted ray that parametrises
it. -/
theorem isRegularAt_twistedRay
    (hS : map (twistedRay p σ Ψ ε l θ) (𝓝 u) = 𝓝[S] (twistedRay p σ Ψ ε l θ u))
    (hd : deriv (fun u => (spiral (twistAngle Ψ ε l) θ u).im) u ≠ 0) :
    IsRegularAt S (twistedRay p σ Ψ ε l θ u) := by
  refine isRegularAt_of_map_nhds (contDiff_twistedRay p σ Ψ ε l θ) hS ?_
  have h : deriv (fun u => (spiral (twistAngle Ψ ε l) θ u).im) u =
      (deriv (spiral (twistAngle Ψ ε l) θ) u).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u
      ((contDiff_spiral (contDiff_twistAngle Ψ ε l) θ).differentiable (by simp) u).hasDerivAt).deriv
  rwa [deriv_twistedRay, stretch_im, ← h]

/-- Velocity and acceleration along a twisted ray where it crosses the diagonal between the rounded
ends of the angle. -/
theorem deriv_twistedRay_of_re_eq_im (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (hu : l - Ψ + ε < u)
    (hu' : u < l - ε)
    (hD : (spiral (twistAngle Ψ ε l) θ u).re = (spiral (twistAngle Ψ ε l) θ u).im) :
    (deriv (twistedRay p σ Ψ ε l θ) u).re = 2 * σ * (spiral (twistAngle Ψ ε l) θ u).im ∧
    (deriv (twistedRay p σ Ψ ε l θ) u).im = 0 ∧
    (deriv (deriv (twistedRay p σ Ψ ε l θ)) u).im = -2 * (spiral (twistAngle Ψ ε l) θ u).im := by
  have h1 : ∀ᶠ t in 𝓝 u, HasDerivAt (spiral (twistAngle Ψ ε l) θ)
      ((1 - Complex.I) * spiral (twistAngle Ψ ε l) θ t) t := by
    filter_upwards [Ioo_mem_nhds hu hu'] with t ht
    obtain ⟨c, -, hc, hmid⟩ := exists_hasDerivAt_twistAngle hε hΨ l t
    simpa [hmid ht.1.le ht.2.le] using hasDerivAt_spiral hc θ
  have h2 : HasDerivAt (deriv (twistedRay p σ Ψ ε l θ))
      (stretch σ ((1 - Complex.I) * ((1 - Complex.I) * spiral (twistAngle Ψ ε l) θ u))) u := by
    refine HasDerivAt.congr_of_eventuallyEq ((stretch σ).hasFDerivAt.comp_hasDerivAt u
      (h1.self_of_nhds.const_mul (1 - Complex.I))) (h1.mono fun t ht => ?_)
    rw [deriv_twistedRay, ht.deriv]
    rfl
  rw [h2.deriv, deriv_twistedRay, h1.self_of_nhds.deriv]
  refine ⟨?_, ?_, ?_⟩ <;> simp [hD] <;> ring

/-- A set has a minimum where a twisted ray that parametrises it crosses the diagonal below the
centre. -/
theorem isMinAt_twistedRay (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (hσ : σ ≠ 0) (hu : l - Ψ + ε < u)
    (hu' : u < l - ε)
    (hS : map (twistedRay p σ Ψ ε l θ) (𝓝 u) = 𝓝[S] (twistedRay p σ Ψ ε l θ u))
    (hD : (spiral (twistAngle Ψ ε l) θ u).re = (spiral (twistAngle Ψ ε l) θ u).im)
    (h : (spiral (twistAngle Ψ ε l) θ u).im < 0) : IsMinAt S (twistedRay p σ Ψ ε l θ u) := by
  obtain ⟨h1, h2, h3⟩ := deriv_twistedRay_of_re_eq_im (p := p) (σ := σ) hε hΨ hu hu' hD
  refine isMinAt_of_map_nhds (contDiff_twistedRay p σ Ψ ε l θ) hS ?_ h2 (h3 ▸ by linarith)
  rw [h1]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hσ) h.ne

/-- A set has a maximum where a twisted ray that parametrises it crosses the diagonal above the
centre. -/
theorem isMaxAt_twistedRay (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (hσ : σ ≠ 0) (hu : l - Ψ + ε < u)
    (hu' : u < l - ε)
    (hS : map (twistedRay p σ Ψ ε l θ) (𝓝 u) = 𝓝[S] (twistedRay p σ Ψ ε l θ u))
    (hD : (spiral (twistAngle Ψ ε l) θ u).re = (spiral (twistAngle Ψ ε l) θ u).im)
    (h : 0 < (spiral (twistAngle Ψ ε l) θ u).im) : IsMaxAt S (twistedRay p σ Ψ ε l θ u) := by
  obtain ⟨h1, h2, h3⟩ := deriv_twistedRay_of_re_eq_im (p := p) (σ := σ) hε hΨ hu hu' hD
  refine isMaxAt_of_map_nhds (contDiff_twistedRay p σ Ψ ε l θ) hS ?_ h2 (h3 ▸ by linarith)
  rw [h1]
  exact mul_ne_zero (mul_ne_zero two_ne_zero hσ) h.ne'

end Events

end Spiral

/-! ### The rays of a disc

The rays from a vertex to the marked points of its disc have angles strictly between `π / 4` and
`3 π / 4`, which decrease from left to right and are symmetric about the vertical direction. -/

section Cone

/-- The angle of the ray to the marked point number `j` of a disc with `n` marked points. -/
def markAngle (n j : ℕ) : ℝ :=
  3 * Real.pi / 4 - (j + 1) / (n + 1) * (Real.pi / 2)

variable {n i j : ℕ}

/-- The rays lie strictly between the two diagonals. -/
theorem markAngle_mem (h : j < n) :
    Real.pi / 4 + 2 * (Real.pi / (4 * (n + 1))) ≤ markAngle n j ∧
      markAngle n j < 3 * Real.pi / 4 := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hj : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
  have hpi := Real.pi_pos
  constructor
  · have h1 : ((j : ℝ) + 1) / (n + 1) ≤ 1 - 1 / (n + 1) := by
      rw [le_sub_iff_add_le, ← add_div, div_le_one hn]
      linarith
    have h2 : Real.pi / (4 * (n + 1)) = 1 / (n + 1) * (Real.pi / 4) := by field_simp
    rw [markAngle, h2]
    nlinarith
  · have h1 : 0 < ((j : ℝ) + 1) / (n + 1) := by positivity
    rw [markAngle]
    nlinarith

/-- The angles decrease from left to right. -/
theorem markAngle_lt (h : i < j) : markAngle n j < markAngle n i := by
  have hij : (i : ℝ) < j := by exact_mod_cast h
  have h1 : ((i : ℝ) + 1) / (n + 1) < ((j : ℝ) + 1) / (n + 1) := by gcongr
  rw [markAngle, markAngle]
  nlinarith [Real.pi_pos]

/-- The angles are symmetric about the vertical direction. -/
theorem markAngle_reflect (h : i + j + 1 = n) : Real.pi - markAngle n i = markAngle n j := by
  have hn : (n : ℝ) = i + j + 1 := by exact_mod_cast h.symm
  rw [markAngle, markAngle, hn]
  field_simp
  ring

/-- The points of the rays in logarithmic polar coordinates, with either orientation. -/
theorem mem_cone_iff {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} :
    w ∈ cone n ↔ w = 0 ∨
      ∃ (j : Fin n) (u : ℝ), w = stretch σ (Complex.exp (u + markAngle n j * Complex.I)) := by
  obtain ⟨τ, hτ, hτe⟩ : ∃ τ : Fin n → Fin n, Function.Involutive τ ∧ ∀ (j : Fin n) (u : ℝ),
      stretch σ (Complex.exp (u + markAngle n j * Complex.I)) = Real.exp u * markDir n (τ j) := by
    have hdir : ∀ (j : ℕ) (u : ℝ), (Real.exp u * markDir n j : ℂ) =
        ⟨Real.exp u * Real.cos (markAngle n j), Real.exp u * Real.sin (markAngle n j)⟩ :=
      fun j u => by
        apply Complex.ext
        · rw [Complex.re_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_re]
          rfl
        · rw [Complex.im_ofReal_mul, markDir, Complex.exp_ofReal_mul_I_im]
          rfl
    rcases hσ with rfl | rfl
    · refine ⟨id, fun j => rfl, fun j u => ?_⟩
      rw [hdir]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
    · refine ⟨Fin.rev, Fin.rev_rev, fun j u => ?_⟩
      rw [hdir, ← markAngle_reflect (n := n) (i := j) (j := Fin.rev j) (by
        rw [Fin.val_rev]
        omega)]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  constructor
  · rintro (rfl | ⟨j, hj, t, ht, rfl⟩)
    · exact Or.inl rfl
    · rcases ht.eq_or_lt with rfl | ht
      · exact Or.inl (by simp)
      · exact Or.inr ⟨τ ⟨j, hj⟩, Real.log t, by rw [hτe, hτ, Real.exp_log ht]⟩
  · rintro (rfl | ⟨j, u, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨τ j, (τ j).2, Real.exp u, (Real.exp_pos u).le, hτe j u⟩

/-- The rays lie above both diagonals. -/
theorem abs_re_le_im_of_mem_cone {w : ℂ} (hw : w ∈ cone n) : |w.re| ≤ w.im := by
  rcases (mem_cone_iff (Or.inl rfl)).1 hw with rfl | ⟨j, u, rfl⟩
  · simp
  · have h := markAngle_mem j.2
    have h0 : 0 < Real.pi / (4 * (n + 1)) := by have := Real.pi_pos; positivity
    have h1 := cos_lt_sin (φ := markAngle n j) (by linarith) (by linarith [h.2, Real.pi_pos])
    have h2 := cos_lt_sin (φ := Real.pi - markAngle n j) (by linarith [h.2]) (by linarith)
    rw [Real.cos_pi_sub, Real.sin_pi_sub] at h2
    rw [stretch_re, stretch_im, Complex.exp_re, Complex.exp_im, one_mul, abs_le]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      zero_add, add_zero]
    have h3 := Real.exp_pos u
    constructor <;> nlinarith

end Cone

/-! ### Twists of the plane

The twist about a point `p` with a given total angle, anticlockwise from outside to inside or, for
`σ = -1`, clockwise, is an orientation-preserving diffeomorphism. It is the identity far from `p`
and a rotation near `p`, and carries the rays from `p` to twisted rays. -/

section Twist

variable {Ψ ε : ℝ}

/-- The angle of a twist as a smooth function of the square of the distance. -/
theorem exists_twistAngle_sq (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l : ℝ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ ∀ q, 0 < q → f q = twistAngle Ψ ε l (Real.log q / 2) := by
  set q₀ := Real.exp (2 * (l - Ψ - ε))
  have hq₀ : 0 < q₀ := Real.exp_pos _
  have hf : ∀ q, 0 < q → (if q < q₀ then Ψ else twistAngle Ψ ε l (Real.log q / 2)) =
      twistAngle Ψ ε l (Real.log q / 2) := fun q hq => by
    split_ifs with h
    · have h1 : Real.log q < 2 * (l - Ψ - ε) := (Real.log_lt_iff_lt_exp hq).2 h
      rw [twistAngle_of_le hε hΨ (by linarith)]
    · rfl
  refine ⟨fun q => if q < q₀ then Ψ else twistAngle Ψ ε l (Real.log q / 2),
    contDiff_iff_contDiffAt.2 fun q => ?_, hf⟩
  rcases lt_or_ge 0 q with hq | hq
  · refine (((contDiff_twistAngle Ψ ε l).contDiffAt.comp q
      ((Real.contDiffAt_log.2 hq.ne').div_const 2))).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hq] with t ht using hf t ht
  · refine (contDiffAt_const (c := Ψ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (hq.trans_lt hq₀)] with t ht using if_pos ht

/-- A twist is an orientation-preserving diffeomorphism. -/
theorem exists_isOrientedDiffeo_planeTwist (p : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ F : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo F ∧ ∀ z, F z = planeTwist p f z := by
  have hs := contDiff_planeTwist_smul p hf
  obtain ⟨F, hF, hFz⟩ := PlaneDiffeo.exists_isOrientedDiffeo_of_isotopy hs
    (hs.comp (contDiff_fst.neg.prodMk contDiff_snd)) (fun s z => by
      simp only [Function.comp_apply, neg_smul, planeTwist_neg, planeTwist_neg', and_self])
    (fun z => by simp [planeTwist])
  exact ⟨F, isOrientedDiffeo_iff.2 hF, fun z => by rw [hFz, one_smul]⟩

/-- **Twists.** The twist about `p` by the total angle `Ψ` turns the circles about `p` by smooth
angles. -/
theorem exists_planeTwist (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l : ℝ) (p : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ z, Real.exp (l + ε) ≤ ‖z - p‖ → f (‖z - p‖ ^ 2) = 0) ∧
      (∀ z, ‖z - p‖ ≤ Real.exp (l - Ψ - ε) →
        planeTwist p f z = p + Complex.exp ((σ * Ψ : ℝ) * Complex.I) * (z - p)) ∧
      ∀ θ u : ℝ, planeTwist p f (p + stretch σ (Complex.exp (u + θ * Complex.I))) =
        twistedRay p σ Ψ ε l θ u := by
  obtain ⟨f, hf, hfq⟩ := exists_twistAngle_sq hε hΨ l
  have hlog : ∀ z, z ≠ p → f (‖z - p‖ ^ 2) = twistAngle Ψ ε l (Real.log ‖z - p‖) := fun z hz => by
    have h : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    rw [hfq _ (by positivity), Real.log_pow]
    congr 1
    push_cast
    ring
  refine ⟨σ • f, contDiff_const.smul hf, fun z hz => ?_, fun z hz => ?_, fun θ u => ?_⟩
  · have h0 : 0 < ‖z - p‖ := (Real.exp_pos _).trans_le hz
    have hne : z ≠ p := sub_ne_zero.1 (norm_pos_iff.1 h0)
    rw [Pi.smul_apply, hlog z hne, twistAngle_of_ge hε hΨ ((Real.le_log_iff_exp_le h0).2 hz),
      smul_zero]
  · rcases eq_or_ne z p with rfl | hne
    · simp [planeTwist]
    · have h0 : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      rw [planeTwist_of_eq]
      rw [Pi.smul_apply, hlog z hne, twistAngle_of_le hε hΨ ((Real.log_le_iff_le_exp h0).2 hz),
        smul_eq_mul]
  · have hn : ‖stretch σ (Complex.exp (u + θ * Complex.I))‖ = Real.exp u := by
      have h1 : ‖stretch σ (Complex.exp (u + θ * Complex.I))‖ =
          ‖Complex.exp (u + θ * Complex.I)‖ := by
        rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply]
        rcases hσ with rfl | rfl <;> simp
      rw [h1, Complex.norm_exp]
      simp
    have hne : p + stretch σ (Complex.exp (u + θ * Complex.I)) ≠ p := fun h => by
      rw [add_eq_left] at h
      rw [h, norm_zero] at hn
      exact (Real.exp_pos u).ne hn
    rw [planeTwist, Pi.smul_apply, hlog _ hne, add_sub_cancel_left, hn, Real.log_exp,
      twistedRay, add_right_inj]
    apply Complex.ext
    · rcases hσ with rfl | rfl <;>
        simp [spiral_re, Complex.exp_re, Complex.exp_im, Real.cos_add] <;> ring
    · rcases hσ with rfl | rfl <;>
        simp [spiral_im, Complex.exp_re, Complex.exp_im, Real.sin_add] <;> ring

/-- The twist about `p` by the total angle `Ψ` is a diffeomorphism. -/
theorem exists_twist (hε : 0 < ε) (hΨ : 0 ≤ Ψ) (l : ℝ) (p : ℂ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ F : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo F ∧
      (∀ z, Real.exp (l + ε) ≤ ‖z - p‖ → F z = z) ∧
      (∀ z, ‖z - p‖ ≤ Real.exp (l - Ψ - ε) →
        F z = p + Complex.exp ((σ * Ψ : ℝ) * Complex.I) * (z - p)) ∧
      (∀ z, ‖F z - p‖ = ‖z - p‖) ∧
      ∀ θ u : ℝ, F (p + stretch σ (Complex.exp (u + θ * Complex.I))) =
        twistedRay p σ Ψ ε l θ u := by
  obtain ⟨f, hf, hfar, hnear, hray⟩ := exists_planeTwist hε hΨ l p hσ
  obtain ⟨F, hF, hFz⟩ := exists_isOrientedDiffeo_planeTwist p hf
  exact ⟨F, hF, fun z hz => by rw [hFz, planeTwist_of_eq_zero (hfar z hz)],
    fun z hz => by rw [hFz, hnear z hz], fun z => by rw [hFz, norm_planeTwist_sub],
    fun θ u => by rw [hFz, hray]⟩

end Twist

end FurtherNotions.PlanarIsotopy
