/-
The figure eight in the half-plane: the marks at its double point.
-/
import Canon.Lemmas.Diagram.MarkedCurves
import Canon.Lemmas.Diagram.MarkedShadow.Chart
import Canon.Lemmas.Manifold.BoundaryLine
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The marks at the double point of a figure eight

A marked diagram with one component on the figure eight of the half-plane has one vertex, its
double point.  However the figure eight is run through, the two branches pass the double point
both upwards or both downwards.  So the marked corner lies above or below the double point if it
is bounded by two half-branches ahead or by two half-branches behind, and beside it otherwise.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.HalfPlaneEight

open Diagram

/-! ### Curves on the figure eight of the plane -/

variable {u v : ℝ → ℝ} {u' v' s t : ℝ}

/-- At the double point the figure eight has the slopes `± 2`. -/
theorem sq_eq_of_vertex (h : ∀ t, v t ^ 2 = 4 * u t ^ 2 * (1 - u t ^ 2)) (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (hu0 : u s = 0) (hv0 : v s = 0) : v' ^ 2 = 4 * u' ^ 2 := by
  have h1 := hasDerivAt_iff_tendsto_slope_zero.1 hu
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 hv
  have h3 : Tendsto (fun t => u (s + t)) (𝓝[≠] 0) (𝓝 0) := by
    have h4 : ContinuousAt (fun t => u (s + t)) 0 :=
      ContinuousAt.comp (by simpa using hu.continuousAt) (by fun_prop)
    have := h4.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [hu0] using this
  have h5 := ((h1.pow 2).const_mul 4).mul ((h3.pow 2).const_sub 1)
  have h6 := tendsto_nhds_unique (h2.pow 2) (h5.congr fun t => ?_)
  · linarith
  · have := h (s + t)
    simp only [smul_eq_mul, hu0, hv0, sub_zero]
    rw [mul_pow, mul_pow, this]
    ring

/-- The velocity of a curve on the figure eight is tangent to it. -/
theorem mul_eq_of_hasDerivAt (h : ∀ t, v t ^ 2 = 4 * u t ^ 2 * (1 - u t ^ 2))
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    v s * v' = 4 * u s * (1 - 2 * u s ^ 2) * u' := by
  have h1 := hv.pow 2
  have h2 := ((hu.pow 2).const_mul 4).mul ((hu.pow 2).const_sub 1)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (.of_forall h))
  simp at h3
  linarith

/-- A regular curve on the figure eight never stops in the direction of the form
`x y dx + (1 - 2 x²) dy`. -/
theorem turning_ne_zero (h : ∀ t, v t ^ 2 = 4 * u t ^ 2 * (1 - u t ^ 2)) (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (hne : ¬ (u' = 0 ∧ v' = 0)) :
    u s * v s * u' + (1 - 2 * u s ^ 2) * v' ≠ 0 := by
  intro hG
  have hs := h s
  have ht := mul_eq_of_hasDerivAt h hu hv
  have hpos : 0 < v s ^ 2 + 4 * (1 - 2 * u s ^ 2) ^ 2 := by
    rcases eq_or_ne (v s) 0 with h0 | h0
    · rw [h0] at hs ⊢
      have : u s ^ 2 * (1 - u s ^ 2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · rw [h1]; norm_num
      · rw [show u s ^ 2 = 1 by linarith]; norm_num
    · positivity
  have h1 : u s * u' * (v s ^ 2 + 4 * (1 - 2 * u s ^ 2) ^ 2) = 0 := by
    linear_combination v s * hG - (1 - 2 * u s ^ 2) * ht
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hpos.ne') with h2 | h2
  · have hv0 : v s = 0 := by
      rw [h2] at hs
      simpa using hs
    have h3 := sq_eq_of_vertex h hu hv h2 hv0
    rw [h2, hv0] at hG
    have hv' : v' = 0 := by linarith
    rw [hv'] at h3
    exact hne ⟨by nlinarith [sq_nonneg u'], hv'⟩
  · rw [h2] at hG ht
    refine hne ⟨h2, ?_⟩
    by_contra hv'
    have h3 : 1 - 2 * u s ^ 2 = 0 := by simpa [hv'] using hG
    have h4 : v s = 0 := by simpa [hv'] using ht
    rw [h4] at hs
    nlinarith

/-- A regular curve on the figure eight passes the double point always upwards or always
downwards. -/
theorem mul_deriv_pos (h : ∀ t, v t ^ 2 = 4 * u t ^ 2 * (1 - u t ^ 2)) (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (hne : ∀ t, ¬ (deriv u t = 0 ∧ deriv v t = 0)) (hs : u s = 0)
    (ht : u t = 0) : 0 < deriv v s * deriv v t := by
  have hd : ∀ {w : ℝ → ℝ}, ContDiff ℝ 1 w → ∀ r, HasDerivAt w (deriv w r) r := fun hw r =>
    (hw.differentiable (by simp) r).hasDerivAt
  have hG : ∀ r, u r * v r * deriv u r + (1 - 2 * u r ^ 2) * deriv v r ≠ 0 := fun r =>
    turning_ne_zero h (hd hu r) (hd hv r) (hne r)
  have hc : Continuous fun r => u r * v r * deriv u r + (1 - 2 * u r ^ 2) * deriv v r := by
    have := hu.continuous
    have := hv.continuous
    have := hu.continuous_deriv le_rfl
    have := hv.continuous_deriv le_rfl
    fun_prop
  have hz : ∀ {r}, u r = 0 →
      u r * v r * deriv u r + (1 - 2 * u r ^ 2) * deriv v r = deriv v r := fun hr => by
    rw [hr]; ring
  have hs0 := hG s
  have ht0 := hG t
  rw [hz hs] at hs0
  rw [hz ht] at ht0
  by_contra hn
  have hlt : deriv v s * deriv v t < 0 := lt_of_le_of_ne (not_lt.1 hn) (mul_ne_zero hs0 ht0)
  have : (0 : ℝ) ∈ range fun r => u r * v r * deriv u r + (1 - 2 * u r ^ 2) * deriv v r := by
    rcases mul_neg_iff.1 hlt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨t, by rw [hz ht]; exact h2.le⟩
        ⟨s, by rw [hz hs]; exact h1.le⟩
    · exact mem_range_of_exists_le_of_exists_ge hc ⟨s, by rw [hz hs]; exact h1.le⟩
        ⟨t, by rw [hz ht]; exact h2.le⟩
  obtain ⟨r, hr⟩ := this
  exact hG r hr

/-! ### Curves in the half-plane -/

/-- The velocity of a curve in the half-plane, in coordinates. -/
theorem mfderiv_halfPlane {γ : ℝ → EuclideanHalfSpace 2}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) =
      deriv (fun r => (γ r).1) t := by
  refine (DFunLike.congr_fun h.mfderiv (1 : ℝ)).trans ?_
  have h1 : writtenInExtChartAt 𝓘(ℝ, ℝ) (𝓡∂ 2) t γ = fun r => (γ r).1 := by
    funext r
    simp only [writtenInExtChartAt, mfld_simps]
    rfl
  rw [h1, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  rfl

/-- The figure eight of the half-plane, with its double point at `(2, 0)`. -/
def eight (t : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[2 + Real.sin t, Real.sin (2 * t)], by simpa using by linarith [Real.neg_one_le_sin t]⟩

/-- The points above and below the double point. -/
def above (τ : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[2, τ], by simp⟩

/-- The equation of the figure eight. -/
theorem sq_eq_of_mem_range {x : EuclideanHalfSpace 2} (hx : x ∈ range eight) :
    x.1 1 ^ 2 = 4 * (x.1 0 - 2) ^ 2 * (1 - (x.1 0 - 2) ^ 2) := by
  obtain ⟨t, rfl⟩ := hx
  have h := Real.sin_sq_add_cos_sq t
  simp only [eight, Matrix.cons_val_zero, Matrix.cons_val_one, Real.sin_two_mul]
  linear_combination (4 * Real.sin t ^ 2) * h

/-! ### Marked diagrams on the figure eight -/

variable {n : ℕ} {Q : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) n} {i : Fin n}

/-- The components of a marked diagram in the half-plane are smooth curves of the plane. -/
theorem contDiff_val (Q : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) n) (i : Fin n) :
    ContDiff ℝ ∞ fun t => (Q i t).1 :=
  ((𝓡∂ 2).contMDiff.comp (Q.contMDiff i)).contDiff

/-- The velocities of the coordinates of a component. -/
theorem hasDerivAt_val (Q : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) n) (i : Fin n) (t : ℝ)
    (k : Fin 2) : HasDerivAt (fun r => (Q i r).1 k) (deriv (fun r => (Q i r).1) t k) t :=
  Knot.hasDerivAt_euclidean_iff.1 ((contDiff_val Q i).differentiable (by simp) t).hasDerivAt k

/-- The velocity of a component vanishes nowhere. -/
theorem deriv_val_ne_zero (Q : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) n) (i : Fin n)
    (t : ℝ) : deriv (fun r => (Q i r).1) t ≠ 0 := by
  intro h
  have h1 := mfderiv_halfPlane ((Q.contMDiff i).mdifferentiable (by simp) t)
  rw [h] at h1
  exact Q.mfderiv_ne_zero' i t (ContinuousLinearMap.ext_ring (R₁ := ℝ) h1)

/-- The velocities of the two branches through a vertex are not parallel. -/
theorem det_ne_zero {j : Fin n} (h : Q i s = Q j t) (hne : ¬ SameParam i j s t) :
    deriv (fun r => (Q i r).1) s 0 * deriv (fun r => (Q j r).1) t 1 -
      deriv (fun r => (Q i r).1) s 1 * deriv (fun r => (Q j r).1) t 0 ≠ 0 := by
  have h1 := Q.transversal h hne
  rw [mfderiv_halfPlane ((Q.contMDiff i).mdifferentiable (by simp) s),
    mfderiv_halfPlane ((Q.contMDiff j).mdifferentiable (by simp) t)] at h1
  intro h0
  have h2 : ∀ k : Fin 2, deriv (fun r => (Q j r).1) t k = 0 ∧ -deriv (fun r => (Q i r).1) s k = 0 :=
    fun k => LinearIndependent.pair_iff.1 h1 _ _ (by
      ext l
      fin_cases k <;> fin_cases l <;> simp <;> linarith)
  exact deriv_val_ne_zero Q j t (PiLp.ext fun k => (h2 k).1)

/-- The double point is the only vertex of a marked diagram on the figure eight. -/
theorem eq_above_of_vertex (hQ : ∀ i t, Q i t ∈ range eight) {j : Fin n} (h : Q i s = Q j t)
    (hne : ¬ SameParam i j s t) : Q i s = above 0 := by
  have hdet := det_ne_zero h hne
  have htan : ∀ (k : Fin n) (r : ℝ), (Q k r).1 1 * deriv (fun r => (Q k r).1) r 1 =
      4 * ((Q k r).1 0 - 2) * (1 - 2 * ((Q k r).1 0 - 2) ^ 2) * deriv (fun r => (Q k r).1) r 0 :=
    fun k r => mul_eq_of_hasDerivAt (u := fun r => (Q k r).1 0 - 2)
      (fun r => sq_eq_of_mem_range (hQ k r)) ((hasDerivAt_val Q k r 0).sub_const 2)
      (hasDerivAt_val Q k r 1)
  have h1 := htan i s
  have h2 := htan j t
  rw [← h] at h2
  have heq := sq_eq_of_mem_range (hQ i s)
  set x := (Q i s).1 0 - 2 with hx
  have hy : (Q i s).1 1 = 0 := by
    refine (mul_eq_zero.1 (?_ : (Q i s).1 1 * _ = 0)).resolve_right hdet
    linear_combination deriv (fun r => (Q i r).1) s 0 * h2 - deriv (fun r => (Q j r).1) t 0 * h1
  rw [hy] at heq h1 h2
  have hx0 : x = 0 := by
    by_contra hx0
    have hx2 : x ^ 2 = 1 := by
      have : x ^ 2 * (1 - x ^ 2) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hx0)
      linarith
    have h3 : deriv (fun r => (Q i r).1) s 0 = 0 := by
      rw [hx2] at h1
      refine (mul_eq_zero.1 (?_ : x * _ = 0)).resolve_left hx0
      linarith
    have h4 : deriv (fun r => (Q j r).1) t 0 = 0 := by
      rw [hx2] at h2
      refine (mul_eq_zero.1 (?_ : x * _ = 0)).resolve_left hx0
      linarith
    exact hdet (by rw [h3, h4]; ring)
  refine Subtype.ext (PiLp.ext fun k => ?_)
  fin_cases k
  · simp only [above, Fin.zero_eta, Matrix.cons_val_zero]
    linarith
  · simpa [above] using hy

/-- The velocity of a curve read in a chart of the half-plane. -/
theorem hasDerivAt_chart {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source) {γ : ℝ → EuclideanHalfSpace 2}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {x : EuclideanHalfSpace 2} (hx : γ 0 = x)
    (hs : x ∈ e.source) :
    HasDerivAt (fun τ => e (γ τ))
      (mfderiv (𝓡∂ 2) (𝓡 2) e x (deriv (fun τ => (γ τ).1) 0) : EuclideanSpace ℝ (Fin 2)) 0 := by
  subst hx
  have h1 : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e (γ 0) :=
    (he.contMDiffAt (e.open_source.mem_nhds hs)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 := hγ.mdifferentiable (by simp) 0
  have h3 : DifferentiableAt ℝ (fun τ => e (γ τ)) 0 := (h1.comp 0 h2).differentiableAt
  exact h3.hasDerivAt.congr_deriv ((MarkedDiagram.deriv_chart_comp_eq he h2 hs).trans
    (congrArg (mfderiv (𝓡∂ 2) (𝓡 2) e (γ 0)) (mfderiv_halfPlane h2)))

/-- The vertical line through the double point is smooth. -/
theorem contMDiff_above : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ above := by
  have h : ContDiff ℝ ∞ fun τ : ℝ => (!₂[2, τ] : EuclideanSpace ℝ (Fin 2)) :=
    contDiff_piLp' 2 fun k => by fin_cases k <;> simp <;> fun_prop
  exact ((𝓡∂ 2).contMDiffOn_symm.comp_contMDiff h.contMDiff fun τ => ⟨above τ, rfl⟩).congr
    fun τ => ((𝓡∂ 2).left_inv (above τ)).symm

/-- **The corner above the double point.**  Read in coordinates in which the half-branches of the
two branches through the double point are the positive half-axes, the points above and below the
double point have coordinates of one sign if both half-branches are run through ahead or both
behind, and of opposite signs otherwise. -/
theorem eventually_above (hQ : ∀ i t, Q i t ∈ range eight) (h : Q i s = Q i t)
    (hne : ¬ SameParam i i s t) {σ ρ : ℝ} (hσ : σ ≠ 0) (hρ : ρ ≠ 0)
    {e : OpenPartialHomeomorph (EuclideanHalfSpace 2) (EuclideanSpace ℝ (Fin 2))}
    (he : ContMDiffOn (𝓡∂ 2) (𝓡 2) ∞ e e.source) (hs : Q i s ∈ e.source)
    (hev : ∀ᶠ τ in 𝓝 (0 : ℝ), e (Q i (s + σ * τ)) = !₂[τ, 0] ∧ e (Q i (t + ρ * τ)) = !₂[0, τ]) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℝ), 0 < σ * ρ * (e (above τ) 0 * e (above τ) 1) := by
  have hv := eq_above_of_vertex hQ h hne
  have hdet := det_ne_zero h hne
  set a := deriv (fun r => (Q i r).1) s with ha
  set b := deriv (fun r => (Q i r).1) t with hb
  -- the slopes
  have hu : ∀ r, Q i r = above 0 → (Q i r).1 0 - 2 = 0 ∧ (Q i r).1 1 = 0 := fun r hr => by
    rw [hr]
    simp [above]
  have hsl : ∀ r, Q i r = above 0 → deriv (fun r => (Q i r).1) r 1 ^ 2 =
      4 * deriv (fun r => (Q i r).1) r 0 ^ 2 := fun r hr =>
    sq_eq_of_vertex (u := fun r => (Q i r).1 0 - 2) (fun r => sq_eq_of_mem_range (hQ i r))
      ((hasDerivAt_val Q i r 0).sub_const 2) (hasDerivAt_val Q i r 1) (hu r hr).1 (hu r hr).2
  have ha2 := hsl s hv
  have hb2 := hsl t (h ▸ hv)
  have hab : a 0 * b 1 + a 1 * b 0 = 0 := by
    refine (mul_eq_zero.1 (?_ : _ * (a 0 * b 1 + a 1 * b 0) = 0)).resolve_left hdet
    linear_combination a 0 ^ 2 * hb2 - b 0 ^ 2 * ha2
  have hd : ∀ k : Fin 2, deriv (fun r => (Q i r).1 k) = fun r => deriv (fun r => (Q i r).1) r k :=
    fun k => funext fun r => (hasDerivAt_val Q i r k).deriv
  have hpos : 0 < a 1 * b 1 := by
    have h1 := mul_deriv_pos (u := fun r => (Q i r).1 0 - 2) (v := fun r => (Q i r).1 1)
      (fun r => sq_eq_of_mem_range (hQ i r))
      (((contDiff_euclidean.1 (contDiff_val Q i) 0).sub contDiff_const).of_le (by simp))
      ((contDiff_euclidean.1 (contDiff_val Q i) 1).of_le (by simp))
      (fun r hr => deriv_val_ne_zero Q i r (PiLp.ext fun k => ?_)) (hu s hv).1 (hu t (h ▸ hv)).1
    · rwa [hd] at h1
    · simp only [deriv_sub_const_fun, hd] at hr
      fin_cases k
      exacts [hr.1, hr.2]
  have ha1 : a 1 ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have hb1 : b 1 ≠ 0 := right_ne_zero_of_mul hpos.ne'
  -- the velocities in the chart
  have hcurve : ∀ r c : ℝ, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ fun τ => Q i (r + c * τ) := fun r c =>
    (Q.contMDiff i).comp (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  have hval : ∀ r c : ℝ, deriv (fun τ => (Q i (r + c * τ)).1) 0 =
      c • deriv (fun r => (Q i r).1) r := fun r c => by
    have h1 : HasDerivAt (fun τ : ℝ => r + c * τ) c 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).const_add r
    have h2 : HasDerivAt (fun r => (Q i r).1) (deriv (fun r => (Q i r).1) r) (r + c * 0) := by
      rw [mul_zero, add_zero]
      exact ((contDiff_val Q i).differentiable (by simp) r).hasDerivAt
    exact (h2.scomp 0 h1).deriv
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡 2) e (Q i s)
  have hline : ∀ w : EuclideanSpace ℝ (Fin 2), HasDerivAt (fun τ : ℝ => τ • w) w 0 := fun w => by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  have hA1 : A (σ • a) = !₂[1, 0] := by
    have h1 : HasDerivAt (fun τ => e (Q i (s + σ * τ))) (A (σ • a)) 0 := by
      rw [ha, ← hval]
      exact hasDerivAt_chart he (hcurve s σ) (by simp) hs
    refine h1.unique ((hline !₂[1, 0]).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with τ hτ
    rw [hτ.1]
    ext k
    fin_cases k <;> simp
  have hA2 : A (ρ • b) = !₂[0, 1] := by
    have h1 : HasDerivAt (fun τ => e (Q i (t + ρ * τ))) (A (ρ • b)) 0 := by
      rw [hb, ← hval]
      exact hasDerivAt_chart he (hcurve t ρ) (by simp [h]) hs
    refine h1.unique ((hline !₂[0, 1]).congr_of_eventuallyEq ?_)
    filter_upwards [hev] with τ hτ
    rw [hτ.2]
    ext k
    fin_cases k <;> simp
  have hw : deriv (fun τ => (above τ).1) 0 =
      (2 * σ * a 1)⁻¹ • (σ • a) + (2 * ρ * b 1)⁻¹ • (ρ • b) := by
    have h1 : HasDerivAt (fun τ => (above τ).1) (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) 0 := by
      refine ((hline !₂[0, 1]).const_add !₂[2, 0]).congr_of_eventuallyEq (.of_forall fun τ => ?_)
      ext k
      fin_cases k <;> simp [above]
    rw [h1.deriv]
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith
    · simp only [Fin.mk_one, Matrix.cons_val_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      norm_num
  have hf : HasDerivAt (fun τ => e (above τ))
      (!₂[(2 * σ * a 1)⁻¹, (2 * ρ * b 1)⁻¹] : EuclideanSpace ℝ (Fin 2)) 0 := by
    have h1 : HasDerivAt (fun τ => e (above τ)) (A (deriv (fun τ => (above τ).1) 0)) 0 :=
      hasDerivAt_chart he contMDiff_above hv.symm hs
    refine h1.congr_deriv ?_
    rw [hw, map_add, A.map_smul _ (σ • a), A.map_smul _ (ρ • b), hA1, hA2]
    ext k
    fin_cases k <;> simp
  have h0 : e (above 0) = 0 := by
    have h1 := hev.self_of_nhds.1
    rw [mul_zero, add_zero, hv] at h1
    rw [h1]
    ext k
    fin_cases k <;> simp
  have hk : ∀ k : Fin 2, Tendsto (fun τ : ℝ => τ⁻¹ * e (above τ) k) (𝓝[≠] 0)
      (𝓝 ((!₂[(2 * σ * a 1)⁻¹, (2 * ρ * b 1)⁻¹] : EuclideanSpace ℝ (Fin 2)) k)) := fun k => by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.1 (Knot.hasDerivAt_euclidean_iff.1 hf k)
    simpa [h0] using h1
  have hlim := ((hk 0).mul (hk 1)).const_mul (σ * ρ)
  have hl : σ * ρ * ((!₂[(2 * σ * a 1)⁻¹, (2 * ρ * b 1)⁻¹] : EuclideanSpace ℝ (Fin 2)) 0 *
      (!₂[(2 * σ * a 1)⁻¹, (2 * ρ * b 1)⁻¹] : EuclideanSpace ℝ (Fin 2)) 1) =
      (4 * (a 1 * b 1))⁻¹ := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp
    norm_num
  rw [hl] at hlim
  filter_upwards [hlim.eventually (lt_mem_nhds (inv_pos.2 (by linarith))), self_mem_nhdsWithin]
    with τ hτ h1
  have h2 : σ * ρ * (τ⁻¹ * e (above τ) 0 * (τ⁻¹ * e (above τ) 1)) =
      τ⁻¹ ^ 2 * (σ * ρ * (e (above τ) 0 * e (above τ) 1)) := by ring
  rw [h2] at hτ
  exact pos_of_mul_pos_right hτ (sq_nonneg _)

/-- The Tait number of a marked diagram with one component on the figure eight is the sign of the
double point. -/
theorem tait_eq_selfSign {Q : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) 1}
    (hQ : ∀ i t, Q i t ∈ range eight) : Q.tait 0 = Q.selfSign 0 (above 0) := by
  refine finsum_eq_single _ _ fun x hx => ?_
  rw [MarkedDiagram.selfSign, if_neg, if_neg]
  · rintro ⟨s, t, rfl, ht, hne⟩
    exact hx (eq_above_of_vertex hQ ht.symm hne)
  · rintro ⟨s, t, rfl, ht, hne, -⟩
    exact hx (eq_above_of_vertex hQ ht.symm hne)

/-! ### The marked figure eight -/

/-- The figure eight of the half-plane is the figure eight of the plane moved to the right. -/
theorem eight_val (t : ℝ) : (eight t).1 = eightCurve t + !₂[2, 0] := by
  ext k
  fin_cases k <;> simp [eight, eightCurve, add_comm]

/-- The double points of the two figure eights have the same parameters. -/
theorem eight_eq_iff : eight s = eight t ↔ eightCurve s = eightCurve t := by
  rw [Subtype.ext_iff, eight_val, eight_val, add_left_inj]

/-- The figure eight of the half-plane is smooth. -/
theorem contMDiff_eight : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ eight := by
  have h : ContDiff ℝ ∞ fun t => (eight t).1 := by
    simp only [eight_val]
    exact contDiff_eightCurve.add contDiff_const
  exact ((𝓡∂ 2).contMDiffOn_symm.comp_contMDiff h.contMDiff fun τ => ⟨eight τ, rfl⟩).congr
    fun τ => ((𝓡∂ 2).left_inv (eight τ)).symm

/-- The velocity of the figure eight of the half-plane. -/
theorem mfderiv_eight (t : ℝ) :
    (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) eight t (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = deriv eightCurve t := by
  rw [mfderiv_halfPlane (contMDiff_eight.mdifferentiable (by simp) t)]
  simp only [eight_val]
  exact ((hasDerivAt_eightCurve t).add_const _).deriv.trans (hasDerivAt_eightCurve t).deriv.symm

/-- The figure eight of the half-plane with a marked corner: it is bounded by the half-branch ahead
at the parameter `0`, and at the parameter `π` by the half-branch ahead if `b` is true and by the
half-branch behind otherwise. -/
def eightDiagram (b : Bool) : MarkedDiagram (𝓡∂ 2) (EuclideanHalfSpace 2) 1 where
  t2Space := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  toFun _ := eight
  finrank_eq_two' := by simp
  contMDiff' _ := contMDiff_eight
  periodic' _ t := eight_eq_iff.2 (periodic_eightCurve t)
  interior' _ t := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint,
      Manifold.isBoundaryPoint_halfSpace_iff, Manifold.extChartAt_halfSpace_self]
    simp only [eight, Matrix.cons_val_zero]
    linarith [Real.neg_one_le_sin t]
  mfderiv_ne_zero' _ t h := by
    refine deriv_eightCurve_ne_zero t ?_
    rw [← mfderiv_eight, h]
    rfl
  transversal' i j s t h hne := by
    rw [mfderiv_eight, mfderiv_eight]
    exact eightCurve_transversal_fin i j s t (eight_eq_iff.1 h) hne
  no_triple' i j k s t u h h' :=
    eightCurve_no_triple_fin i j k s t u (eight_eq_iff.1 h) (eight_eq_iff.1 h')
  IsAhead _ t := Real.sin t = 0 ∧ (Real.cos t = 1 ∨ b = true)
  isAhead_periodic' _ t := by rw [Real.sin_add_two_pi, Real.cos_add_two_pi]
  isAhead_crossing' i s h := by
    obtain ⟨j, t, h1, h2⟩ := eightCurve_vertex_fin i h.1
    exact ⟨j, t, eight_eq_iff.2 h1, h2⟩

end FurtherNotions.HalfPlaneEight
