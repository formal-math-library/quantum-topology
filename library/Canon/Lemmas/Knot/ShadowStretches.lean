/-
Two links with the same points outside a column, seen in the drawings of their shadows.
-/
import Canon.Lemmas.Diagram.Raw.Drawing.Follows
import Canon.Lemmas.Knot.LinkPathLift
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Shadows of links that agree outside a column

Let two drawings be the shadows of two links whose points over the complement of the interior of
a plane set agree, and which run in the same directions over the complement of the set.  Then
stretches outside the set of one drawing are stretches of the other, and the darts outside it are
darts of the other at the same points, in the same directions and at the same heights.

## Main results

* `Knot.Link.follows_of_carrier`;
* `Knot.Link.exists_dart_of_carrier`.
-/

open Set Filter
open scoped Topology Manifold

noncomputable section

namespace Knot

/-- A point of three-space seen from above in the complex plane. -/
def shadowC : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight Complex.I

theorem shadowC_re (x : EuclideanSpace ℝ (Fin 3)) : (shadowC x).re = x 0 := by simp [shadowC]

theorem shadowC_im (x : EuclideanSpace ℝ (Fin 3)) : (shadowC x).im = x 1 := by simp [shadowC]

namespace Link

open Diagram Diagram.RawPD ComplexCurve

variable {P P' : RawPD} {o : P.Orientation} {o' : P'.Orientation} {k k' : ℕ}
  {A : P.ComplexDrawing o k} {B : P'.ComplexDrawing o' k'}
  {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k'}
  {K : Set ℂ}

theorem velocity_eq_shadowC (hA : ∀ i t, A.curve i t = shadowC (L₀ i t)) (i : Fin k) (t : ℝ) :
    A.velocity i t = shadowC (deriv (L₀ i) t) := by
  have h := (A.hasDerivAt i t).congr_of_eventuallyEq
    (Eventually.of_forall fun u => (hA i u).symm)
  have hd : DifferentiableAt ℝ (L₀ i) t :=
    (contMDiff_iff_contDiff.1 (L₀.contMDiff i)).differentiable (by simp) t
  exact h.unique (shadowC.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt)

variable (hA : ∀ i t, A.curve i t = shadowC (L₀ i t))
  (hB : ∀ j s, B.curve j s = shadowC (L₁ j s))
  (hmem : ∀ i t, shadowC (L₀ i t) ∉ interior K → L₀ i t ∈ L₁.carrier)
  (hray : ∀ i t j s, shadowC (L₀ i t) ∉ K → L₁ j s = L₀ i t →
    SameRay ℝ (deriv (L₀ i) t) (deriv (L₁ j) s))

include hA hB hray in
/-- Outside the set the velocities are positive multiples of one another. -/
theorem exists_velocity_eq {i : Fin k} {t : ℝ} {j : Fin k'} {s : ℝ}
    (ht : shadowC (L₀ i t) ∉ K) (hs : L₁ j s = L₀ i t) :
    ∃ c : ℝ, 0 < c ∧ B.velocity j s = c * A.velocity i t := by
  have h0 : deriv (L₀ i) t ≠ 0 := fun h => A.velocity_ne_zero i t (by
    rw [velocity_eq_shadowC hA, h, map_zero])
  have h1 : deriv (L₁ j) s ≠ 0 := fun h => B.velocity_ne_zero j s (by
    rw [velocity_eq_shadowC hB, h, map_zero])
  obtain ⟨c, hc, he⟩ := (hray i t j s ht hs).exists_pos_left h0 h1
  refine ⟨c, hc, ?_⟩
  rw [velocity_eq_shadowC hA, velocity_eq_shadowC hB, ← he, map_smul, Complex.real_smul]

include hA hB hmem hray in
/-- The velocities are positive multiples of one another at limits of places outside the set. -/
theorem exists_velocity_eq_of_closure {i : Fin k} {t : ℝ} {j : Fin k'} {s : ℝ}
    (ht : t ∈ closure {u | A.curve i u ∉ K}) (hs : L₁ j s = L₀ i t) :
    ∃ c : ℝ, 0 < c ∧ B.velocity j s = c * A.velocity i t := by
  set C : Set (ℂ × ℂ) :=
    {vw | cross vw.1 vw.2 = 0} ∩ {vw | 0 ≤ (starRingEnd ℂ vw.1 * vw.2).re}
  have hCc : IsClosed C := by
    refine (isClosed_eq continuous_cross continuous_const).inter
      (isClosed_le continuous_const ?_)
    exact Complex.continuous_re.comp
      ((Complex.continuous_conj.comp continuous_fst).mul continuous_snd)
  suffices hC : (A.velocity i t, B.velocity j s) ∈ C by
    obtain ⟨hcross, hre⟩ := hC
    set v := A.velocity i t with hv
    set w := B.velocity j s with hw
    have hv0 : v ≠ 0 := A.velocity_ne_zero i t
    have hz : starRingEnd ℂ v * w = ((starRingEnd ℂ v * w).re : ℂ) := by
      refine Complex.ext (by simp only [Complex.ofReal_re]) ?_
      rw [Complex.ofReal_im, ← cross_eq_im]
      exact hcross
    have hne : starRingEnd ℂ v * w ≠ 0 :=
      mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).2 hv0) (B.velocity_ne_zero j s)
    have hn : 0 < Complex.normSq v := Complex.normSq_pos.2 hv0
    refine ⟨(starRingEnd ℂ v * w).re / Complex.normSq v, div_pos
      (lt_of_le_of_ne hre fun h => hne (by rw [hz, ← h, Complex.ofReal_zero])) hn, ?_⟩
    rw [Complex.ofReal_div, ← hz, Complex.normSq_eq_conj_mul_self, mul_comm (starRingEnd ℂ v) v]
    have hvc : starRingEnd ℂ v ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hv0
    field_simp
  by_contra hC
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hCc.isOpen_compl.preimage
    (show Continuous fun p : ℝ × ℝ => (A.velocity i p.1, B.velocity j p.2) from
      ((A.continuous_velocity i).comp continuous_fst).prodMk
        ((B.continuous_velocity j).comp continuous_snd))) (t, s) hC
  obtain ⟨r, hr, hnear⟩ := exists_near_param_of_dist_lt Real.two_pi_pos
    (fun j' => (L₁.contMDiff j').continuous) L₁.periodic (L₀ i t) hη
  have e₁ : ∀ᶠ u in 𝓝 t, u ∈ Metric.ball t η := Metric.ball_mem_nhds t hη
  have e₂ : ∀ᶠ u in 𝓝 t, dist (L₀ i u) (L₀ i t) < r :=
    (L₀.contMDiff i).continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (L₀ i t) hr)
  obtain ⟨u, hu, hut, hur⟩ :=
    ((mem_closure_iff_frequently.1 ht).and_eventually (e₁.and e₂)).exists
  have huK : shadowC (L₀ i u) ∉ K := hA i u ▸ hu
  obtain ⟨j', s', hs'⟩ := mem_iUnion.1 (hmem i u fun h => huK (interior_subset h))
  obtain ⟨s'', hs'', hlt⟩ := hnear j' s' (by rw [hs']; exact hur)
  obtain ⟨rfl, m, hm⟩ := L₁.injective (hs''.trans hs.symm)
  obtain ⟨c, hc, hvel⟩ := exists_velocity_eq hA hB hray huK hs'
  have he : B.velocity j' (s + (s' - s'')) = B.velocity j' s' :=
    B.velocity_eq_of_sameParam ⟨rfl, -m, by push_cast; linarith⟩
  refine hball (show (u, s + (s' - s'')) ∈ Metric.ball (t, s) η from ?_) ?_
  · rw [← ball_prod_same]
    exact ⟨hut, by rwa [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]⟩
  · refine ⟨?_, ?_⟩ <;> simp only [he, hvel]
    · show cross (A.velocity i u) (c * A.velocity i u) = 0
      rw [cross_real_mul_right, cross_self, mul_zero]
    · show 0 ≤ (starRingEnd ℂ (A.velocity i u) * (c * A.velocity i u)).re
      rw [mul_left_comm, Complex.re_ofReal_mul]
      refine mul_nonneg hc.le ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      exact Complex.normSq_nonneg _

include hA hB hmem hray in
/-- Stretches outside a set are stretches of the other drawing, when the parameters not inside
it are limits of parameters outside it. -/
theorem follows_of_carrier
    (hlim : ∀ i t, A.curve i t ∉ interior K → t ∈ closure {u | A.curve i u ∉ K}) :
    A.Follows B K := by
  intro i a b hab hout
  obtain ⟨j, ψ, hψ, he⟩ := L₁.exists_param_path hab (L₀.contMDiff i).continuous.continuousOn
    fun t ht => hmem i t (hA i t ▸ hout t ht)
  have heq : ∀ t ∈ Icc a b, B.curve j (ψ t) = A.curve i t := fun t ht => by
    rw [hA, hB, he t ht]
  have hvel : ∀ t ∈ Icc a b, ∃ c : ℝ, 0 < c ∧ B.velocity j (ψ t) = c * A.velocity i t :=
    fun t ht => exists_velocity_eq_of_closure hA hB hmem hray (hlim i t (hout t ht)) (he t ht)
  exact ⟨j, ψ, hψ.continuousOn, ComplexDrawing.strictMonoOn_of_velocity hψ.continuousOn heq hvel,
    fun t ht => ⟨heq t ht, hvel t ht⟩⟩

include hA hB hmem hray in
/-- A dart outside a set is a dart of the other drawing at the same point and height in the same
direction, when the points of that drawing that are not simple are places of darts. -/
theorem exists_dart_of_carrier (d : P.Dart) (hd : A.point d ∉ K)
    (hdart : ∀ j s, ¬ B.IsSimple j s → ∃ d', SameParam (B.comp d') j (B.par d') s) :
    ∃ d', o'.out d' = o.out d ∧ B.point d' = A.point d ∧
      (∃ r : ℝ, 0 < r ∧ B.dir d' = r * A.dir d) ∧
      L₁ (B.comp d') (B.par d') = L₀ (A.comp d) (A.par d) := by
  have hd' : shadowC (L₀ (A.comp d) (A.par d)) ∉ K := hA _ _ ▸ hd
  have hpt : shadowC (L₀ (A.comp (P.rot d)) (A.par (P.rot d))) =
      shadowC (L₀ (A.comp d) (A.par d)) := by
    rw [← hA, ← hA]
    exact A.point_rot d
  obtain ⟨j, s, hs⟩ := mem_iUnion.1 (hmem _ _ fun h => hd' (interior_subset h))
  obtain ⟨j', s', hs'⟩ := mem_iUnion.1 (hmem (A.comp (P.rot d)) (A.par (P.rot d))
    fun h => hd' (hpt ▸ interior_subset h))
  have hnot : ¬ B.IsSimple j s := fun hsim => by
    have hsame := hsim j' s' (by rw [hB, hB, hs, hs', hpt])
    obtain ⟨h1, m, hm⟩ := hsame
    have hx : L₁ j' s' = L₁ j s := by
      subst h1
      rw [show s' = s + m * (2 * Real.pi) by linarith]
      exact (L₁.periodic j').int_mul m s
    rw [hs, hs'] at hx
    exact A.not_sameParam_rot d (L₀.injective hx.symm)
  obtain ⟨d₁, hd₁⟩ := hdart j s hnot
  obtain ⟨c, hc, hvel⟩ := exists_velocity_eq hA hB hray hd' hs
  have key : ∀ d', SameParam (B.comp d') j (B.par d') s → o'.out d' = o.out d →
      B.point d' = A.point d ∧ (∃ r : ℝ, 0 < r ∧ B.dir d' = r * A.dir d) ∧
        L₁ (B.comp d') (B.par d') = L₀ (A.comp d) (A.par d) := fun d' h ho => by
    have hL : L₁ (B.comp d') (B.par d') = L₀ (A.comp d) (A.par d) := by
      obtain ⟨h1, m, hm⟩ := h
      rw [h1, show B.par d' = s + m * (2 * Real.pi) by linarith]
      exact ((L₁.periodic j).int_mul m s).trans hs
    refine ⟨?_, ⟨c, hc, ?_⟩, hL⟩
    · show B.curve (B.comp d') (B.par d') = A.curve (A.comp d) (A.par d)
      rw [hA, hB, hL]
    · show (o'.sgn d' : ℂ) * B.velocity (B.comp d') (B.par d') =
        (c : ℂ) * ((o.sgn d : ℂ) * A.velocity (A.comp d) (A.par d))
      rw [B.velocity_eq_of_sameParam h, hvel, show o'.sgn d' = o.sgn d by
        simp only [Orientation.sgn, ho]]
      ring
  by_cases ho : o'.out d₁ = o.out d
  · exact ⟨d₁, ho, key d₁ hd₁ ho⟩
  · have ho' : o'.out (P'.opp d₁) = o.out d := by
      rw [o'.out_opp]
      cases h₁ : o'.out d₁ <;> cases h₂ : o.out d <;> simp [h₁, h₂] at ho ⊢
    exact ⟨P'.opp d₁, ho', key _ (by rwa [B.comp_opp, B.par_opp]) ho'⟩

end Link

end Knot

end
