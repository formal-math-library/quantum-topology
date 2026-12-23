/-
Solutions on an end of a four-manifold, replaced by constant ones at a calm time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderCut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.EndEnergy

/-!
# Cutting on one end

A connection on a four-manifold solves the equation with the slice terms between two times of an end
and has little energy there.  Then it is replaced by a constant connection from a time between them
on, in a way which is controlled by the distances of this time to the two times.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.End.IsCutAt`: connections on the cylinder which
  replace one on the end.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.End.exists_isCutAt`: the replacement.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.End

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace} (e : F.End J)

/-- On the cylinder the connection `A'` agrees with `A` between the times `a` and `c`, and after
`c + 1` it is the critical connection `X`.  At the time `t` it solves the equation up to `f t`, and
in the gauge `u` it is within `f t` of the representative of the class of `X`. -/
structure IsCutAt (A : M → FormSpace) (a c : ℝ) (f : ℝ → ℝ) (A' : ℝ × e.toEnd.Slice → FormSpace)
    (u : ℝ × e.toEnd.Slice → ℍ[ℝ]) (X : {X // e.term.IsCritical X}) : Prop where
  isConnection : e.bundle.cylinder.IsConnection A'
  mem_gaugeGroup : u ∈ e.bundle.cylinder.gaugeGroup
  apply_eq {p : ℝ × e.toEnd.Slice} : e.toEnd.sign * p.1 ∈ Icc a c → A' p = A (e.toEnd.map p)
  apply_eq_liftForm {p : ℝ × e.toEnd.Slice} : c + 1 ≤ e.toEnd.sign * p.1 → A' p = liftForm (X.1 p.2)
  gaugeTransform_eq {p : ℝ × e.toEnd.Slice} : c + 1 ≤ e.toEnd.sign * p.1 →
    e.bundle.cylinder.gaugeTransform u A' p = liftForm ((⟦X⟧ : e.term.CriticalClass).out.1 p.2)
  norm_sub_le {p : ℝ × e.toEnd.Slice} : e.toEnd.sign * p.1 ∈ Icc a (c + 1) →
    ‖e.bundle.cylinder.gaugeTransform u A' p -
      liftForm ((⟦X⟧ : e.term.CriticalClass).out.1 p.2)‖ ≤ f (e.toEnd.sign * p.1)
  norm_equation_le {p : ℝ × e.toEnd.Slice} : e.toEnd.sign * p.1 ∈ Icc c (c + 1) → ∀ i,
    ‖e.bundle.cylinder.selfDualCurvature A' i p + e.term.toFun (timeSlice A' p.1) p.2 i‖ ≤
      f (e.toEnd.sign * p.1)
  norm_curvature_le {p : ℝ × e.toEnd.Slice} : e.toEnd.sign * p.1 ∈ Icc c (c + 1) → ∀ i : Fin 3,
    ‖e.bundle.cylinder.curvature A' 0 i.succ p‖ ≤ f (e.toEnd.sign * p.1)

omit [J.Boundaryless] [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Larger bounds. -/
theorem IsCutAt.mono {e : F.End J} {a c : ℝ} {f f' : ℝ → ℝ} {A' : ℝ × e.toEnd.Slice → FormSpace}
    {u : ℝ × e.toEnd.Slice → ℍ[ℝ]} {X : {X // e.term.IsCritical X}}
    (h : e.IsCutAt A a c f A' u X) (hac : a ≤ c) (hf : ∀ t ∈ Icc a (c + 1), f t ≤ f' t) :
    e.IsCutAt A a c f' A' u X :=
  { h with
    norm_sub_le := fun hp => (h.norm_sub_le hp).trans (hf _ hp)
    norm_equation_le := fun hp i => (h.norm_equation_le hp i).trans (hf _ ⟨hac.trans hp.1, hp.2⟩)
    norm_curvature_le := fun hp i =>
      (h.norm_curvature_le hp i).trans (hf _ ⟨hac.trans hp.1, hp.2⟩) }

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] {τ : M → ℝ}

/-- **Cutting on one end.**  A solution with little energy between the times `a` and `b` is replaced
by a constant one from the time `c` on. -/
theorem exists_isCutAt [ConnectedSpace e.toEnd.Slice] (hS : e.term.IsRegular) (hτ : Continuous τ)
    (he : ∀ p : ℝ × e.toEnd.Slice, 0 < e.toEnd.sign * p.1 →
      τ (e.toEnd.map p) = e.toEnd.sign * p.1) :
    ∃ ε > 0, ∃ δ > 0, ∃ C > 0, ∃ r, 3 ≤ r ∧ ∀ (A : M → FormSpace) (a b c : ℝ), F.IsConnection A →
      0 ≤ a → a + r ≤ c → c + r ≤ b → (∀ t y, e.toEnd.sign * t ∈ Ioo a b → ∀ i : Fin 3,
        F.selfDualCurvature A i (e.toEnd.map (t, y)) + e.term.toFun (e.slice A t) y i = 0) →
      ∫⁻ x in {x | τ x ∈ Ioo a b}, F.endDensity τ A x ∂T.volume ≤ ENNReal.ofReal ε →
      ∃ A' u X,
        e.IsCutAt A (a + 2) c (fun t => C * Real.exp (-δ * min (t - a) (b - t))) A' u X := by
  obtain ⟨ε, hε, δ, hδ, C, hC, r, hcalm⟩ := SliceTerm.exists_norm_sub_le_of_calm hS
  obtain ⟨r', hr', hr3⟩ : ∃ r', C * Real.exp δ * Real.exp (-(δ * (r' - 1))) ≤ 1 ∧
      max 3 (|r| + 2) ≤ r' := by
    have h1 : Tendsto (fun r' => C * Real.exp δ * Real.exp (-(δ * (r' - 1)))) atTop
        (𝓝 (C * Real.exp δ * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_id.atTop_add
        tendsto_const_nhds).const_mul_atTop hδ)).const_mul _
    rw [mul_zero] at h1
    exact ((h1.eventually_le_const one_pos).and (eventually_ge_atTop _)).exists
  obtain ⟨hr3, hrr⟩ := max_le_iff.1 hr3
  set K : ℝ := 20 + 2 * e.term.bound
  have hK : 20 ≤ K := le_add_of_nonneg_right (by positivity)
  refine ⟨ε, hε, δ, hδ, K * (C * Real.exp δ * Real.exp δ), by positivity, r', hr3,
    fun A a b c hA ha hac hcb hs hE => ?_⟩
  have hσσ (t : ℝ) : e.toEnd.sign * (e.toEnd.sign * t) = t := by
    rw [← mul_assoc, e.toEnd.sign_mul_self, one_mul]
  -- the solution on the cylinder
  obtain ⟨D, hD, hDA⟩ := e.exists_isSolutionOn (s := {t | e.toEnd.sign * t ∈ Ico (a + 1) b}) hA
    (by linarith : 0 < a + 1) (fun t ht => ht.1) fun t ht y =>
      hs t y ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨X, hX, g, hg, hgX⟩ := hcalm D e.toEnd.sign (a + 1) (b - 1) e.toEnd.sign_mul_self
    (hD.mono fun t ht => ⟨ht.1.le, by linarith [ht.2]⟩) (by linarith [le_abs_self r])
    fun t hat htb => by
      have h1 := e.ofReal_integral_sliceEnergy_le hτ he hA hD.isConnection
        (by linarith : 0 < t) (by linarith : t ≤ t + 1) fun p hp => hDA p (hat.trans hp.1)
      refine (ENNReal.ofReal_le_ofReal_iff hε.le).1 (h1.trans ((lintegral_mono_set
        fun x hx => ?_).trans hE))
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  -- the bounds, in terms of the distances to `a` and `b`
  set f : ℝ → ℝ := fun t => C * Real.exp δ * Real.exp (-δ * min (t - a) (b - t))
  have hgf (t : ℝ) : C * Real.exp (-δ * min (t - (a + 1)) (b - 1 - t)) = f t := by
    show _ = C * Real.exp δ * Real.exp (-δ * min (t - a) (b - t))
    rw [mul_assoc, ← Real.exp_add, show t - (a + 1) = t - a + -1 by ring,
      show b - 1 - t = b - t + -1 by ring, min_add_add_right]
    ring_nf
  simp only [hgf] at hgX
  set m : ℝ := C * Real.exp δ * Real.exp (-δ * min (c - a) (b - (c + 1)))
  have hm1 : m ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) hr'
    have h1 : r' - 1 ≤ min (c - a) (b - (c + 1)) := le_min (by linarith) (by linarith)
    nlinarith
  have hfm {t : ℝ} (ht : t ∈ Icc c (c + 1)) : f t ≤ m := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : min (c - a) (b - (c + 1)) ≤ min (t - a) (b - t) :=
      min_le_min (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith
  have hmf {t : ℝ} (ht : t ∈ Icc c (c + 1)) : m ≤ Real.exp δ * f t := by
    have h1 : min (t - a) (b - t) ≤ min (c - a) (b - (c + 1)) + 1 := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith [ht.2]) (by linarith [ht.1])
    show _ ≤ Real.exp δ * (C * Real.exp δ * Real.exp (-δ * min (t - a) (b - t)))
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    nlinarith
  obtain ⟨A', X', u, hA', hX', -, hu, h0, h1, h01⟩ := SliceTerm.IsSolutionOn.exists_cut (c := c)
    (hD.mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) e.toEnd.sign_mul_self hX hg hm1
      fun t ht y => by
        have h1 := hgX t ⟨by linarith [ht.1], by linarith [ht.2]⟩ y
        exact ⟨h1.1.trans (hfm ht), h1.2.trans (hfm ht)⟩
  -- the representative of the class
  obtain ⟨v, hv, hvX⟩ : e.bundle.IsGaugeEquivalent X'
      (⟦⟨X', hX'⟩⟧ : e.term.CriticalClass).out.1 :=
    Quotient.exact (Quotient.out_eq (⟦⟨X', hX'⟩⟧ : e.term.CriticalClass)).symm
  have hgv (p : ℝ × e.toEnd.Slice) :
      ‖e.bundle.cylinder.gaugeTransform (u * fun p => v p.2) A' p -
        liftForm ((⟦⟨X', hX'⟩⟧ : e.term.CriticalClass).out.1 p.2)‖ =
          ‖e.bundle.cylinder.gaugeTransform u A' p - liftForm (X' p.2)‖ := by
    rw [gaugeTransform_mul hu (static_mem_gaugeGroup hv), ← hvX]
    exact norm_gaugeTransform_static_sub hv _ X' p.1 p.2
  have hfK (t : ℝ) : K * (C * Real.exp δ * Real.exp δ) * Real.exp (-δ * min (t - a) (b - t)) =
      K * (Real.exp δ * f t) := by
    show _ = K * (Real.exp δ * (C * Real.exp δ * Real.exp (-δ * min (t - a) (b - t))))
    ring
  have hp (p : ℝ × e.toEnd.Slice) : (e.toEnd.sign * (e.toEnd.sign * p.1), p.2) = p := by rw [hσσ]
  have h2 {p : ℝ × e.toEnd.Slice} (ht : e.toEnd.sign * p.1 ∈ Icc c (c + 1)) :=
    h01 (e.toEnd.sign * p.1) ht p.2
  simp only [hσσ] at h2
  have hmK {t : ℝ} (ht : t ∈ Icc c (c + 1)) :
      K * m ≤ K * (C * Real.exp δ * Real.exp δ) * Real.exp (-δ * min (t - a) (b - t)) :=
    (mul_le_mul_of_nonneg_left (hmf ht) (by linarith)).trans (hfK t).ge
  have hm0 : 0 ≤ m := by positivity
  refine ⟨A', u * fun p => v p.2, ⟨X', hX'⟩, hA', mul_mem hu (static_mem_gaugeGroup hv),
    fun {p} hp => (h0 p hp.2).1.trans (hDA p (by linarith [hp.1])).eq_of_nhds,
    fun {p} hp => (h1 p hp).1, fun {p} hp => ?_, fun {p} ht => ?_,
    fun ht i => (((h2 ht).2 i).1).trans (hmK ht), fun ht i => (((h2 ht).2 i).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) hm0)).trans (hmK ht)⟩
  · have h2 := hgv p
    rwa [(h1 p hp).2, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h2
  · rw [hgv]
    rcases le_total (e.toEnd.sign * p.1) c with htc | htc
    · have h3 := (hgX (e.toEnd.sign * p.1) ⟨by linarith [ht.1], by linarith⟩ p.2).2
      rw [hp] at h3
      refine ((h0 p htc).2.trans_le h3).trans (le_trans ?_ (hfK _).ge)
      have hf0 : 0 ≤ f (e.toEnd.sign * p.1) := by positivity
      rw [← mul_assoc]
      exact le_mul_of_one_le_left hf0 (one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_exp hδ.le))
    · exact ((h2 ⟨htc, ht.2⟩).1.trans (le_mul_of_one_le_left hm0 (by linarith))).trans
        (hmK ⟨htc, ht.2⟩)

end FurtherProofs.InstantonKnot.QuaternionBundle.End
