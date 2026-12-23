/-
The disc round a banded point and the points close to the strip over it.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimStrip
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.FurtherNotions.PointAction.IntervalCharts

/-!
# The disc round a banded point

A banded point lies in an embedded disc.  The points close to the strip over the banded point lie on
lines of the collar which begin in this disc.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_pointDisc`: the disc.
* `FurtherTheorems.GraphLikeBasis.IsRimStrip.exists_shadow`: the points close to the strip.
-/

open scoped Manifold ContDiff Topology
open BordismB WRT Set Function Filter Metric

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- A banded point lies in an embedded disc. -/
theorem exists_pointDisc {S : ExtendedSurface} (P : BandedPoints S) (i : Fin P.count) :
    ∃ d : ℂ → S.surface.carrier, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ d ∧ Injective d ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, P.interval i t ∈ d '' ball 0 1 := by
  obtain ⟨E, hE, hEi, -, -, hEP⟩ := FurtherNotions.PointAction.exists_intervalCharts P
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)).trans
      Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  refine ⟨E i ∘ L, fun z => (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hE i _),
    (hEi i).comp L.injective, fun t ht => ⟨((t / 2 : ℝ) : ℂ), ?_, ?_⟩⟩
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    linarith [abs_le.2 ht]
  · rw [← hEP i t ht]
    refine congrArg (E i) ?_
    show Complex.orthonormalBasisOneI.repr ((2 : ℝ) • ((t / 2 : ℝ) : ℂ)) = _
    ext k
    fin_cases k
    · simp [mul_div_cancel₀]
    · simp

/-- A strip is one with a smaller width. -/
theorem IsRimStrip.mono {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {S : ExtendedSurface} {β : ℝ × S.surface.carrier → F × ℝ} {γ : ℝ → S.surface.carrier}
    {ρ : F → ℝ} {ε ε' : ℝ} (h : IsRimStrip ρ β γ ε) (h0 : 0 < ε') (hε : ε' ≤ ε) :
    IsRimStrip ρ β γ ε' := by
  have h1 : ∀ {t : ℝ}, |t| < 1 + ε' → |t| < 1 + ε := fun ht => ht.trans_le (by linarith)
  exact ⟨h0, h.contMDiff, h.injOn.mono fun t ht => h1 ht,
    fun t s ht hs => h.level t s (h1 ht) (hs.trans_le hε), fun t ht => h.eq_zero t (h1 ht),
    fun q hq hq' => h.isLocalDiffeomorphAt q (h1 hq) (hq'.trans_le hε),
    fun q hq hq' => h.deriv_pos q (h1 hq) (hq'.trans_le hε)⟩

/-- The points close to the strip lie on lines which begin close to the arc. -/
theorem IsRimStrip.exists_shadow {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    {S : ExtendedSurface} {β : ℝ × S.surface.carrier → F × ℝ} {γ : ℝ → S.surface.carrier}
    {ρ : F → ℝ} {ε : ℝ} (h : IsRimStrip ρ β γ ε) (hβ : ∀ p : ℝ × S.surface.carrier, |p.1| < ε →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ β p)
    {O : Set S.surface.carrier} (hO : IsOpen O) (hγO : ∀ t, |t| < 1 + ε → γ t ∈ O) :
    ∃ e : ℝ, 0 < e ∧ ∀ t, |t| ≤ 1 + ε / 2 → ∀ s w, |s| < e → |w| < e →
      ∃ p : ℝ × S.surface.carrier, |p.1| < ε ∧ p.2 ∈ O ∧ β p = ((β (s, γ t)).1, w) := by
  have hε := h.pos
  set N : Set (F × ℝ) := β '' {p | |p.1| < ε ∧ p.2 ∈ O} with hN
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (hβ p hp.1).map_nhds_eq']
    exact image_mem_map (((isOpen_lt continuous_fst.abs continuous_const).inter
      (hO.preimage continuous_snd)).mem_nhds hp)
  have hU : IsOpen {q : ℝ × ℝ × ℝ | |q.1| < 1 + ε ∧ |q.2.1| < ε} :=
    (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt (continuous_fst.comp continuous_snd).abs continuous_const)
  have hc : ContinuousOn (fun q : ℝ × ℝ × ℝ => ((β (q.2.1, γ q.1)).1, q.2.2))
      {q | |q.1| < 1 + ε ∧ |q.2.1| < ε} := fun q hq =>
    ((((hβ (q.2.1, γ q.1) hq.2).contMDiffAt.continuousAt.comp (f := fun q : ℝ × ℝ × ℝ =>
      (q.2.1, γ q.1)) (by have := h.contMDiff.continuous; fun_prop)).fst).prodMk
      (by fun_prop)).continuousWithinAt
  obtain ⟨u, v, -, hv, hKu, h0v, huv⟩ := generalized_tube_lemma
    (s := Icc (-(1 + ε / 2)) (1 + ε / 2)) isCompact_Icc (t := {((0 : ℝ), (0 : ℝ))})
    isCompact_singleton (hc.isOpen_inter_preimage hU hNo) (by
      rintro ⟨t, s⟩ ⟨ht, rfl : s = (0, 0)⟩
      have h1 : |t| < 1 + ε := (abs_le.2 ht).trans_lt (by linarith)
      refine ⟨⟨h1, by simpa using hε⟩, (0, γ t), ⟨by simpa using hε, hγO t h1⟩, ?_⟩
      exact Prod.ext rfl (h.level t 0 h1 (by simpa using hε)))
  obtain ⟨e, he, hball⟩ := Metric.isOpen_iff.1 hv (0, 0) (h0v rfl)
  refine ⟨e, he, fun t ht s w hs hw => ?_⟩
  obtain ⟨-, p, hp, hpe⟩ := huv (a := (t, s, w)) ⟨hKu (abs_le.1 ht), hball (by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨hs, hw⟩)⟩
  exact ⟨p, hp.1, hp.2, hpe⟩

end FurtherTheorems.GraphLikeBasis
