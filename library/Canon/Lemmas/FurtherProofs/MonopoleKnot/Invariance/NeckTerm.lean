/-
Gauge transformations and the perturbations of the Seiberg-Witten equations on necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.GaugeGroup

/-!
# Perturbations on necks at gauge transforms

The slices of a gauge transform on a neck are the gauge transforms of the slices.  Tame
perturbations are equivariant, hence so are the terms which they give on necks.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.slice_gauge`: the slices of a transform.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.term_gauge`: the term at a transform.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (contMDiff_direction)

/-- The action on variations of the slices is that on the cylinder. -/
theorem toPath_turnField {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)
    {z w : ℝ → MonopoleFloer.Field Y} {g : Y → ℂ} {t : ℝ} (h : z t = turnField he u g (w t))
    (y : Y) : toPath he hu h0 0 z (t, y) = turnPair (g y) (toPath he hu h0 0 w (t, y)) := by
  have h1 : toPath he hu h0 0 z (t, y) =
      toPath he hu h0 0 (fun t => turnField he u g (w t)) (t, y) := by simp only [toPath, h]
  rw [h1]
  exact ofLp_injective 2 (Prod.ext rfl (phase_toSpinor he hu h0 _).symm)

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {N : S.Neck}
  {g : M → ℂ} {u : M → PairSpace} {t : ℝ}

variable (N) in
/-- The slices of gauge transformations. -/
theorem mem_gaugeGroup (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1) (ht : t ∈ N.times) :
    (fun y => g (N.map (t, y))) ∈ gaugeGroup N.datum.Slice :=
  ⟨fun y => (hg _).comp y ((N.isIdentification_plus.toIsIdentification.contMDiffAt
    (N.source_map ▸ ⟨ht, trivial⟩ : (t, y) ∈ N.map.source)).comp y
      (contMDiffAt_const.prodMk contMDiffAt_id)), fun _ => h1 _⟩

/-- **The slices of a gauge transform** are the transforms of the slices. -/
theorem slice_gauge (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (ht : t ∈ N.times) :
    N.slice (gauge T g u) t = gaugeField N.datum.isLocalFrameOn N.datum.field
      (fun y => g (N.map (t, y))) (N.slice u t) := by
  set he := N.datum.isLocalFrameOn
  set hu := N.datum.contMDiff_field
  set h0 := N.datum.field_ne_zero
  have h1 (y : N.datum.Slice) :
      toPath he hu h0 (N.time (gauge T g u)) (N.slice (gauge T g u)) (t, y) =
        toLp 2 ((toPath he hu h0 (N.time u) (N.slice u) (t, y)).fst - gaugeForm T g (N.map (t, y)),
          phase (g (N.map (t, y))) (toPath he hu h0 (N.time u) (N.slice u) (t, y)).snd) := by
    rw [N.toPath_time_slice, N.toPath_time_slice]
    rfl
  refine Prod.ext (funext fun y => funext fun k => ?_)
    ((bijective_toSpinor he hu h0).injective (funext fun y => ?_))
  · have hy : (t, y) ∈ N.map.source := N.source_map ▸ ⟨ht, trivial⟩
    have hd := hg.mdifferentiableAt (x := N.map (t, y)) (by simp)
    have h2 := N.isIdentification_plus.toIsIdentification.frameDeriv_comp hy k.succ hd
    have h3 := frameDeriv_cylinderFrame_succ (e := N.datum.frame) (hd.comp (t, y)
      ((N.isIdentification_plus.toIsIdentification.contMDiffAt hy).mdifferentiableAt (by simp))) k
    have h4 : (N.slice (gauge T g u) t).1 y k / 2 = (N.slice u t).1 y k / 2 -
        ((g (N.map (t, y)))⁻¹ * frameDeriv T.frame k.succ g (N.map (t, y))).im :=
      congrArg (fun q : PairSpace => q.fst k.succ) (h1 y)
    rw [← h2] at h4
    have h5 : (N.slice (gauge T g u) t).1 y k / 2 = (N.slice u t).1 y k / 2 -
      ((g (N.map (t, y)))⁻¹ * frameDeriv N.datum.frame k (fun y => g (N.map (t, y))) y).im :=
      h4.trans (congrArg (fun w => (N.slice u t).1 y k / 2 - ((g (N.map (t, y)))⁻¹ * w).im) h3)
    simp only [gaugeField]
    linarith
  · exact (congrArg WithLp.snd (h1 y)).trans (phase_toSpinor he hu h0 _)

/-- **The term of a neck at a gauge transform.** -/
theorem term_gauge (β : ℝ → ℝ) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (h1 : ∀ x, ‖g x‖ = 1)
    (hu : S.pairs.IsSmooth u) (x : M) :
    N.term β (gauge T g u) x = turnPair (g x) (N.term β u x) := by
  by_cases hx : x ∈ N.map.target
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ N.map.source, N.map p = x :=
      ⟨N.map.symm x, N.map.map_target hx, N.map.right_inv hx⟩
    have ht : t ∈ N.times := (N.source_map ▸ hp : (t, y) ∈ N.times ×ˢ univ).1
    have he := N.datum.isLocalFrameOn
    have hf := N.datum.contMDiff_field
    have h0 := N.datum.field_ne_zero
    have hk := N.mem_gaugeGroup hg h1 ht
    have h2 : N.datum.perturbation (N.slice (gauge T g u) t) = _ := (congrArg N.datum.perturbation
      (slice_gauge hg ht)).trans (apply_gaugeField_of_isTame N.datum.isTame h0
        (contMDiff_direction he N.datum.field hf h0) hk (isSmoothField_slice hu ht))
    have h3 (v : M → PairSpace) : N.term β v (N.map (t, y)) = β t • toPath he hf h0 0
        (fun t => N.datum.perturbation (N.slice v t)) (t, y) := by
      rw [term, if_pos hx, N.map.left_inv hp]
      rfl
    have h4 := toPath_turnField he hf h0
      (z := fun t => N.datum.perturbation (N.slice (gauge T g u) t))
      (w := fun t => N.datum.perturbation (N.slice u t)) h2 y
    rw [h3, h3, h4, map_smul]
  · rw [term, term, if_neg hx, if_neg hx, map_zero]

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
