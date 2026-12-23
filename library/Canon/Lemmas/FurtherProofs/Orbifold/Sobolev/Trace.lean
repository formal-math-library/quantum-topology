/-
Slices of sections of class `L²_1` over cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Trace
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.SlicePath
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Slices of sections over a cylinder over an orbifold

The slices of a smooth section of class `L²_1` over the cylinder of a closed orbifold are bounded
in `L²` by the norm of the section.

## Main definition

* `FurtherProofs.Orbifold.SmoothSection.toLp`: smooth sections as elements of `L²`.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsJet.norm_path_le`: the bound of the slices.
-/

open scoped RealInnerProductSpace
open MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (norm_sq_le_integral_add)
open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [I.Boundaryless] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

namespace MetricBundle

variable {u : ℝ × N → V}

/-- The square of the norm of a slice. -/
theorem IsSmooth.norm_path_sq (hu : F.cylinder.IsSmooth u) (t : ℝ) :
    ‖hu.path t‖ ^ 2 = ∫ y, ‖u (t, y)‖ ^ 2 ∂T.volume := by
  simp only [← real_inner_self_eq_norm_sq, SmoothSection.inner_def, path_apply]

/-- **The slices of a section of class `L²_1`** are bounded in `L²`. -/
theorem IsJet.norm_path_le {J : JetSpace T.cylinder V} (hJ : F.cylinder.IsJet J u) (t : ℝ) :
    ‖hJ.isSmooth.path t‖ ≤ 2 * ‖J‖ := by
  have := secondCountableTopology_quotient I N
  have hu := hJ.isSmooth
  have h1 : MemLp u 2 T.cylinder.volume := (Lp.memLp J.fst).ae_eq hJ.fst_ae_eq
  have h2 : MemLp (F.cylinder.gradient u) 2 T.cylinder.volume := (Lp.memLp J.snd).ae_eq hJ.snd_ae_eq
  have h3 : MemLp (F.cylinder.deriv 0 u) 2 T.cylinder.volume :=
    (PiLp.proj 2 (fun _ : Fin (n + 1) => V) 0 : _ →L[ℝ] V).comp_memLp' h2
  have hi {f : ℝ × N → V} (hf : MemLp f 2 T.cylinder.volume) :
      Integrable (fun p => ‖f p‖ ^ 2) (Measure.prod MeasureTheory.volume T.volume) :=
    T.volume_cylinder ▸ hf.norm.integrable_sq
  have hn {W : Type _} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
      (f : Lp W 2 T.cylinder.volume) : ‖f‖ ^ 2 = ∫ p, ‖f p‖ ^ 2 ∂T.cylinder.volume := by
    simp only [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h4 := norm_sq_le_integral_add hu.hasDerivAt_path
    (continuous_iff_continuousAt.2 fun t => (hu.cylinder_deriv_zero.hasDerivAt_path t).continuousAt)
    (by simpa only [IsSmooth.norm_path_sq] using (hi h1).integral_prod_left)
    (by simpa only [IsSmooth.norm_path_sq] using (hi h3).integral_prod_left) t
  simp only [IsSmooth.norm_path_sq] at h4
  rw [integral_add (hi h1).integral_prod_left (hi h3).integral_prod_left, ← integral_prod _ (hi h1),
    ← integral_prod _ (hi h3), ← T.volume_cylinder] at h4
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have h5 : ∫ p, ‖F.cylinder.deriv 0 u p‖ ^ 2 ∂T.cylinder.volume ≤ ‖J.snd‖ ^ 2 := by
    rw [hn]
    refine integral_mono_ae h3.norm.integrable_sq (Lp.memLp J.snd).norm.integrable_sq
      (hJ.snd_ae_eq.mono fun p hp => ?_)
    simp only [hp]
    exact pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le (F.cylinder.gradient u p) 0) 2
  have h6 : ∫ p, ‖u p‖ ^ 2 ∂T.cylinder.volume = ‖J.fst‖ ^ 2 := by
    rw [hn]
    exact integral_congr_ae (hJ.fst_ae_eq.mono fun p hp => by simp only [hp])
  rw [hu.norm_path_sq, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  have h7 := sq_nonneg ‖J.fst‖
  have h8 := sq_nonneg ‖J.snd‖
  change _ ≤ 2 ^ 2 * (‖J.fst‖ ^ 2 + ‖J.snd‖ ^ 2)
  linarith

end MetricBundle

variable [T2Space N]

variable (F) in
/-- Smooth sections as elements of `L²`. -/
def SmoothSection.toLp : SmoothSection F →ₗᵢ[ℝ] Lp V 2 T.volume where
  toFun u := (u.isSmooth.memLp 2 (.of_compactSpace _)).toLp u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      L2.inner_def]
    refine integral_congr_ae ((u.isSmooth.memLp 2 (.of_compactSpace _)).coeFn_toLp.mono
      fun y hy => ?_)
    exact congrArg (fun v => ⟪v, v⟫) hy

theorem SmoothSection.coeFn_toLp (u : SmoothSection F) :
    SmoothSection.toLp F u =ᵐ[T.volume] u :=
  (u.isSmooth.memLp 2 (.of_compactSpace _)).coeFn_toLp

end FurtherProofs.Orbifold
