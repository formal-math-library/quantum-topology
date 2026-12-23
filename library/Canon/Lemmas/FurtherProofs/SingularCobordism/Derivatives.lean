/-
Covariant derivatives over the complement of a surface and a sheet in the product of the line and
the three-sphere.
-/
import Canon.InstantonFloer.CobordismSign
import Canon.Lemmas.FurtherProofs.SingularCobordism.RootForm
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections

/-!
# Covariant derivatives over a cobordism

Over the complement of the surface and the sheet of a cobordism the bundle of the singular
connections is the trivial one with the model connection.  A square root of an equation of the
surface gives a map to its double cover, under which the vectors of the orthonormal frame go to
lifts of their images in `ℝ × S³`.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.isDiffAt_and_deriv_eq`: the derivatives.
* `FurtherProofs.InstantonKnot.readPath_apply_eq_formValue`: the components of a one-form.
* `FurtherProofs.Orbifold.frameDeriv_rootPoint`: the frame on the double cover.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter Manifold SingularInstanton
open Metric (sphere)
open FurtherProofs.InstantonKnot (IsCobordismReading readPath)

noncomputable section

namespace FurtherProofs

attribute [local instance] fact_finrank_four

/-- The value of a one-form on a vector of the frame. -/
theorem InstantonKnot.readPath_apply_eq_formValue {N : Type*} (R : Gram4) (p : N → ℝ × ℍ[ℝ])
    (u : PairPath) (y : N) (μ : Fin 4) :
    readPath R p u y μ = formValue u (p y).1 (p y).2 (R (p y).1 (p y).2 μ) :=
  Fin.sum_univ_succ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4}
  {A₀ : PairPath} {F : InstantonKnot.QuaternionBundle T} {y : N}

/-- **The covariant derivatives** of functions over the complement of surface and sheet. -/
theorem InstantonKnot.IsCobordismReading.isDiffAt_and_deriv_eq {p : N → ℝ × ℍ[ℝ]}
    (h : IsCobordismReading W G A₀ R F p) (hy : (p y).2 ∈ W (p y).1)
    {f : N → ℍ[ℝ]} (hf : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) f y) : F.IsDiffAt f y ∧
      ∀ μ, F.deriv μ f y = Manifold.frameDeriv T.frame μ f y + ⁅readPath R p A₀ y μ, f y⁆ := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h2 : F.read k f =ᶠ[𝓝 y] f := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz using (h1 z hz).2.2.1 _
  have h3 : F.IsDiffAt f y := (InstantonKnot.MetricBundle.isDiffAt_iff hk).2
    (hf.congr_of_eventuallyEq h2)
  refine ⟨h3, fun μ => ?_⟩
  have h4 := InstantonKnot.MetricBundle.turn_deriv hk h3 μ
  rw [(h1 y hk).2.2.1, h2.self_of_nhds, F.form_apply, (h1 y hk).2.2.2] at h4
  rw [h4, Manifold.frameDeriv, h2.mfderiv_eq]
  rfl

variable {p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {w : N → ℂ} {S U : Set (ℝ × ℍ[ℝ])}
  {ζ : ℝ → ℍ[ℝ] → ℂ}

/-- The frame in terms of the double cover. -/
theorem Orbifold.frameDeriv_rootPoint (h : IsCobordismReading W G A₀ R F (cylinderPoint ∘ p))
    (hy : toQuaternion (p y).2 ∈ W (p y).1) (hζ : IsSurfaceFunctionOn S U ζ)
    (hU : cylinderPoint (p y) ∈ U) (hw : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ) w y)
    (h0 : w y ≠ 0) (μ : Fin 4) : Manifold.frameDeriv T.frame μ (rootPoint p w) y =
      liftVector (toQuaternion (p y).2) (R (p y).1 (toQuaternion (p y).2) μ) (surfaceDeriv ζ
        (cylinderPoint (p y)) (R (p y).1 (toQuaternion (p y).2) μ) / (2 * w y)) := by
  have hp := hw.eventually_contMDiffAt_proj.self_of_nhds
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × ℍ[ℝ]) cylinderPoint (p y)
      (mfderiv I (𝓘(ℝ, ℝ).prod (𝓡 3)) p y (T.frame μ y)) =
        (R (p y).1 (toQuaternion (p y).2) μ 0, ∑ a : Fin 3,
          R (p y).1 (toQuaternion (p y).2) μ a.succ • (toQuaternion (p y).2 * imUnit a)) := by
    refine Eq.trans ?_ (h.mfderiv_frame μ hy)
    rw [mfderiv_comp y (contMDiff_cylinderPoint.mdifferentiable (by simp) _)
      (hp.mdifferentiableAt (by simp))]
    rfl
  have h2 := hw.two_mul_eq ((contMDiffAt_onCylinder hζ hU).mdifferentiableAt (by simp)) rfl
    (mfderiv_onCylinder hζ hU h1)
  rw [Manifold.frameDeriv, mfderiv_rootPoint hp hw.eventually_contMDiffAt.self_of_nhds,
    ← eq_div_of_mul_eq (mul_ne_zero two_ne_zero h0) ((mul_comm _ _).trans h2)]
  have h3 := (mfderiv_cylinderPoint _).symm.trans h1
  exact Prod.ext (congrArg Prod.fst h3 :) (Prod.ext (congrArg Prod.snd h3 :) rfl)

end FurtherProofs
