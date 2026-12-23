/-
Functions and one-forms over a cobordism as sections over a manifold above it.
-/
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic

/-!
# Sections over the complement of a surface

Functions on an open part of `ℝ × S³` which are smooth there give smooth functions on a manifold
above it, whose derivatives along the orthonormal frame are combinations of those along the frame
`(∂/∂t, e₁, e₂, e₃)`.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.contMDiffAt_comp`,
  `FurtherProofs.InstantonKnot.IsCobordismReading.frameDeriv_comp`: functions.
* `FurtherProofs.InstantonKnot.IsCobordismReading.frameDeriv_comp_of_differentiableAt`: functions
  near one point.
* `FurtherProofs.InstantonKnot.IsCobordismReading.isSmoothAt_readPath`: one-forms.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Manifold Filter Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

section Derivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : ℝ → ℍ[ℝ] → V) (q : ℝ × ℍ[ℝ])

theorem surfaceDeriv_single_zero :
    surfaceDeriv f q (Pi.single 0 1) = deriv (fun s => f s q.2) q.1 := by
  simp [surfaceDeriv, fun a : Fin 3 => Fin.succ_ne_zero a]

theorem surfaceDeriv_single_succ (a : Fin 3) :
    surfaceDeriv f q (Pi.single a.succ 1) = SingularInstanton.frameDeriv a (f q.1) q.2 := by
  simp [surfaceDeriv, Pi.single_apply, fun a : Fin 3 => (Fin.succ_ne_zero a).symm]

theorem surfaceDeriv_eq_sum (w : Fin 4 → ℝ) :
    surfaceDeriv f q w = ∑ μ, w μ • surfaceDeriv f q (Pi.single μ 1) := by
  simp only [Fin.sum_univ_succ (n := 3), surfaceDeriv_single_zero, surfaceDeriv_single_succ]
  rfl

end Derivatives

namespace IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 4} {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath}
  {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]} {y : N} {V : Type*} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {f : ℝ → ℍ[ℝ] → V}

/-- The extension of a smooth function which is constant along rays is smooth. -/
theorem contDiffAt_radial (h : IsCobordismReading W G A₀ R F p) (hf : IsSmoothOver W f)
    (hy : (p y).2 ∈ W (p y).1) :
    ContDiffAt ℝ ∞ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) (p y) := by
  have h1 : p y ∈ {q : ℝ × ℍ[ℝ] | ‖q.2‖⁻¹ • q.2 ∈ W q.1} := by simpa [h.norm_eq_one y] using hy
  exact (hf _ h1).contDiffAt (h.isOpen.mem_nhds h1)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- A function on the manifold as the composition with an extension. -/
private theorem comp_eq (h : IsCobordismReading W G A₀ R F p) (f : ℝ → ℍ[ℝ] → V) :
    (fun z => f (p z).1 (p z).2) = (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) ∘ p :=
  funext fun z => by simp [h.norm_eq_one z]

/-- Smooth functions give smooth functions on the manifold. -/
theorem contMDiffAt_comp (h : IsCobordismReading W G A₀ R F p) (hf : IsSmoothOver W f)
    (hy : (p y).2 ∈ W (p y).1) : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun z => f (p z).1 (p z).2) y := by
  rw [h.comp_eq f]
  exact (h.contDiffAt_radial hf hy).comp_contMDiffAt h.contMDiff.contMDiffAt

/-- The derivatives along the orthonormal frame at one point. -/
theorem frameDeriv_comp_of_differentiableAt (h : IsCobordismReading W G A₀ R F p)
    (h1 : DifferentiableAt ℝ (fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)) (p y))
    (hy : (p y).2 ∈ W (p y).1) (μ : Fin 4) :
    Manifold.frameDeriv T.frame μ (fun z => f (p z).1 (p z).2) y =
      surfaceDeriv f (p y) (R (p y).1 (p y).2 μ) := by
  set g := fun q : ℝ × ℍ[ℝ] => f q.1 (‖q.2‖⁻¹ • q.2)
  rw [h.comp_eq f, Manifold.frameDeriv, mfderiv_comp y h1.mdifferentiableAt
    (h.contMDiff.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply,
    h.mfderiv_frame μ hy, mfderiv_eq_fderiv]
  have h2 : HasDerivAt (fun s => f s (p y).2) (fderiv ℝ g (p y) (1, 0)) (p y).1 := by
    have h3 : HasDerivAt (fun s : ℝ => (s, (p y).2)) ((1, 0) : ℝ × ℍ[ℝ]) (p y).1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have h4 := HasFDerivAt.comp_hasDerivAt (p y).1 (l := g) h1.hasFDerivAt h3
    refine h4.congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [g, h.norm_eq_one y]
  have h3 (a : Fin 3) : SingularInstanton.frameDeriv a (f (p y).1) (p y).2 =
      fderiv ℝ g (p y) (0, (p y).2 * imUnit a) := by
    have h4 : HasFDerivAt (fun x => g ((p y).1, x))
        ((fderiv ℝ g (p y)).comp (ContinuousLinearMap.inr ℝ ℝ ℍ[ℝ])) (p y).2 :=
      HasFDerivAt.comp (p y).2 (g := g) h1.hasFDerivAt (hasFDerivAt_prodMk_right _ _)
    rw [← frameDeriv_radial a (f (p y).1) (h.norm_eq_one y), frameDeriv_eq_of_hasFDerivAt a h4]
    rfl
  have h4 : ((R (p y).1 (p y).2 μ 0, ∑ a : Fin 3, R (p y).1 (p y).2 μ a.succ •
      ((p y).2 * imUnit a)) : ℝ × ℍ[ℝ]) = R (p y).1 (p y).2 μ 0 • ((1, 0) : ℝ × ℍ[ℝ]) +
        ∑ a : Fin 3, R (p y).1 (p y).2 μ a.succ • ((0, (p y).2 * imUnit a) : ℝ × ℍ[ℝ]) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [surfaceDeriv, h2.deriv]
  simp only [h3]
  refine (congrArg (fderiv ℝ g (p y)) h4).trans ?_
  simp only [map_add, map_smul, map_sum]

/-- **The derivatives along the orthonormal frame.** -/
theorem frameDeriv_comp (h : IsCobordismReading W G A₀ R F p) (hf : IsSmoothOver W f)
    (hy : (p y).2 ∈ W (p y).1) (μ : Fin 4) :
    Manifold.frameDeriv T.frame μ (fun z => f (p z).1 (p z).2) y =
      surfaceDeriv f (p y) (R (p y).1 (p y).2 μ) :=
  h.frameDeriv_comp_of_differentiableAt ((h.contDiffAt_radial hf hy).differentiableAt (by simp))
    hy μ

/-- The components of smooth one-forms. -/
theorem contMDiffAt_component (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) (μ : Fin 4) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => readPath R p u z μ) y := by
  change ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
    (fun z => ∑ ν, R (p z).1 (p z).2 μ ν • component u ν (p z).1 (p z).2) y
  exact contMDiffAt_finsetSum fun ν _ => (h.contMDiffAt_comp (h.isSmoothOver μ ν) hy).smul
    (h.contMDiffAt_comp (hu ν) hy)

/-- **Smooth one-forms.** -/
theorem isSmoothAt_readPath [CompleteSpace E] (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) :
    F.forms.IsSmoothAt (readPath R p u) y := by
  obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
  have h3 := (PiLp.contDiff_toLp (p := 2) (n := ∞)).contMDiff.contMDiffAt.comp y
    (contMDiffAt_pi_space.2 (h.contMDiffAt_component hu hy))
  refine (MetricBundle.isSmoothAt_iff hk).2 (h3.congr_of_eventuallyEq ?_)
  filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
  refine PiLp.ext fun i => (F.forms_turn_apply k z _ i).trans ?_
  simp [(h1 z hz).2.1, (h1 z hz).2.2.1, Matrix.one_apply]

end IsCobordismReading

end FurtherProofs.InstantonKnot
