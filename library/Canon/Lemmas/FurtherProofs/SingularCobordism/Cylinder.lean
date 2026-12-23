/-
The cylinder over the three-sphere as a manifold over a cobordism.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.SingularCobordism.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.Geometry.FrameStructure
import Canon.Lemmas.FurtherProofs.SingularForms.Sphere

/-!
# Cylinders over the three-sphere

Let a manifold over the complement of a link in the three-sphere have a frame and a bundle which are
given by matrices and by a connection form.  Then the cylinder over it is a manifold over the
product of the line with this complement, and its frame and its bundle do not depend on the time.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.isCobordismReading_cylinder`: manifolds.
* `FurtherProofs.Orbifold.IsSphere.isCobordismReading_cylinder`: orbifolds.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Manifold

namespace FurtherProofs

/-- **The cylinder over a manifold over the three-sphere.** -/
theorem InstantonKnot.IsReading.isCobordismReading_cylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {T : InstantonKnot.MetricFrame I N 3}
    {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {F : InstantonKnot.QuaternionBundle T} {p : N → ℍ[ℝ]}
    (h : InstantonKnot.IsReading V G A₀ R F p) :
    InstantonKnot.IsCobordismReading (fun _ => V) (fun _ x => productGram (G x)) (fun _ => (0, A₀))
      (fun _ x => productGram (R x)) F.cylinder (Prod.map id p) where
  contMDiff := contMDiff_fst.prodMk_space (h.contMDiff.comp contMDiff_snd)
  norm_eq_one y := h.norm_eq_one y.2
  isOpen := h.isOpen.preimage continuous_snd
  isSmoothOver μ ν := by
    refine Fin.cases (Fin.cases contDiffOn_const (fun _ => contDiffOn_const) ν) (fun i =>
      Fin.cases contDiffOn_const (fun a => ?_) ν) μ
    exact (h.smoothOn i a).comp contDiff_snd.contDiffOn fun _ hq => hq
  mul_mul_transpose hx := by
    rw [SingularCube.transpose_productGram, ← SingularCube.productGram_mul,
      ← SingularCube.productGram_mul, h.mul_mul_transpose hx, SingularCube.productGram_one]
  det_pos hx := by
    rw [SingularCube.det_productGram]
    exact h.det_pos hx
  apply_zero_succ a _ := rfl
  mfderiv_frame {y} μ hy := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Prod.fst y (ContinuousLinearMap.fst ℝ ℝ E) :=
      hasMFDerivAt_fst y
    have h2 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (fun q => p q.2) y
        ((mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y.2 : E →L[ℝ] ℍ[ℝ]).comp (ContinuousLinearMap.snd ℝ ℝ E)) :=
      (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp y (hasMFDerivAt_snd y)
    have h3 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × ℍ[ℝ]) (Prod.map id p) y
        ((ContinuousLinearMap.fst ℝ ℝ E).prod
          ((mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y.2 : E →L[ℝ] ℍ[ℝ]).comp (ContinuousLinearMap.snd ℝ ℝ E))) :=
      ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
    rw [h3.mfderiv]
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl (h.mfderiv_frame i hy)) μ
    refine (map_zero (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y.2)).trans ?_
    show 0 = ∑ a, (0 : ℝ) • (p y.2 * imUnit a)
    simp
  exists_gauge {y} hy := by
    obtain ⟨k, hk, h1⟩ := h.exists_gauge hy
    refine ⟨k, hk, fun z hz => ⟨(h1 z.2 hz).1, ?_, (h1 z.2 hz).2.2.1, fun μ => ?_⟩⟩
    · refine (congrArg InstantonKnot.cylinderTurn (h1 z.2 hz).2.1).trans ?_
      ext i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [Matrix.one_apply, (Fin.succ_ne_zero _).symm]
    · refine Eq.trans ?_ (Fin.sum_univ_succ _).symm
      refine Fin.cases ?_ (fun i => ?_) μ
      · have h2 : InstantonKnot.innerPart 0 = 0 :=
          QuaternionAlgebra.ext rfl (zero_div 2) (zero_div 2) (zero_div 2)
        refine h2.trans ?_
        show 0 = (1 : ℝ) • (0 : ℍ[ℝ]) + ∑ a, (0 : ℝ) • A₀ a (p z.2)
        simp
      · refine ((h1 z.2 hz).2.2.2 i).trans ?_
        show _ = (0 : ℝ) • (0 : ℍ[ℝ]) + ∑ a, R (p z.2) i a • A₀ a (p z.2)
        rw [smul_zero, zero_add]

/-- **The cylinder over the three-sphere** as a manifold over `ℝ × S³`. -/
theorem Orbifold.IsSphere.isCobordismReading_cylinder {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {T : Orbifold.MetricFrame I X 3} {F : Orbifold.QuaternionBundle T}
    {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {r : X → ℍ[ℝ]} (h : Orbifold.IsSphere V G A₀ R F r) :
    InstantonKnot.IsCobordismReading (fun _ => V) (fun _ x => productGram (G x)) (fun _ => (0, A₀))
      (fun _ x => productGram (R x)) F.cylinder.onCover (Prod.map id r ∘ OrbifoldSpace.proj) :=
  h.isReading.isCobordismReading_cylinder

end FurtherProofs
