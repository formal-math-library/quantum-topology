/-
The left side of the Seiberg-Witten equations is a smooth section.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.SpinorBound

/-!
# Smoothness of the Seiberg-Witten equations

The curvature of a connection on the determinant line of a spin-c structure is a smooth two-form.
For a smooth pair the left side of the Seiberg-Witten equations is a smooth section.

## Main definition

* `FurtherProofs.MonopoleKnot.SpincBundle.curvatureForm`: the curvature as a two-form.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.contMDiffAt_gaugeCurvature`: the curvature of a metric
  bundle is smooth in the gauges.
* `FurtherProofs.MonopoleKnot.SpincBundle.isSmooth_curvatureForm`: the two-form is smooth.
* `FurtherProofs.MonopoleKnot.SpincBundle.isSmooth_equation`: the left side of the equations.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

namespace InstantonKnot.MetricBundle

variable {n : ℕ} {T : MetricFrame I M n} {k : T.Index} {x : M}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The curvature in a gauge is smooth. -/
theorem contMDiffAt_gaugeCurvature (F : MetricBundle T V) (hk : x ∈ T.source k) (i j : Fin n) :
    ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞ (F.gaugeCurvature k i j) x := by
  have h1 (i : Fin n) := F.contMDiffAt_gaugeForm hk i
  have h2 (i j : Fin n) : ContMDiffAt I 𝓘(ℝ, V →L[ℝ] V) ∞
      (frameDeriv (T.gauge k) i (F.gaugeForm k j)) x := contMDiffAt_frameDeriv
    ((T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) (h1 j)
  exact (((h2 i j).sub (h2 j i)).add (((h1 i).clm_comp (h1 j)).sub ((h1 j).clm_comp (h1 i)))).sub
    (contMDiffAt_finsetSum fun m _ => (T.contMDiffAt_bracket hk i j m).smul (h1 m))

end InstantonKnot.MetricBundle

namespace MonopoleKnot

open InstantonKnot

/-- The pairing of a spinor with itself is its square. -/
theorem spinorPairing_self (p : ℍ[ℝ]) :
    spinorPairing p p = toLp 2 (Fin.cons 0 fun i => 2 * spinorSquare p i) := by
  have h1 (q : ℍ[ℝ]) : Quaternion.linearIsometryEquivTuple q =
      toLp 2 ![q.re, q.imI, q.imJ, q.imK] := rfl
  have h2 : (p * (Complex.I : ℍ[ℝ]) * star p).re = 0 := by
    simp
    ring
  rw [spinorPairing_apply, phase_apply, h1, h2]
  ext i
  refine Fin.cases rfl (fun i => ?_) i
  fin_cases i <;> exact (mul_div_cancel₀ _ two_ne_zero).symm

namespace SpincBundle

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M] {T : MetricFrame I M 4} {k : T.Index}
  {x : M} (S : SpincBundle T) {a : M → PiLp 2 fun _ : Fin 4 => ℝ} {u : M → PairSpace}

/-- The curvature of the determinant line in a gauge. -/
theorem sum_turn_lineCurvature (hk : x ∈ T.source k) (i j : Fin 4) :
    ∑ a, ∑ b, (T.turn k x i a * T.turn k x j b) • S.lineCurvature a b x =
      -LinearMap.trace ℝ ℍ[ℝ] ((S.plus.gaugeCurvature k i j x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ
        phase Complex.I) / 4 := by
  set U := (S.plus.turn k x).toLinearEquiv
  have h1 : (S.plus.gaugeCurvature k i j x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I =
      U.conj (∑ a, ∑ b, (T.turn k x i a * T.turn k x j b) •
        ((S.plus.curvatureMap a b x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I)) := by
    ext p : 1
    obtain ⟨p, rfl⟩ := U.surjective p
    have h2 := S.plus.sum_turn_curvatureMap hk i j (phase Complex.I p)
    rw [S.isParallel_plus.turn hk] at h2
    simp only [LinearMap.comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
    exact h2.symm
  rw [h1, LinearMap.trace_conj']
  simp only [map_sum, map_smul, lineCurvature, smul_eq_mul, Finset.sum_div, neg_div,
    ← Finset.sum_neg_distrib, mul_neg, mul_div_assoc]

/-- The curvature of the determinant line is smooth. -/
private theorem isSmooth_lineCurvature : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth fun x =>
    toLp 2 fun i => toLp 2 fun j => S.lineCurvature i j x := fun k x hx => by
  have h1 (i j : Fin 4) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y => -LinearMap.trace ℝ ℍ[ℝ]
      ((S.plus.gaugeCurvature k i j y : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I) / 4) x := by
    let L : (ℍ[ℝ] →L[ℝ] ℍ[ℝ]) →ₗ[ℝ] ℝ := LinearMap.trace ℝ ℍ[ℝ] ∘ₗ
      (LinearMap.lcomp ℝ ℍ[ℝ] (phase Complex.I)) ∘ₗ ContinuousLinearMap.coeLM ℝ
    exact (L.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
      (S.plus.contMDiffAt_gaugeCurvature hx i j)).neg.div_const 4
  refine ContMDiffAt.contMDiffWithinAt (((PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x
    (contMDiffAt_pi_space.2 fun i => (PiLp.contDiff_toLp (n := ∞)).contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_space.2 fun j => h1 i j))).congr_of_eventuallyEq ?_)
  filter_upwards [(T.isOpen_source k).mem_nhds hx] with y hy
  refine PiLp.ext fun i => PiLp.ext fun j => Eq.trans ?_ (S.sum_turn_lineCurvature hy i j)
  have h2 (L : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) :
      (MetricBundle.trivial T ℝ).forms.forms.turn k y L i j =
        (∑ a, T.turn k y i a • (MetricBundle.trivial T ℝ).forms.turn k y (L a)) j := rfl
  have h3 (v : PiLp 2 fun _ : Fin 4 => ℝ) : (MetricBundle.trivial T ℝ).forms.turn k y v j =
      ∑ b, T.turn k y j b • v b := rfl
  rw [MetricBundle.read, h2]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, h3, Finset.smul_sum, smul_smul]

/-- The curvature of the determinant line for another connection. -/
theorem lineCurvature_twist (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) (i j : Fin 4)
    (x : M) : (S.twist ha).lineCurvature i j x = S.curvature a i j x := by
  have h1 : (((S.twist ha).plus.curvatureMap i j x : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ
      phase Complex.I = (S.plus.curvatureMap i j x : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) ∘ₗ phase Complex.I -
        (MetricBundle.trivial T ℝ).extDeriv a i j x • LinearMap.id := by
    ext p : 1
    have h2 : phase Complex.I (phase Complex.I p) = -p := by
      rw [← phase_mul, Complex.I_mul_I, phase_eq]
      simp
    have h3 := S.plus_curvatureMap_twist ha (x := x) i j (phase Complex.I p)
    rw [h2, smul_neg, ← sub_eq_add_neg] at h3
    exact h3
  rw [lineCurvature, h1, map_sub, map_smul, LinearMap.trace_id, Quaternion.finrank_eq_four,
    curvature, lineCurvature]
  simp only [smul_eq_mul]
  push_cast
  ring

/-- The curvature of the determinant line for the connection given by the form `a`. -/
def curvatureForm (a : M → PiLp 2 fun _ : Fin 4 => ℝ) (x : M) :
    PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ :=
  toLp 2 fun i => toLp 2 fun j => S.curvature a i j x

/-- **The curvature of the determinant line is a smooth two-form.** -/
theorem isSmooth_curvatureForm (ha : (MetricBundle.trivial T ℝ).forms.IsSmooth a) :
    (MetricBundle.trivial T ℝ).forms.forms.IsSmooth (S.curvatureForm a) := by
  have h := (S.twist ha).isSmooth_lineCurvature
  simp only [lineCurvature_twist] at h
  exact h

/-- **The left side of the Seiberg-Witten equations is a smooth section.** -/
theorem isSmooth_equation (hu : S.pairs.IsSmooth u) : S.targets.IsSmooth (S.equation u) := by
  obtain ⟨ha, hφ⟩ := MetricBundle.isSmooth_prod.1 hu
  refine MetricBundle.isSmooth_prod.2 ⟨?_, ?_⟩
  · have h1 := (isParallelSymbol_iff.1
      (MetricBundle.trivial T ℝ).isParallelSymbol_valueSymbol).isSmooth
        ((S.isSmooth_curvatureForm ha).const_smul (1 / 2))
    have h2 := (S.isParallelPairing_spinorPairing.isSmooth hφ hφ).const_smul (1 / 2)
    refine (congrArg (MetricBundle.trivial T ℝ).values.IsSmooth (funext fun x => ?_)).mp (h1.add h2)
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, sum_valueSymbol]
    have h3 (i j : Fin 4) := S.curvature_swap (a := fun y => (u y).fst) i j x
    ext i
    rw [spinorPairing_self]
    refine Fin.cases ?_ (fun i => ?_) i
    · have h4 (i : Fin 4) : S.curvature (fun y => (u y).fst) i i x = 0 := by linarith [h3 i i]
      show (∑ k, 1 / 2 * S.curvature (fun y => (u y).fst) k k x) + 1 / 2 * (0 : ℝ) = 0
      simp [h4]
    · show PropertyP.selfDual (fun j k => 1 / 2 * S.curvature (fun y => (u y).fst) j k x -
        1 / 2 * S.curvature (fun y => (u y).fst) k j x) i + 1 / 2 * (2 * spinorSquare (u x).snd i) =
          PropertyP.selfDual (fun j k => S.curvature (fun y => (u y).fst) j k x) i +
            spinorSquare (u x).snd i
      simp only [PropertyP.selfDual, h3 _ 0, h3 (i + 2).succ]
      ring
  · have h1 := (isParallelSymbol_iff.1 (S.twist ha).isParallelSymbol_cliffordSymbol).isSmooth
      (MetricBundle.isSmooth_gradient (F := (S.twist ha).plus) hφ)
    refine (congrArg (S.twist ha).minus.IsSmooth (funext fun x => ?_)).mp h1
    simp only [ContinuousLinearMap.coe_coe, symbolMap_apply, MetricBundle.gradient_apply,
      plus_deriv_twist]
    rfl

end SpincBundle

end MonopoleKnot

end FurtherProofs
