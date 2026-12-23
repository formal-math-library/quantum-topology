/-
Gauge transformations of class `C²` and their action on connections and curvature.
-/
import Canon.Lemmas.InstantonFloer.Closed.GaugeCalculus
import Canon.Lemmas.SeibergWitten.GaugeGroup.Commutator

/-!
# Transforms by functions of class `C²`

On a closed framed three-manifold let `g` be a quaternionic function of class `C²` without zeros, of
any norm.  The transform `g⁻¹ b g + g⁻¹ dg` of a one-form of class `C¹` is of class `C¹` and has the
curvature `g⁻¹ F g`.

* `FurtherTheory.EmptyLink.deriv_deriv_sub`: the commutators of the fields of the frame.
* `FurtherTheory.EmptyLink.starCurvature_gaugeTransform_of_ne_zero`: the curvature.
-/

open Set MeasureTheory Module Manifold InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {b : Form M} {g : M → ℍ[ℝ]}

/-- The derivatives along the frame of a function of class `C²` are of class `C¹`. -/
theorem contMDiff_deriv_of_two (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (e.deriv i g) := by
  have h1 : ContMDiff (𝓡 3) (𝓘(ℝ, ℍ[ℝ])).tangent 1
      fun x => tangentMap (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g (⟨x, e.toFun i x⟩ : TangentBundle (𝓡 3) M) :=
    (hg.contMDiff_tangentMap (m := 1) (by norm_num)).comp
      ((e.contMDiff_toFun i).of_le (by simp))
  have h2 := (contMDiff_tangentBundleModelSpaceHomeomorph (I := 𝓘(ℝ, ℍ[ℝ])) (n := 1)).comp h1
  rw [← modelWithCornersSelf_prod] at h2
  exact (ContinuousLinearMap.snd ℝ ℍ[ℝ] ℍ[ℝ]).contMDiff.comp h2

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The commutator of the fields of the frame** on functions of class `C²`. -/
theorem deriv_deriv_sub (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g) (i j : Fin 3) (x : M) :
    e.deriv i (e.deriv j g) x - e.deriv j (e.deriv i g) x =
      ∑ l, structureFunction e.isFrame i j l x • e.deriv l g x := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  have := isOpenPosMeasure_frameVolume e.isFrame
  have hL : ∀ {f : M → ℍ[ℝ]}, Continuous f → MemLp f 2 (frameVolume e.toFun) := fun hf =>
    hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd := fun i => contMDiff_deriv_of_two (e := e) hg i
  have hdd : ∀ i j, Continuous (e.deriv i (e.deriv j g)) := fun i j =>
    continuous_frameDeriv (e.contMDiff_toFun i).continuous (hd j) le_rfl
  have h := weakFrameDeriv_commutator e.isFrame (f := g) (g := fun i => e.deriv i g)
    (g₂ := fun i j => e.deriv i (e.deriv j g)) (hL hg.continuous) (fun i => hL (hd i).continuous)
    (fun i => isWeakFrameDeriv_frameDeriv e.isFrame i (hg.of_le (by norm_num)))
    (fun i j => hL (hdd i j)) (fun i j => isWeakFrameDeriv_frameDeriv e.isFrame i (hd j)) i j
  exact congrFun ((((hdd i j).sub (hdd j i)).ae_eq_iff_eq (frameVolume e.toFun)
    (continuous_finsetSum _ fun l _ => (contMDiff_structureFunction e.isFrame i j l).continuous.smul
      (hd l).continuous)).1 h) x

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The inverse of a quaternionic function without zeros is as regular as the function. -/
theorem contMDiff_inv_of_ne_zero {n : WithTop ℕ∞} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n g)
    (h0 : ∀ x, g x ≠ 0) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n fun x => (g x)⁻¹ := fun x => by
  have h : ContDiffAt ℝ n (fun q : ℍ[ℝ] => q⁻¹) (g x) := by
    simpa only [Ring.inverse_eq_inv'] using!
      contDiffAt_ringInverse ℝ (n := n) (Units.mk0 (g x) (h0 x))
  exact h.comp_contMDiffAt (hg x)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The derivative of the inverse. -/
theorem deriv_inv_of_ne_zero (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 g) (h0 : ∀ x, g x ≠ 0) (i : Fin 3)
    (x : M) : e.deriv i (fun y => (g y)⁻¹) x = -((g x)⁻¹ * e.deriv i g x) * (g x)⁻¹ := by
  have h1 := e.deriv_fun_mul i (((contMDiff_inv_of_ne_zero hg h0) x).mdifferentiableAt one_ne_zero)
    ((hg x).mdifferentiableAt one_ne_zero)
  rw [funext fun y => inv_mul_cancel₀ (h0 y), show e.deriv i (fun _ : M => (1 : ℍ[ℝ])) x = 0 from
    frameDeriv_fun_const e.toFun i 1 x] at h1
  rw [eq_mul_inv_iff_mul_eq₀ (h0 x)]
  exact eq_neg_of_add_eq_zero_right h1.symm

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- Products of quaternionic functions of class `C^n`. -/
theorem contMDiff_mul_quaternion {n : WithTop ℕ∞} {p q : M → ℍ[ℝ]}
    (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n p) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n q) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) n fun x => p x * q x :=
  (ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff (hp.prodMk_space hq)

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The transform by a function of class `C²` without zeros. -/
theorem contMDiff_gaugeTransform (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g) (h0 : ∀ x, g x ≠ 0)
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a)) (i : Fin 3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (gaugeTransform e g b i) := by
  have hg1 := hg.of_le (m := 1) (by norm_num)
  have hi := contMDiff_inv_of_ne_zero hg1 h0
  exact (contMDiff_mul_quaternion (contMDiff_mul_quaternion hi (hb i)) hg1).add
    (contMDiff_mul_quaternion hi (contMDiff_deriv_of_two hg i))

/-- **The curvature of a transform** by a function of class `C²` without zeros. -/
theorem starCurvature_gaugeTransform_of_ne_zero (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 2 g)
    (h0 : ∀ x, g x ≠ 0) (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 (b a)) (a : Fin 3) (x : M) :
    starCurvature e (gaugeTransform e g b) a x = (g x)⁻¹ * starCurvature e b a x * g x := by
  have hg1 := hg.of_le (m := 1) (by norm_num)
  have hi := contMDiff_inv_of_ne_zero hg1 h0
  have hd : ∀ {f : M → ℍ[ℝ]}, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) 1 f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) f x := fun hf => (hf x).mdifferentiableAt one_ne_zero
  have hp := fun i => contMDiff_deriv_of_two (e := e) hg i
  have hC : ∀ i j, e.deriv i (gaugeTransform e g b j) x =
      -((g x)⁻¹ * e.deriv i g x * (g x)⁻¹ * b j x * g x) + (g x)⁻¹ * e.deriv i (b j) x * g x +
        (g x)⁻¹ * b j x * e.deriv i g x + (-((g x)⁻¹ * e.deriv i g x * (g x)⁻¹ * e.deriv j g x) +
          (g x)⁻¹ * e.deriv i (e.deriv j g) x) := fun i j => by
    have h1 : e.deriv i (gaugeTransform e g b j) x = e.deriv i (fun y => (g y)⁻¹ * b j y * g y) x +
        e.deriv i (fun y => (g y)⁻¹ * e.deriv j g y) x :=
      e.deriv_fun_add i (hd (contMDiff_mul_quaternion (contMDiff_mul_quaternion hi (hb j)) hg1))
        (hd (contMDiff_mul_quaternion hi (hp j)))
    rw [h1, e.deriv_fun_mul i (hd (contMDiff_mul_quaternion hi (hb j))) (hd hg1),
      e.deriv_fun_mul i (hd hi) (hd (hb j)), e.deriv_fun_mul i (hd hi) (hd (hp j)),
      deriv_inv_of_ne_zero hg1 h0]
    simp only [neg_mul, add_mul]
    abel
  have hc := deriv_deriv_sub (e := e) hg (a + 1) (a + 2) x
  rw [sub_eq_iff_eq_add] at hc
  simp only [starCurvature, hC, hc]
  simp only [gaugeTransform, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    mul_assoc, mul_inv_cancel_left₀ (h0 x)]
  abel

end FurtherTheory.EmptyLink
