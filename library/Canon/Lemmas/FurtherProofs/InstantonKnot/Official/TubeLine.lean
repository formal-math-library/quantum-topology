/-
Complex lines over a three-manifold whose first projection vanishes along a given link.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CurveLine
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The complex line of a link

Let `z` be the disc coordinate of a tube round a link in a three-manifold and `χ` a bump function.
The complex lines through the vectors `(z, χ)` of `ℂ × ℂ` do not depend on `z` far from the link,
so they form a smooth field over the whole manifold, whose first projection vanishes exactly along
the link.

## Main definitions

* `FurtherProofs.InstantonKnot.Official.discCoordinate`: the disc coordinate of a tube.
* `FurtherProofs.InstantonKnot.Official.tubeVector`: the vector `(z, χ)`.

## Main results

* `FurtherProofs.InstantonKnot.Official.isLineOf_carrier`: the lines belong to the link.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter GaugeAnalysis.SphereMarking

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

/-! ### The disc coordinate -/

section Disc

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)

open Classical in
/-- The disc coordinate of a tube, and one off the tube. -/
def discCoordinate (m : M) : ℂ :=
  if h : ∃ p : Fin n × ℝ × ℂ, T p.1 p.2 = m then h.choose.2.2 else 1

theorem discCoordinate_apply (i : Fin n) (p : ℝ × ℂ) : discCoordinate T (T i p) = p.2 := by
  have h : ∃ q : Fin n × ℝ × ℂ, T q.1 q.2 = T i p := ⟨(i, p), rfl⟩
  rw [discCoordinate, dif_pos h]
  exact (T.injective h.choose_spec).2.1

theorem discCoordinate_of_forall_ne {m : M} (h : ∀ i p, T i p ≠ m) : discCoordinate T m = 1 :=
  dif_neg fun ⟨p, hp⟩ => h p.1 p.2 hp

/-- The disc coordinate vanishes exactly along the link. -/
theorem discCoordinate_eq_zero_iff {m : M} : discCoordinate T m = 0 ↔ m ∈ L.carrier := by
  constructor
  · intro h
    by_cases hm : ∃ i p, T i p = m
    · obtain ⟨i, ⟨t, z⟩, rfl⟩ := hm
      rw [discCoordinate_apply] at h
      obtain rfl : z = 0 := h
      exact mem_iUnion.2 ⟨i, t, (T.core i t).symm⟩
    · push Not at hm
      rw [discCoordinate_of_forall_ne T hm] at h
      exact absurd h one_ne_zero
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    rw [← T.core i t, discCoordinate_apply]

/-- A smooth function of the disc coordinate which is constant off the unit disc is smooth. -/
theorem contMDiff_comp_discCoordinate [T2Space M] {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {F : ℂ → W} (hF : ContDiff ℝ ∞ F) (h1 : ∀ z, 1 ≤ ‖z‖ → F z = F 1) :
    ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ fun m => F (discCoordinate T m) := by
  have := L.isManifold
  intro m
  by_cases hm : ∃ i p, T i p = m
  · obtain ⟨i, p, rfl⟩ := hm
    obtain ⟨g, -, hg, hTg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
      ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun y => F (g y).2) ?_ ?_
    · exact (hF.comp contDiff_snd).contMDiff.contMDiffAt.comp _ hg
    · filter_upwards [hTg] with y hy
      rw [← discCoordinate_apply T i (g y), hy]
  · push Not at hm
    refine contMDiffAt_const (c := F 1) |>.congr_of_eventuallyEq ?_
    have hmc : m ∉ T.closedTube := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hm i p hp
    filter_upwards [T.isClosed_closedTube.isOpen_compl.mem_nhds hmc] with y hy
    by_cases h : ∃ i p, T i p = y
    · obtain ⟨i, p, rfl⟩ := h
      rw [discCoordinate_apply]
      refine h1 _ (not_lt.1 fun hp => hy (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, ?_⟩, rfl⟩))
      exact mem_closedBall_zero_iff.2 hp.le
    · push Not at h
      rw [discCoordinate_of_forall_ne T h]

end Disc

/-! ### The vectors of the line -/

/-- The vector `(z, χ)` of the disc coordinate and a bump function. -/
def tubeVector (z : ℂ) : ℂ × ℂ := (z, (Real.smoothTransition (2 - 4 * Complex.normSq z) : ℂ))

theorem tubeVector_fst (z : ℂ) : (tubeVector z).1 = z := rfl

/-- Near the core the bump function is one. -/
theorem tubeVector_snd {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : (tubeVector z).2 = 1 := by
  have h1 : 1 ≤ 2 - 4 * Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  show (Real.smoothTransition (2 - 4 * Complex.normSq z) : ℂ) = 1
  rw [Real.smoothTransition.one_of_one_le h1, Complex.ofReal_one]

/-- Off the unit disc it is zero. -/
theorem tubeVector_snd_eq_zero {z : ℂ} (h : 1 ≤ ‖z‖) : (tubeVector z).2 = 0 := by
  have h1 : 2 - 4 * Complex.normSq z ≤ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith
  show (Real.smoothTransition (2 - 4 * Complex.normSq z) : ℂ) = 0
  rw [Real.smoothTransition.zero_of_nonpos h1, Complex.ofReal_zero]

theorem tubeVector_ne_zero (z : ℂ) : tubeVector z ≠ 0 := fun h => by
  obtain rfl : z = 0 := congrArg Prod.fst h
  have h1 : (tubeVector 0).2 = 0 := congrArg Prod.snd h
  rw [tubeVector_snd (by simp)] at h1
  exact one_ne_zero h1

theorem contDiff_tubeVector : ContDiff ℝ ∞ tubeVector := by
  refine contDiff_id.prodMk (Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ?_))))
  rw [show ⇑Complex.normSq = fun z : ℂ => ‖z‖ ^ 2 from funext Complex.normSq_eq_norm_sq]
  exact contDiff_norm_sq ℝ

/-! ### The lines -/

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

theorem contDiff_unitPair_tubeVector (a b : Fin 2) :
    ContDiff ℝ ∞ fun z => unitPair (tubeVector z) a * conj (unitPair (tubeVector z) b) := by
  have h (a : Fin 2) : ContDiff ℝ ∞ fun z => unitPair (tubeVector z) a :=
    contDiff_iff_contDiffAt.2 fun z =>
      (contDiffAt_unitPair (tubeVector_ne_zero z) a).comp z contDiff_tubeVector.contDiffAt
  exact (h a).mul (Complex.conjCLE.contDiff.comp (h b))

theorem contMDiff_unitPair_discCoordinate (T : Knot.Tube L) (a b : Fin 2) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun m => unitPair (tubeVector (discCoordinate T m)) a *
      conj (unitPair (tubeVector (discCoordinate T m)) b) := by
  refine contMDiff_comp_discCoordinate T (contDiff_unitPair_tubeVector a b) fun z hz => ?_
  have key {z : ℂ} (hz : 1 ≤ ‖z‖) : unitPair (tubeVector z) 1 = 0 ∧
      unitPair (tubeVector z) 0 * conj (unitPair (tubeVector z) 0) = 1 := by
    have h0 : unitPair (tubeVector z) 1 = 0 := by simp [unitPair, tubeVector_snd_eq_zero hz]
    have h1 := sum_unitPair (tubeVector_ne_zero z)
    rw [Fin.sum_univ_two, h0, zero_mul, add_zero] at h1
    exact ⟨h0, h1⟩
  have h1 := key hz
  have h2 := key (z := 1) (by simp)
  fin_cases a <;> fin_cases b <;> simp [h1.1, h1.2, h2.1, h2.2]

/-- Along the link the line turns as the disc coordinate does. -/
theorem mfderiv_unitPair_discCoordinate (T : Knot.Tube L) (k : Fin n) (t : ℝ) (v : ℝ × ℂ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun m => unitPair (tubeVector (discCoordinate T m)) 0 *
      conj (unitPair (tubeVector (discCoordinate T m)) 1)) (T k (t, 0))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T k) (t, 0) v) = v.2 := by
  have hu : unitPair (tubeVector 0) 1 = 1 := by
    simp [unitPair, lengthSq, tubeVector_fst, tubeVector_snd]
  have hmul : (fun p : ℝ × ℂ => unitPair (tubeVector p.2) 0 * conj (unitPair (tubeVector p.2) 1))
      =ᶠ[𝓝 (t, 0)]
        fun p => p.2 * (unitPair (tubeVector p.2) 1 * conj (unitPair (tubeVector p.2) 1)) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ)
      (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
    have hp' : ‖p.2‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hp
    simp only [unitPair, tubeVector_fst, tubeVector_snd hp', Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.real_smul]
    ring
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((t, 0) : ℝ × ℂ))).mul
    ((((contDiff_unitPair_tubeVector 1 1).comp contDiff_snd).differentiable
      (by simp)) (t, 0)).hasFDerivAt |>.congr_of_eventuallyEq hmul
  have hc := mfderiv_comp ((t, 0) : ℝ × ℂ)
    ((contMDiff_unitPair_discCoordinate T 0 1).mdifferentiableAt (by simp))
    ((T.contMDiff_self k).mdifferentiableAt (by simp))
  have he : ((fun m => unitPair (tubeVector (discCoordinate T m)) 0 *
      conj (unitPair (tubeVector (discCoordinate T m)) 1)) ∘ T k) =
        fun p => unitPair (tubeVector p.2) 0 * conj (unitPair (tubeVector p.2) 1) :=
    funext fun p => by simp only [Function.comp_apply, discCoordinate_apply]
  rw [he, mfderiv_eq_fderiv, hd.fderiv] at hc
  refine (congrArg (fun L : ℝ × ℂ →L[ℝ] ℂ => L v) hc).symm.trans ?_
  simp [hu]

/-- The lines of a link with a tube. -/
theorem isLineOf_carrier (T : Knot.Tube L) : IsLineOf (𝓡 3) L.carrier fun m =>
    Matrix.of fun a b => unitPair (tubeVector (discCoordinate T m)) a *
      conj (unitPair (tubeVector (discCoordinate T m)) b) := by
  refine ⟨⟨contMDiff_unitPair_discCoordinate T, fun m =>
    ⟨_, sum_unitPair (tubeVector_ne_zero _), fun a b => rfl⟩⟩, fun m => ?_, fun m hm v => ?_⟩
  · have h1 := (Real.sqrt_pos.2 (lengthSq_pos (tubeVector_ne_zero (discCoordinate T m)))).ne'
    rw [← discCoordinate_eq_zero_iff T]
    simp [unitPair, h1, tubeVector_fst]
  · obtain ⟨k, t, rfl⟩ := mem_iUnion.1 hm
    rw [← T.core]
    exact ⟨_, mfderiv_unitPair_discCoordinate T k t (0, v)⟩

end FurtherProofs.InstantonKnot.Official

end
