/-
The exterior derivative and the curvature of singular forms, read on a manifold over the sphere.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Commutator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.SingularForms.Stars

/-!
# Exterior derivatives and curvature over the complement of a link

The structure functions of the orthonormal frame come from those of the left-invariant frame and
from the derivatives of the turning matrices.  So the exterior derivative and the curvature on the
manifold over the sphere are the Hodge stars of those in the left-invariant frame.

## Main results

* `FurtherProofs.InstantonKnot.IsReading.sum_bracket_mul`: the structure functions.
* `FurtherProofs.InstantonKnot.IsReading.extDeriv_readForm`: the exterior derivative.
* `FurtherProofs.InstantonKnot.IsReading.curvature_readForm`: the curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

private theorem eq_of_sum_smul_mul_imUnit {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {v w : Fin 3 → ℝ}
    (h : ∑ a, v a • (x * imUnit a) = ∑ a, w a • (x * imUnit a)) : v = w := by
  have h1 := norm_sq_sum_smul_mul_imUnit hx (v - w)
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h1.symm.trans (zero_pow two_ne_zero)))

/-- Sums over the pairs of indices as sums over the minors of two rows. -/
private theorem sum_minor_smul {W : Type*} [AddCommGroup W] [Module ℝ W] (v w : Fin 3 → ℝ)
    (B : Fin 3 → Fin 3 → W) : ∑ a, ∑ c, (v c * w a - v a * w c) • B c a =
      ∑ a, (v (a + 1) * w (a + 2) - v (a + 2) * w (a + 1)) •
        (B (a + 1) (a + 2) - B (a + 2) (a + 1)) := by
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd]
  module

/-- The bracket of two combinations of the same quaternions. -/
private theorem lie_sum_smul_sum_smul (v w : Fin 3 → ℝ) (B : Fin 3 → ℍ[ℝ]) :
    ⁅∑ a, v a • B a, ∑ a, w a • B a⁆ =
      ∑ a, (v (a + 1) * w (a + 2) - v (a + 2) * w (a + 1)) • ⁅B (a + 1), B (a + 2)⁆ := by
  simp only [Ring.lie_def, Fin.sum_univ_three, Fin.isValue, zero_add, Fin.reduceAdd, add_mul,
    mul_add, smul_mul_smul_comm]
  module

/-- The bracket of two imaginary quaternions. -/
private theorem lie_sum_imUnit (v w : Fin 3 → ℝ) : ⁅∑ a, v a • imUnit a, ∑ a, w a • imUnit a⁆ =
    ∑ a, (2 * (v (a + 1) * w (a + 2) - v (a + 2) * w (a + 1))) • imUnit a := by
  simp only [lie_sum_smul_sum_smul, lie_imUnit, smul_smul, mul_comm (2 : ℝ)]

/-- The bracket of two combinations of quaternions. -/
private theorem sum_smul_lie_sum_smul (v w : Fin 3 → ℝ) (A b : Fin 3 → ℍ[ℝ]) :
    ⁅∑ a, v a • A a, ∑ a, w a • b a⁆ = ∑ a, ∑ c, (v c * w a) • ⁅A c, b a⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul_sum, smul_sub, Finset.sum_sub_distrib, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  simp only [mul_comm (w _)]

private theorem sum_one_mul_one_smul (f : Fin 3 → Fin 3 → ℍ[ℝ]) (i j : Fin 3) :
    ∑ a, ∑ c, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i a * (1 : Matrix (Fin 3) (Fin 3) ℝ) j c) • f a c =
      f i j := by
  simp only [mul_smul, ← Finset.smul_sum]
  simp [Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 3}
  {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form} {F : QuaternionBundle T} {p : N → ℍ[ℝ]} {y : N}
  {k : T.Index} {b : Form}

namespace IsReading

/-- **The structure functions** of the frame in terms of its rotation from the left-invariant
frame. -/
theorem sum_bracket_mul (h : IsReading V G A₀ R F p) (hk : y ∈ T.source k)
    (hT : ∀ z ∈ T.source k, p z ∈ V ∧ T.turn k z = 1) (i j a : Fin 3) :
    ∑ m, T.bracket k i j m y * R (p y) m a =
      Manifold.frameDeriv T.frame i (fun z => R (p z) j a) y -
        Manifold.frameDeriv T.frame j (fun z => R (p z) i a) y +
        2 * (R (p y) i (a + 1) * R (p y) j (a + 2) - R (p y) i (a + 2) * R (p y) j (a + 1)) := by
  have hX {z} (hz : z ∈ T.source k) (i) : T.gauge k i z = T.frame i z := by
    simp [MetricFrame.gauge, (hT z hz).2, Matrix.one_apply]
  have hp : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ p y := h.contMDiff y
  have hd : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) p y := hp.mdifferentiableAt (by simp)
  have hR (i a) : MDifferentiableAt I 𝓘(ℝ) (fun z => R (p z) i a) y :=
    (h.contMDiffAt_comp (h.smoothOn i a) (hT y hk).1).mdifferentiableAt (by simp)
  have h1 := mfderiv_mlieBracket_apply_of_contMDiffAt (X := T.gauge k)
    (fun i => (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) i j
    (hp.of_le (by norm_cast))
  have h2 (i) : Manifold.frameDeriv T.frame i p y = ∑ a, R (p y) i a • (p y * imUnit a) :=
    h.mfderiv_frame i (hT y hk).1
  have h3 (i j) : Manifold.frameDeriv (T.gauge k) i (Manifold.frameDeriv (T.gauge k) j p) y =
      ∑ a, Manifold.frameDeriv T.frame i (fun z => R (p z) j a) y • (p y * imUnit a) +
        p y * ((∑ a, R (p y) i a • imUnit a) * ∑ a, R (p y) j a • imUnit a) := by
    have h4 : Manifold.frameDeriv (T.gauge k) j p =ᶠ[𝓝 y]
        fun z => ∑ a, R (p z) j a • (p z * imUnit a) := by
      filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
      exact (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) p z) (hX hz j)).trans (h.mfderiv_frame j (hT z hz).1)
    have h5 : Manifold.frameDeriv (T.gauge k) i (Manifold.frameDeriv (T.gauge k) j p) y =
        Manifold.frameDeriv T.frame i (fun z => ∑ a, R (p z) j a • (p z * imUnit a)) y := by
      rw [Manifold.frameDeriv, h4.mfderiv_eq, hX hk]
      rfl
    have h6 (a) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => p z * imUnit a) y :=
      (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit a) |>.mdifferentiableAt.comp y hd
    have h7 (a) : Manifold.frameDeriv T.frame i (fun z => p z * imUnit a) y =
        Manifold.frameDeriv T.frame i p y * imUnit a :=
      frameDeriv_clm_apply T.frame i ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit a)) hd
    rw [h5, frameDeriv_finsetSum (f := fun a z => R (p z) j a • (p z * imUnit a)) _ _ _
      fun a _ => (hR j a).smul (h6 a)]
    simp only [frameDeriv_fun_smul _ _ (hR j _) (h6 _), h7, h2, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, mul_assoc,
      Finset.smul_sum]
  have h4 : mfderiv I 𝓘(ℝ, ℍ[ℝ]) p y (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) y) =
      ∑ a, (∑ m, T.bracket k i j m y * R (p y) m a) • (p y * imUnit a) := by
    rw [(T.isLocalFrameOn_gauge k).coeff_sum_eq
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) hk, map_sum]
    simp only [Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, ← Finset.smul_sum, ← h2, hX hk]
    rfl
  have h5 := congrArg (p y * ·) (lie_sum_imUnit (R (p y) i) (R (p y) j))
  simp only [Ring.lie_def, mul_sub (p y), Finset.mul_sum (a := p y) .univ _, mul_smul_comm] at h5
  refine congrFun (eq_of_sum_smul_mul_imUnit (h.norm_eq_one y) (w := fun a =>
    Manifold.frameDeriv T.frame i (fun z => R (p z) j a) y -
        Manifold.frameDeriv T.frame j (fun z => R (p z) i a) y +
        2 * (R (p y) i (a + 1) * R (p y) j (a + 2) - R (p y) i (a + 2) * R (p y) j (a + 1)))
    (h4.symm.trans (h1.trans ?_))) a
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h3, h3, ← h5]
  abel

/-- The exterior derivative of a one-form in the frame of a gauge. -/
private theorem frameDeriv_sub_frameDeriv (h : IsReading V G A₀ R F p) (hk : y ∈ T.source k)
    (hT : ∀ z ∈ T.source k, p z ∈ V ∧ T.turn k z = 1) {B : Form} (hB : ∀ a, SmoothOn (B a) V)
    (i j : Fin 3) : Manifold.frameDeriv T.frame i (fun z => ∑ a, R (p z) j a • B a (p z)) y -
        Manifold.frameDeriv T.frame j (fun z => ∑ a, R (p z) i a • B a (p z)) y -
        ∑ m, T.bracket k i j m y • ∑ a, R (p y) m a • B a (p y) =
      ∑ a, (R (p y) i (a + 1) * R (p y) j (a + 2) - R (p y) i (a + 2) * R (p y) j (a + 1)) •
        covCurl 0 B a (p y) := by
  have hy := (hT y hk).1
  have h1 (i j : Fin 3) :
      Manifold.frameDeriv T.frame i (fun z => ∑ a, R (p z) j a • B a (p z)) y =
        ∑ a, ∑ c, (R (p y) i c * R (p y) j a) • SingularInstanton.frameDeriv c (B a) (p y) +
          ∑ a, Manifold.frameDeriv T.frame i (fun z => R (p z) j a) y • B a (p y) := by
    have hR (a) : MDifferentiableAt I 𝓘(ℝ) (fun z => R (p z) j a) y :=
      (h.contMDiffAt_comp (h.smoothOn j a) hy).mdifferentiableAt (by simp)
    have hB' (a) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => B a (p z)) y :=
      (h.contMDiffAt_comp (hB a) hy).mdifferentiableAt (by simp)
    have h2 (a) : Manifold.frameDeriv T.frame i (fun z => B a (p z)) y =
        ∑ c, R (p y) i c • SingularInstanton.frameDeriv c (B a) (p y) :=
      h.frameDeriv_comp (hB a) hy i
    rw [frameDeriv_finsetSum (f := fun a z => R (p z) j a • B a (p z)) _ _ _
      fun a _ => (hR a).smul (hB' a)]
    simp only [frameDeriv_fun_smul _ _ (hR _) (hB' _), h2, Finset.sum_add_distrib, Finset.smul_sum,
      smul_smul, mul_comm (R (p y) j _)]
  have h2 : ∑ m, T.bracket k i j m y • ∑ a, R (p y) m a • B a (p y) =
      ∑ a, (∑ m, T.bracket k i j m y * R (p y) m a) • B a (p y) := by
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h3 := sum_minor_smul (R (p y) i) (R (p y) j) fun c a =>
    SingularInstanton.frameDeriv c (B a) (p y)
  have h4 (a) : covCurl 0 B a (p y) = SingularInstanton.frameDeriv (a + 1) (B (a + 2)) (p y) -
      SingularInstanton.frameDeriv (a + 2) (B (a + 1)) (p y) - (2 : ℝ) • B a (p y) := by
    simp [covCurl, Ring.lie_def]
  simp only [h1, h2, h4, h.sum_bracket_mul hk hT, smul_sub _ (_ - _), Finset.sum_sub_distrib, ← h3]
  simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_smul,
    mul_comm (R (p y) j _) (R (p y) i _), mul_comm (2 : ℝ)]
  abel

/-- The exterior derivative on two fields of the frame. -/
private theorem extDeriv_eq (h : IsReading V G A₀ R F p) (hb : ∀ a, SmoothOn (b a) V)
    (hy : p y ∈ V) (i j : Fin 3) : F.extDeriv (readForm R p b) i j y =
      ∑ a, (R (p y) i (a + 1) * R (p y) j (a + 2) - R (p y) i (a + 2) * R (p y) j (a + 1)) •
        covCurl A₀ b a (p y) := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have h1 := MetricBundle.sum_turn_extDeriv hk (h.isSmoothAt_readForm hb hy).isDiffAt i j
  have h2 (j) : (fun z => F.forms.read k (readForm R p b) z j) =ᶠ[𝓝 y]
      fun z => ∑ a, R (p z) j a • b a (p z) := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
    refine (F.forms_turn_apply k z _ j).trans ?_
    simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply, readForm]
  have h3 (i j) : Manifold.frameDeriv (T.gauge k) i
      (fun z => F.forms.read k (readForm R p b) z j) y =
        Manifold.frameDeriv T.frame i (fun z => ∑ a, R (p z) j a • b a (p z)) y := by
    have h4 : T.gauge k i y = T.frame i y := by
      simp [MetricFrame.gauge, (hT y hk).2.1, Matrix.one_apply]
    rw [Manifold.frameDeriv, (h2 j).mfderiv_eq, h4]
    rfl
  have h4 := h.frameDeriv_sub_frameDeriv hk (fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩) hb i j
  have h5 (i) (q : ℍ[ℝ]) : ∑ m, (1 : Matrix (Fin 3) (Fin 3) ℝ) i m • F.form k m y q =
      ⁅F.potential k i y, q⁆ := by
    simp [Matrix.one_apply, QuaternionBundle.form_apply]
  simp only [h3, fun j => (h2 j).eq_of_nhds, h4, h5, (hT y hk).2.1, (hT y hk).2.2.1,
    (hT y hk).2.2.2, sum_one_mul_one_smul, sum_smul_lie_sum_smul] at h1
  have h6 := sum_minor_smul (R (p y) i) (R (p y) j) fun c a => ⁅A₀ c (p y), b a (p y)⁆
  have h7 (a) : covCurl A₀ b a (p y) = covCurl 0 b a (p y) +
      (⁅A₀ (a + 1) (p y), b (a + 2) (p y)⁆ - ⁅A₀ (a + 2) (p y), b (a + 1) (p y)⁆) := by
    simp only [covCurl, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_self]
    abel
  simp only [h1, h7, smul_add, Finset.sum_add_distrib, ← h6]
  simp only [sub_smul, Finset.sum_sub_distrib, mul_comm (R (p y) j _)]

/-- **The exterior derivative.** -/
theorem extDeriv_readForm (h : IsReading V G A₀ R F p) (hb : ∀ a, SmoothOn (b a) V)
    (hy : p y ∈ V) (i : Fin 3) : F.extDeriv (readForm R p b) (i + 1) (i + 2) y =
      readForm R p (starTwo G (covCurl A₀ b)) y i := by
  rw [h.readForm_starTwo _ hy, h.extDeriv_eq hb hy]

/-- **The curvature.** -/
theorem curvature_readForm (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (hb : ∀ a, SmoothOn (b a) V) (hy : p y ∈ V) (i : Fin 3) :
    F.curvature (readForm R p b) (i + 1) (i + 2) y =
      readForm R p (starTwo G (curvatureForm (A₀ + b))) y i := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have hB (a) : SmoothOn ((A₀ + b) a) V := (hA a).add (hb a)
  have h1 := QuaternionBundle.sum_turn_curvature (k := k) (x := ⟨y, hk⟩)
    (h.isSmoothAt_readForm hb hy).isDiffAt (i + 1) (i + 2)
  have h2 (i) (x : T.piece k) : F.localForm k (readForm R p b) i x =
      ∑ a, R (p x) i a • (A₀ + b) a (p x) := by
    simp [QuaternionBundle.localForm, (hT x x.2).2.1, (hT x x.2).2.2.1, (hT x x.2).2.2.2,
      Matrix.one_apply, readForm, Finset.sum_add_distrib]
  have h3 (i j) : Manifold.frameDeriv (T.gaugeFrame k) i (F.localForm k (readForm R p b) j)
      ⟨y, hk⟩ = Manifold.frameDeriv T.frame i (fun z => ∑ a, R (p z) j a • (A₀ + b) a (p z)) y := by
    have h4 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => ∑ a, R (p z) j a • (A₀ + b) a (p z)) y :=
      contMDiffAt_finsetSum fun a _ => (h.contMDiffAt_comp (h.smoothOn j a) hy).smul
        (h.contMDiffAt_comp (hB a) hy)
    rw [funext (h2 j), T.frameDeriv_gaugeFrame k (x := ⟨y, hk⟩) (h4.mdifferentiableAt (by simp))]
    simp [(hT y hk).2.1, Matrix.one_apply]
  have h4 := h.frameDeriv_sub_frameDeriv hk (fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩) hB
    (i + 1) (i + 2)
  rw [PropertyP.curvature, PropertyP.extDeriv, h3, h3] at h1
  simp only [T.structureFunction_gaugeFrame, h2, h4, (hT y hk).2.1, (hT y hk).2.2.1,
    sum_one_mul_one_smul, lie_sum_smul_sum_smul] at h1
  rw [h.readForm_starTwo _ hy, h1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_add]
  congr 1
  simp [covCurl, curvatureForm, Ring.lie_def]

end IsReading

end FurtherProofs.InstantonKnot
