/-
The exterior derivative and the curvature of singular forms over a cobordism, read on a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Commutator
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.SingularCobordism.Sections

/-!
# Exterior derivatives and curvature over the complement of a surface

The structure functions of the orthonormal frame come from those of the frame `(∂/∂t, e₁, e₂, e₃)`
and from the derivatives of the turning matrices.  So the components of the exterior derivative and
of the curvature are those of the two-forms `dt ∧ E + β` of the electric and magnetic parts.

## Main definition

* `FurtherProofs.InstantonKnot.twoForm`: the two-form `dt ∧ E + β`.

## Main results

* `FurtherProofs.InstantonKnot.IsCobordismReading.sum_bracket_mul`: the structure functions.
* `FurtherProofs.InstantonKnot.IsCobordismReading.extDeriv_readPath`: the exterior derivative.
* `FurtherProofs.InstantonKnot.IsCobordismReading.curvature_readPath`: the curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open SingularInstanton Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The value of the two-form `dt ∧ E + β` on two vectors, where `β` is given by its values on the
pairs `(e_{a+1}, e_{a+2})`. -/
def twoForm {V : Type*} [AddCommGroup V] [Module ℝ V] (E β : Fin 3 → V) (v w : Fin 4 → ℝ) : V :=
  ∑ a : Fin 3, ((v 0 * w a.succ - v a.succ * w 0) • E a +
    (v (a + 1).succ * w (a + 2).succ - v (a + 2).succ * w (a + 1).succ) • β a)

/-- The structure constants of the frame `(∂/∂t, e₁, e₂, e₃)`. -/
def frameConstants (v w : Fin 4 → ℝ) : Fin 4 → ℝ :=
  Fin.cons 0 fun a => 2 * (v (a + 1).succ * w (a + 2).succ - v (a + 2).succ * w (a + 1).succ)

section Algebra

private theorem eq_of_sum_smul_mul_imUnit {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {v w : Fin 3 → ℝ}
    (h : ∑ a, v a • (x * imUnit a) = ∑ a, w a • (x * imUnit a)) : v = w := by
  have h1 := norm_sq_sum_smul_mul_imUnit hx (v - w)
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self, norm_zero] at h1
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (h1.symm.trans (zero_pow two_ne_zero)))

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Sums over the pairs of indices. -/
private theorem sum_sub_sum (v w : Fin 4 → ℝ) (D : Fin 4 → Fin 4 → V) :
    ∑ ν, w ν • ∑ μ, v μ • D μ ν - ∑ ν, v ν • ∑ μ, w μ • D μ ν =
      twoForm (fun a => D 0 a.succ - D a.succ 0)
        (fun a => D (a + 1).succ (a + 2).succ - D (a + 2).succ (a + 1).succ) v w := by
  simp only [twoForm, Fin.sum_univ_succ (n := 3), Fin.sum_univ_three, Fin.isValue, zero_add,
    Fin.reduceAdd]
  module

/-- The combination of a one-form with the structure constants. -/
private theorem sum_frameConstants (v w : Fin 4 → ℝ) (u : Fin 4 → V) :
    ∑ ν, frameConstants v w ν • u ν = twoForm 0 (fun a => (2 : ℝ) • u a.succ) v w := by
  simp only [twoForm, frameConstants, Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ,
    zero_smul, zero_add, Pi.zero_apply, smul_zero, smul_smul, mul_comm (2 : ℝ)]

private theorem twoForm_add (E β E' β' : Fin 3 → V) (v w : Fin 4 → ℝ) :
    twoForm E β v w + twoForm E' β' v w = twoForm (E + E') (β + β') v w := by
  simp only [twoForm, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem twoForm_sub (E β E' β' : Fin 3 → V) (v w : Fin 4 → ℝ) :
    twoForm E β v w - twoForm E' β' v w = twoForm (E - E') (β - β') v w := by
  simp only [twoForm, Pi.sub_apply, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

/-- The bracket of two combinations of the same quaternions. -/
private theorem lie_sum_sum (v w : Fin 4 → ℝ) (B : Fin 4 → ℍ[ℝ]) :
    ⁅∑ ν, v ν • B ν, ∑ ν, w ν • B ν⁆ = twoForm (fun a => ⁅B 0, B a.succ⁆)
      (fun a => ⁅B (a + 1).succ, B (a + 2).succ⁆) v w := by
  simp only [twoForm, Ring.lie_def, Fin.sum_univ_succ (n := 3), Fin.sum_univ_three, Fin.isValue,
    zero_add, Fin.reduceAdd, add_mul, mul_add, smul_mul_smul_comm]
  module

/-- The bracket of two imaginary quaternions. -/
private theorem lie_sum_imUnit (v w : Fin 4 → ℝ) :
    ⁅∑ a : Fin 3, v a.succ • imUnit a, ∑ a : Fin 3, w a.succ • imUnit a⁆ =
      ∑ a : Fin 3, frameConstants v w a.succ • imUnit a := by
  have h := lie_sum_sum v w (Fin.cons 0 imUnit)
  simp only [Fin.sum_univ_succ (n := 3), Fin.cons_zero, Fin.cons_succ, smul_zero, zero_add,
    lie_imUnit] at h
  rw [h]
  simp only [twoForm, frameConstants, Fin.cons_succ, Ring.lie_def, zero_mul, mul_zero, sub_self,
    smul_zero, zero_add, smul_smul, mul_comm (2 : ℝ)]

/-- The bracket of two combinations of quaternions. -/
private theorem lie_sum_smul (v w : Fin 4 → ℝ) (A u : Fin 4 → ℍ[ℝ]) :
    ⁅∑ μ, v μ • A μ, ∑ ν, w ν • u ν⁆ = ∑ ν, w ν • ∑ μ, v μ • ⁅A μ, u ν⁆ := by
  simp only [Ring.lie_def, Finset.sum_mul_sum, smul_sub, Finset.sum_sub_distrib,
    smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm (w _)]

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}
  {y : N} {k : T.Index}

namespace IsCobordismReading

/-- **The structure functions** of the frame in terms of its rotation from the frame
`(∂/∂t, e₁, e₂, e₃)`. -/
theorem sum_bracket_mul (h : IsCobordismReading W G A₀ R F p) (hk : y ∈ T.source k)
    (hT : ∀ z ∈ T.source k, (p z).2 ∈ W (p z).1 ∧ T.turn k z = 1) (i j ν : Fin 4) :
    ∑ m, T.bracket k i j m y * R (p y).1 (p y).2 m ν =
      Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j ν) y -
        Manifold.frameDeriv T.frame j (fun z => R (p z).1 (p z).2 i ν) y +
        frameConstants (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j) ν := by
  have hX {z} (hz : z ∈ T.source k) (i) : T.gauge k i z = T.frame i z := by
    simp [MetricFrame.gauge, (hT z hz).2, Matrix.one_apply]
  have hy := (hT y hk).1
  have hp : ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ p y := h.contMDiff y
  have hR (i ν) : ContMDiffAt I 𝓘(ℝ) ∞ (fun z => R (p z).1 (p z).2 i ν) y :=
    h.contMDiffAt_comp (h.isSmoothOver i ν) hy
  have hq : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (p z).2) y :=
    (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ]).contMDiff.contMDiffAt.comp y hp
  have hqa (a) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => (p z).2 * imUnit a) y :=
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit a)).contMDiff.contMDiffAt.comp y hq
  set D : Fin 4 → N → ℝ × ℍ[ℝ] := fun j z => (R (p z).1 (p z).2 j 0,
    ∑ a : Fin 3, R (p z).1 (p z).2 j a.succ • ((p z).2 * imUnit a))
  have hD (j) : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z => ∑ a : Fin 3, R (p z).1 (p z).2 j a.succ • ((p z).2 * imUnit a)) y :=
    contMDiffAt_finsetSum fun a _ => (hR j a.succ).smul (hqa a)
  have h1 := mfderiv_mlieBracket_apply_of_contMDiffAt (X := T.gauge k)
    (fun i => (T.isLocalFrameOn_gauge k).contMDiffAt (T.isOpen_source k) hk i) i j
    (hp.of_le (by norm_cast))
  have h2 (j) : Manifold.frameDeriv (T.gauge k) j p =ᶠ[𝓝 y] D j := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
    exact (congrArg (mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p z) (hX hz j)).trans (h.mfderiv_frame j (hT z hz).1)
  have h3 (i j) : Manifold.frameDeriv (T.gauge k) i (Manifold.frameDeriv (T.gauge k) j p) y =
      Manifold.frameDeriv T.frame i (D j) y := by
    rw [Manifold.frameDeriv, (h2 j).mfderiv_eq, hX hk]
    rfl
  have hDs (j) : MDifferentiableAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) (D j) y :=
    ((hR j 0).prodMk_space (hD j)).mdifferentiableAt (by simp)
  have h4 (i j) : (Manifold.frameDeriv T.frame i (D j) y).1 =
      Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j 0) y :=
    (frameDeriv_clm_apply T.frame i (ContinuousLinearMap.fst ℝ ℝ ℍ[ℝ]) (hDs j)).symm
  have h5 (i) : Manifold.frameDeriv T.frame i (fun z => (p z).2) y =
      (p y).2 * ∑ a : Fin 3, R (p y).1 (p y).2 i a.succ • imUnit a := by
    refine (frameDeriv_clm_apply T.frame i (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])
      (hp.mdifferentiableAt (by simp))).trans ?_
    refine (congrArg Prod.snd (h.mfderiv_frame i hy)).trans ?_
    simp only [Finset.mul_sum, mul_smul_comm]
  have h6 (i j) : (Manifold.frameDeriv T.frame i (D j) y).2 =
      ∑ a : Fin 3, Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j a.succ) y •
        ((p y).2 * imUnit a) + (p y).2 * ((∑ a : Fin 3, R (p y).1 (p y).2 i a.succ • imUnit a) *
          ∑ a : Fin 3, R (p y).1 (p y).2 j a.succ • imUnit a) := by
    have h7 (a) : Manifold.frameDeriv T.frame i (fun z => (p z).2 * imUnit a) y =
        Manifold.frameDeriv T.frame i (fun z => (p z).2) y * imUnit a :=
      frameDeriv_clm_apply T.frame i ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (imUnit a))
        (hq.mdifferentiableAt (by simp))
    refine (frameDeriv_clm_apply T.frame i (ContinuousLinearMap.snd ℝ ℝ ℍ[ℝ])
      (hDs j)).symm.trans ?_
    change Manifold.frameDeriv T.frame i
      (fun z => ∑ a : Fin 3, R (p z).1 (p z).2 j a.succ • ((p z).2 * imUnit a)) y = _
    rw [frameDeriv_finsetSum (f := fun (a : Fin 3) z => R (p z).1 (p z).2 j a.succ •
      ((p z).2 * imUnit a)) _ _ _ fun a _ =>
        ((hR j a.succ).smul (hqa a)).mdifferentiableAt (by simp)]
    simp only [frameDeriv_fun_smul _ _ ((hR j _).mdifferentiableAt (by simp))
      ((hqa _).mdifferentiableAt (by simp)), h7, h5, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    generalize ∑ a : Fin 3, R (p y).1 (p y).2 i a.succ • imUnit a = r
    simp only [Finset.mul_sum, mul_smul_comm, mul_assoc]
  have h7 : mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) p y
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j) y) =
        ∑ m, T.bracket k i j m y • D m y := by
    rw [(T.isLocalFrameOn_gauge k).coeff_sum_eq
      (VectorField.mlieBracket I (T.gauge k i) (T.gauge k j)) hk, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, ← (h2 m).eq_of_nhds]
    rfl
  have h8 := h7.symm.trans h1
  rw [h3, h3] at h8
  refine Fin.cases ?_ (fun a => ?_) ν
  · have h9 := congrArg Prod.fst h8
    rw [Prod.fst_sub, h4, h4, Prod.fst_sum] at h9
    simpa [frameConstants, D] using h9
  · have h9 := congrArg Prod.snd h8
    rw [Prod.snd_sub, h6, h6, Prod.snd_sum] at h9
    have h10 := congrArg ((p y).2 * ·) (lie_sum_imUnit (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j))
    simp only [Ring.lie_def, mul_sub (p y).2, Finset.mul_sum (a := (p y).2) .univ _,
      mul_smul_comm] at h10
    refine congrFun (eq_of_sum_smul_mul_imUnit (h.norm_eq_one y)
      (v := fun a => ∑ m, T.bracket k i j m y * R (p y).1 (p y).2 m a.succ) (w := fun a =>
        Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j a.succ) y -
          Manifold.frameDeriv T.frame j (fun z => R (p z).1 (p z).2 i a.succ) y +
          frameConstants (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j) a.succ)
      (Eq.trans ?_ (h9.trans ?_))) a
    · simp only [D, Prod.smul_snd, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    · simp only [add_smul, sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [← h10]
      abel

/-- The exterior derivative of a one-form in the frame of a gauge. -/
private theorem frameDeriv_sub_frameDeriv (h : IsCobordismReading W G A₀ R F p)
    (hk : y ∈ T.source k) (hT : ∀ z ∈ T.source k, (p z).2 ∈ W (p z).1 ∧ T.turn k z = 1)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (i j : Fin 4) :
    Manifold.frameDeriv T.frame i (fun z => readPath R p u z j) y -
        Manifold.frameDeriv T.frame j (fun z => readPath R p u z i) y -
        ∑ m, T.bracket k i j m y • readPath R p u y m =
      twoForm (fun a => electric 0 u (p y).1 a (p y).2)
        (fun a => covCurl 0 (u (p y).1).2 a (p y).2) (R (p y).1 (p y).2 i)
        (R (p y).1 (p y).2 j) := by
  have hy := (hT y hk).1
  set D : Fin 4 → Fin 4 → ℍ[ℝ] := fun μ ν => surfaceDeriv (component u ν) (p y) (Pi.single μ 1)
  have h1 (i j : Fin 4) : Manifold.frameDeriv T.frame i (fun z => readPath R p u z j) y =
      ∑ ν, R (p y).1 (p y).2 j ν • ∑ μ, R (p y).1 (p y).2 i μ • D μ ν +
        ∑ ν, Manifold.frameDeriv T.frame i (fun z => R (p z).1 (p z).2 j ν) y •
          component u ν (p y).1 (p y).2 := by
    have hR (ν) : MDifferentiableAt I 𝓘(ℝ) (fun z => R (p z).1 (p z).2 j ν) y :=
      (h.contMDiffAt_comp (h.isSmoothOver j ν) hy).mdifferentiableAt (by simp)
    have hu' (ν) : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun z => component u ν (p z).1 (p z).2) y :=
      (h.contMDiffAt_comp (hu ν) hy).mdifferentiableAt (by simp)
    have h2 (ν) : surfaceDeriv (component u ν) (p y) (R (p y).1 (p y).2 i) =
        ∑ μ, R (p y).1 (p y).2 i μ • D μ ν := surfaceDeriv_eq_sum _ _ _
    change Manifold.frameDeriv T.frame i
      (fun z => ∑ ν, R (p z).1 (p z).2 j ν • component u ν (p z).1 (p z).2) y = _
    rw [frameDeriv_finsetSum (f := fun ν z => R (p z).1 (p z).2 j ν •
      component u ν (p z).1 (p z).2) _ _ _ fun ν _ => (hR ν).smul (hu' ν)]
    simp only [frameDeriv_fun_smul _ _ (hR _) (hu' _), h.frameDeriv_comp (hu _) hy, h2,
      Finset.sum_add_distrib]
  have h2 : ∑ m, T.bracket k i j m y • readPath R p u y m =
      ∑ ν, (∑ m, T.bracket k i j m y * R (p y).1 (p y).2 m ν) • component u ν (p y).1 (p y).2 := by
    change ∑ m, T.bracket k i j m y •
      ∑ ν, R (p y).1 (p y).2 m ν • component u ν (p y).1 (p y).2 = _
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have h3 := sum_sub_sum (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j) D
  have h4 := sum_frameConstants (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j)
    fun ν => component u ν (p y).1 (p y).2
  rw [h1, h1, h2]
  simp only [h.sum_bracket_mul hk hT, add_smul, sub_smul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [h4, add_sub_add_comm, h3, ← sub_sub, add_sub_cancel_right, twoForm_sub]
  have h5 (ν) : D 0 ν = deriv (fun s => component u ν s (p y).2) (p y).1 :=
    surfaceDeriv_single_zero _ _
  have h6 (a : Fin 3) (ν) :
      D a.succ ν = SingularInstanton.frameDeriv a (component u ν (p y).1) (p y).2 :=
    surfaceDeriv_single_succ _ _ a
  congr 1
  · funext a
    simp [h5, h6, component, electric, covDeriv, Ring.lie_def]
  · funext a
    simp [h6, component, covCurl, Ring.lie_def]

/-- **The exterior derivative** is the two-form with the given electric and magnetic parts. -/
theorem extDeriv_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (hy : (p y).2 ∈ W (p y).1) (i j : Fin 4) :
    F.extDeriv (readPath R p u) i j y =
      twoForm (fun a => electric A₀ u (p y).1 a (p y).2)
        (fun a => covCurl (A₀ (p y).1).2 (u (p y).1).2 a (p y).2) (R (p y).1 (p y).2 i)
        (R (p y).1 (p y).2 j) := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have h1 := MetricBundle.sum_turn_extDeriv hk (h.isSmoothAt_readPath hu hy).isDiffAt i j
  have h2 (j) : (fun z => F.forms.read k (readPath R p u) z j) =ᶠ[𝓝 y]
      fun z => readPath R p u z j := by
    filter_upwards [(T.isOpen_source k).mem_nhds hk] with z hz
    refine (F.forms_turn_apply k z _ j).trans ?_
    simp [(hT z hz).2.1, (hT z hz).2.2.1, Matrix.one_apply]
  have h3 (i j) : Manifold.frameDeriv (T.gauge k) i
      (fun z => F.forms.read k (readPath R p u) z j) y =
        Manifold.frameDeriv T.frame i (fun z => readPath R p u z j) y := by
    have h4 : T.gauge k i y = T.frame i y := by
      simp [MetricFrame.gauge, (hT y hk).2.1, Matrix.one_apply]
    rw [Manifold.frameDeriv, (h2 j).mfderiv_eq, h4]
    rfl
  have h4 := h.frameDeriv_sub_frameDeriv hk (fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩) hu i j
  have h5 (i) (q : ℍ[ℝ]) : ∑ m, (1 : Matrix (Fin 4) (Fin 4) ℝ) i m • F.form k m y q =
      ⁅readPath R p A₀ y i, q⁆ := by
    simp [Matrix.one_apply, QuaternionBundle.form_apply, (hT y hk).2.2.2]
  have h6 (i j : Fin 4) (f : Fin 4 → Fin 4 → ℍ[ℝ]) :
      ∑ a, ∑ c, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i a * (1 : Matrix (Fin 4) (Fin 4) ℝ) j c) • f a c =
        f i j := by
    simp only [mul_smul, ← Finset.smul_sum]
    simp [Matrix.one_apply]
  simp only [h3, fun j => (h2 j).eq_of_nhds, h4, h5, (hT y hk).2.1, (hT y hk).2.2.1, h6] at h1
  have h7 (i j : Fin 4) := lie_sum_smul (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j)
    (fun μ => component A₀ μ (p y).1 (p y).2) fun ν => component u ν (p y).1 (p y).2
  have h8 : ⁅readPath R p A₀ y i, readPath R p u y j⁆ - ⁅readPath R p A₀ y j, readPath R p u y i⁆ =
      _ := (congrArg₂ (· - ·) (h7 i j) (h7 j i)).trans (sum_sub_sum _ _ _)
  rw [h1, h8, twoForm_add]
  congr 1
  · funext a
    simp [electric, component, covDeriv, Ring.lie_def]
    abel
  · funext a
    simp [covCurl, component, Ring.lie_def]
    abel

/-- **The curvature** is the two-form with the given electric and magnetic parts. -/
theorem curvature_readPath (h : IsCobordismReading W G A₀ R F p)
    (hA : ∀ ν, IsSmoothOver W (component A₀ ν)) (hu : ∀ ν, IsSmoothOver W (component u ν))
    (hy : (p y).2 ∈ W (p y).1) (i j : Fin 4) :
    F.curvature (readPath R p u) i j y =
      twoForm (fun a => curvatureElectric (A₀ + u) (p y).1 a (p y).2)
        (fun a => curvatureForm ((A₀ + u) (p y).1).2 a (p y).2) (R (p y).1 (p y).2 i)
        (R (p y).1 (p y).2 j) := by
  obtain ⟨k, hk, hT⟩ := h.exists_gauge hy
  have hB (ν) : IsSmoothOver W (component (A₀ + u) ν) :=
    (ContDiffOn.add (hA ν) (hu ν)).congr fun q _ => component_add A₀ u ν _ _
  have h1 := QuaternionBundle.sum_turn_curvature (k := k) (x := ⟨y, hk⟩)
    (h.isSmoothAt_readPath hu hy).isDiffAt i j
  have h2 (i) (x : T.piece k) : F.localForm k (readPath R p u) i x =
      readPath R p (A₀ + u) x i := by
    simp [QuaternionBundle.localForm, (hT x x.2).2.1, (hT x x.2).2.2.1, (hT x x.2).2.2.2,
      Matrix.one_apply, readPath_add, Finset.sum_add_distrib]
  have h3 (i j) : Manifold.frameDeriv (T.gaugeFrame k) i (F.localForm k (readPath R p u) j)
      ⟨y, hk⟩ = Manifold.frameDeriv T.frame i (fun z => readPath R p (A₀ + u) z j) y := by
    have h4 := h.contMDiffAt_component hB hy j
    rw [funext (h2 j), T.frameDeriv_gaugeFrame k (x := ⟨y, hk⟩) (h4.mdifferentiableAt (by simp))]
    simp [(hT y hk).2.1, Matrix.one_apply]
  have h4 := h.frameDeriv_sub_frameDeriv hk (fun z hz => ⟨(hT z hz).1, (hT z hz).2.1⟩) hB i j
  have h6 (i j : Fin 4) (f : Fin 4 → Fin 4 → ℍ[ℝ]) :
      ∑ a, ∑ c, ((1 : Matrix (Fin 4) (Fin 4) ℝ) i a * (1 : Matrix (Fin 4) (Fin 4) ℝ) j c) • f a c =
        f i j := by
    simp only [mul_smul, ← Finset.smul_sum]
    simp [Matrix.one_apply]
  rw [PropertyP.curvature, PropertyP.extDeriv, h3, h3] at h1
  simp only [T.structureFunction_gaugeFrame, h2, h4, (hT y hk).2.1, (hT y hk).2.2.1, h6] at h1
  refine h1.trans ?_
  have h7 : ⁅readPath R p (A₀ + u) y i, readPath R p (A₀ + u) y j⁆ = _ :=
    lie_sum_sum (R (p y).1 (p y).2 i) (R (p y).1 (p y).2 j) fun ν =>
      component (A₀ + u) ν (p y).1 (p y).2
  rw [h7, twoForm_add]
  congr 1
  · funext a
    simp [electric, curvatureElectric, component, covDeriv, Ring.lie_def]
    abel
  · funext a
    simp [covCurl, curvatureForm, component, Ring.lie_def]

end IsCobordismReading

end FurtherProofs.InstantonKnot
