/-
The Levi-Civita connections of the metrics of a smooth family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.PieceBracket
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family

/-!
# The Levi-Civita connections of a family of metrics

The structure functions of the gauges for another metric are given by those for the first metric and
the derivatives of the matrices.  So for the metrics of a smooth family they are smooth in the
parameter and the point together, and so are the Levi-Civita connections.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.sum_bracket_mul_turned`: the structure
  functions for another metric.
* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.contMDiffOn_bracket`,
  `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.contMDiffOn_leviCivita`: the structure
  functions and the Levi-Civita connections of a family.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

section Bracket

variable (G : T.Stretch) {k : T.Index} {x : M}

omit [FiniteDimensional ℝ E] in
/-- The new frame of a gauge. -/
theorem Stretch.gauge_stretch (k : T.Index) (i : Fin n) (x : M) :
    (T.stretch G).gauge k i x = ∑ j, G.turned k x i j • T.gauge k j x := by
  have h := sum_mul_smul (G.turned k x) (T.turn k x) (fun j => T.frame j x) i
  rw [G.turned_mul_turn, sum_mul_smul] at h
  exact h

omit [FiniteDimensional ℝ E] in
/-- The old frame of a gauge in terms of the new one. -/
theorem Stretch.gauge_eq_sum_inv (k : T.Index) (i : Fin n) (x : M) :
    T.gauge k i x = ∑ j, (G.turned k x)⁻¹ i j • (T.stretch G).gauge k j x := by
  have h0 : (G.turned k x).det ≠ 0 := by
    rw [G.det_turned]
    exact (G.det_pos x).ne'
  have h := sum_mul_smul (G.turned k x)⁻¹ (G.turned k x) (fun j => T.gauge k j x) i
  rw [Matrix.nonsing_inv_mul _ h0.isUnit] at h
  simp only [G.gauge_stretch]
  rw [← h]
  simp [Matrix.one_apply]

omit [FiniteDimensional ℝ E] in
/-- Derivatives along the new frames of a gauge. -/
theorem Stretch.frameDeriv_gauge {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : T.Index)
    (i : Fin n) (f : M → V) (x : M) : frameDeriv ((T.stretch G).gauge k) i f x =
      ∑ j, G.turned k x i j • frameDeriv (T.gauge k) j f x := by
  refine (congrArg (mfderiv I 𝓘(ℝ, V) f x) (G.gauge_stretch k i x)).trans ((map_sum _ _ _).trans ?_)
  exact Finset.sum_congr rfl fun j _ => map_smul _ _ _

/-- **The structure functions of a gauge for another metric.** -/
theorem Stretch.sum_bracket_mul_turned (hk : x ∈ T.source k) (i j m : Fin n) :
    ∑ p, (T.stretch G).bracket k i j p x * G.turned k x p m =
      ∑ a, ∑ b, G.turned k x i a * G.turned k x j b * T.bracket k a b m x +
        frameDeriv ((T.stretch G).gauge k) i (fun y => G.turned k y j m) x -
        frameDeriv ((T.stretch G).gauge k) j (fun y => G.turned k y i m) x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := sum_structureFunction_mul_frameMatrix (T.isLocalFrameOn_gaugeFrame k)
    ((T.stretch G).isLocalFrameOn_gaugeFrame k) i j m (⟨x, hk⟩ : T.piece k)
  have hd (i a b : Fin n) : frameDeriv ((T.stretch G).gaugeFrame k) i
      (fun y : T.piece k => G.turned k y a b) ⟨x, hk⟩ =
        frameDeriv ((T.stretch G).gauge k) i (fun y => G.turned k y a b) x :=
    ((T.stretch G).frameDeriv_gaugeFrame k (x := ⟨x, hk⟩) (((G.contMDiffOn_turned k a b).contMDiffAt
      ((T.isOpen_source k).mem_nhds hk)).mdifferentiableAt (by simp)) i).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun j _ => map_smul _ _ _)).symm
  simp only [G.frameMatrix_gaugeFrame, structureFunction_gaugeFrame] at h
  refine Eq.trans ?_ (h.trans ?_)
  · exact Finset.sum_congr rfl fun p _ => congrArg (· * _)
      ((T.stretch G).structureFunction_gaugeFrame k i j p ⟨x, hk⟩).symm
  · exact congrArg₂ (· - ·) (congrArg _ (hd i j m)) (hd j i m)

end Bracket

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {G : P → T.Stretch}
  (hG : IsSmoothFamily G)

include hG

omit [FiniteDimensional ℝ E] in
/-- Derivatives along the frames of the gauges for the metrics of a smooth family. -/
theorem IsSmoothFamily.contMDiffOn_frameDeriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {k : T.Index} {g : P × M → V}
    (hg : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ g (univ ×ˢ T.source k)) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V) ∞ (fun z : P × M =>
      frameDeriv ((T.stretch (G z.1)).gauge k) i (fun y => g (z.1, y)) z.2)
        (univ ×ˢ T.source k) := by
  simp only [Stretch.frameDeriv_gauge]
  exact contMDiffOn_finsetSum fun j _ => (hG k i j).smul (contMDiffOn_mvfderiv_snd
    (isOpen_univ.prod (T.isOpen_source k)) hg (T.isOpen_source k)
      ((T.isLocalFrameOn_gauge k).contMDiffOn j) fun z hz => hz.2)

omit [FiniteDimensional ℝ E] in
/-- The inverses of the matrices of a smooth family in a gauge. -/
theorem IsSmoothFamily.contMDiffOn_inv_turned (k : T.Index) (a b : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => ((G z.1).turned k z.2)⁻¹ a b) (univ ×ˢ T.source k) := by
  intro z hz
  refine ContDiffAt.comp_contMDiffWithinAt (f := fun z : P × M => fun a b =>
    (G z.1).turned k z.2 a b) ((PropertyP.contDiffOn_matrix_inv_apply
      (A := fun A : Fin n → Fin n → ℝ => Matrix.of A) (s := {A | (Matrix.of A).det ≠ 0})
      (fun a b => (contDiff_apply_apply ℝ ℝ a b).contDiffOn) (fun A hA => hA) a b).contDiffAt
        ((isOpen_ne.preimage continuous_id.matrix_det).mem_nhds ?_))
    (contMDiffWithinAt_pi_space.2 fun a => contMDiffWithinAt_pi_space.2 fun b => hG k a b z hz)
  show ((G z.1).turned k z.2).det ≠ 0
  rw [Stretch.det_turned]
  exact ((G z.1).det_pos z.2).ne'

/-- **The structure functions of the gauges for the metrics of a smooth family.** -/
theorem IsSmoothFamily.contMDiffOn_bracket (k : T.Index) (i j p : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => (T.stretch (G z.1)).bracket k i j p z.2) (univ ×ˢ T.source k) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h2 (a b m : Fin n) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => T.bracket k a b m z.2) (univ ×ˢ T.source k) := fun z hz =>
    ((T.contMDiffAt_bracket hz.2 a b m).comp z contMDiffAt_snd).contMDiffWithinAt
  refine (contMDiffOn_finsetSum (t := Finset.univ) fun m _ =>
    (((contMDiffOn_finsetSum (t := Finset.univ) fun a _ => contMDiffOn_finsetSum
      (t := Finset.univ) fun b _ => ((hG k i a).mul (hG k j b)).mul (h2 a b m)).add
        (hG.contMDiffOn_frameDeriv (hG k j m) i)).sub (hG.contMDiffOn_frameDeriv (hG k i m) j)).mul
          (hG.contMDiffOn_inv_turned k m p)).congr fun z hz => ?_
  set A := (G z.1).turned k z.2 with hA
  have h3 : IsUnit A.det := by
    rw [hA, Stretch.det_turned]
    exact ((G z.1).det_pos z.2).ne'.isUnit
  have h4 : Matrix.vecMul (Matrix.vecMul (fun q => (T.stretch (G z.1)).bracket k i j q z.2) A) A⁻¹ =
      fun q => (T.stretch (G z.1)).bracket k i j q z.2 := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h3, Matrix.vecMul_one]
  exact (congrFun h4 p).symm.trans (congrFun (congrArg (fun v => Matrix.vecMul v A⁻¹)
    (funext fun m => (G z.1).sum_bracket_mul_turned hz.2 i j m)) p)

/-- **The Levi-Civita connections of the metrics of a smooth family** in the gauges. -/
theorem IsSmoothFamily.contMDiffOn_leviCivita (k : T.Index) (i j m : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => (T.stretch (G z.1)).leviCivita k i j m z.2) (univ ×ˢ T.source k) :=
  (((hG.contMDiffOn_bracket k i j m).sub (hG.contMDiffOn_bracket k j m i)).add
    (hG.contMDiffOn_bracket k m i j)).div_const 2

end Family

end FurtherProofs.InstantonKnot.MetricFrame
