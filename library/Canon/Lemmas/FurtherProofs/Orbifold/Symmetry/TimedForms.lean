/-
Changes of the time keep the two-forms of the slices.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.PartForms

/-!
# Two-forms and changes of the time

A two-form on the cylinder without components in the direction of the time is its own pull-back
along all changes of the time.  So one which is that of a slice near a point of the cylinder over
the slice remains so if the time is changed.

## Main results

* `FurtherProofs.Orbifold.isPulledBackAt_time`: the pull-backs.
* `FurtherProofs.Orbifold.FloerSlice.Symmetry.IsFormNear.comp_time`: the two-forms of slices.
-/

open scoped Manifold Topology ContDiff
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {τ : OpenPartialHomeomorph ℝ ℝ}

/-- **Changes of the time** keep two-forms without components in its direction. -/
theorem isPulledBackAt_time (T : MetricFrame I M 3) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) {p : ℝ × M} (hp : p.1 ∈ τ.source)
    {b : Matrix (Fin 4) (Fin 4) ℝ} (hb : ∀ i, b 0 i = 0) (hb' : ∀ i, b i 0 = 0) :
    IsPulledBackAt T.cylinder T.cylinder (τ.prod (.refl M)) (fun _ => b) p b := by
  refine ⟨_, (isLift_refl p.2).prod hτ hτ' hp, 1, one_pos, ?_⟩
  have h1 := InstantonKnot.MetricFrame.derivMatrix_time T.cover (τ := τ) (p := (p.1, lift p.2))
    ((hτ.contDiffAt (τ.open_source.mem_nhds hp)).differentiableAt (by simp))
  have h2 : T.cylinder.cover.derivMatrix T.cylinder.cover (τ.prod (.refl (Cover I M))) (lift p) =
    Matrix.diagonal (Fin.cons (deriv τ p.1) 1) := h1
  rw [one_smul]
  show b = _ * b * _
  rw [h2]
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine Fin.cases (by simp [hb]) (fun i => Fin.cases (by simp [hb']) (fun j => by simp) j) i

variable {N : FloerSlice} {S : N.Symmetry} {T : MetricFrame I M 4}
  {a : M → Matrix (Fin 4) (Fin 4) ℝ} {f : ℝ × N.Space → M} {p : ℝ × N.Space}

/-- The time may be changed. -/
theorem FloerSlice.Symmetry.IsFormNear.comp_time (h : S.IsFormNear T f a (τ p.1, p.2))
    (ha : T.IsOrientingForm a) (hτ : ContDiffOn ℝ ∞ τ τ.source)
    (hτ' : ContDiffOn ℝ ∞ τ.symm τ.target) (h0 : ∀ t ∈ τ.source, 0 < deriv τ t)
    (hp : p.1 ∈ τ.source) : S.IsFormNear T (fun q => f (τ q.1, q.2)) a p := by
  intro j hpj hj hjT
  have h1 := (MetricBundle.AgreesAlong.refl N.datum.bundle.toMetricBundle).prod hτ hτ' h0
  set Θ := τ.prod (OpenPartialHomeomorph.refl N.Space)
  have hpΘ : p ∈ Θ.source := ⟨hp, trivial⟩
  have h2 : Θ.symm (τ p.1, p.2) = p := Θ.left_inv hpΘ
  have h3 : (τ p.1, p.2) ∈ Θ.target := Θ.map_source hpΘ
  obtain ⟨b, hb, h4, h5⟩ := h (Θ.symm.trans j) ⟨h3, (congrArg (· ∈ j.source) h2).mpr hpj⟩ (by
      have h6 := Θ.symm.continuousAt h3
      rw [ContinuousAt, h2] at h6
      filter_upwards [h6.eventually hj, Θ.open_target.mem_nhds h3] with q hq hq'
      exact hq.trans (congrArg f (Θ.right_inv hq')))
    (h1.isPositive.symm.trans hjT)
  have h6 (i) : b i 0 = 0 := by
    obtain ⟨e, -, c, hc, h7⟩ := hb
    have h8 : (c • b).transpose = -(c • b) := by
      rw [h7]
      simp [Matrix.transpose_mul, ha.transpose_eq, Matrix.mul_assoc]
    have h9 : c * b i 0 = -(c * b 0 i) := congrFun (congrFun h8 0) i
    rw [h4, mul_zero, neg_zero] at h9
    exact (mul_eq_zero.1 h9).resolve_left hc.ne'
  refine ⟨b, ((isPulledBackAt_time N.frame hτ hτ' hp h4 h6).trans hb).congr hpj ?_, h4, h5⟩
  filter_upwards [Θ.open_source.mem_nhds hpΘ] with q hq using (congrArg j (Θ.left_inv hq)).symm

end FurtherProofs.Orbifold
