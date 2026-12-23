/-
The complex structures of a two-form on a four-orbifold for a family of metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.StructureMatrix
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Gram
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Mul

/-!
# Complex structures for a family of metrics

A two-form on a four-orbifold whose self-dual part has no zeros gives an almost complex structure.
For a smooth family of metrics the complex structures are a smooth family, in the frames of the
metrics and in the given frames.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_inv`: the inverse matrices of the
  metrics.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.exists_structures`: **smooth families of
  complex structures**.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs

open PropertyP (selfDual)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace InstantonKnot.MetricFrame

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- Smooth functions of matrices which are smooth in a gauge. -/
private theorem contMDiffOn_of_contDiffAt {T : MetricFrame I M n} {k : T.Index}
    {A : P × M → Matrix (Fin n) (Fin n) ℝ} {f : (Fin n → Fin n → ℝ) → ℝ}
    (hA : ∀ i j, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z => A z i j) (univ ×ˢ T.source k))
    (hf : ∀ z, ContDiffAt ℝ ∞ f fun i j => A z i j) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z => f fun i j => A z i j) (univ ×ˢ T.source k) :=
  fun z hz => ContDiffAt.comp_contMDiffWithinAt (f := fun z i j => A z i j) (hf z)
    (contMDiffWithinAt_pi_space.2 fun i => contMDiffWithinAt_pi_space.2 fun j => hA i j z hz)

/-- The inverse matrices in a gauge. -/
private theorem contMDiffOn_turned_inv {T : MetricFrame I M n} {G : P → T.Stretch}
    (hG : IsSmoothFamily G) (k : T.Index) (i j : Fin n) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : P × M =>
      (T.turn k z.2 * ((G z.1).toFun z.2)⁻¹ * (T.turn k z.2)ᵀ) i j) (univ ×ˢ T.source k) := by
  have h1 (z : P × M) : T.turn k z.2 * ((G z.1).toFun z.2)⁻¹ * (T.turn k z.2)ᵀ =
      ((G z.1).turned k z.2)⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc _ = T.turn k z.2 * ((G z.1).toFun z.2 * ((T.turn k z.2)ᵀ * T.turn k z.2 *
          ((G z.1).toFun z.2)⁻¹)) * (T.turn k z.2)ᵀ := by
            simp only [Stretch.turned, Matrix.mul_assoc]
      _ = 1 := by
        rw [transpose_mul_of_mem (T.turn_mem k z.2), one_mul,
          Matrix.mul_nonsing_inv _ ((G z.1).det_pos z.2).ne'.isUnit, mul_one, T.turn_mul_transpose]
  simp only [h1]
  refine contMDiffOn_of_contDiffAt (f := fun A => (Matrix.of A)⁻¹ i j) (hG k) fun z => ?_
  refine (PropertyP.contDiffOn_matrix_inv_apply (A := fun A : Fin n → Fin n → ℝ => Matrix.of A)
    (s := {A | (Matrix.of A).det ≠ 0}) (fun a b => (contDiff_apply_apply ℝ ℝ a b).contDiffOn)
    (fun A hA => hA) i j).contDiffAt
      ((isOpen_ne.preimage (continuous_id.matrix_det)).mem_nhds ?_)
  show ((G z.1).turned k z.2).det ≠ 0
  rw [Stretch.det_turned]
  exact ((G z.1).det_pos z.2).ne'

/-- The complex structures of a two-form in a gauge. -/
private theorem contMDiffOn_turned_structureMatrix {T : MetricFrame I M 4} {G : P → T.Stretch}
    (hG : IsSmoothFamily G) {a : M → Matrix (Fin 4) (Fin 4) ℝ} {k : T.Index}
    (ha : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => (T.turn k x * a x * (T.turn k x)ᵀ) i j) (T.source k)) (ha' : ∀ x, (a x)ᵀ = -a x)
    (h : ∀ s x, selfDual ((G s).toFun x * a x * ((G s).toFun x)ᵀ) ≠ 0) (i j : Fin 4) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : P × M => (T.turn k z.2 *
      structureMatrix ((G z.1).toFun z.2 * a z.2 * ((G z.1).toFun z.2)ᵀ) * (T.turn k z.2)ᵀ) i j)
      (univ ×ˢ T.source k) := by
  set X : P × M → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
    (G z.1).toFun z.2 * a z.2 * ((G z.1).toFun z.2)ᵀ with hX'
  have hX (z : P × M) : (X z)ᵀ = -X z := by
    simp only [X, Matrix.transpose_mul, Matrix.transpose_transpose, ha', Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  have h1 (z : P × M) : T.turn k z.2 * structureMatrix (X z) * (T.turn k z.2)ᵀ =
      structureMatrix (T.turn k z.2 * X z * (T.turn k z.2)ᵀ) := by
    rw [← structureMatrix_mul (T.turn_mem k z.2) (hX z), Matrix.mul_assoc, T.turn_mul_transpose,
      mul_one]
  have h2 (z : P × M) : T.turn k z.2 * X z * (T.turn k z.2)ᵀ = (G z.1).turned k z.2 *
      (T.turn k z.2 * a z.2 * (T.turn k z.2)ᵀ) * ((G z.1).turned k z.2)ᵀ := by
    have h3 : (T.turn k z.2)ᵀ * T.turn k z.2 = 1 := transpose_mul_of_mem (T.turn_mem k z.2)
    simp only [Stretch.turned, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    simp only [← Matrix.mul_assoc (T.turn k z.2)ᵀ (T.turn k z.2), h3, Matrix.one_mul, X,
      Matrix.mul_assoc]
  have h3 (i j : Fin 4) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : P × M => (T.turn k z.2 * X z * (T.turn k z.2)ᵀ) i j) (univ ×ˢ T.source k) := by
    simp only [h2]
    simp only [Matrix.mul_apply (M := _ * _), Matrix.mul_apply (M := (G _).turned k _),
      Matrix.transpose_apply (M := (G _).turned k _)]
    exact contMDiffOn_finsetSum fun l _ => (contMDiffOn_finsetSum fun m _ => (hG k i m).mul
      ((ha m l).comp contMDiffOn_snd fun _ hz => hz.2)).mul (hG k j l)
  simp only [hX'] at h1
  simp only [h1]
  exact contMDiffOn_of_contDiffAt (f := fun b => structureMatrix (.of b) i j) h3 fun z =>
    contDiffAt_structureMatrix (selfDual_turn_ne_zero (T.turn_mem k z.2) (hX z) (h z.1 z.2)) i j

end InstantonKnot.MetricFrame

namespace Orbifold

open InstantonKnot (det_structureMatrix structureMatrix)
open OrbifoldSpace (Cover proj)

variable [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]

/-- Fields of matrices which are smooth in each gauge. -/
private theorem exists_isSmoothFamily {n : ℕ} {T : MetricFrame I X n}
    {Z : P → X → Matrix (Fin n) (Fin n) ℝ} (hd : ∀ s x, 0 < (Z s x).det)
    (hZ : ∀ k i j, ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : P × Cover I X =>
      (T.cover.turn k z.2 * Z z.1 (proj z.2) * (T.cover.turn k z.2)ᵀ) i j)
        (univ ×ˢ T.cover.source k)) :
    ∃ G : P → T.Stretch, MetricFrame.IsSmoothFamily G ∧ ∀ s, (G s).toFun = Z s :=
  ⟨fun s => ⟨Z s, hd s, fun k i j => (hZ k i j).comp (contMDiff_const.prodMk
    contMDiff_id).contMDiffOn fun _ hy => ⟨mem_univ s, hy⟩⟩, hZ, fun _ => rfl⟩

/-- **The inverse matrices** of a smooth family of metrics are smooth. -/
theorem MetricFrame.IsSmoothFamily.exists_inv {n : ℕ} {T : MetricFrame I X n} {G : P → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) :
    ∃ G' : P → T.Stretch, MetricFrame.IsSmoothFamily G' ∧ ∀ s x,
      (G' s).toFun x = ((G s).toFun x)⁻¹ := by
  obtain ⟨G', hG', h⟩ := exists_isSmoothFamily (T := T) (Z := fun s x => ((G s).toFun x)⁻¹)
    (fun s x => by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_pos.2 ((G s).det_pos x)) fun k i j =>
        InstantonKnot.MetricFrame.contMDiffOn_turned_inv (T := T.cover) hG k i j
  exact ⟨G', hG', fun s => congrFun (h s)⟩

/-- **Smooth families of complex structures.**  The complex structures `S` of the two-form `a` in
the frames of the metrics `G` are smooth, and so are the complex structures `Z` in the given
frames. -/
theorem MetricFrame.IsSmoothFamily.exists_structures {T : MetricFrame I X 4} {G : P → T.Stretch}
    (hG : MetricFrame.IsSmoothFamily G) {a : X → Matrix (Fin 4) (Fin 4) ℝ}
    (ha : (MetricBundle.trivial T ℝ).forms.forms.IsSmooth
      fun x => WithLp.toLp 2 fun i => WithLp.toLp 2 (a x i)) (ha' : ∀ x, (a x)ᵀ = -a x)
    (h : ∀ s x, selfDual ((G s).toFun x * a x * ((G s).toFun x)ᵀ) ≠ 0) :
    ∃ S Z : P → T.Stretch, MetricFrame.IsSmoothFamily S ∧ MetricFrame.IsSmoothFamily Z ∧ ∀ s x,
      (S s).toFun x = structureMatrix ((G s).toFun x * a x * ((G s).toFun x)ᵀ) ∧
      (Z s).toFun x = ((G s).toFun x)⁻¹ * (S s).toFun x * (G s).toFun x := by
  have h1 (k : T.cover.Index) (i j : Fin 4) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun y =>
      (T.cover.turn k y * a (proj y) * (T.cover.turn k y)ᵀ) i j) (T.cover.source k) := by
    refine ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j ∘L
      PiLp.proj 2 (fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) i).contMDiff.comp_contMDiffOn
        (ha k)).congr fun y _ => ?_
    exact congrArg (fun b : PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ => b i j)
      (read_tensor k (fun y => a (proj y)) y).symm
  have hS := exists_isSmoothFamily (T := T) (fun s x => zero_lt_one.trans_eq
    (det_structureMatrix (h s x)).symm) fun k i j =>
      InstantonKnot.MetricFrame.contMDiffOn_turned_structureMatrix (T := T.cover) (k := k) hG (h1 k)
        (fun y => ha' (proj y)) (fun s y => h s (proj y)) i j
  obtain ⟨S, hS, hS'⟩ := hS
  obtain ⟨G', hG', h2⟩ := hG.exists_inv
  refine ⟨S, fun s => G' s * S s * G s, hS, (hG'.mul hS).mul hG, fun s x => ⟨?_, ?_⟩⟩
  · rw [hS']
  · rw [Stretch.mul_toFun, Stretch.mul_toFun, h2]

end Orbifold

end FurtherProofs
