/-
Brackets of combinations of a frame; parallel fields commute.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.Manifold.FrameComparison.StructureFunction

/-!
# Parallel vector fields in a frame

Let `e` be a frame and `∇` the Levi-Civita connection of the metric for which it is orthonormal.
The field `∑ k, a k • e k` is parallel at a point when `e i (a k) + ∑ j, a j * Γ i j k = 0` for all
`i` and `k`, with the coefficients `Γ` of the connection.

## Main results

* `Published3.Links.coeff_mlieBracket_sum_smul`: the bracket of two combinations of the frame.
* `Published3.Links.frameLeviCivitaCoeff_sub`: the connection has no torsion.
* `Published3.Links.mlieBracket_eq_zero_of_parallel`: parallel fields commute.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

theorem structureFunction_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    structureFunction he j i k x = -structureFunction he i j k x := by
  rw [structureFunction, VectorField.mlieBracket_swap_apply, map_neg]
  rfl

/-- The Levi-Civita connection preserves the metric. -/
theorem frameLeviCivitaCoeff_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    frameLeviCivitaCoeff he i k j x = -frameLeviCivitaCoeff he i j k x := by
  simp only [frameLeviCivitaCoeff, structureFunction_swap he i j, structureFunction_swap he i k,
    structureFunction_swap he k j]
  ring

/-- The Levi-Civita connection has no torsion. -/
theorem frameLeviCivitaCoeff_sub (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    frameLeviCivitaCoeff he i j k x - frameLeviCivitaCoeff he j i k x =
      structureFunction he i j k x := by
  simp only [frameLeviCivitaCoeff, structureFunction_swap he i j, structureFunction_swap he i k,
    structureFunction_swap he k j]
  ring

variable [CompleteSpace E] [Fintype ι] {a b : M → ι → ℝ} {x : M}

/-- The bracket of two combinations of the frame with functions as coefficients. -/
theorem coeff_mlieBracket_sum_smul (he : IsLocalFrameOn I E ∞ e univ)
    (ha : ∀ k, MDifferentiableAt I 𝓘(ℝ) (fun y => a y k) x)
    (hb : ∀ k, MDifferentiableAt I 𝓘(ℝ) (fun y => b y k) x) (n : ι) :
    he.coeff n x (VectorField.mlieBracket I (fun y => ∑ k, a y k • e k y)
      (fun y => ∑ k, b y k • e k y) x) =
      ∑ i, (a x i * frameDeriv e i (fun y => b y n) x - b x i * frameDeriv e i (fun y => a y n) x) +
        ∑ i, ∑ j, a x i * b x j * structureFunction he i j n x := by
  classical
  have hE : ∀ l, MDifferentiableAt I I.tangent (fun y => (⟨y, e l y⟩ : TangentBundle I M)) x :=
    fun l => ((he.contMDiffOn l).contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)
  have h1 := mlieBracket_sum_fun_smul_right Finset.univ (fun y => ∑ k, a y k • e k y)
    (g := fun l y => b y l) hb hE
  have h2 (l : ι) := mlieBracket_sum_fun_smul_left Finset.univ (e l) (f := fun k y => a y k) ha hE
  have h3 (n : ι) : mvfderiv I (fun y => b y n) x (∑ k, a x k • e k x) =
      ∑ i, a x i * frameDeriv e i (fun y => b y n) x := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
    rfl
  have h4 (n l : ι) : mvfderiv I (fun y => a y n) x (e l x) = frameDeriv e l (fun y => a y n) x :=
    rfl
  simp only [h2] at h1
  rw [h1]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, map_neg, he.coeff_self (mem_univ x), h3, h4]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.sum_neg_distrib, Finset.mul_sum, mul_add, mul_neg,
    Finset.sum_sub_distrib]
  rw [← add_assoc, ← sub_eq_add_neg]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [structureFunction]
  ring

/-- **Parallel fields commute.** -/
theorem mlieBracket_eq_zero_of_parallel (he : IsLocalFrameOn I E ∞ e univ)
    (ha : ∀ k, MDifferentiableAt I 𝓘(ℝ) (fun y => a y k) x)
    (hb : ∀ k, MDifferentiableAt I 𝓘(ℝ) (fun y => b y k) x)
    (ha' : ∀ i k, frameDeriv e i (fun y => a y k) x +
      ∑ j, a x j * frameLeviCivitaCoeff he i j k x = 0)
    (hb' : ∀ i k, frameDeriv e i (fun y => b y k) x +
      ∑ j, b x j * frameLeviCivitaCoeff he i j k x = 0) :
    VectorField.mlieBracket I (fun y => ∑ k, a y k • e k y) (fun y => ∑ k, b y k • e k y) x =
      0 := by
  refine (he.coeff_sum_eq (VectorField.mlieBracket I (fun y => ∑ k, a y k • e k y)
    fun y => ∑ k, b y k • e k y) (mem_univ x)).trans (Finset.sum_eq_zero fun n _ => ?_)
  rw [coeff_mlieBracket_sum_smul he ha hb]
  simp only [eq_neg_of_add_eq_zero_left (ha' _ _), eq_neg_of_add_eq_zero_left (hb' _ _),
    Finset.mul_sum, mul_neg, sub_neg_eq_add, ← frameLeviCivitaCoeff_sub he, Finset.sum_add_distrib,
    Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun i j => b x i * (a x j * frameLeviCivitaCoeff he i j n x)),
    neg_add_eq_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_eq_zero,
    zero_smul]
  intro i _
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  ring

end Published3.Links
