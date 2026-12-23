/-
Isometries between families of complex lines.
-/
import Canon.Lemmas.Manifold.MatrixEntries
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn

/-!
# Isometries between lines

A matrix which is compressed to two complex lines is an isometry between them, up to a positive
factor, unless it is zero there.  So a fixed matrix gives smooth isometries between smooth families
of lines.

## Main definition

* `FurtherProofs.InstantonKnot.compression`: the isometry.

## Main results

* `FurtherProofs.InstantonKnot.projectsOnto_of_vector`: the projection onto the line of a vector.
* `FurtherProofs.InstantonKnot.ProjectsOnto.mapsLine_compression`,
  `FurtherProofs.InstantonKnot.contMDiffAt_compression`: smooth isometries between lines.
-/

open scoped Manifold ContDiff ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {m m' : ℕ}

/-- The projection onto the line of a vector which is not zero. -/
theorem projectsOnto_of_vector {P : Matrix (Fin m) (Fin m) ℂ} {v : Fin m → ℂ} (hv : v ≠ 0)
    (h : ∀ a b, P a b = v a * conj (v b) / (∑ c, ‖v c‖ ^ 2 : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ProjectsOnto P fun a => r * v a := by
  have h0 : 0 < ∑ c, ‖v c‖ ^ 2 := by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun _ _ => by positivity)
      ⟨c, Finset.mem_univ c, pow_pos (norm_pos_iff.2 hc) 2⟩
  have h1 (a b : Fin m) : ((√(∑ c, ‖v c‖ ^ 2))⁻¹ : ℝ) * v a *
      conj (((√(∑ c, ‖v c‖ ^ 2))⁻¹ : ℝ) * v b) = P a b := by
    rw [h, map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt h0.le, Complex.ofReal_inv, div_eq_inv_mul]
  refine ⟨_, inv_pos.2 (Real.sqrt_pos.2 h0), ?_, fun a b => (h1 a b).symm⟩
  simp only [h1, h, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Finset.sum_div]
  rw [← Complex.ofReal_sum, div_self (Complex.ofReal_ne_zero.2 h0.ne')]

section

variable {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ} (h : ProjectsOnto P s)
include h

theorem ProjectsOnto.sum_norm_sq : ∑ a, ‖s a‖ ^ 2 = 1 := by
  have h1 := h.sum_eq
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h1
  exact_mod_cast h1

/-- A unit vector may be turned by a phase. -/
theorem ProjectsOnto.circle_mul (c : Circle) : ProjectsOnto P fun a => c * s a := by
  have h1 (a b : Fin m) : c * s a * conj (c * s b) = s a * conj (s b) := by
    rw [map_mul]
    linear_combination s a * conj (s b) * conj_mul_circle c
  exact ⟨by simp only [h1, h.sum_eq], fun a b => by rw [h1, h.apply_eq]⟩

end

/-- The compression of a matrix to two lines, with norm one if it is not zero. -/
def compression (A : Matrix (Fin m') (Fin m) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (P' : Matrix (Fin m') (Fin m') ℂ) : Matrix (Fin m') (Fin m) ℂ :=
  (√(∑ a, ∑ b, ‖(P' * A * P) a b‖ ^ 2))⁻¹ • (P' * A * P)

section

variable {A : Matrix (Fin m') (Fin m) ℂ} {P : Matrix (Fin m) (Fin m) ℂ}
  {P' : Matrix (Fin m') (Fin m') ℂ} {s : Fin m → ℂ} {s' : Fin m' → ℂ} (hs : ProjectsOnto P s)
  (hs' : ProjectsOnto P' s')
include hs hs'

theorem ProjectsOnto.mul_mul_apply (a : Fin m') (b : Fin m) : (P' * A * P) a b =
    (∑ a, ∑ b, conj (s' a) * A a b * s b) * (s' a * conj (s b)) := by
  simp only [Matrix.mul_apply, hs.apply_eq, hs'.apply_eq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The compression is not zero if the matrix does not map the first line to the complement of the
second one. -/
theorem ProjectsOnto.mul_mul_ne_zero (h : ∑ a, ∑ b, conj (s' a) * A a b * s b ≠ 0) :
    P' * A * P ≠ 0 := by
  obtain ⟨a, ha⟩ := hs'.exists_ne_zero
  obtain ⟨b, hb⟩ := hs.exists_ne_zero
  refine fun h0 => mul_ne_zero h (mul_ne_zero (hs'.ne_zero ha) ((map_ne_zero _).2 (hs.ne_zero hb)))
    ((hs.mul_mul_apply hs' a b).symm.trans (congrFun₂ h0 a b))

theorem ProjectsOnto.compression_apply (h : P' * A * P ≠ 0) (a : Fin m') (b : Fin m) :
    compression A P P' a b =
      direction (∑ a, ∑ b, conj (s' a) * A a b * s b) * (s' a * conj (s b)) := by
  set z := ∑ a, ∑ b, conj (s' a) * A a b * s b with hz
  have h0 : z ≠ 0 := fun h0 => h (by
    ext a b
    rw [hs.mul_mul_apply hs', ← hz, h0, zero_mul, Matrix.zero_apply])
  have h1 : ‖z‖⁻¹ • z = direction z := by
    rw [inv_smul_eq_iff₀ (norm_ne_zero_iff.2 h0), Complex.real_smul, norm_mul_direction]
  have h2 : ∑ a, ∑ b, ‖(P' * A * P) a b‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [hs.mul_mul_apply hs', norm_mul, mul_pow, RCLike.norm_conj, ← Finset.mul_sum,
      hs.sum_norm_sq, hs'.sum_norm_sq, mul_one, hz]
  rw [compression, Matrix.smul_apply, h2, Real.sqrt_sq (norm_nonneg z), hs.mul_mul_apply hs', ← hz,
    ← smul_mul_assoc, h1]

/-- The compression is an isometry between the lines. -/
theorem ProjectsOnto.mapsLine_compression (h : P' * A * P ≠ 0) :
    MapsLine (compression A P P') P P' :=
  ⟨s, _, hs, hs'.circle_mul _, fun a b => by rw [hs.compression_apply hs' h, mul_assoc]⟩

end

theorem ProjectsOnto.mul_one_mul_ne_zero {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ}
    (h : ProjectsOnto P s) : P * 1 * P ≠ 0 := by
  refine h.mul_mul_ne_zero h (Eq.trans_ne (Eq.trans ?_ h.sum_eq) one_ne_zero)
  simp [Matrix.one_apply, mul_comm (conj _)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}

/-- The compression to smooth families of lines is smooth. -/
theorem contMDiffAt_compression {P : M → Matrix (Fin m) (Fin m) ℂ}
    {P' : M → Matrix (Fin m') (Fin m') ℂ} {A : Matrix (Fin m') (Fin m) ℂ}
    (hP : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => P x a b) x)
    (hP' : ∀ a b, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => P' x a b) x) (hA : P' x * A * P x ≠ 0)
    (a : Fin m') (b : Fin m) :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => compression A (P x) (P' x) a b) x := by
  have h : 0 < ∑ a, ∑ b, ‖(P' x * A * P x) a b‖ ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hA
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
    exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
      ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun _ _ => by positivity)
        ⟨b, Finset.mem_univ b, pow_pos (norm_pos_iff.2 hb) 2⟩⟩
  have hc (a b) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => (P' x * A * P x) a b) x :=
    contMDiffAt_matrix_mul (contMDiffAt_matrix_mul (Q := fun _ => A) hP' fun _ _ =>
      contMDiffAt_const) hP a b
  have h1 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ a, ∑ b, ‖(P' x * A * P x) a b‖ ^ 2) x :=
    ContMDiffAt.sum fun a _ => ContMDiffAt.sum fun b _ =>
      (contDiff_norm_sq ℝ (E := ℂ)).comp_contMDiffAt (hc a b)
  have h2 : ContDiffAt ℝ ∞ (fun t => (√t)⁻¹) (∑ a, ∑ b, ‖(P' x * A * P x) a b‖ ^ 2) :=
    (contDiffAt_id.sqrt h.ne').inv (Real.sqrt_pos.2 h).ne'
  exact (h2.contMDiffAt.comp x h1).smul (hc a b)

end FurtherProofs.InstantonKnot
