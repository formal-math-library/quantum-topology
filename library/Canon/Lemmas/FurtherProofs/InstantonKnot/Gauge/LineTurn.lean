/-
Quaternions as pairs of complex numbers, and projections onto complex lines.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Cobordism.Polar
import Mathlib.Analysis.Quaternion

/-!
# Complex lines

A phase acts on the quaternions `z + w j` by an automorphism which turns `w`.  A complex line in
`ℂ^m` is given by the projection onto it.

## Main definitions

* `FurtherProofs.InstantonKnot.lineTurn`: the automorphism of a phase.
* `FurtherProofs.InstantonKnot.ProjectsOnto`: the projection onto the line of a unit vector.
* `FurtherProofs.InstantonKnot.MapsLine`: isometries between lines.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Quaternions as pairs of complex numbers -/

/-- The quaternion `z + w j`. -/
def ofPair (z w : ℂ) : ℍ[ℝ] := ⟨z.re, z.im, w.re, w.im⟩

section Pairs

variable (z w : ℂ)

@[simp]
theorem re_ofPair : (ofPair z w).re = z.re := rfl

@[simp]
theorem imI_ofPair : (ofPair z w).imI = z.im := rfl

@[simp]
theorem imJ_ofPair : (ofPair z w).imJ = w.re := rfl

@[simp]
theorem imK_ofPair : (ofPair z w).imK = w.im := rfl

end Pairs

theorem contDiff_ofPair : ContDiff ℝ ∞ fun p : ℂ × ℂ => ofPair p.1 p.2 :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun p : ℂ × ℂ => ofPair p.1 p.2
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun r p => by ext <;> simp }).contDiff

theorem norm_ofPair_zero (w : ℂ) : ‖ofPair 0 w‖ = ‖w‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  simp
  ring

theorem normSq_circle (c : Circle) :
    (c : ℂ).re * (c : ℂ).re + (c : ℂ).im * (c : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Circle.normSq_coe]

/-- The automorphism of the quaternions which carries `z + w j` to `z + c w j`. -/
def lineTurn (c : Circle) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] where
  toFun p := ofPair ⟨p.re, p.imI⟩ (c * ⟨p.imJ, p.imK⟩)
  invFun p := ofPair ⟨p.re, p.imI⟩ (conj (c : ℂ) * ⟨p.imJ, p.imK⟩)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp <;> ring
  left_inv p := by
    have h := normSq_circle c
    ext <;> simp
    · linear_combination p.imJ * h
    · linear_combination p.imK * h
  right_inv p := by
    have h := normSq_circle c
    ext <;> simp
    · linear_combination p.imJ * h
    · linear_combination p.imK * h
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [sq, sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def', Quaternion.normSq_def']
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, re_ofPair, imI_ofPair,
      imJ_ofPair, imK_ofPair, Complex.mul_re, Complex.mul_im]
    linear_combination (p.imJ ^ 2 + p.imK ^ 2) * normSq_circle c

theorem lineTurn_apply (c : Circle) (p : ℍ[ℝ]) :
    lineTurn c p = ofPair ⟨p.re, p.imI⟩ (c * ⟨p.imJ, p.imK⟩) := rfl

theorem lineTurn_ofPair (c : Circle) (z w : ℂ) : lineTurn c (ofPair z w) = ofPair z (c * w) := rfl

theorem lineTurn_lineTurn (c d : Circle) (p : ℍ[ℝ]) :
    lineTurn c (lineTurn d p) = lineTurn (c * d) p := by
  rw [lineTurn_apply d, lineTurn_ofPair, ← mul_assoc, ← Circle.coe_mul, ← lineTurn_apply]

theorem lineTurn_mul (c : Circle) (p q : ℍ[ℝ]) :
    lineTurn c (p * q) = lineTurn c p * lineTurn c q := by
  ext <;> simp [lineTurn_apply]
  · linear_combination (p.imJ * q.imJ + p.imK * q.imK) * normSq_circle c
  · linear_combination (p.imK * q.imJ - p.imJ * q.imK) * normSq_circle c
  · ring
  · ring

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {u : M → ℂ}
  {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ u x) (h0 : u x ≠ 0)
include hu h0

/-- The direction of a smooth function without zeros is smooth. -/
theorem contMDiffAt_coe_direction :
    ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun y => (direction (u y) : ℂ)) x :=
  contMDiff_coe_sphere.contMDiffAt.comp x ((contMDiffAt_direction h0).comp x hu)

/-- The automorphism over a function without zeros is smooth. -/
theorem contMDiffAt_lineTurn_direction (p : ℍ[ℝ]) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => lineTurn (direction (u y)) p) x :=
  (contDiff_ofPair.comp (contDiff_const.prodMk (contDiff_id.mul
    contDiff_const))).contMDiff.contMDiffAt.comp x (contMDiffAt_coe_direction hu h0)

end Smooth

/-! ### Projections onto lines -/

variable {m : ℕ}

/-- The matrix `P` is the orthogonal projection of `ℂ^m` onto the line of the unit vector `s`. -/
structure ProjectsOnto (P : Matrix (Fin m) (Fin m) ℂ) (s : Fin m → ℂ) : Prop where
  sum_eq : ∑ a, s a * conj (s a) = 1
  apply_eq (a b : Fin m) : P a b = s a * conj (s b)

/-- The column `a` of a projection onto a line, a vector of length one if it is not zero. -/
def unitColumn (P : Matrix (Fin m) (Fin m) ℂ) (a b : Fin m) : ℂ := (√(P a a).re)⁻¹ • P b a

theorem conj_mul_circle (c : Circle) : conj (c : ℂ) * c = 1 := by
  rw [mul_comm, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

theorem direction_circle_mul (c : Circle) {z : ℂ} (hz : z ≠ 0) :
    direction (c * z) = c * direction z := by
  have h : (c : ℂ) * z = (‖z‖ : ℂ) * (c * direction z : Circle) := by
    rw [Circle.coe_mul, mul_left_comm, norm_mul_direction]
  rw [h, direction_real_mul (norm_pos_iff.2 hz)]

theorem direction_mul_conj {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z * conj w) = direction z * (direction w)⁻¹ := by
  have h : z * conj w = ((‖z‖ * ‖w‖ : ℝ) : ℂ) * (direction z * (direction w)⁻¹ : Circle) := by
    conv_lhs => rw [← norm_mul_direction z, ← norm_mul_direction w]
    rw [map_mul, Complex.conj_ofReal, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.ofReal_mul]
    ring
  rw [h, direction_real_mul (mul_pos (norm_pos_iff.2 hz) (norm_pos_iff.2 hw))]

namespace ProjectsOnto

variable {P : Matrix (Fin m) (Fin m) ℂ} {s : Fin m → ℂ} (h : ProjectsOnto P s) {a b : Fin m}
include h

theorem exists_ne_zero : ∃ a, P a a ≠ 0 := by
  by_contra! h1
  have h2 := h.sum_eq
  simp only [← h.apply_eq, h1, Finset.sum_const_zero] at h2
  exact zero_ne_one h2

theorem ne_zero (ha : P a a ≠ 0) : s a ≠ 0 := fun h1 => ha (by rw [h.apply_eq, h1, zero_mul])

theorem apply_ne_zero (ha : P a a ≠ 0) (hb : P b b ≠ 0) : P a b ≠ 0 := by
  rw [h.apply_eq]
  exact mul_ne_zero (h.ne_zero ha) ((map_ne_zero _).2 (h.ne_zero hb))

theorem direction_apply (ha : P a a ≠ 0) (hb : P b b ≠ 0) :
    direction (P a b) = direction (s a) * (direction (s b))⁻¹ := by
  rw [h.apply_eq, direction_mul_conj (h.ne_zero ha) (h.ne_zero hb)]

theorem unitColumn_eq (ha : P a a ≠ 0) (b : Fin m) :
    unitColumn P a b = conj (direction (s a) : ℂ) * s b := by
  have h1 : (P a a).re = ‖s a‖ ^ 2 := by
    rw [h.apply_eq, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [unitColumn, h1, Real.sqrt_sq (norm_nonneg _),
    inv_smul_eq_iff₀ (norm_ne_zero_iff.2 (h.ne_zero ha)), h.apply_eq, Complex.real_smul]
  conv_lhs => rw [← norm_mul_direction (s a)]
  rw [map_mul, Complex.conj_ofReal]
  ring

theorem projectsOnto_unitColumn (ha : P a a ≠ 0) : ProjectsOnto P (unitColumn P a) := by
  have h1 (b c : Fin m) : unitColumn P a b * conj (unitColumn P a c) = s b * conj (s c) := by
    rw [h.unitColumn_eq ha, h.unitColumn_eq ha, map_mul, Complex.conj_conj]
    linear_combination s b * conj (s c) * conj_mul_circle (direction (s a))
  exact ⟨by simp only [h1, h.sum_eq], fun b c => by rw [h1, h.apply_eq]⟩

end ProjectsOnto

/-- The phase between two unit vectors of one line. -/
theorem ProjectsOnto.exists_eq_mul {P : Matrix (Fin m) (Fin m) ℂ} {s s' : Fin m → ℂ}
    (h : ProjectsOnto P s) (h' : ProjectsOnto P s') : ∃ c : Circle, ∀ a, s' a = c * s a := by
  obtain ⟨b, hb⟩ := h.exists_ne_zero
  refine ⟨direction (s' b) * (direction (s b))⁻¹, fun a => ?_⟩
  have h1 := (h.unitColumn_eq hb a).symm.trans (h'.unitColumn_eq hb a)
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, mul_assoc, h1]
  linear_combination -s' a * conj_mul_circle (direction (s' b))

variable {m' : ℕ}

/-- The matrix `R` maps the line of the projection `P` isometrically onto that of `P'`. -/
def MapsLine (R : Matrix (Fin m') (Fin m) ℂ) (P : Matrix (Fin m) (Fin m) ℂ)
    (P' : Matrix (Fin m') (Fin m') ℂ) : Prop :=
  ∃ s s', ProjectsOnto P s ∧ ProjectsOnto P' s' ∧ ∀ a b, R a b = s' a * conj (s b)

/-- The phase of an isometry between lines in which unit vectors are chosen. -/
theorem MapsLine.exists_mul_eq {R : Matrix (Fin m') (Fin m) ℂ} {P : Matrix (Fin m) (Fin m) ℂ}
    {P' : Matrix (Fin m') (Fin m') ℂ} (h : MapsLine R P P') {s : Fin m → ℂ} {s' : Fin m' → ℂ}
    (hs : ProjectsOnto P s) (hs' : ProjectsOnto P' s') :
    ∃ c : Circle, ∀ a b, (c : ℂ) * R a b = s' a * conj (s b) := by
  obtain ⟨t, t', ht, ht', hR⟩ := h
  obtain ⟨c, hc⟩ := ht.exists_eq_mul hs
  obtain ⟨c', hc'⟩ := ht'.exists_eq_mul hs'
  refine ⟨c' * c⁻¹, fun a b => ?_⟩
  rw [hR, hc, hc', Circle.coe_mul, Circle.coe_inv_eq_conj, map_mul]
  ring

end FurtherProofs.InstantonKnot
