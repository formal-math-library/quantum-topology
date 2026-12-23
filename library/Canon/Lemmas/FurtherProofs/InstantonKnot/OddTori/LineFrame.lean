/-
Frames of the bundle of a complex line along a map from a vector space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.FixedSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.Frame
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# Frames of the bundle of a line

A field of complex lines over a vector space has a smooth section of length one.  So the bundle of a
line has a frame along each map from a vector space, whose changes are those of the section.

## Main results

* `FurtherProofs.InstantonKnot.IsLineField.exists_section`: the section.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOfLine.exists_frameAlong`: the frame.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m : ℕ}

namespace ProjectsOnto

variable {Q : Matrix (Fin m) (Fin m) ℂ} {s u : Fin m → ℂ} (h : ProjectsOnto Q s)
include h

theorem mulVec_eq (v : Fin m → ℂ) : Q.mulVec v = (∑ b, conj (s b) * v b) • s := by
  ext a
  simp only [Matrix.mulVec, dotProduct, h.apply_eq, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem mulVec_self : Q.mulVec s = s := by
  have h1 := h.sum_eq
  simp only [mul_comm (s _)] at h1
  rw [h.mulVec_eq, h1, one_smul]

/-- A unit vector which the projection onto a line keeps. -/
theorem of_mulVec_eq (hu : Q.mulVec u = u) (hu1 : ∑ a, u a * conj (u a) = 1) :
    ProjectsOnto Q u := by
  set c := ∑ b, conj (s b) * u b
  have hc (a : Fin m) : u a = c * s a := by
    conv_lhs => rw [← hu, h.mulVec_eq]
    rfl
  have h1 : c * conj c = 1 := by
    rw [← hu1, ← mul_one (c * conj c), ← h.sum_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [hc, map_mul]; ring
  refine ⟨hu1, fun a b => ?_⟩
  rw [h.apply_eq, hc, hc, map_mul]
  linear_combination -s a * conj (s b) * h1

end ProjectsOnto

/-- **Sections of a field of lines** over a vector space. -/
theorem IsLineField.exists_section {Q : X → Matrix (Fin m) (Fin m) ℂ}
    (hQ : IsLineField 𝓘(ℝ, X) Q) : ∃ u : X → Fin m → ℂ, (∀ a, ContDiff ℝ ∞ fun z => u z a) ∧
      ∀ z, ProjectsOnto (Q z) (u z) := by
  let N (z : X) : EuclideanSpace ℂ (Fin m) →L[ℝ] EuclideanSpace ℂ (Fin m) :=
    LinearMap.toContinuousLinearMap (((2 : ℂ) • Matrix.toLpLin 2 2 (Q z) - 1).restrictScalars ℝ)
  have hN (z : X) (v : EuclideanSpace ℂ (Fin m)) :
      N z v = WithLp.toLp 2 ((2 : ℂ) • (Q z).mulVec v - v) := by
    simp [N, Matrix.toLpLin_apply]
  have h1 : ContDiff ℝ ∞ N := contDiff_clm_apply_iff.2 fun v => (contDiff_piLp 2).2 fun a => by
    simp only [hN, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul]
    exact (contDiff_const.mul (ContDiff.sum fun b _ => (hQ.contMDiff a b).contDiff.mul
      contDiff_const)).sub contDiff_const
  have h2 (z : X) (v : EuclideanSpace ℂ (Fin m)) : N z (N z v) = v := by
    obtain ⟨s, hs⟩ := hQ.exists_projectsOnto z
    have h3 : (Q z).mulVec ((Q z).mulVec v) = (Q z).mulVec v := by
      rw [hs.mulVec_eq v, Matrix.mulVec_smul, hs.mulVec_self]
    rw [hN, hN, Matrix.mulVec_sub, Matrix.mulVec_smul, h3]
    refine congrArg (WithLp.toLp 2) (show _ = v.ofLp from ?_)
    module
  have h3 (z : X) : ∃ v : EuclideanSpace ℂ (Fin m), v ≠ 0 ∧ N z v = v := by
    obtain ⟨s, hs⟩ := hQ.exists_projectsOnto z
    obtain ⟨a, ha⟩ := hs.exists_ne_zero
    refine ⟨WithLp.toLp 2 s, fun h0 => hs.ne_zero ha (congrArg (fun v => v.ofLp a) h0), ?_⟩
    rw [hN, hs.mulVec_self]
    refine congrArg (WithLp.toLp 2) ?_
    module
  obtain ⟨σ, hσ, hσ1⟩ := Official.exists_fixed_section isOpen_univ convex_univ h1.contDiffOn
    (fun z _ => h2 z) fun z _ => h3 z
  have h4 (z : X) : σ z ≠ 0 := (hσ1 z (mem_univ z)).1
  have h5 : ContDiff ℝ ∞ σ := contDiffOn_univ.1 hσ
  refine ⟨fun z => (‖σ z‖⁻¹ • σ z).ofLp, (contDiff_piLp 2).1 (((h5.norm ℂ h4).inv fun z =>
    norm_ne_zero_iff.2 (h4 z)).smul h5), fun z => ?_⟩
  obtain ⟨s, hs⟩ := hQ.exists_projectsOnto z
  refine hs.of_mulVec_eq ?_ ?_
  · have h6 := congrArg WithLp.ofLp (hσ1 z (mem_univ z)).2
    rw [hN, sub_eq_iff_eq_add, ← two_smul ℂ] at h6
    show (Q z).mulVec (‖σ z‖⁻¹ • (σ z).ofLp) = ‖σ z‖⁻¹ • (σ z).ofLp
    rw [Matrix.mulVec_smul, smul_right_injective _ two_ne_zero h6]
  · have h6 := EuclideanSpace.norm_sq_eq (‖σ z‖⁻¹ • σ z)
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h4 z))] at h6
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h6.symm.trans (one_pow 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {P : M → Matrix (Fin m) (Fin m) ℂ} {φ : X → M}

/-- **The frame of the bundle of a line** along a map: it changes as a unit vector of the line. -/
theorem QuaternionBundle.IsOfLine.exists_frameAlong (h : F.IsOfLine P)
    (hφ : ContMDiff 𝓘(ℝ, X) I ∞ φ) : ∃ (V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (u : X → Fin m → ℂ),
      F.IsFrameAlong φ V ∧ (∀ a, ContDiff ℝ ∞ fun z => u z a) ∧
        (∀ z, ProjectsOnto (P (φ z)) (u z)) ∧ ∀ {z z' : X} {c : Circle}, φ z' = φ z →
          (∀ a, u z' a = c * u z a) → ∀ p, V z' p = V z (lineTurn c p) := by
  have hP := h.isLineField
  obtain ⟨U, s, hU, hs, hi, hj⟩ := h
  obtain ⟨u, hu, hu1⟩ := IsLineField.exists_section (Q := fun z => P (φ z))
    ⟨fun a b => (hP.contMDiff a b).comp hφ, fun z => hP.exists_projectsOnto (φ z)⟩
  choose c hc using fun z => (hs (φ z)).exists_eq_mul (hu1 z)
  refine ⟨fun z => (lineTurn (c z)).trans (U (φ z)), u, ⟨fun z p q => ?_, fun {z k} p hk => ?_⟩, hu,
    hu1, fun {z z' d} hz hd p => ?_⟩
  · simp only [LinearIsometryEquiv.trans_apply, lineTurn_mul, hU]
  · let τ (y : X) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := (U (φ y)).trans (F.turn k (φ y))
    have hτ (y : X) (p q : ℍ[ℝ]) : τ y (p * q) = τ y p * τ y q := by simp [τ, hU, F.turn_mul]
    have hτ1 (y : X) : τ y 1 = 1 :=
      (mul_eq_left₀ (show τ y 1 ≠ 0 by simp)).1 (by rw [← hτ, mul_one])
    have h1 {f : M → ℍ[ℝ]} (hf : F.IsSmooth f) :
        ContDiffAt ℝ ∞ (fun y => F.turn k (φ y) (f (φ y))) z :=
      ((hf.contMDiffAt hk).comp z (hφ z)).contDiffAt
    let L : ℂ →ₗ[ℝ] ℍ[ℝ] :=
      { toFun := ofPair 0
        map_add' := fun p q => by ext <;> simp
        map_smul' := fun r p => by ext <;> simp }
    have h2 (y : X) : ∑ a, ((u y a).re • 1 + (u y a).im • ofPair Complex.I 0) *
        ofPair 0 (conj (s (φ y) a)) = ofPair 0 (c y) := by
      have h3 := congrArg (fun w => L (c y * w)) (hs (φ y)).sum_eq
      simp only [Finset.mul_sum, map_sum, mul_one] at h3
      refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h3
      rw [← mul_assoc, ← hc]
      ext <;> simp [L]
    have h3 (y : X) : τ y (lineTurn (c y) p) = p.re • 1 + p.imI • τ y (ofPair Complex.I 0) +
        (p.imJ • 1 + p.imK • τ y (ofPair Complex.I 0)) * ∑ a, ((u y a).re • 1 +
          (u y a).im • τ y (ofPair Complex.I 0)) * τ y (ofPair 0 (conj (s (φ y) a))) := by
      have h4 : lineTurn (c y) p = p.re • 1 + p.imI • ofPair Complex.I 0 +
          (p.imJ • 1 + p.imK • ofPair Complex.I 0) * ofPair 0 (c y) := by
        ext <;> simp [lineTurn_apply] <;> ring
      rw [h4, ← h2]
      simp only [map_add, map_smul, hτ, map_sum, hτ1]
    refine ContDiffAt.congr_of_eventuallyEq ?_ (.of_forall h3)
    have h4 (a : Fin m) := (hu a).contDiffAt (x := z)
    have h5 (a : Fin m) : ContDiffAt ℝ ∞ (fun y => (u y a).re) z :=
      Complex.reCLM.contDiff.contDiffAt.comp z (h4 a)
    have h6 (a : Fin m) : ContDiffAt ℝ ∞ (fun y => (u y a).im) z :=
      Complex.imCLM.contDiff.contDiffAt.comp z (h4 a)
    have h7 := h1 hi
    have h8 (a : Fin m) := h1 (hj a)
    have h9 : ContDiffAt ℝ ∞ (fun y => ∑ a, ((u y a).re • (1 : ℍ[ℝ]) +
        (u y a).im • τ y (ofPair Complex.I 0)) * τ y (ofPair 0 (conj (s (φ y) a)))) z :=
      ContDiffAt.sum fun a _ => (((h5 a).smul contDiffAt_const).add ((h6 a).smul h7)).mul (h8 a)
    exact (contDiffAt_const.add (h7.const_smul _)).add
      ((contDiffAt_const.add (h7.const_smul _)).mul h9)
  · obtain ⟨a, ha⟩ := (hs (φ z)).exists_ne_zero
    have h1 := hd a
    rw [hc, hc, hz] at h1
    have h2 : c z' = c z * d := Circle.ext (mul_right_cancel₀ ((hs (φ z)).ne_zero ha) (by
      rw [h1, Circle.coe_mul]
      ring))
    simp only [LinearIsometryEquiv.trans_apply, lineTurn_lineTurn, h2, hz]

end FurtherProofs.InstantonKnot
