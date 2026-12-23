/-
Comparison of the orientations of two tubes of a link.
-/
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Manifold.Orientation.Coorientation
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Comparison of two tubes of a link

Let `G` be a complex function on a three-manifold that vanishes on a link and is a submersion there.
Two tubes of the link on whose discs `G` is a non-negative multiple of the disc coordinate preserve
orientation together.

## Main result

* `FurtherProofs.ContactClass.preservesOrientation_of_nonneg`: the comparison.
-/

open scoped Manifold ContDiff ComplexConjugate ComplexOrder
open Set

noncomputable section

namespace FurtherProofs.ContactClass

/-- The differential at the core of a submersion that vanishes on the core and is a non-negative
multiple of the disc coordinate on the disc. -/
theorem apply_core_of_nonneg {φ : ℝ × ℂ → ℂ} {D : ℝ × ℂ →L[ℝ] ℂ} (hφ : HasFDerivAt φ D 0)
    (hD : Function.Surjective D) (h0 : ∀ t, φ (t, 0) = 0)
    (h : ∀ w : ℂ, 0 ≤ φ (0, w) * conj w) :
    D (1, 0) = 0 ∧ ∀ w : ℂ, w ≠ 0 → 0 < (D (0, w) * conj w).re := by
  have h1 : D (1, 0) = 0 := by
    refine (hφ.hasLineDerivAt (1, 0)).unique ?_
    simpa [HasLineDerivAt, h0] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hw : ∀ (t : ℝ) (w : ℂ), D (t, w) = D (0, w) := fun t w => by
    rw [show ((t, w) : ℝ × ℂ) = t • (1, 0) + (0, w) by simp, map_add, map_smul, h1, smul_zero,
      zero_add]
  refine ⟨h1, fun w hw0 => ?_⟩
  have h2 : 0 ≤ D (0, w) * conj w := by
    refine ge_of_tendsto ((HasDerivAt.tendsto_slope_zero_right
      (hφ.hasLineDerivAt (0, w))).mul_const (conj w)) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : 0 < t := ht
    have h3 := mul_nonneg (Complex.zero_le_real.2 (sq_nonneg t⁻¹)) (h (t * w))
    convert h3 using 1
    simp [show φ 0 = 0 from h0 0, field]
  have h3 : Function.Injective (D ∘L ContinuousLinearMap.inr ℝ ℝ ℂ) := by
    refine LinearMap.injective_iff_surjective.2 fun z => ?_
    obtain ⟨⟨t, w⟩, rfl⟩ := hD z
    exact ⟨w, (hw t w).symm⟩
  have h4 : D (0, w) * conj w ≠ 0 := mul_ne_zero
    (fun h => hw0 (h3 (h.trans (map_zero (D ∘L ContinuousLinearMap.inr ℝ ℝ ℂ)).symm))) (by simpa)
  exact (Complex.pos_iff.1 (h2.lt_of_ne h4.symm)).1

/-- Two linear maps of `ℝ × ℂ` that agree on `(1, 0)` carry orientations in the same way if some
map `g` vanishes on the image of `(1, 0)` and turns the images of `(0, w)` by less than a right
angle from `w`. -/
theorem carriesOrientation_of_re_pos {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {o : _root_.Orientation ℝ (ℝ × ℂ) (Fin (Module.finrank ℝ (ℝ × ℂ)))}
    {o' : _root_.Orientation ℝ E' (Fin (Module.finrank ℝ E'))} {A A' : ℝ × ℂ →L[ℝ] E'}
    (h : Manifold.CarriesOrientation o o' A) (h1 : A' (1, 0) = A (1, 0)) {g : E' →L[ℝ] ℂ}
    (hg : g (A (1, 0)) = 0) (hA : ∀ w : ℂ, w ≠ 0 → 0 < (g (A (0, w)) * conj w).re)
    (hA' : ∀ w : ℂ, w ≠ 0 → 0 < (g (A' (0, w)) * conj w).re) :
    Manifold.CarriesOrientation o o' A' := by
  obtain ⟨e, he, -⟩ := id h
  have hbij (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : Function.Bijective ((1 - r) • A + r • A') := by
    have hinj : Function.Injective ((1 - r) • A + r • A') := by
      refine (injective_iff_map_eq_zero _).2 fun ⟨t, w⟩ h0 => ?_
      have h2 : t • A (1, 0) + ((1 - r) • A (0, w) + r • A' (0, w)) = 0 := by
        rw [show ((t, w) : ℝ × ℂ) = t • (1, 0) + (0, w) by simp, map_add, map_smul] at h0
        simp only [add_apply, smul_apply, h1] at h0
        rw [← h0]
        module
      have hw : w = 0 := by
        by_contra hw
        have h3 := congrArg (fun v => (g v * conj w).re) h2
        simp only [map_add, map_smul, hg, smul_zero, zero_add, map_zero, zero_mul, add_mul,
          Complex.add_re, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul,
          Complex.zero_re] at h3
        exact (convex_Ioi (0 : ℝ) (hA w hw) (hA' w hw) (sub_nonneg.2 hr.2) hr.1
          (sub_add_cancel 1 r)).ne' h3
      have ht : t = 0 := by simpa [hw, ← he, Prod.mk_zero_zero] using h2
      rw [hw, ht, Prod.mk_zero_zero]
    have := e.finiteDimensional
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := ((1 - r) • A + r • A').toLinearMap) e.finrank_eq).1 hinj⟩
  have key := Manifold.CarriesOrientation.of_isPreconnected (w := o) (w' := o')
    (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) (L := fun r : ℝ => (1 - r) • A + r • A')
    (Continuous.continuousOn (by fun_prop)) hbij (left_mem_Icc.2 zero_le_one) (by simpa)
    (right_mem_Icc.2 zero_le_one)
  simpa using key

/-- **Comparison of two tubes.**  Let `G` be a submersion at the points of the link that vanishes
there.  If on the discs of two tubes `G` is a non-negative multiple of the disc coordinate and one
tube preserves orientation, then the other does as well. -/
theorem preservesOrientation_of_nonneg {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} {o : Manifold.Orientation (𝓡 3) M} {T T' : Knot.Tube L}
    (hT : T.PreservesOrientation o) {G : M → ℂ} (hG : MDifferentiable (𝓡 3) 𝓘(ℝ, ℂ) G)
    (hG' : ∀ i t, Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G (L i t)))
    (h0 : ∀ i t, G (L i t) = 0) (h : ∀ i w, 0 ≤ G (T i (0, w)) * conj w)
    (h' : ∀ i w, 0 ≤ G (T' i (0, w)) * conj w) : T'.PreservesOrientation o := by
  refine (T'.preservesOrientation_iff_forall_exists o).2 fun i => ⟨0, ?_⟩
  let A (T : Knot.Tube L) : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) 0
  let g : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ := mfderiv (𝓡 3) 𝓘(ℝ, ℂ) G (L i 0)
  have hA (T : Knot.Tube L) : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) 0 (A T) :=
    ((T.contMDiff_self i).mdifferentiable (by simp) 0).hasMFDerivAt
  have hl (T : Knot.Tube L) :
      A T (1, 0) = (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) 0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) := by
    have h1 := (hA T).comp (0 : ℝ)
      (ContinuousLinearMap.inl ℝ ℝ ℂ).hasFDerivAt.hasMFDerivAt
    rw [show T i ∘ ContinuousLinearMap.inl ℝ ℝ ℂ = L i from funext (T.core i)] at h1
    exact (congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => B 1) h1.mfderiv).symm
  have hg (T : Knot.Tube L) (h : ∀ i w, 0 ≤ G (T i (0, w)) * conj w) :
      g (A T (1, 0)) = 0 ∧ ∀ w : ℂ, w ≠ 0 → 0 < (g (A T (0, w)) * conj w).re := by
    have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) G (T i 0) g := by
      rw [show T i 0 = L i 0 from T.core i 0]
      exact (hG _).hasMFDerivAt
    refine apply_core_of_nonneg (φ := fun p => G (T i p)) (D := g ∘L A T)
      (h1.comp 0 (hA T)).hasFDerivAt ?_ (fun t => by rw [T.core, h0]) (h i)
    exact (hG' i 0).comp (T.mfderiv_self_bijective i 0).2
  have hc (T : Knot.Tube L) : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).PreservesAt o (T i) 0 ↔
        Manifold.CarriesOrientation (E := ℝ × ℂ) (E' := EuclideanSpace ℝ (Fin 3))
          Manifold3.stdOrientationRealComplex (o.toFun (L i 0)) (A T) := by
    have ho (y : M) (hy : y = L i 0) : (o.toFun y : _root_.Orientation ℝ
        (EuclideanSpace ℝ (Fin 3)) _) = o.toFun (L i 0) := by
      subst hy
      rfl
    rw [← ho _ (T.core i 0)]
    exact Iff.rfl
  exact (hc T').2 (carriesOrientation_of_re_pos ((hc T).1 (hT i 0)) ((hl T').trans (hl T).symm)
    (hg T h).1 (hg T h).2 (hg T' h').2)

end FurtherProofs.ContactClass
