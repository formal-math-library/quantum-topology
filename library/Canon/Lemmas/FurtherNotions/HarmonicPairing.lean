/-
The pairing of the periods of two twisted forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.One
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Bracket
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Periods

/-!
# The pairing of harmonic classes

The periods of a holomorphic one-form with values in the adjoint bundle are a tangent cocycle.  The
pairing of Atiyah and Bott of two of them is the imaginary part of the Hermitian product of the
forms, integrated over the surface.  So multiplication by `√-1` preserves the pairing, and a form
that does not vanish pairs positively with its multiple by `√-1`.

## Main results

* `FurtherNotions.atiyahBottPairing_smul_I`: the pairing is invariant under `√-1`.
* `FurtherNotions.atiyahBottPairing_smul_I_pos`: it is positive on a form and its multiple by `√-1`.
-/

open Complex Matrix Set MeasureTheory FlatConnection QuantumRep.SUn LowDimensionalTopology.TwistedHodge
open FurtherTheory.Faithful
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherNotions

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}

/-- A map with the periods of a cocycle at the generators has them at every word. -/
theorem apply_moebius_mk {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hP : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι (PresentedGroup.of x)) z) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (w : FreeGroup (Fin g × Fin 2)) : ∀ z ∈ upperHalfPlaneSet,
      P (moebius (ι (PresentedGroup.mk _ w)) z) =
        toVec (c.1 w) + adjointRep ρ (PresentedGroup.mk _ w) (P z) := by
  have hT : ∀ u v p, toVec (c.1 (u * v)) + adjointRep ρ (PresentedGroup.mk _ (u * v)) p =
      toVec (c.1 u) + adjointRep ρ (PresentedGroup.mk _ u)
        (toVec (c.1 v) + adjointRep ρ (PresentedGroup.mk _ v) p) := fun u v p => by
    rw [c.2.2.1, map_add toVec, ← adjointRep_mk, map_add (adjointRep ρ _),
      map_mul (PresentedGroup.mk _), map_mul (adjointRep ρ), add_assoc]
    rfl
  have h1 : ∀ p, toVec (c.1 1) + adjointRep ρ (PresentedGroup.mk _ 1) p = p := fun p => by
    have e : c.1 1 = 0 := by simpa [IrreducibleRep.holonomy] using c.2.2.1 1 1
    rw [e, map_one, map_one, map_zero, zero_add]
    rfl
  induction w using FreeGroup.induction_on with
  | C1 => intro z hz; rw [h1, map_one, map_one, moebius_one hz]
  | of x => exact hP x
  | inv_of x hx =>
    intro z hz
    have e := hx _ (moebius_mem (ι (PresentedGroup.mk _ (FreeGroup.of x)⁻¹)) hz)
    rw [← moebius_mul _ _ hz, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      moebius_one hz] at e
    rw [e, ← hT, inv_mul_cancel, h1]
  | mul u v hu hv =>
    intro z hz
    rw [hT, ← hv z hz, ← hu _ (moebius_mem _ hz), map_mul, map_mul, moebius_mul _ _ hz]

variable (n) in
/-- The real part of the Hermitian product of two matrices, given as vectors. -/
def realInner : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ _ ℂ ℝ reCLM).comp (isBoundedBilinearMap_inner (𝕜 := ℂ)
    (E := EuclideanSpace ℂ (Fin n × Fin n))).toContinuousLinearMap

/-- The bilinear map `realInner` has the real part of the Hermitian product as its values. -/
theorem realInner_apply (x y : EuclideanSpace ℂ (Fin n × Fin n)) :
    realInner n x y = (inner ℂ x y).re := rfl

/-- For skew-Hermitian matrices the trace of the product is minus the Hermitian product. -/
theorem re_trace_mul {X Y : Matrix (Fin n) (Fin n) ℂ} (hX : star X = -X) :
    (Matrix.trace (X * Y)).re = -realInner n (toVec X) (toVec Y) := by
  rw [realInner_apply, inner_toVec, hX, neg_mul, Matrix.trace_neg, neg_re, neg_neg]

/-- **The pairing of harmonic classes** is the imaginary part of the Hermitian product of the
twisted forms, integrated over the surface. -/
theorem atiyahBottPairing_eq_integral (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hι : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x)
    (hpc : IsProperCocompact ι) {χ : ℂ → ℝ} (hχ : IsCutoff ι χ)
    {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ} (hf : IsAdjointDifferential h ρ f)
    (hf' : IsAdjointDifferential h ρ f') {c c' : ρ.tangentCocycles}
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf' (PresentedGroup.of (some x))) :
    atiyahBottPairing c c' =
      1 / (2 * π ^ 2) * ∫ z, χ z * (inner ℂ (toVec (f z)) (toVec (f' z))).im := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  obtain ⟨P, hPs, hP0, -, hPd, hPe⟩ := exists_skewPrimitive hh hf
  obtain ⟨Q, hQs, hQ0, -, hQd, hQe⟩ := exists_skewPrimitive hh hf'
  have hP := apply_moebius_mk (ι := ι) (c := c) (P := P) fun x z hz => by rw [hι, hPe x z hz, hc]
  have hQ := apply_moebius_mk (ι := ι) (c := c') (P := Q) fun x z hz => by rw [hι, hQe x z hz, hc']
  have haff : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}, P I = 0 →
      (∀ w, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι (PresentedGroup.mk _ w)) z) =
        toVec (c.1 w) + adjointRep ρ (PresentedGroup.mk _ w) (P z)) →
      IsAffineEquivariant ι (adjointRep ρ) (fun γ => P (moebius (ι γ) I)) P :=
    fun h0 hP γ z hz => by
      obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective _ γ
      beta_reduce
      rw [hP w z hz, hP w I hI, h0, map_zero, add_zero]
  have key := sum_corner_eq_integral (B := realInner n) hg hh hι hpc hχ (haff hP0 hP) (haff hQ0 hQ)
    (hPs.of_le ENat.LEInfty.out) (hQs.of_le ENat.LEInfty.out) fun γ x y => by
      rw [realInner_apply, LinearIsometryEquiv.inner_map_map, realInner_apply]
  have hval : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}, P I = 0 →
      (∀ w, ∀ z ∈ upperHalfPlaneSet, P (moebius (ι (PresentedGroup.mk _ w)) z) =
        toVec (c.1 w) + adjointRep ρ (PresentedGroup.mk _ w) (P z)) → ∀ l,
      P (relatorCorner ι l) = toVec (c.1 (FreeGroup.mk ((surfaceWord g).take l))) :=
    fun h0 hP l => by rw [relatorCorner, relatorPrefix, hP _ I hI, h0, map_zero, add_zero]
  have hsum : atiyahBottPairing c c' = -(1 / (16 * π ^ 2) * ∑ l : Fin (surfaceWord g).length,
      (realInner n (P (relatorCorner ι l)) (Q (relatorCorner ι (l + 1))) -
        realInner n (P (relatorCorner ι (l + 1))) (Q (relatorCorner ι l)))) := by
    rw [atiyahBottPairing, ← mul_neg, ← Finset.sum_neg_distrib, re_sum, Finset.sum_range]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hval hP0 hP, hval hP0 hP, hval hQ0 hQ, hval hQ0 hQ, Matrix.trace_sub, sub_re,
      Matrix.trace_mul_comm (c'.1 _), re_trace_mul (c.2.1 _).1, re_trace_mul (c.2.1 _).1]
    ring
  have hcross : ∀ z, χ z * crossDensity (realInner n) P Q z =
      -4 * (χ z * (inner ℂ (toVec (f z)) (toVec (f' z))).im) := fun z => by
    by_cases hz : χ z = 0
    · simp [hz]
    have hzU := hχ.tsupport_subset (subset_tsupport _ hz)
    have h1 : (inner ℂ (toVec (star (f z))) (toVec (star (f' z)))).im =
        -(inner ℂ (toVec (f z)) (toVec (f' z))).im := by
      rw [inner_toVec, inner_toVec, star_star, Matrix.trace_mul_comm, ← conj_im, ← star_def,
        ← Matrix.trace_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, star_star]
    simp only [crossDensity, fderiv_apply_eq_dz, hPd z hzU, hQd z hzU, realInner_apply]
    simp [inner_add_left, inner_smul_left, h1]
    ring
  rw [hsum, key]
  simp only [hcross, integral_const_mul]
  ring

section Rotation

variable {h : SurfaceGroupExtension g →* SL(2, ℝ)} {f f' : ℂ → Matrix (Fin n) (Fin n) ℂ}
  {c c' e e' : ρ.tangentCocycles}

/-- **Multiplication of the forms by `√-1` preserves the pairing of their periods.** -/
theorem atiyahBottPairing_smul_I (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f) (hf' : IsAdjointDifferential h ρ f')
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (hc' : ∀ x, c'.1 (FreeGroup.of x) = harmonicPeriod h hh hf' (PresentedGroup.of (some x)))
    (he : ∀ x, e.1 (FreeGroup.of x) =
      harmonicPeriod h hh (hf.const_smul I) (PresentedGroup.of (some x)))
    (he' : ∀ x, e'.1 (FreeGroup.of x) =
      harmonicPeriod h hh (hf'.const_smul I) (PresentedGroup.of (some x))) :
    atiyahBottPairing e e' = atiyahBottPairing c c' := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨h1, h2, h3, h4, h5⟩
  rw [atiyahBottPairing_eq_integral hg hh hι hpc hχ _ _ he he',
    atiyahBottPairing_eq_integral hg hh hι hpc hχ hf hf' hc hc']
  simp

/-- **A form that does not vanish pairs positively with its multiple by `√-1`.** -/
theorem atiyahBottPairing_smul_I_pos (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hf : IsAdjointDifferential h ρ f)
    (hc : ∀ x, c.1 (FreeGroup.of x) = harmonicPeriod h hh hf (PresentedGroup.of (some x)))
    (he : ∀ x, e.1 (FreeGroup.of x) =
      harmonicPeriod h hh (hf.const_smul I) (PresentedGroup.of (some x)))
    (hne : ∃ z : UpperHalfPlane, f z ≠ 0) : 0 < atiyahBottPairing c e := by
  obtain ⟨ι, hι, hpc⟩ := exists_surfaceHom hg hh
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := hpc.exists_cutoff
  have hχ : IsCutoff ι χ := ⟨h1, h2, h3, h4, h5⟩
  have hfv : DifferentiableOn ℂ (fun z => toVec (f z)) upperHalfPlaneSet :=
    differentiableOn_euclidean.2 fun p => hf.1 p.1 p.2
  rw [atiyahBottPairing_eq_integral hg hh hι hpc hχ hf _ hc he]
  refine mul_pos (by positivity) ?_
  have hval : ∀ z, χ z * (inner ℂ (toVec (f z)) (toVec (I • f z))).im = χ z * ‖toVec (f z)‖ ^ 2 :=
    fun z => by
      rw [map_smul, inner_smul_right, I_mul_im]
      exact congrArg _ (inner_self_eq_norm_sq (𝕜 := ℂ) _)
  simp only [hval]
  have hcont : Continuous fun z => χ z * ‖toVec (f z)‖ ^ 2 :=
    ContinuousOn.continuous_of_tsupport_subset (h1.continuous.continuousOn.mul
      (hfv.continuousOn.norm.pow 2)) isOpen_upperHalfPlaneSet (tsupport_mul_subset_left.trans h3)
  obtain ⟨z, hz⟩ : ∃ z, χ z * ‖toVec (f z)‖ ^ 2 ≠ 0 := by
    by_contra! hall
    have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
    obtain ⟨γ, hγ⟩ : ∃ γ, χ (moebius (ι γ) I) ≠ 0 := by
      by_contra! h0
      simpa [periodize, h0] using h5 I hI
    have h0 := (hfv.analyticOnNhd
      isOpen_upperHalfPlaneSet).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_halfSpace_im_gt 0).isPreconnected (moebius_mem (ι γ) hI)
        ((h1.continuous.continuousAt.eventually_ne hγ).mono fun w hw => by simpa [hw] using hall w)
    obtain ⟨z, hz⟩ := hne
    exact hz (toVec.injective ((h0 z.im_pos).trans (map_zero toVec).symm))
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero h2.mul_right
    (fun z => mul_nonneg (h4 z) (sq_nonneg _)) hz

end Rotation

end FurtherNotions
