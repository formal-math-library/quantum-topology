/-
The pairing of Atiyah and Bott is an integral over the surface.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Degree.One
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Positivity

/-!
# The pairing of Atiyah and Bott as an integral

Two maps of the half-plane to the matrices have the periods of two tangent cocycles of a
representation of the surface group, twisted by its adjoint action.  The pairing of the cocycles is
the integral over the surface of the trace of the product of the differentials of the maps.

## Main definitions

* `FurtherTheory.Faithful.vecTracePairing`: the real part of the trace of a product.

## Main results

* `FurtherTheory.Faithful.sum_cocycle_eq_integral`: the same for any invariant pairing.
* `FurtherTheory.Faithful.atiyahBottPairing_eq_integral_crossDensity`: the pairing as an integral.
-/

open Complex FlatConnection LowDimensionalTopology.TwistedHodge MeasureTheory QuantumRep.SUn Set
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {j : RelatorGroup g →* SL(2, ℝ)}
  {χ : ℂ → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P Q : ℂ → V} {R : RelatorGroup g →* (V ≃ₗᵢ[ℂ] V)} {c c' v : RelatorGroup g → V}

/-- Infinitesimal conjugations pair to zero with every function that has equivariant chords. -/
theorem sum_cross_eq_zero (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y)
    (hv : ∀ γ δ, v (γ * δ) = v γ + R γ (v δ - v 1)) (p : V) :
    ∑ l : Fin (surfaceWord g).length,
      (B (R (relatorPrefix g l) p) (v (relatorPrefix g (l + 1))) -
        B (R (relatorPrefix g (l + 1)) p) (v (relatorPrefix g l))) = 0 := by
  have htele : ∑ l : Fin (surfaceWord g).length,
      (B (R (relatorPrefix g l) p) (v (relatorPrefix g l)) -
        B (R (relatorPrefix g (l + 1)) p) (v (relatorPrefix g (l + 1)))) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun l => B (R (relatorPrefix g l) p) (v (relatorPrefix g l)) -
        B (R (relatorPrefix g (l + 1)) p) (v (relatorPrefix g (l + 1)))),
      Finset.sum_range_sub' (fun l => B (R (relatorPrefix g l) p) (v (relatorPrefix g l))),
      relatorPrefix_zero, relatorPrefix_length, sub_self]
  have hstep : ∀ w x, B (R w p) (v (w * x)) - B (R (w * x) p) (v w) =
      B (R w p) (v w) - B (R (w * x) p) (v (w * x)) + B (p + R x p) (v x - v 1) := fun w x => by
    have e1 := hB w p (v x - v 1)
    have e2 := hB w (R x p) (v x - v 1)
    rw [map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, hv w x, map_add,
      map_add, map_add, _root_.add_apply, e1, e2]
    ring
  have hletter := sum_letterSign_eq_zero fun x =>
    B (p + R (PresentedGroup.of x) p) (v (PresentedGroup.of x) - v 1)
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_)
    (Finset.sum_add_distrib.trans ((congrArg₂ (· + ·) htele hletter).trans (add_zero 0)))
  rw [relatorPrefix_succ l]
  unfold letterSign
  generalize relatorPrefix g l = w
  cases ((surfaceWord g).get l).2
  · have e := hstep (w * (PresentedGroup.of ((surfaceWord g).get l).1)⁻¹)
      (PresentedGroup.of ((surfaceWord g).get l).1)
    rw [inv_mul_cancel_right] at e
    simp only [cond_false]
    linarith
  · exact hstep _ _

/-- **The pairing of the periods** of two maps, on the relator, is that of their values at the
corners of the polygon. -/
theorem sum_period_eq_sum_corner {B : V →L[ℝ] V →L[ℝ] ℝ}
    (hP : IsAffineEquivariant j R c P) (hQ : IsAffineEquivariant j R c' Q)
    (hB : ∀ γ x y, B (R γ x) (R γ y) = B x y) :
    ∑ l : Fin (surfaceWord g).length,
      (B (c (relatorPrefix g l)) (c' (relatorPrefix g (l + 1))) -
        B (c (relatorPrefix g (l + 1))) (c' (relatorPrefix g l))) =
    ∑ l : Fin (surfaceWord g).length,
      (B (P (relatorCorner j l)) (Q (relatorCorner j (l + 1))) -
        B (P (relatorCorner j (l + 1))) (Q (relatorCorner j l))) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have h1 : c 1 = 0 := by simpa [moebius_one hI] using hP 1 I hI
  have hc : ∀ γ δ, c (γ * δ) = c γ + R γ (c δ - c 1) := fun γ δ => by
    have e := hP (γ * δ) I hI
    rw [map_mul, moebius_mul _ _ hI, hP _ _ (moebius_mem _ hI), hP _ _ hI, map_add, ← add_assoc,
      map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply] at e
    rw [h1, sub_zero]
    exact (add_right_cancel e).symm
  have hv : ∀ γ δ, Q (moebius (j (γ * δ)) I) = Q (moebius (j γ) I) +
      R γ (Q (moebius (j δ) I) - Q (moebius (j 1) I)) := fun γ δ => by
    rw [map_mul, moebius_mul _ _ hI, hQ γ _ (moebius_mem _ hI), hQ γ _ hI, map_one, moebius_one hI,
      map_sub]
    abel
  have e1 := sum_cross_eq_zero (v := fun γ => Q (moebius (j γ) I)) B hB hv (P I)
  have e2 := sum_cross_eq_zero B.flip (fun γ x y => hB γ y x) hc (Q I)
  rw [← sub_eq_zero, ← neg_eq_zero, ← sub_eq_zero.2 (e1.trans e2.symm), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [relatorCorner, hP _ _ hI, hQ _ _ hI, map_add, _root_.add_apply,
    ContinuousLinearMap.flip_apply]
  ring

variable {n : ℕ} {d : ZMod n}

variable (n) in
/-- The real part of the trace of the product of two matrices, given as vectors. -/
def vecTracePairing : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ]
    EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun x y => (Matrix.trace (toVec.symm x * toVec.symm y)).re)
      (fun x y z => by simp [add_mul])
      (fun r x y => by
        rw [show toVec.symm (r • x) = r • toVec.symm x from rfl, smul_mul_assoc, Matrix.trace_smul,
          smul_re])
      (fun x y z => by simp [mul_add])
      (fun r x y => by
        rw [show toVec.symm (r • y) = r • toVec.symm y from rfl, mul_smul_comm, Matrix.trace_smul,
          smul_re]))

/-- The values of the pairing. -/
theorem vecTracePairing_apply (x y : EuclideanSpace ℂ (Fin n × Fin n)) :
    vecTracePairing n x y = (Matrix.trace (toVec.symm x * toVec.symm y)).re :=
  rfl

/-- The transformation law of a map with the periods of a cocycle. -/
theorem moebius_mk_eq {ρ : IrreducibleRep g n d} {c : ρ.tangentCocycles}
    {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}
    (hP : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (j (PresentedGroup.of x)) z) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (w : FreeGroup (Fin g × Fin 2)) : ∀ z ∈ upperHalfPlaneSet,
      P (moebius (j (PresentedGroup.mk _ w)) z) =
        toVec (c.1 w) + adjointRep ρ (PresentedGroup.mk _ w) (P z) := by
  have hmul : ∀ u v, toVec (c.1 (u * v)) =
      toVec (c.1 u) + adjointRep ρ (PresentedGroup.mk _ u) (toVec (c.1 v)) := fun u v => by
    rw [c.2.2.1 u v, map_add, adjointRep_mk]
  have h1 : toVec (c.1 1) = 0 := by
    have e := hmul 1 1
    rw [mul_one, map_one, map_one] at e
    exact left_eq_add.1 e
  induction w using FreeGroup.induction_on with
  | C1 =>
    intro z hz
    rw [map_one, map_one, map_one, moebius_one hz, h1, zero_add]
    rfl
  | of x => exact hP x
  | inv_of x hx =>
    intro z hz
    have e := hmul (FreeGroup.of x) (FreeGroup.of x)⁻¹
    rw [mul_inv_cancel, h1] at e
    have e' := hx _ (moebius_mem (j (PresentedGroup.mk _ (FreeGroup.of x)⁻¹)) hz)
    rw [← moebius_mul _ _ hz, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one,
      moebius_one hz] at e'
    have hinv : ∀ y, adjointRep ρ (PresentedGroup.mk _ (FreeGroup.of x))
        (adjointRep ρ (PresentedGroup.mk _ (FreeGroup.of x)⁻¹) y) = y := fun y => by
      rw [← LinearIsometryEquiv.trans_apply, ← LinearIsometryEquiv.mul_def, ← map_mul, ← map_mul,
        mul_inv_cancel, map_one, map_one]
      rfl
    refine (adjointRep ρ (PresentedGroup.mk _ (FreeGroup.of x))).injective ?_
    rw [map_add, hinv, e', ← add_assoc, add_comm _ (toVec _), ← e, zero_add]
  | mul u v hu hv =>
    intro z hz
    rw [map_mul, map_mul, moebius_mul _ _ hz, hu _ (moebius_mem _ hz), hv z hz, hmul, map_add,
      map_mul, LinearIsometryEquiv.mul_def, LinearIsometryEquiv.trans_apply, add_assoc]

section Surface

variable {ρ : IrreducibleRep g n d} {c c' : ρ.tangentCocycles}
  {P Q : ℂ → EuclideanSpace ℂ (Fin n × Fin n)}

/-- **The pairing of two cocycles** on the relator, for any invariant pairing of the matrices, is an
integral over the surface of two maps with their periods. -/
theorem sum_cocycle_eq_integral (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hχ : IsCutoff j χ)
    (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) (hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet)
    (hP : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (j (PresentedGroup.of x)) z) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (hQ : ∀ x, ∀ z ∈ upperHalfPlaneSet, Q (moebius (j (PresentedGroup.of x)) z) =
      toVec (c'.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (Q z))
    {B : EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n × Fin n) →L[ℝ] ℝ}
    (hB : ∀ γ x y, B (adjointRep ρ γ x) (adjointRep ρ γ y) = B x y) :
    ∑ l : Fin (surfaceWord g).length,
      (B (toVec (c.1 (FreeGroup.mk ((surfaceWord g).take l))))
          (toVec (c'.1 (FreeGroup.mk ((surfaceWord g).take (l + 1))))) -
        B (toVec (c.1 (FreeGroup.mk ((surfaceWord g).take (l + 1)))))
          (toVec (c'.1 (FreeGroup.mk ((surfaceWord g).take l))))) =
      2 * ∫ z, χ z * crossDensity B P Q z := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  have hval : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (j (PresentedGroup.of x)) z) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z)) → ∀ w,
      P (moebius (j (PresentedGroup.mk _ w)) I) - adjointRep ρ (PresentedGroup.mk _ w) (P I) =
        toVec (c.1 w) := fun hP w => by rw [moebius_mk_eq hP w I hI, add_sub_cancel_right]
  have haff : ∀ {c : ρ.tangentCocycles} {P : ℂ → EuclideanSpace ℂ (Fin n × Fin n)},
      (∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (j (PresentedGroup.of x)) z) =
        toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z)) →
      IsAffineEquivariant j (adjointRep ρ)
        (fun γ => P (moebius (j γ) I) - adjointRep ρ γ (P I)) P := fun hP γ z hz => by
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective γ
    exact (moebius_mk_eq hP w z hz).trans (by rw [← hval hP w]; rfl)
  rw [← sum_corner_eq_integral hg hh hj hp hχ (haff hP) (haff hQ) hPd hQd hB,
    ← sum_period_eq_sum_corner (haff hP) (haff hQ) hB]
  simp only [relatorPrefix, hval hP, hval hQ]

/-- **The pairing of Atiyah and Bott is an integral over the surface**: for two maps with the
periods of two cocycles it is that of the trace of the product of their differentials. -/
theorem atiyahBottPairing_eq_integral_crossDensity (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    (hj : ∀ x, j (PresentedGroup.of x) = markedGenerator h x) (hp : IsProperCocompact j)
    (hχ : IsCutoff j χ)
    (hPd : ContDiffOn ℝ 2 P upperHalfPlaneSet) (hQd : ContDiffOn ℝ 2 Q upperHalfPlaneSet)
    (hP : ∀ x, ∀ z ∈ upperHalfPlaneSet, P (moebius (j (PresentedGroup.of x)) z) =
      toVec (c.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (P z))
    (hQ : ∀ x, ∀ z ∈ upperHalfPlaneSet, Q (moebius (j (PresentedGroup.of x)) z) =
      toVec (c'.1 (FreeGroup.of x)) + adjointRep ρ (PresentedGroup.of x) (Q z)) :
    16 * π ^ 2 * atiyahBottPairing c c' =
      2 * ∫ z, χ z * crossDensity (vecTracePairing n) P Q z := by
  rw [← sum_cocycle_eq_integral hg hh hj hp hχ hPd hQd hP hQ
    fun γ x y => congrArg re (trace_adjointRep γ x y), atiyahBottPairing, ← mul_assoc,
    mul_one_div_cancel (by positivity), one_mul, Finset.sum_range, re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.trace_sub, sub_re, Matrix.trace_mul_comm (c'.1 _)]
  rfl

end Surface

end FurtherTheory.Faithful
