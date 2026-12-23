/-
Gradients of invariant polynomial functions on the Lie algebra of a group.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.Legs
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Gradient.Differential
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Triple
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Slice.Transversal

/-!
# Gradients of invariants

The gradient of an invariant polynomial function on the Lie algebra of a semisimple group, for the
Killing form, is equivariant, and at `v` it commutes with the centraliser of `v`.  Along the slice
of a principal triple every element of the centraliser is a gradient, so the centralisers are
abelian.

## Main definitions

* `FurtherTheory.KostantSection.gradient P v`: the gradient.
* `FurtherTheory.KostantSection.sliceInvariant t he l`: the invariant function that is the linear
  form `l` on the slice.

## Main results

* `FurtherTheory.KostantSection.lie_gradient_eq_zero`: the gradient commutes with the centraliser.
* `FurtherTheory.KostantSection.eq_gradient_of_lie_eq_zero`: the centraliser consists of gradients.
* `FurtherTheory.KostantSection.lie_eq_zero_of_lie_eq_zero`: the centraliser is abelian.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module TensorProduct WithConv

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

section Gradient

variable {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]
  [IsKilling k L]

/-- The gradient of a polynomial function on a Lie algebra for the Killing form. -/
def gradient (P : L → k) (v : L) : L :=
  ((killingForm k L).toDual (IsKilling.killingForm_nondegenerate k L)).symm (differential P v)

/-- The gradient represents the differential. -/
theorem killingForm_gradient (P : L → k) (v w : L) :
    killingForm k L (gradient P v) w = differential P v w :=
  LinearMap.BilinForm.apply_toDual_symm_apply _ _

/-- The gradient is polynomial in the point. -/
theorem isPolynomialMap_gradient [Infinite k] {P : L → k} (hP : P ∈ polynomialFunctions k L) :
    IsPolynomialMap k (gradient P) :=
  (isPolynomialMap_linear _).comp (isPolynomialMap_differential hP)

end Gradient

section Invariant

variable {k H : Type*} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {P : PointDerivation k H → k}
  (hP : P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions)

include hP

/-- The differential of an invariant function vanishes along the orbits. -/
theorem differential_lie_eq_zero (x v : PointDerivation k H) : differential P v ⁅x, v⁆ = 0 := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := k) (H := H)
  obtain ⟨a, ha⟩ := exists_chainRule hP.1 (Φ v)
  have ha0 : a = algebraMap k H (P v) := by
    refine sub_eq_zero.1 (OpenOrbit.eq_zero_of_forall_point (k := k) _ fun g ↦ ?_)
    rw [map_sub, (ha g).1, hΦ, AlgHom.commutes, sub_eq_zero]
    exact hP.2 (toConv g) v
  have h := (ha (1 : WithConv (H →ₐ[k] k)).ofConv).2 (PointDerivation.toForm k H x)
    (PointDerivation.toForm_mul x)
  rw [hΦ, hΦ', ha0, Algebra.algebraMap_eq_smul_one, map_smul, PointDerivation.toForm_one,
    smul_zero, PointDerivation.adjoint_one] at h
  exact h.symm

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The differential of an invariant function is equivariant. -/
theorem differential_adjoint (g : WithConv (H →ₐ[k] k)) (v w : PointDerivation k H) :
    differential P (lieAdjointRepresentation k H g v) (lieAdjointRepresentation k H g w) =
      differential P v w := by
  have h : IsDifferential P fun v ↦ differential P (lieAdjointRepresentation k H g v) ∘ₗ
      lieAdjointRepresentation k H g := fun v w ↦ by
    obtain ⟨p, hp, hp1⟩ := isDifferential_differential hP.1 (lieAdjointRepresentation k H g v)
      (lieAdjointRepresentation k H g w)
    exact ⟨p, fun t ↦ by rw [hp, ← map_smul, ← map_add, hP.2], hp1⟩
  conv_rhs => rw [differential_eq h]
  rfl

/-- The differential of an invariant function at `v` vanishes on the brackets with a vector that
commutes with `v`. -/
theorem differential_lie_eq_zero_of_lie_eq_zero {z v : PointDerivation k H} (hz : ⁅z, v⁆ = 0)
    (w : PointDerivation k H) : differential P v ⁅z, w⁆ = 0 := by
  have hF : (fun v ↦ differential P v ⁅z, w⁆) ∈ polynomialFunctions k (PointDerivation k H) :=
    isPolynomialMap_differential hP.1 (Dual.eval k _ ⁅z, w⁆)
  obtain ⟨p, hp, -⟩ := isDifferential_differential hF v w
  have h0 : p * Polynomial.X = 0 := Polynomial.funext fun t ↦ by
    have h := differential_lie_eq_zero hP z (v + t • w)
    rw [lie_add, hz, zero_add, lie_smul, map_smul, smul_eq_mul] at h
    rw [Polynomial.eval_mul, hp, Polynomial.eval_X, mul_comm, h, Polynomial.eval_zero]
  have h1 := hp 0
  rw [(mul_eq_zero.1 h0).resolve_right Polynomial.X_ne_zero, Polynomial.eval_zero, zero_smul,
    add_zero] at h1
  exact h1.symm

variable [IsKilling k (PointDerivation k H)]

omit [CharZero k] in
/-- The gradient of an invariant function is equivariant. -/
theorem gradient_adjoint (g : WithConv (H →ₐ[k] k)) (v : PointDerivation k H) :
    gradient P (lieAdjointRepresentation k H g v) =
      lieAdjointRepresentation k H g (gradient P v) := by
  refine sub_eq_zero.1 ((IsKilling.killingForm_nondegenerate k _).1 _ fun w ↦ ?_)
  have h := differential_adjoint hP g v (lieAdjointRepresentation k H g⁻¹ w)
  rw [Representation.self_inv_apply] at h
  rw [map_sub, LinearMap.sub_apply, killingForm_gradient, GinzburgKazhdan.killingForm_adjoint_apply,
    killingForm_gradient, h, sub_self]

/-- **The gradient of an invariant function commutes with the centraliser.** -/
theorem lie_gradient_eq_zero {z v : PointDerivation k H} (hz : ⁅z, v⁆ = 0) :
    ⁅gradient P v, z⁆ = 0 := by
  refine (IsKilling.killingForm_nondegenerate k _).1 _ fun w ↦ ?_
  rw [LieModule.traceForm_apply_lie_apply, killingForm_gradient,
    differential_lie_eq_zero_of_lie_eq_zero hP hz]

end Invariant

section Slice

universe u

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [IsKilling k (PointDerivation k H)]
  {e h f : PointDerivation k H} (t : IsSl2Triple h e f)
  (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H))

/-- The invariant function that is the linear form `l` on the slice. -/
def sliceInvariant (l : Dual k (PointDerivation k H)) : PointDerivation k H → k :=
  (existsUnique_invariant t he (q := l) (Algebra.subset_adjoin ⟨l, rfl⟩)).choose

/-- It is invariant. -/
theorem sliceInvariant_mem (l : Dual k (PointDerivation k H)) :
    sliceInvariant t he l ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions :=
  (existsUnique_invariant t he (q := l) (Algebra.subset_adjoin ⟨l, rfl⟩)).choose_spec.1.1

/-- Its values on the slice. -/
theorem sliceInvariant_apply (l : Dual k (PointDerivation k H)) {s : PointDerivation k H}
    (hs : ⁅f, s⁆ = 0) : sliceInvariant t he l (e + s) = l s :=
  (existsUnique_invariant t he (q := l) (Algebra.subset_adjoin ⟨l, rfl⟩)).choose_spec.1.2 s hs

variable {s : PointDerivation k H} (hs : ⁅f, s⁆ = 0)

include hs

/-- The gradient of an invariant function at a point of the slice, paired with a direction of the
slice. -/
theorem killingForm_gradient_sliceInvariant (l : Dual k (PointDerivation k H))
    {n : PointDerivation k H} (hn : ⁅f, n⁆ = 0) :
    killingForm k _ (gradient (sliceInvariant t he l) (e + s)) n = l n := by
  rw [killingForm_gradient]
  obtain ⟨p, hp, hp1⟩ := isDifferential_differential (sliceInvariant_mem t he l).1 (e + s) n
  obtain ⟨q, hq, hq1⟩ := isDifferential_linear l s n
  have hpq : p = q := Polynomial.funext fun c ↦ by
    rw [hp, hq, add_assoc, sliceInvariant_apply t he l (by
      rw [lie_add, hs, lie_smul, hn, smul_zero, add_zero])]
  rw [← hp1, ← hq1, hpq]

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
include t in
/-- An element of the centraliser of a point of the slice that is orthogonal to the slice is
zero. -/
theorem eq_zero_of_lie_eq_zero {x : PointDerivation k H} (hx : ⁅e + s, x⁆ = 0)
    (h0 : ∀ n, ⁅f, n⁆ = 0 → killingForm k _ x n = 0) : x = 0 := by
  refine (IsKilling.killingForm_nondegenerate k _).1 _ fun y ↦ ?_
  obtain ⟨a, z, ha, rfl⟩ := GinzburgKazhdan.exists_add_lie_lie k t hs y
  rw [map_add, h0 a ha, zero_add, ← LieModule.traceForm_apply_lie_apply, ← lie_skew, hx, neg_zero,
    map_zero, LinearMap.zero_apply]

/-- **The centraliser of a point of the slice consists of gradients of invariants.** -/
theorem eq_gradient_of_lie_eq_zero {x : PointDerivation k H} (hx : ⁅e + s, x⁆ = 0) :
    x = gradient (sliceInvariant t he (killingForm k _ x)) (e + s) := by
  refine sub_eq_zero.1 (eq_zero_of_lie_eq_zero t hs ?_ fun n hn ↦ ?_)
  · rw [lie_sub, hx, zero_sub, ← lie_skew, neg_neg]
    exact lie_gradient_eq_zero (sliceInvariant_mem t he _) (lie_self _)
  · rw [map_sub, LinearMap.sub_apply, killingForm_gradient_sliceInvariant t he hs _ hn, sub_self]

include t he in
/-- **The centralisers of the points of the slice are abelian.** -/
theorem lie_eq_zero_of_lie_eq_zero {x y : PointDerivation k H} (hx : ⁅e + s, x⁆ = 0)
    (hy : ⁅e + s, y⁆ = 0) : ⁅x, y⁆ = 0 := by
  rw [eq_gradient_of_lie_eq_zero t he hs hx]
  exact lie_gradient_eq_zero (sliceInvariant_mem t he _) (by rw [← lie_skew, hy, neg_zero])

end Slice

end FurtherTheory.KostantSection
