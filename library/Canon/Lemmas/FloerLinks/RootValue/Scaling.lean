/-
Lemmas only: how colour vectors behave when all roots are multiplied by four.
-/
import Canon.Lemmas.FloerLinks.RootValue.Coordinates
import Canon.Lemmas.LinkPoly.FoamEvaluation.SlabFoamDegree
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Scaling the roots

Multiplying every root by four multiplies a rational function of degree `m` by `4 ^ m = 2 ^ (2 m)`,
so homogeneity becomes an equation in one field.  At each colouring of a resolution the coordinate
of a class of degree `j` is multiplied by `2 ^ (j + κ)` with `κ` a number of the colouring.

## Main results

* `FloerLinks.RootValue.exists_scaling`: the endomorphism of the field.
* `FloerLinks.RootValue.exists_scaling_lowerWeight`: lower factors of foams.
* `FloerLinks.RootValue.scaling_stateVector`: coordinates of homogeneous classes.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.Triangulation GlFoam.FoamBetween MvPolynomial

set_option maxSynthPendingDepth 3

variable {N : ℕ}

/-- The integers lie in the rational functions of the roots. -/
theorem intCast_injective : Function.Injective (Int.cast : ℤ → RatFunInt N) := fun a b h =>
  C_injective (Fin N) ℤ (IsFractionRing.injective (MvPolynomial (Fin N) ℤ) (RatFunInt N)
    (by simpa using h))

/-- Two is not zero. -/
theorem two_ne_zero_ratFun : (2 : RatFunInt N) ≠ 0 := fun h =>
  two_ne_zero (intCast_injective (N := N) (a₁ := 2) (a₂ := 0) (by simp at h))

/-- Multiplying the variables multiplies a homogeneous polynomial by the power of its degree. -/
theorem aeval_C_mul_X_of_isHomogeneous {σ : Type*} {A : MvPolynomial σ ℤ} {a : ℕ}
    (hA : A.IsHomogeneous a) (c : ℤ) :
    aeval (fun i => C c * X i) A = C (c ^ a) * A := by
  conv_lhs => rw [A.as_sum]
  conv_rhs => rw [A.as_sum]
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i ∈ d.support, d i = a := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hA (mem_support_iff.1 hd)
  rw [aeval_monomial, algebraMap_eq, monomial_eq]
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
    Finset.prod_pow_eq_pow_sum, hd']
  ring

/-- **The scaling.**  An endomorphism of the rational functions of the roots multiplies those of
degree `m` by `2 ^ (2 m)`. -/
theorem exists_scaling (N : ℕ) : ∃ φ : RatFunInt N →+* RatFunInt N,
    ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x := by
  classical
  have h4 : ∀ a : ℕ, (4 : ℤ) ^ a ≠ 0 := fun a => pow_ne_zero _ (by norm_num)
  let θ : MvPolynomial (Fin N) ℤ →+* MvPolynomial (Fin N) ℤ :=
    (aeval fun i => C 4 * X i : MvPolynomial (Fin N) ℤ →ₐ[ℤ] _).toRingHom
  have hθ : ∀ {A : MvPolynomial (Fin N) ℤ} {a : ℕ}, A.IsHomogeneous a →
      θ A = C ((4 : ℤ) ^ a) * A := fun hA => aeval_C_mul_X_of_isHomogeneous hA 4
  have hinj : Function.Injective θ := (injective_iff_map_eq_zero _).2 fun p hp => by
    rw [← p.sum_homogeneousComponent, map_sum, Finset.sum_congr rfl fun i _ =>
      hθ (homogeneousComponent_isHomogeneous i p)] at hp
    rw [← p.sum_homogeneousComponent]
    refine Finset.sum_eq_zero fun i hi => ?_
    have := congrArg (homogeneousComponent i) hp
    rw [map_sum, map_zero, Finset.sum_eq_single i (fun j _ hji => by
        rw [homogeneousComponent_C_mul, homogeneousComponent_of_mem
          (homogeneousComponent_isHomogeneous j p), if_neg hji.symm, mul_zero])
        fun h => absurd hi h,
      homogeneousComponent_C_mul, homogeneousComponent_of_mem
        (homogeneousComponent_isHomogeneous i p), if_pos rfl] at this
    exact (mul_eq_zero.1 this).resolve_left ((C_eq_zero).not.2 (h4 i))
  let φ : RatFunInt N →+* RatFunInt N := IsFractionRing.lift
    (g := (algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N)).comp θ)
    ((IsFractionRing.injective _ _).comp hinj)
  have hφ : ∀ p, φ (algebraMap _ _ p) = algebraMap _ _ (θ p) := fun p =>
    IsFractionRing.lift_algebraMap _ p
  refine ⟨φ, fun x m hx => ?_⟩
  rcases hx with rfl | ⟨A, B, a, b, hA, hB, hB0, hAB, rfl⟩
  · simp
  have hne : algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) B ≠ 0 := fun e =>
    hB0 (IsFractionRing.injective _ (RatFunInt N) (e.trans (map_zero _).symm))
  have e := congrArg φ hAB
  rw [map_mul, hφ, hφ, hθ hA, hθ hB, map_mul, map_mul, ← hAB] at e
  simp only [map_pow, map_ofNat] at e
  have h4' : (4 : RatFunInt N) = 2 ^ (2 : ℤ) := by norm_num
  have h2 := two_ne_zero_ratFun (N := N)
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero b (h4' ▸ zpow_ne_zero 2 h2)) hne) ?_
  rw [e, h4', ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_sub, zpow_sub₀ h2]
  field_simp

/-- Powers of two that agree on something not zero have one exponent. -/
theorem eq_of_two_zpow_mul {a b : ℤ} {x : RatFunInt N} (h : 2 ^ a * x = 2 ^ b * x)
    (hx : x ≠ 0) : a = b := by
  have h2 := two_ne_zero_ratFun (N := N)
  have e := mul_right_cancel₀ hx h
  have one : ∀ n : ℕ, (2 : RatFunInt N) ^ n = 1 → n = 0 := fun n hn => by
    have : ((2 : ℤ) ^ n : ℤ) = 1 := intCast_injective (N := N) (by simpa using hn)
    rcases Nat.eq_zero_or_pos n with h | h
    · exact h
    · exact absurd this (one_lt_pow₀ (by norm_num) h.ne').ne'
  have e' : (2 : RatFunInt N) ^ (a - b) = 1 := by rw [zpow_sub₀ h2, e, div_self (zpow_ne_zero _ h2)]
  obtain ⟨n, hn | hn⟩ := (a - b).eq_nat_or_neg
  · rw [hn, zpow_natCast] at e'
    have := one n e'
    omega
  · rw [hn, zpow_neg, inv_eq_one, zpow_natCast] at e'
    have := one n e'
    omega

variable {φ : RatFunInt N →+* RatFunInt N}

/-- The weight of a closed coloured foam is scaled by the degree of the foam. -/
theorem scaling_colourWeight (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x) {α : Type}
    [DecidableEq α] {F : Foam α} (hF : F.IsClosed) (c : Colouring N F) :
    φ c.colourWeight = 2 ^ F.degree N * c.colourWeight := by
  obtain ⟨m, hm, hc⟩ := c.hasDegree_colourWeight hF
  rw [hφ _ m hc, hm, c.sum_eulerChar_bichrome hF, neg_neg]

variable {Γ : PlaneWeb}

/-- **Lower factors.**  On one colouring of a web the lower factors are scaled by the degrees of
the foams, all moved by one number. -/
theorem exists_scaling_lowerWeight (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x)
    {γ : Fin Γ.numEdges → Finset (Fin N)} (hγ : IsFillable γ) :
    ∃ κ : ℤ, ∀ (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam),
      F.topPigments x = γ →
        φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ) * lowerWeight F x := by
  refine ⟨-((filling _ hγ).1.toFoam.degree N), fun F x hx => ?_⟩
  subst hx
  rw [lowerWeight, dif_pos hγ, map_div₀, scaling_colourWeight hφ (isClosed_stack _ _),
    scaling_colourWeight hφ (isClosed_stack _ _), stack_degree, stack_degree, mul_div_mul_comm]
  congr 1
  have h2 := two_ne_zero_ratFun (N := N)
  rw [← zpow_sub₀ h2]
  congr 1
  ring

/-- **Colour vectors.**  The coordinate of the vector of a homogeneous foam is scaled by its
degree and the number of the colouring. -/
theorem scaling_colourVector (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x)
    {γ : Fin Γ.numEdges → Finset (Fin N)} {κ : ℤ}
    (hκ : ∀ (F : FoamBetween PlaneWeb.empty Γ) (x : Colouring N F.toFoam),
      F.topPigments x = γ → φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ) * lowerWeight F x)
    (F : FoamBetween PlaneWeb.empty Γ) (hF : F.toDecoratedFoam.IsHomogeneous) :
    φ (colourVector N F γ) = 2 ^ (F.toDecoratedFoam.degree N + κ) * colourVector N F γ := by
  classical
  rw [colourVector, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [map_mul, hκ F x (Finset.mem_filter.1 hx).2, hφ _ _ (hasDegree_algebraMap
    (F.toDecoratedFoam.numerator_isHomogeneous hF x))]
  have h2 := two_ne_zero_ratFun (N := N)
  have e : F.toDecoratedFoam.degree N + κ = 2 * ((∑ᶠ f, (F.decoration f).1.totalDegree : ℕ) : ℤ) +
      (F.toFoam.degree N + κ) := by
    let : Fintype (Facet F.vertex) := Fintype.ofFinite _
    simp only [DecoratedFoam.degree, finsum_eq_sum_of_fintype, Nat.cast_sum, Finset.mul_sum]
    ring
  rw [e, zpow_add₀ h2 (2 * _) (F.toFoam.degree N + κ)]
  ring

variable {D : DrawnDiagram} {r : D.State}

/-- **Coordinates of homogeneous classes.**  The coordinate at a colouring of a class of degree
`j` is scaled by `j` and the number of the colouring. -/
theorem scaling_stateVector (hφ : ∀ x m, HasDegree x m → φ x = 2 ^ (2 * m) * x)
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)} {κ : ℤ}
    (hκ : ∀ (F : FoamBetween PlaneWeb.empty (D.resolution r)) (x : Colouring N F.toFoam),
      F.topPigments x = γ → φ (lowerWeight F x) = 2 ^ (F.toFoam.degree N + κ) * lowerWeight F x)
    {j : ℤ} {y : StateSpace N ℤ (D.resolution r)}
    (hy : y ∈ StateSpace.part N ℤ (D.resolution r) j) :
    φ (stateVector N D r y γ) = 2 ^ (j + κ) * stateVector N D r y γ := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, d, F, hp, hF, rfl, rfl⟩ := hy
    have h2 := two_ne_zero_ratFun (N := N)
    rw [map_smul, Pi.smul_apply, stateVector_foamClass, Algebra.smul_def, map_mul,
      scaling_colourVector hφ hκ F hF,
      hφ (algebraMap (SymPoly N ℤ) (RatFunInt N) p) d (hasDegree_algebraMap hp),
      add_assoc, zpow_add₀ h2 (2 * (d : ℤ)) (F.toDecoratedFoam.degree N + κ)]
    ring
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, Pi.add_apply, hy, hz, mul_add]
  | smul c y _ hy =>
    rw [LinearMap.map_smul_of_tower, Pi.smul_apply, map_zsmul, hy, mul_smul_comm]

end FloerLinks.RootValue
