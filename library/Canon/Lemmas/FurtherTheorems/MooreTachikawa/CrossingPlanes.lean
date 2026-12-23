/-
Two symplectic planes that cross in a line of points.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Basic
import Canon.Lemmas.FurtherTheory.PoissonSubvariety
import Canon.Lemmas.Hamiltonian.WeightComodule
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.Poisson.CommutingDerivations
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.Unicity.Density
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Derivation.Lie

/-!
# Two planes that cross in a line

On the planes `y = 0` and `z = 0` in space with coordinates `x`, `y`, `z` the bracket with
`{x, y} = y`, `{x, z} = z` and `{y, z} = 0` is nondegenerate away from the line in which they cross,
and zero on it.  So all smooth points of this singular surface are symplectic, while each point of
the line is a leaf of its own.

## Main definitions

* `FurtherTheorems.MooreTachikawa.crossingBracket`: the bracket on the two planes.
* `FurtherTheorems.MooreTachikawa.crossingComodule`: an action of `ℂ^×` that scales it.

## Main results

* `FurtherTheorems.MooreTachikawa.isHolomorphicSymplecticVariety_crossingPlanes`: the smooth points are
  symplectic.
* `FurtherTheorems.MooreTachikawa.infinite_crossingPlanes`: infinitely many points are leaves.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace FurtherTheorems.MooreTachikawa

/-- The polynomials that vanish on the two planes. -/
abbrev crossingIdeal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {X 1 * X 2}

/-- The functions on the two planes. -/
abbrev CrossingPlanes : Type :=
  MvPolynomial (Fin 3) ℂ ⧸ crossingIdeal

/-- The derivation `y ∂/∂y + z ∂/∂z`. -/
def radialDerivation : Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ) :=
  mkDerivation ℂ ![0, X 1, X 2]

theorem radialDerivation_apply (a : MvPolynomial (Fin 3) ℂ) :
    radialDerivation a = pderiv 1 a * X 1 + pderiv 2 a * X 2 := by
  have h : radialDerivation = (X 1 : MvPolynomial (Fin 3) ℂ) • pderiv 1 +
      (X 2 : MvPolynomial (Fin 3) ℂ) • pderiv 2 := MvPolynomial.derivation_ext fun i ↦ by
    fin_cases i <;> simp [radialDerivation, mkDerivation_X, pderiv_X]
  rw [h]
  simp [mul_comm]

theorem pderiv_radialDerivation (a : MvPolynomial (Fin 3) ℂ) :
    pderiv 0 (radialDerivation a) = radialDerivation (pderiv 0 a) := by
  have h : ⁅(pderiv 0 : Derivation ℂ (MvPolynomial (Fin 3) ℂ) (MvPolynomial (Fin 3) ℂ)),
      radialDerivation⁆ = 0 := MvPolynomial.derivation_ext fun i ↦ by
    rw [Derivation.commutator_apply]
    fin_cases i <;> simp [radialDerivation, mkDerivation_X]
  exact sub_eq_zero.mp (DFunLike.congr_fun h a)

/-- The bracket in space with `{x, y} = y`, `{x, z} = z` and `{y, z} = 0`. -/
def spaceBracket : PoissonAlgebra ℂ (MvPolynomial (Fin 3) ℂ) :=
  .ofCommutingDerivations (pderiv 0) radialDerivation pderiv_radialDerivation 1

theorem spaceBracket_apply (a b : MvPolynomial (Fin 3) ℂ) : spaceBracket.bracket a b =
    pderiv 0 a * radialDerivation b - radialDerivation a * pderiv 0 b := by
  rw [spaceBracket, PoissonAlgebra.ofCommutingDerivations_bracket, one_mul]

theorem spaceBracket_mem (a b) (hb : b ∈ crossingIdeal) :
    spaceBracket.bracket a b ∈ crossingIdeal := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine Ideal.mem_span_singleton'.mpr ⟨pderiv 0 a * (radialDerivation c + 2 * c) -
    radialDerivation a * pderiv 0 c, ?_⟩
  simp [spaceBracket_apply, radialDerivation, mkDerivation_X, Derivation.leibniz, pderiv_X]
  ring

/-- The bracket on the two planes. -/
def crossingBracket : PoissonAlgebra ℂ CrossingPlanes :=
  FurtherTheory.PoissonLeaf.quotient spaceBracket crossingIdeal spaceBracket_mem

theorem crossingBracket_mk (a b : MvPolynomial (Fin 3) ℂ) :
    crossingBracket.bracket (Ideal.Quotient.mk _ a) (Ideal.Quotient.mk _ b) =
      Ideal.Quotient.mk _ (spaceBracket.bracket a b) :=
  FurtherTheory.PoissonLeaf.quotient_bracket_mk ..

/-- The union of the two planes is reduced. -/
instance isReduced_crossingPlanes : IsReduced CrossingPlanes := by
  refine (Ideal.isRadical_iff_quotient_reduced _).mp fun a ⟨n, ha⟩ ↦ ?_
  rw [Ideal.mem_span_singleton] at ha ⊢
  obtain ⟨b, rfl⟩ := X_prime.dvd_of_dvd_pow ((dvd_mul_right _ _).trans ha)
  refine mul_dvd_mul_left _ ((X_prime.dvd_mul.mp (X_prime.dvd_of_dvd_pow
    ((dvd_mul_left _ _).trans ha))).resolve_left fun h ↦ ?_)
  simp [X_dvd_X] at h

/-- The coordinates as functions on the two planes. -/
abbrev crossingX (i : Fin 3) : CrossingPlanes := Ideal.Quotient.mk _ (X i)

theorem crossingX_mul : crossingX 1 * crossingX 2 = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- A function that is killed by a coordinate of one plane vanishes on the other one. -/
theorem apply_eq_zero_of_mul_crossingX {i j : Fin 3}
    (h : (X i * X j : MvPolynomial (Fin 3) ℂ) = X 1 * X 2) (χ : CrossingPlanes →ₐ[ℂ] ℂ)
    (hj : χ (crossingX j) = 0) {s : CrossingPlanes} (hs : s * crossingX i = 0) : χ s = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← h, mul_comm s] at hs
  obtain ⟨t, rfl⟩ := (mul_dvd_mul_iff_left (X_ne_zero i)).mp hs
  rw [map_mul, map_mul, hj, zero_mul]

/-- A smooth point of the union of the two planes does not lie on both. -/
theorem ne_zero_of_isRegularLocalRing (χ : CrossingPlanes →ₐ[ℂ] ℂ) [(RingHom.ker χ).IsMaximal]
    (h : IsRegularLocalRing (Localization.AtPrime (RingHom.ker χ))) :
    χ (crossingX 1) ≠ 0 ∨ χ (crossingX 2) ≠ 0 := by
  by_contra! h0
  have hd := IsRegularLocalRing.isDomain (Localization.AtPrime (RingHom.ker χ))
  have h1 := congrArg (algebraMap CrossingPlanes (Localization.AtPrime (RingHom.ker χ)))
    crossingX_mul
  rw [map_mul, map_zero, mul_eq_zero, IsLocalization.map_eq_zero_iff (RingHom.ker χ).primeCompl,
    IsLocalization.map_eq_zero_iff (RingHom.ker χ).primeCompl] at h1
  rcases h1 with ⟨s, hs⟩ | ⟨s, hs⟩
  · exact s.2 (apply_eq_zero_of_mul_crossingX (i := 1) (j := 2) rfl χ h0.2 hs)
  · exact s.2 (apply_eq_zero_of_mul_crossingX (i := 2) (j := 1) (mul_comm _ _) χ h0.1 hs)

/-- The first two terms of the expansion at a point. -/
theorem sub_linear_mem (χ : CrossingPlanes →ₐ[ℂ] ℂ) (a : MvPolynomial (Fin 3) ℂ) :
    (Ideal.Quotient.mk _ a : CrossingPlanes) - algebraMap ℂ _ (χ (Ideal.Quotient.mk _ a)) -
      ∑ i, algebraMap ℂ _ (χ (Ideal.Quotient.mk _ (pderiv i a))) *
        (crossingX i - algebraMap ℂ _ (χ (crossingX i))) ∈ RingHom.ker χ ^ 2 := by
  induction a using MvPolynomial.induction_on with
  | C r =>
    have h : (Ideal.Quotient.mk _ (C r) : CrossingPlanes) = algebraMap ℂ _ r := rfl
    simp [h]
  | add u v hu hv =>
    convert add_mem hu hv using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X u i h =>
    have hm : ∀ a : CrossingPlanes, a - algebraMap ℂ _ (χ a) ∈ RingHom.ker χ := fun a ↦ by simp
    have h2 := add_mem (Ideal.mul_mem_left _ (algebraMap ℂ _ (χ (crossingX i))) h)
      (pow_two (RingHom.ker χ) ▸ Ideal.mul_mem_mul (hm (Ideal.Quotient.mk _ u)) (hm (crossingX i)))
    convert h2 using 1
    fin_cases i <;> simp [pderiv_X, Fin.sum_univ_three] <;> ring

theorem crossingBracket_crossingX (a : MvPolynomial (Fin 3) ℂ) (i : Fin 3) :
    crossingBracket.bracket (Ideal.Quotient.mk _ a) (crossingX i) =
      Ideal.Quotient.mk _ (pderiv 0 a) * (if i = 0 then 0 else crossingX i) -
        if i = 0 then Ideal.Quotient.mk _ (pderiv 1 a) * crossingX 1 +
          Ideal.Quotient.mk _ (pderiv 2 a) * crossingX 2 else 0 := by
  rw [crossingBracket_mk, spaceBracket_apply, radialDerivation_apply, radialDerivation_apply]
  fin_cases i <;> simp [pderiv_X]

/-- At all smooth points the union of the two planes is symplectic. -/
theorem isHolomorphicSymplecticVariety_crossingPlanes :
    crossingBracket.IsHolomorphicSymplecticVariety := by
  refine ⟨inferInstance, inferInstance, fun m hm hreg ↦ ?_⟩
  obtain ⟨χ, rfl⟩ := Unicity.exists_algHom_ker_eq (k := ℂ) m
  have h12 : χ (crossingX 1) * χ (crossingX 2) = 0 := by rw [← map_mul, crossingX_mul, map_zero]
  intro a ha hb
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h0 : χ (Ideal.Quotient.mk _ (pderiv 0 a)) = 0 := by
    rcases ne_zero_of_isRegularLocalRing χ hreg with h | h
    · have := hb (crossingX 1)
      rw [crossingBracket_crossingX] at this
      simpa [h] using this
    · have := hb (crossingX 2)
      rw [crossingBracket_crossingX] at this
      simpa [h] using this
  have hb0 := hb (crossingX 0)
  rw [crossingBracket_crossingX] at hb0
  simp only [if_true, mul_zero, zero_sub, neg_mem_iff, RingHom.mem_ker, map_add, map_mul] at hb0
  have hsq : ∀ u v : CrossingPlanes, u * v = 0 → χ u ≠ 0 → v ∈ RingHom.ker χ ^ 2 := by
    intro u v huv hu
    have hv : χ v = 0 := (mul_eq_zero.mp ((map_mul χ u v).symm.trans
      ((congrArg χ huv).trans (map_zero χ)))).resolve_left hu
    have h : (u - algebraMap ℂ _ (χ u)) * v ∈ RingHom.ker χ ^ 2 :=
      pow_two (RingHom.ker χ) ▸ Ideal.mul_mem_mul (by simp) hv
    have hc : algebraMap ℂ CrossingPlanes (χ u)⁻¹ * algebraMap ℂ _ (χ u) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hu, map_one]
    convert Ideal.mul_mem_left _ (-algebraMap ℂ CrossingPlanes (χ u)⁻¹) h using 1
    linear_combination algebraMap ℂ CrossingPlanes (χ u)⁻¹ * huv - v * hc
  have hlin := sub_linear_mem χ a
  rw [show χ (Ideal.Quotient.mk _ a) = 0 from ha, Fin.sum_univ_three, h0] at hlin
  rcases ne_zero_of_isRegularLocalRing χ hreg with h | h
  · have h2 : χ (crossingX 2) = 0 := (mul_eq_zero.mp h12).resolve_left h
    have h1 : χ (Ideal.Quotient.mk _ (pderiv 1 a)) = 0 := by simpa [h2, h] using hb0
    have := add_mem hlin (Ideal.mul_mem_left _
      (algebraMap ℂ _ (χ (Ideal.Quotient.mk _ (pderiv 2 a)))) (hsq _ _ crossingX_mul h))
    simpa [h1, h2] using this
  · have h1 : χ (crossingX 1) = 0 := (mul_eq_zero.mp h12).resolve_right h
    have h2 : χ (Ideal.Quotient.mk _ (pderiv 2 a)) = 0 := by simpa [h1, h] using hb0
    have := add_mem hlin (Ideal.mul_mem_left _
      (algebraMap ℂ _ (χ (Ideal.Quotient.mk _ (pderiv 1 a))))
      (hsq _ _ ((mul_comm _ _).trans crossingX_mul) h))
    simpa [h1, h2] using this

/-- The points of the line in which the two planes cross. -/
def crossingPoint (c : ℂ) : CrossingPlanes →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ crossingIdeal (aeval ![c, 0, 0]) fun a ha ↦ by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    simp

theorem crossingPoint_mk (c : ℂ) (a : MvPolynomial (Fin 3) ℂ) :
    crossingPoint c (Ideal.Quotient.mk _ a) = aeval ![c, 0, 0] a :=
  rfl

/-- There are infinitely many points at which all brackets vanish. -/
theorem infinite_crossingPlanes :
    {m : Ideal CrossingPlanes | m.IsMaximal ∧ ∀ a b, crossingBracket.bracket a b ∈ m}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun c ↦ RingHom.ker (crossingPoint c))
    (fun c d h ↦ ?_) fun c ↦ ⟨RingHom.ker_isMaximal_of_surjective _ fun z ↦
      ⟨algebraMap ℂ _ z, (crossingPoint c).commutes z⟩, fun a b ↦ ?_⟩
  · have hc : crossingX 0 - algebraMap ℂ _ c ∈ RingHom.ker (crossingPoint c) := by
      simp [crossingPoint_mk]
    rw [show RingHom.ker (crossingPoint c) = RingHom.ker (crossingPoint d) from h] at hc
    simpa [crossingPoint_mk, sub_eq_zero, eq_comm] using hc
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [crossingBracket_mk, RingHom.mem_ker, spaceBracket_apply, radialDerivation_apply,
      radialDerivation_apply]
    exact (crossingPoint_mk c _).trans (by simp)

/-- The action of `ℂ^×` on the two planes with weight two on `x`. -/
def crossingCoact : CrossingPlanes →ₐ[ℂ] CrossingPlanes ⊗[ℂ] LaurentPolynomial ℂ :=
  Ideal.Quotient.liftₐ crossingIdeal
    ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ crossingIdeal) (AlgHom.id ℂ _)).comp
      (HamiltonianWitness.weightCoact ![2, 0, 0])) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      simp [HamiltonianWitness.weightCoact_X]

theorem crossingCoact_crossingX (i : Fin 3) :
    crossingCoact (crossingX i) = crossingX i ⊗ₜ LaurentPolynomial.T (![2, 0, 0] i) := by
  show Algebra.TensorProduct.map _ _ (HamiltonianWitness.weightCoact ![2, 0, 0] (X i)) = _
  rw [HamiltonianWitness.weightCoact_X]
  rfl

theorem crossingPlanes_algHom_ext {B : Type} [Semiring B] [Algebra ℂ B]
    {f g : CrossingPlanes →ₐ[ℂ] B} (h : ∀ i, f (crossingX i) = g (crossingX i)) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext h)

/-- The comodule of this action. -/
def crossingComodule : RightComodule ℂ (LaurentPolynomial ℂ) CrossingPlanes :=
  RightComodule.ofAlgHom crossingCoact
    (by
      have key : ((Algebra.TensorProduct.assoc ℂ ℂ ℂ CrossingPlanes (LaurentPolynomial ℂ)
            (LaurentPolynomial ℂ)).toAlgHom.comp
          (Algebra.TensorProduct.map crossingCoact (AlgHom.id ℂ _))).comp crossingCoact =
          (Algebra.TensorProduct.map (AlgHom.id ℂ CrossingPlanes)
            (Bialgebra.comulAlgHom ℂ (LaurentPolynomial ℂ))).comp crossingCoact :=
        crossingPlanes_algHom_ext fun i ↦ by simp [crossingCoact_crossingX]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)
    (by
      have key : ((Algebra.TensorProduct.rid ℂ ℂ CrossingPlanes).toAlgHom.comp
          (Algebra.TensorProduct.map (AlgHom.id ℂ CrossingPlanes)
            (Bialgebra.counitAlgHom ℂ (LaurentPolynomial ℂ)))).comp crossingCoact =
          AlgHom.id ℂ _ :=
        crossingPlanes_algHom_ext fun i ↦ by simp [crossingCoact_crossingX]
      exact LinearMap.ext fun p ↦ DFunLike.congr_fun key p)

theorem isAlgebraCoaction_crossingComodule : crossingComodule.IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

theorem formAction_crossingComodule (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Fin 3) ℂ) :
    crossingComodule.formAction t.toLinearMap (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (HamiltonianWitness.weightAct ![2, 0, 0] t a) := by
  have h : (isAlgebraCoaction_crossingComodule.point t).comp (Ideal.Quotient.mkₐ ℂ crossingIdeal) =
      (Ideal.Quotient.mkₐ ℂ crossingIdeal).comp (HamiltonianWitness.weightAct ![2, 0, 0] t) :=
    MvPolynomial.algHom_ext fun i ↦ by
      have hi : crossingComodule.coact (crossingX i) =
          crossingX i ⊗ₜ LaurentPolynomial.T (![2, 0, 0] i) := crossingCoact_crossingX i
      refine (isAlgebraCoaction_crossingComodule.point_apply t (crossingX i)).trans ?_
      rw [RightComodule.reynolds_apply, hi, AlgHom.comp_apply, HamiltonianWitness.weightAct_X]
      simp
  exact (isAlgebraCoaction_crossingComodule.point_apply t _).symm.trans (DFunLike.congr_fun h a)

/-- It scales the symplectic form with weight `-2`. -/
theorem crossingComodule_bracket (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (a b : CrossingPlanes) :
    t (LaurentPolynomial.T 2) •
        crossingComodule.formAction t.toLinearMap (crossingBracket.bracket a b) =
      crossingBracket.bracket (crossingComodule.formAction t.toLinearMap a)
        (crossingComodule.formAction t.toLinearMap b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [crossingBracket_mk, formAction_crossingComodule, formAction_crossingComodule,
    formAction_crossingComodule, crossingBracket_mk]
  refine congrArg (Ideal.Quotient.mk crossingIdeal)
    (HamiltonianWitness.bracket_weightAct spaceBracket ![2, 0, 0] t (fun u v ↦ ?_) a b)
  fin_cases u <;> fin_cases v <;>
    simp [HamiltonianWitness.weightAct_X, spaceBracket_apply, radialDerivation_apply, pderiv_X]

end FurtherTheorems.MooreTachikawa
