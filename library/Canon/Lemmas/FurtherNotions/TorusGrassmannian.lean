import Canon.LanglandsStatement.TorusGrassmannian
import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.LanglandsStatement.Torus.LocalCocharacters
import Mathlib.RingTheory.DualNumber

/-!
# A point of the affine Grassmannian of a torus that is not discrete

The affine Grassmannian of the multiplicative group is not reduced: over the dual numbers the loop
`1 + ε t⁻¹` has a class that no locally constant map to the cocharacters gives.

## Main results

* `FurtherNotions.exists_forall_not_isCocharacterValued`: such a point over the dual numbers.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement
open scoped DualNumber

namespace FurtherNotions

variable (F : Type) [Field F]

/-- The unit `1 + ε t⁻¹` of the Laurent series over the dual numbers. -/
def dualLoopUnit : (LaurentSeries F[ε])ˣ :=
  have h : (HahnSeries.single (-1 : ℤ) (ε : F[ε])) * HahnSeries.single (-1) ε = 0 := by
    rw [HahnSeries.single_mul_single, DualNumber.eps_mul_eps, map_zero]
  ⟨1 + HahnSeries.single (-1) ε, 1 - HahnSeries.single (-1) ε, by linear_combination -h,
    by linear_combination -h⟩

/-- A map on the spectrum of the dual numbers, which is a point, is constant. -/
theorem exists_forall_eq_of_dualNumber {A : Type*} (l : PrimeSpectrum F[ε] → A) :
    ∃ a, ∀ p, l p = a := by
  have : Subsingleton (PrimeSpectrum F[ε]) := by
    have h (p : PrimeSpectrum F[ε]) : p.asIdeal = Ideal.span {ε} := by
      have hp := p.isPrime
      have he : (ε : F[ε]) ∈ p.asIdeal :=
        (hp.mem_or_mem (DualNumber.eps_mul_eps (R := F) ▸ zero_mem _)).elim id id
      obtain h | h | h := DualNumber.ideal_trichotomy p.asIdeal
      · rw [h, Ideal.mem_bot] at he
        exact absurd (congrArg TrivSqZeroExt.snd he) one_ne_zero
      · exact h
      · exact absurd h hp.ne_top
    exact ⟨fun p q => PrimeSpectrum.ext ((h p).trans (h q).symm)⟩
  obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum F[ε]))
  exact ⟨l p, fun q => congrArg l (Subsingleton.elim q p)⟩

/-- A point given by a constant map is the class of `t^λ`. -/
theorem eq_loopQuotientPoint_of_isCocharacterValued {k : Type u} [Field k] {M : Type u}
    [AddCommGroup M] {R : CommAlgCat.{u} k} {y : TorusGrassmannianAt k M R}
    {l : LocallyConstant (PrimeSpectrum R) (M →+ ℤ)} (hl : IsCocharacterValued y l) {lam : M →+ ℤ}
    (hlam : ∀ p, l p = lam) :
    y = loopQuotientPoint k (AddMonoidAlgebra k M) R (tPowLoop k R lam) := by
  let Gr := loopQuotient k (AddMonoidAlgebra k M)
  let ψ : Localization.Away (1 : R) →ₐ[k] R :=
    IsLocalization.liftAlgHom (M := Submonoid.powers (1 : R)) (f := AlgHom.id k R)
      fun y => by obtain ⟨_, n, rfl⟩ := y; simp
  have h : Gr.map (CommAlgCat.ofHom ψ) (Gr.map _ _) = Gr.map (CommAlgCat.ofHom ψ) (Gr.map _ _) :=
    congrArg (Gr.map (CommAlgCat.ofHom ψ)) (hl 1 lam fun p _ => hlam p)
  have e1 : (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R (Localization.Away (1 : R))) :
      R ⟶ _) ≫ CommAlgCat.ofHom ψ = 𝟙 R :=
    CommAlgCat.hom_ext (AlgHom.ext fun x => IsLocalization.lift_eq _ x)
  have e2 : CommAlgCat.ofHom (Algebra.ofId k (Localization.Away (1 : R))) ≫ CommAlgCat.ofHom ψ =
      CommAlgCat.ofHom (Algebra.ofId k R) :=
    CommAlgCat.hom_ext (Subsingleton.elim _ _)
  rw [← loopQuotient_map_tPow]
  refine ((Gr.map_id_apply _ y).symm.trans (e1 ▸ Gr.map_comp_apply _ _ y)).trans (h.trans ?_)
  exact e2 ▸ (Gr.map_comp_apply _ _ _).symm

/-- **The affine Grassmannian of `𝔾ₘ` has points that are not discrete.** -/
theorem exists_forall_not_isCocharacterValued :
    ∃ y : TorusGrassmannianAt F ℤ (CommAlgCat.of F F[ε]), ∀ l, ¬ IsCocharacterValued y l := by
  let R := CommAlgCat.of F F[ε]
  refine ⟨loopQuotientPoint F (LaurentPolynomial F) R
    (gmPointOfUnit F (LaurentSeries F[ε]) (dualLoopUnit F)), fun l hl => ?_⟩
  obtain ⟨lam, hlam⟩ := exists_forall_eq_of_dualNumber F l
  obtain ⟨a, ha⟩ := (loopQuotientPoint_torus_eq_iff F ℤ R).1
    (eq_loopQuotientPoint_of_isCocharacterValued hl hlam)
  rw [eq_inv_mul_iff_mul_eq] at ha
  set p := gmPointValue F (PowerSeries F[ε]) a
  have h : (1 + HahnSeries.single (-1 : ℤ) (ε : F[ε])) * HahnSeries.ofPowerSeries ℤ F[ε] p =
      HahnSeries.single (lam 1) 1 := by
    rw [← charactersEval_tPowLoop F R lam 1, ← ha]
    change _ = ((gmPointValue F (LaurentSeries F[ε]) (_ * _) : (LaurentSeries F[ε])ˣ) :
      LaurentSeries F[ε])
    rw [map_mul, gmPointValue_gmPointOfUnit]
    rfl
  have h' := congrArg (HahnSeries.coeff · (0 + -1)) h
  simp only [add_mul, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul_add] at h'
  rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, if_pos (by omega), if_neg (by omega), zero_add,
    HahnSeries.coeff_single] at h'
  have hε : (ε : F[ε]) ≠ 0 := fun h => one_ne_zero (congrArg TrivSqZeroExt.snd h)
  split_ifs at h'
  · refine hε ?_
    rw [← mul_one ε, ← h', ← mul_assoc, DualNumber.eps_mul_eps, zero_mul]
  · have hc : IsUnit (PowerSeries.coeff 0 (p : PowerSeries F[ε])) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact p.isUnit.map PowerSeries.constantCoeff
    exact hε (hc.mul_left_eq_zero.1 h')

end FurtherNotions
