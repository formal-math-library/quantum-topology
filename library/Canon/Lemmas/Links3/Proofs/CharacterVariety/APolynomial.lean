import Canon.Bridge.Proofs.QHolonomic.KnotAPolynomial
import Canon.Other.Proofs.Lemmas.CharacterVariety.APolynomial.KnotExistence
import Canon.Other.Proofs.Lemmas.CharacterVariety.CurvePart

/-!
# The A-polynomial

Some proofs use A-polynomials `Canon.CharacterVariety.IsAPolynomialOf μ ℓ B` of a group with two
elements and `Canon.CharacterVariety.IsKnotAPolynomial S B` of a tame knot `S` in the 3-sphere,
where `B` is a polynomial in `L` over the polynomials in `M` with complex coefficients.  They are
the official A-polynomials, read as polynomials of that kind.

## Main results

* `Published3.Links.APolynomials.isAPolynomialOf_iff`: for a group with two elements whose pairs of
  eigenvalues are not dense in the plane; there is no `B` if they are dense.
* `Published3.Links.APolynomials.isKnotAPolynomial_iff`: for every knot in the 3-sphere.
* `Published3.Links.APolynomials.isKnotAPolynomial_iff_exists_tube`: for every subset of the
  3-sphere, by the official A-polynomials of groups with two elements.
-/

open APolynomial MvPolynomial Metric
open scoped Manifold Polynomial

namespace Published3.Links.APolynomials

section Group

variable {G : Type*} [Group G] {μ ℓ : G}

/-- Integer coefficients are read as complex ones before or after the polynomial is written as a
polynomial in the first variable. -/
theorem toIterated_map (A : MvPolynomial (Fin 2) ℤ) :
    toIterated (map (Int.castRingHom ℂ) A) =
      (toIterated A).map (Polynomial.mapRingHom (Int.castRingHom ℂ)) := by
  refine RingHom.congr_fun (show (toIterated (R := ℂ)).toRingHom.comp (map (Int.castRingHom ℂ)) =
    (Polynomial.mapRingHom (Polynomial.mapRingHom (Int.castRingHom ℂ))).comp
      (toIterated (R := ℤ)).toRingHom from ?_) A
  exact ringHom_ext (fun a => by simp [toIterated]) fun i => by fin_cases i <;> simp [toIterated]

/-- A constant divides a polynomial in two variables exactly when it divides the same polynomial
written as a polynomial in the first variable. -/
theorem C_dvd_toIterated {A : MvPolynomial (Fin 2) ℤ} {n : ℤ} :
    Polynomial.C (Polynomial.C n) ∣ toIterated A ↔ C n ∣ A := by
  rw [← map_dvd_iff toIterated (a := C n), show toIterated (C n : MvPolynomial (Fin 2) ℤ) =
    Polynomial.C (Polynomial.C n) by simp [toIterated]]

/-- The pairs of eigenvalues are dense in the plane exactly when no polynomial except zero vanishes
on them. -/
theorem deformationVariety_eq_univ_iff :
    deformationVariety G ℓ μ = Set.univ ↔ Canon.CharacterVariety.planeVanishingIdeal
      (Canon.CharacterVariety.eigenvalueSet μ ℓ) = ⊥ := by
  refine ⟨fun h => (Submodule.eq_bot_iff _).2 fun p hp => ?_, fun h => ?_⟩
  · refine (map_eq_zero_iff toIterated.symm toIterated.symm.injective).1
      (MvPolynomial.funext fun x => ?_)
    rw [map_zero, ← aeval_eq_eval]
    have hx : x ∈ deformationVariety G ℓ μ := h ▸ Set.mem_univ x
    exact hx _ ((toIterated_mem_planeVanishingIdeal_iff _).1 (by simpa using hp))
  · refine Set.eq_univ_of_forall fun x p hp => ?_
    have hp' := (toIterated_mem_planeVanishingIdeal_iff p).2 hp
    rw [h, Ideal.mem_bot, map_eq_zero_iff toIterated toIterated.injective] at hp'
    rw [hp', map_zero]

/-- The official A-polynomial condition on the zero set, for a polynomial that is an A-polynomial in
the sense of the proofs. -/
theorem zeroLocus_symm_toIterated {B : ℂ[X][X]}
    (hB : Canon.CharacterVariety.IsAPolynomialOf μ ℓ B) :
    zeroLocus ℂ (Ideal.span {toIterated.symm B}) = purePart ℂ 1 (deformationVariety G ℓ μ) := by
  rw [deformationVariety, purePart_zeroLocus_vanishingIdeal]
  ext x
  have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  rw [zeroLocus_span, hx, ← mem_curvePart_iff_mem_purePart (x 0, x 1), hB.curvePart_eigenvalueSet]
  simp only [Set.mem_singleton_iff, forall_eq, Set.mem_ofPred_eq]
  rw [← evalEval_toIterated, RingEquiv.apply_symm_apply]

/-- **A-polynomial of a group with two elements.** The polynomial `B` is an A-polynomial in the
sense of the proofs exactly when the pairs of eigenvalues are not dense in the plane and `B` is an
official A-polynomial with integer coefficients, read as a polynomial in the first variable. -/
theorem isAPolynomialOf_iff {B : ℂ[X][X]} :
    Canon.CharacterVariety.IsAPolynomialOf μ ℓ B ↔ deformationVariety G ℓ μ ≠ Set.univ ∧
      ∃ A : MvPolynomial (Fin 2) ℤ, IsAPolynomial G ℓ μ A ∧
        toIterated (map (Int.castRingHom ℂ) A) = B := by
  refine ⟨fun hB => ⟨mt deformationVariety_eq_univ_iff.1 hB.planeVanishingIdeal_ne_bot, ?_⟩, ?_⟩
  · obtain ⟨B₀, hB₀, hprim⟩ := hB.2.2.2.2
    have hA : map (Int.castRingHom ℂ) (toIterated.symm B₀) = toIterated.symm B := by
      rw [← hB₀, RingEquiv.eq_symm_apply, toIterated_map, RingEquiv.apply_symm_apply]
    refine ⟨toIterated.symm B₀, ⟨fun n hn => hprim n ?_, ?_, ?_⟩, by simp [hA]⟩
    · simpa using C_dvd_toIterated.2 hn
    · exact hA ▸ PlaneLocus.squarefree_ringEquiv toIterated.symm hB.1
    · rw [hA, zeroLocus_symm_toIterated hB]
  · rintro ⟨h, A, hA, rfl⟩
    obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isAPolynomialOf
      (mt deformationVariety_eq_univ_iff.2 h)
    obtain ⟨c, hc, hfB⟩ := hA.exists_C_mul_toIterated_eq hB
    have hassoc : Associated B (toIterated (map (Int.castRingHom ℂ) A)) :=
      hfB ▸ (associated_unit_mul_left B _
        (Polynomial.isUnit_C.2 (Polynomial.isUnit_C.2 (IsUnit.mk0 c hc)))).symm
    exact ⟨hB.1.squarefree_of_dvd hassoc.symm.dvd, fun h => hB.2.1 (hassoc.dvd_iff_dvd_right.2 h),
      fun h => hB.2.2.1 (hassoc.dvd_iff_dvd_right.2 h),
      fun p hp hax => hassoc.dvd_iff_dvd_right.symm.trans (hB.2.2.2.1 p hp hax),
      toIterated A, (toIterated_map A).symm, fun n hn => hA.1 n (C_dvd_toIterated.1 hn)⟩

end Group

/-- The A-polynomials of a knot in the sense of the proofs are those of its group with a peripheral
pair. -/
theorem isKnotAPolynomial_iff_of_isPeripheralPair
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {x : K.complement}
    {μ ℓ : FundamentalGroup K.complement x} (hp : Knot.IsPeripheralPair K μ ℓ) {B : ℂ[X][X]} :
    Canon.CharacterVariety.IsKnotAPolynomial K.carrier B ↔
      Canon.CharacterVariety.IsAPolynomialOf μ ℓ B := by
  unfold Canon.CharacterVariety.IsAPolynomialOf
  constructor
  · rintro ⟨τ, hτ, ho, hS, hK, hB⟩
    rwa [← hp.eigenvalueSet_eq_of_tube hτ ho hS hK]
  · intro hB
    obtain ⟨T, h0, hT, -⟩ := id hp
    refine ⟨T.solidTorus, T.isTube_solidTorus, T.isOrientationPreservingTube_solidTorus hT,
      T.isSeifertFramed_solidTorus h0 hT, T.tubeCore_solidTorus, ?_⟩
    unfold Canon.CharacterVariety.IsAPolynomialOf
    rwa [hp.eigenvalueSet_eq_of_tube T.isTube_solidTorus
      (T.isOrientationPreservingTube_solidTorus hT) (T.isSeifertFramed_solidTorus h0 hT)
      T.tubeCore_solidTorus]

/-- **A-polynomial of a knot.** The polynomial `B` is an A-polynomial of a knot in the 3-sphere in
the sense of the proofs exactly when it is an official A-polynomial of the knot with integer
coefficients, read as a polynomial in the first variable. -/
theorem isKnotAPolynomial_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    {B : ℂ[X][X]} : Canon.CharacterVariety.IsKnotAPolynomial K.carrier B ↔
      ∃ A : MvPolynomial (Fin 2) ℤ, Knot.IsAPolynomial K A ∧
        toIterated (map (Int.castRingHom ℂ) A) = B := by
  constructor
  · intro hB
    obtain ⟨x, μ, ℓ, hp⟩ := Knot.exists_basePoint_isPeripheralPair K
    obtain ⟨-, A, hA, rfl⟩ :=
      isAPolynomialOf_iff.1 ((isKnotAPolynomial_iff_of_isPeripheralPair hp).1 hB)
    exact ⟨A, ⟨x, μ, ℓ, hp, hA⟩, rfl⟩
  · rintro ⟨A, ⟨x, μ, ℓ, hp, hA⟩, rfl⟩
    obtain ⟨T, h0, hT, -⟩ := id hp
    obtain ⟨B, hB⟩ := Canon.CharacterVariety.exists_isKnotAPolynomial T.isTube_solidTorus
      (T.isOrientationPreservingTube_solidTorus hT) (T.isSeifertFramed_solidTorus h0 hT)
    rw [T.tubeCore_solidTorus, isKnotAPolynomial_iff_of_isPeripheralPair hp] at hB
    exact (isKnotAPolynomial_iff_of_isPeripheralPair hp).2
      (isAPolynomialOf_iff.2 ⟨(isAPolynomialOf_iff.1 hB).1, A, hA, rfl⟩)

open Canon Canon.SphereThree Canon.CharacterVariety in
/-- **A-polynomial of a tame knot.** For every subset `S` of the 3-sphere, the polynomial `B` is an
A-polynomial of `S` in the sense of the proofs exactly when `S` is the core of a solid torus such
that `B` is an official A-polynomial, with integer coefficients, of the group of the complement with
the longitude and the meridian of the solid torus. -/
theorem isKnotAPolynomial_iff_exists_tube {S : Set SphereThree} {B : ℂ[X][X]} :
    Canon.CharacterVariety.IsKnotAPolynomial S B ↔
      ∃ (τ : SolidTorus → SphereThree) (hτ : IsTube τ), IsOrientationPreservingTube τ ∧
        IsSeifertFramed τ ∧ tubeCore τ = S ∧ ∃ A : MvPolynomial (Fin 2) ℤ,
          IsAPolynomial _ hτ.longitudeClass hτ.meridianClass A ∧
            toIterated (map (Int.castRingHom ℂ) A) = B := by
  refine exists_congr fun τ => exists_congr fun hτ => and_congr_right fun _ => and_congr_right
    fun _ => and_congr_right fun _ => isAPolynomialOf_iff.trans (and_iff_right ?_)
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  have := fg_fundamentalGroup_compl_tubeCore hτ (hτ.torusToCompl (1, 1))
  have := hτ.subsingleton_singularHomology_compl_tubeCore (n := 2) le_rfl
  exact mt deformationVariety_eq_univ_iff.1 (planeVanishingIdeal_eigenvalueSet_ne_bot
    fun _ _ _ hf => (GroupCocycle.apply_comm_of_torus hτ.torusToCompl hf).symm)

end Published3.Links.APolynomials
