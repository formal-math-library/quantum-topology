/-
The grading by the holes in the proofs about canonical bases.
-/
import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Grading.Degree
import Canon.Lemmas.Links2.HoleGrading.Basic

/-!
# The grading by the holes in the proofs

The proofs about canonical bases grade the rational functions on the space of decorated local
systems by the holes.  They only rescale the decorations by powers of two.  The official notions
rescale them by all non-zero rational numbers.  Both give the same homogeneous functions, with the
same degrees.

## Main results

* `Published2.Links.HoleGrading.monomialDegree_eq`: the degrees of a monomial agree.
* `Published2.Links.HoleGrading.isHomogeneous_iff`: the homogeneous functions agree.
-/

namespace Published2.Links.HoleGrading

open FockGoncharov ConjectureProofs Published2.HoleGrading

variable {E : Type*} [Fintype E] [DecidableEq E] (Γ : TrivalentRibbonGraph E)

/-- **The degree of a monomial.**  For every trivalent ribbon graph and all exponents, the degree
of the monomial in the proofs is the official one. -/
theorem monomialDegree_eq (n : E → ℤ) : FGDuality.monomialDegree Γ n = monomialDegree Γ n :=
  funext fun _ => (Finset.sum_filter _ _).symm

omit [DecidableEq E] in
/-- The rescaling of the decorations by the powers `2 ^ v p` in the proofs is the official
rescaling by these numbers. -/
theorem scale_eq_rescale (v : Γ.Hole → ℤ) :
    FGDuality.scale Γ v = rescale Γ fun p => Units.mk0 2 two_ne_zero ^ v p := by
  have := charZero E
  have h (e : E) : FGDuality.scale Γ v (coord e) =
      rescale Γ (fun p => Units.mk0 2 two_ne_zero ^ v p) (coord e) := by
    rw [FGDuality.scale_coord, rescale_coord, ← zpow_add]
    simp [FGDuality.holeExp]
  exact IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial E ℤ))
    (MvPolynomial.ringHom_ext (fun n => by simp) h)

variable {Γ} {D : Γ.Hole → ℤ} {f : FractionRing (MvPolynomial E ℤ)}

/-- A function that is homogeneous in the official sense is homogeneous in the proofs. -/
private theorem isHomogeneous_of_official (h : IsHomogeneous Γ D f) :
    FGDuality.IsHomogeneous Γ D f := by
  have := charZero E
  intro v
  have h2 : ∏ p, (Units.mk0 (2 : ℚ) two_ne_zero ^ v p) ^ D p =
      Units.mk0 2 two_ne_zero ^ ∑ p, D p * v p := by
    simp_rw [← zpow_mul, mul_comm (v _)]
    exact (map_sum (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)).toAdditiveRight _ _).symm
  rw [scale_eq_rescale, h, h2]
  simp

/-- The inverse of a homogeneous function has the opposite degree. -/
private theorem isHomogeneous_inv (h : IsHomogeneous Γ D f) : IsHomogeneous Γ (-D) f⁻¹ := by
  have := charZero E
  intro c
  rw [map_inv₀, h c, mul_inv]
  simp

variable (Γ) in
/-- Every polynomial is a sum of homogeneous functions of different degrees. -/
private theorem exists_finsupp (P : MvPolynomial E ℤ) :
    ∃ c : (Γ.Hole → ℤ) →₀ FractionRing (MvPolynomial E ℤ),
      (∀ D, IsHomogeneous Γ D (c D)) ∧ c.sum (fun _ x => x) = algebraMap _ _ P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    refine ⟨.single (monomialDegree Γ fun e => u e) (algebraMap _ _ (MvPolynomial.monomial u a)),
      fun D => ?_, Finsupp.sum_single_index rfl⟩
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      intro c
      have h := isHomogeneous_monomial Γ (fun e => u e) c
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ fun _ => pow_zero _, map_mul, map_mul,
        map_prod, mul_left_comm]
      simp_rw [zpow_natCast] at h
      simp_rw [map_pow]
      exact congrArg₂ _ (by simp) h
    · exact fun c => by simp
  | add P Q hP hQ =>
    obtain ⟨p, hp, hp'⟩ := hP
    obtain ⟨q, hq, hq'⟩ := hQ
    refine ⟨p + q, fun D => (hp D).add (hq D), ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, hp', hq', map_add]

/-- **The homogeneous functions.**  For every trivalent ribbon graph, every degree and every
rational function, the function is homogeneous of this degree in the proofs if and only if it is so
in the official sense. -/
theorem isHomogeneous_iff : FGDuality.IsHomogeneous Γ D f ↔ IsHomogeneous Γ D f := by
  refine ⟨fun h => ?_, isHomogeneous_of_official⟩
  obtain ⟨P, Q, hQ, hf⟩ := IsFractionRing.div_surjective (A := MvPolynomial E ℤ) f
  obtain ⟨p, hp, hp'⟩ := exists_finsupp Γ P
  obtain ⟨q, hq, hq'⟩ := exists_finsupp Γ Q
  have hQ' : algebraMap (MvPolynomial E ℤ) (FractionRing (MvPolynomial E ℤ)) Q ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hQ
  obtain ⟨b, hb⟩ : ∃ b, q b ≠ 0 := by
    by_contra! h0
    exact hQ' (by rw [← hq', Finsupp.ext (g := 0) h0, Finsupp.sum_zero_index])
  have hD : Function.Injective (D + ·) := add_right_injective D
  have key : (f • q).mapDomain (D + ·) = p := by
    refine FGDuality.IsHomogeneous.finsupp_eq Γ _ _ (fun a => ?_)
      (fun a => isHomogeneous_of_official (hp a)) ?_
    · rw [← add_sub_cancel D a, Finsupp.mapDomain_apply hD]
      exact h.mul (isHomogeneous_of_official (hq _))
    · rw [Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl,
        Finsupp.sum_smul_index' fun _ => rfl, ← Finsupp.smul_sum, hq', hp', ← hf, smul_eq_mul,
        div_mul_cancel₀ _ hQ']
  have h1 : p (D + b) = f * q b := by
    rw [← key, Finsupp.mapDomain_apply hD, Finsupp.smul_apply, smul_eq_mul]
  have h2 := (hp (D + b)).mul (isHomogeneous_inv (hq b))
  rwa [h1, mul_inv_cancel_right₀ hb, add_neg_cancel_right] at h2

end Published2.Links.HoleGrading
