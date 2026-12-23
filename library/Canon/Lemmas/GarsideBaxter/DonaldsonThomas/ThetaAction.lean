import Canon.Cluster.TropicalARun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.PositiveRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TropicalRun
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The action of a returning run on labels and on Laurent polynomials

A run of mutations can be undone on the tropical points of the cluster `A`-variety, so a run that
leads back to its seed permutes the labels of the theta functions.  An identity between Laurent
polynomials in the coordinates after a run and in those before it, in the field of rational
functions, holds at every point off the zeros of one polynomial, the same for all of them.

## Main statements

* `GarsideBaxter.DonaldsonThomas.exists_perm_tropicalARun`: the permutation of the labels.
* `GarsideBaxter.DonaldsonThomas.exists_sum_eq_of_generic`: identities at points.
-/

open Cluster MvPolynomial

namespace GarsideBaxter.DonaldsonThomas

variable {I : Type} [Fintype I] [DecidableEq I] {ε : Matrix I I ℤ}

/-- The mutation at the same index in the mutated seed undoes a tropical mutation. -/
theorem tropicalAMutation_mutation (hk : ∀ i, ε i i = 0) (k : I) (a : I → ℤ) :
    tropicalAMutation (matrixMutation id ε k) k (tropicalAMutation ε k a) = a := by
  set a' := tropicalAMutation ε k a with ha'
  have hterm : ∀ c j, max (c * ε k j) 0 * a' j = max (c * ε k j) 0 * a j := fun c j => by
    rcases eq_or_ne j k with rfl | hj
    · simp [hk]
    · rw [ha', tropicalAMutation, Function.update_of_ne hj]
  funext i
  rcases eq_or_ne i k with rfl | hi
  · rw [tropicalAMutation, Function.update_self]
    simp only [matrixMutation_of_eq id ε i i _ (.inl rfl), neg_neg]
    rw [show ∑ j, max (-ε i j) 0 * a' j = ∑ j, max (-ε i j) 0 * a j from
        Finset.sum_congr rfl fun j _ => by simpa using hterm (-1) j,
      show ∑ j, max (ε i j) 0 * a' j = ∑ j, max (ε i j) 0 * a j from
        Finset.sum_congr rfl fun j _ => by simpa using hterm 1 j,
      ha', tropicalAMutation, Function.update_self, min_comm]
    ring
  · rw [tropicalAMutation, Function.update_of_ne hi, ha', tropicalAMutation,
      Function.update_of_ne hi]

/-- The mutations of a run made backwards undo it on tropical points of the `A`-variety. -/
theorem tropicalARun_reverse (hε : ∀ i j, ε i j = -ε j i) (ks : List I) (a : I → ℤ) :
    tropicalARun (ks.foldl (matrixMutation id) ε) ks.reverse (tropicalARun ε ks a) = a := by
  induction ks generalizing ε a with
  | nil => rfl
  | cons k ks ih =>
    have happend : ∀ (rs : List I) (η : Matrix I I ℤ) (b : I → ℤ),
        tropicalARun η (rs ++ [k]) b =
          tropicalAMutation (rs.foldl (matrixMutation id) η) k (tropicalARun η rs b) := by
      intro rs
      induction rs with
      | nil => exact fun _ _ => rfl
      | cons r rs ihr => exact fun η b => ihr _ _
    have hskew : ∀ i j, matrixMutation id ε k i j = -matrixMutation id ε k j i :=
      fun i j => matrixMutation_apply_eq_neg _ hε k i j
    rw [List.reverse_cons, List.foldl_cons, tropicalARun, happend, ih hskew,
      foldl_matrixMutation_reverse]
    exact tropicalAMutation_mutation (fun i => by have := hε i i; omega) k a

/-- A run followed by a relabelling permutes the tropical points of the `A`-variety. -/
theorem exists_perm_tropicalARun (hε : ∀ i j, ε i j = -ε j i) (ks : List I) (π : Equiv.Perm I) :
    ∃ τ : Equiv.Perm (I → ℤ), ∀ l i, tropicalARun ε ks (τ l) (π i) = l i := by
  let ε' := ks.foldl (matrixMutation id) ε
  let e : Equiv.Perm (I → ℤ) :=
    { toFun := fun a => tropicalARun ε ks a ∘ π
      invFun := fun l => tropicalARun ε' ks.reverse (l ∘ π.symm)
      left_inv := fun a => by
        simp [ε', Function.comp_assoc, tropicalARun_reverse hε]
      right_inv := fun l => by
        have hskew : ∀ i j, ε' i j = -ε' j i := by
          simp only [ε']
          clear * - hε
          induction ks generalizing ε with
          | nil => exact hε
          | cons k ks ih => exact ih fun i j => matrixMutation_apply_eq_neg _ hε k i j
        have h := tropicalARun_reverse hskew ks.reverse (l ∘ π.symm)
        rw [foldl_matrixMutation_reverse, List.reverse_reverse] at h
        simp [h, Function.comp_assoc] }
  exact ⟨e.symm, fun l i => congrFun (e.apply_symm_apply l) i⟩

variable {ι : Type} [Fintype ι]

/-- The image under a ring homomorphism of a Laurent polynomial in units. -/
theorem map_finsupp_sum_units {S K : Type} [CommRing S] [Algebra ℚ S] [Field K]
    (φ : S →+* K) (u : ι → Sˣ) (θ : (ι → ℤ) →₀ ℚ) :
    φ (θ.sum fun a c => algebraMap ℚ S c * ↑(∏ i, u i ^ a i)) =
      θ.sum fun a c => (c : K) * ∏ i, φ ↑(u i) ^ a i := by
  rw [map_finsuppSum]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [map_mul, Units.coe_prod, map_prod, ← RingHom.comp_apply, eq_ratCast]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  change ((Units.map (φ : S →* K) (u i ^ a i) : Kˣ) : K) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

omit [DecidableEq I] in
/-- An identity between Laurent polynomials in positive rational functions of the coordinates and
in the coordinates holds wherever one polynomial does not vanish, at once for all of them. -/
theorem exists_sum_eq_of_generic (f : ι → ∀ (K : Type) [Field K] [CharZero K], (I → K) → K)
    (hf : ∀ i, IsPositiveRational (f i)) :
    ∃ q : MvPolynomial I ℚ, q ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (x : I → K),
      aeval x q ≠ 0 → ∀ (θ : (ι → ℤ) →₀ ℚ) (θ' : (I → ℤ) →₀ ℚ),
      θ.sum (fun a c => (c : FractionRing (MvPolynomial I ℚ)) *
          ∏ i, f i _ (fun j => algebraMap (MvPolynomial I ℚ) _ (X j)) ^ a i) =
        θ'.sum (fun a c => (c : FractionRing (MvPolynomial I ℚ)) *
          ∏ j, algebraMap (MvPolynomial I ℚ) _ (X j) ^ a j) →
      θ.sum (fun a c => (c : K) * ∏ i, f i K x ^ a i) =
        θ'.sum (fun a c => (c : K) * ∏ i, x i ^ a i) := by
  choose g N D hpos hval using hf
  let R := MvPolynomial I ℚ
  let r : R := (∏ i, g i * N i * D i) * ∏ j, X j
  have hr : r ≠ 0 := by
    refine fun h0 => ne_of_gt ?_ (congrArg (aeval fun _ : I => (1 : ℝ)) h0)
    simp only [r, map_mul, map_prod, map_zero, aeval_X, Finset.prod_const_one, mul_one]
    exact Finset.prod_pos fun i _ => mul_pos (mul_pos (hpos i _ fun _ => one_pos).1
      (hpos i _ fun _ => one_pos).2.1) (hpos i _ fun _ => one_pos).2.2
  refine ⟨r, hr, fun K _ _ x hx θ θ' h => ?_⟩
  let x₀ : I → FractionRing R := fun i => algebraMap R _ (X i)
  let S := Localization.Away r
  let ψ : S →+* FractionRing R := IsLocalization.Away.lift r
    (g := algebraMap R (FractionRing R)) (IsUnit.mk0 _ (by simpa using hr))
  let φ : S →+* K := IsLocalization.Away.lift r
    (g := (aeval x : R →ₐ[ℚ] K).toRingHom) (IsUnit.mk0 _ hx)
  have hψ : Function.Injective ψ := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ?_
    rw [(IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors hr)).eq_iff,
      (IsFractionRing.injective R (FractionRing R)).eq_iff]
  have hdvd : ∀ i, g i * N i * D i ∣ r := fun i =>
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  have hunit : ∀ a, a ∣ r → IsUnit (algebraMap R S a) := fun a ha =>
    isUnit_of_dvd_unit (map_dvd _ ha) (IsLocalization.Away.algebraMap_isUnit r)
  let u : ι → Sˣ := fun i =>
    (hunit (N i) ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (hdvd i)))).unit *
      (hunit (D i) ((dvd_mul_left _ _).trans (hdvd i))).unit⁻¹
  let v : I → Sˣ := fun j => (hunit (X j)
    ((Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).mul_left _)).unit
  have hu : ∀ {L : Type} [Field L] [CharZero L] (χ : S →+* L) (y : I → L),
      (∀ p : R, χ (algebraMap R S p) = aeval y p) → aeval y r ≠ 0 →
      (∀ i, χ ↑(u i) = f i L y) ∧ ∀ j, χ ↑(v j) = y j := by
    intro L _ _ χ y hχ hy
    refine ⟨fun i => ?_, fun j => by simp [v, hχ]⟩
    have hg : aeval y (g i) ≠ 0 := by
      obtain ⟨c, hc⟩ := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans (hdvd i))
      exact fun h0 => hy (by rw [hc, map_mul, h0, zero_mul])
    rw [(hval i L y hg).2.2]
    simp only [u, Units.val_mul, map_mul, map_units_inv, IsUnit.unit_spec, hχ, div_eq_mul_inv]
  have hφ : ∀ p : R, φ (algebraMap R S p) = aeval x p := IsLocalization.Away.lift_eq r _
  have hψ' : ∀ p : R, ψ (algebraMap R S p) = aeval x₀ p := fun p => by
    rw [IsLocalization.Away.lift_eq r _ p]
    exact DFunLike.congr_fun (MvPolynomial.algHom_ext
      (f := IsScalarTower.toAlgHom ℚ R (FractionRing R)) (g := aeval x₀) fun i =>
        (aeval_X x₀ i).symm) p
  have hr₀ : aeval x₀ r ≠ 0 := by
    rw [← hψ', IsLocalization.Away.lift_eq]
    simpa using hr
  have key : (θ.sum fun a c => algebraMap ℚ S c * ↑(∏ i, u i ^ a i)) =
      θ'.sum fun a c => algebraMap ℚ S c * ↑(∏ i, v i ^ a i) := by
    apply hψ
    simpa only [map_finsupp_sum_units, (hu ψ x₀ hψ' hr₀).1, (hu ψ x₀ hψ' hr₀).2] using h
  simpa only [map_finsupp_sum_units, (hu φ x hφ hx).1, (hu φ x hφ hx).2] using congrArg φ key

end GarsideBaxter.DonaldsonThomas
