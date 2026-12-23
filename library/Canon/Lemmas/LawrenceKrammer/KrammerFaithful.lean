import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.LawrenceKrammer.Faithful
import Canon.Lemmas.LawrenceKrammer.KrammerBasis

/-!
# Faithfulness of an action of the braid group from one vector

Let the braid group on `n` strands act on a module `M` through a homomorphism `φ` to the units
of an algebra, and let `y` be a Krammer vector of `M` for the images of the Artin generators
(`LawrenceKrammer.KrammerVector`). The linear map `v_{j,k} ↦ w_{j,k}` from the Lawrence–Krammer
module to `M` then intertwines the Lawrence–Krammer representation with the action of every
braid (`KrammerVector.krammerMap_rep`). If this map is injective and the parameters satisfy no
polynomial relation, the action is faithful, because the Lawrence–Krammer representation is
(`KrammerVector.injective_of_krammerMap_injective`).

Both hypotheses hold over a field of fractions of the ring of Laurent polynomials
`ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ`, as soon as `y ≠ 0`
(`KrammerVector.injective_of_isFractionRing`).
-/

namespace LawrenceKrammer

open scoped Matrix

namespace KrammerVector

section Ring

variable {R : Type*} [CommRing R] {A : Type*} [Ring A] [Algebra R A] {M : Type*} [AddCommGroup M]
  [Module A M] [Module R M] [IsScalarTower R A M] {n : ℕ} {y : M}

/-- For a homomorphism `φ` from the braid group on `n` strands to the units of an algebra acting
on a module, and a Krammer vector `y` for the images of the Artin generators, the linear map
`v_{j,k} ↦ w_{j,k}` intertwines the Lawrence–Krammer representation with the action of the braid
group through `φ`. -/
theorem krammerMap_rep (q t : Rˣ) (φ : Braid.BraidGroup n →* Aˣ)
    (h : KrammerVector (q : R) (t : R) (fun k => φ (Braid.BraidGroup.σNat n k)) y n)
    (b : Braid.BraidGroup n) (c : Pair n → R) :
    krammerMap R (fun k => φ (Braid.BraidGroup.σNat n k)) y n
        ((rep q t n b : Matrix (Pair n) (Pair n) R) *ᵥ c) =
      φ b • krammerMap R (fun k => φ (Braid.BraidGroup.σNat n k)) y n c := by
  have hb : b ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ (n := n))) :=
    Braid.BraidGroup.closure_range_σ n ▸ Subgroup.mem_top b
  induction hb using Subgroup.closure_induction generalizing c with
  | mem s hs =>
    obtain ⟨i, rfl⟩ := hs
    rw [rep_σ_val, h.krammerMap_mulVec, Braid.BraidGroup.σNat_val]
  | one => simp
  | mul a b _ _ ha hb =>
    rw [map_mul, map_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ha, hb, mul_smul]
  | inv a _ ha =>
    have e := ha ((rep q t n a⁻¹ : Matrix (Pair n) (Pair n) R) *ᵥ c)
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.one_mulVec] at e
    rw [e, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]

/-- **Faithfulness from a Krammer vector.** Let `q` and `t` be units that satisfy no polynomial
relation with integer coefficients, and let the braid group on `n` strands act on a module
through a homomorphism `φ` to the units of an algebra. If the module has a Krammer vector for
the images of the Artin generators such that the vectors `w_{j,k}` are linearly independent,
then `φ` is injective: the module contains the Lawrence–Krammer representation, which is
faithful. -/
theorem injective_of_krammerMap_injective (q t : Rˣ)
    (hqt : Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom R) ![(q : R), (t : R)]))
    (φ : Braid.BraidGroup n →* Aˣ)
    (h : KrammerVector (q : R) (t : R) (fun k => φ (Braid.BraidGroup.σNat n k)) y n)
    (hinj : Function.Injective (krammerMap R (fun k => φ (Braid.BraidGroup.σNat n k)) y n)) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_one]
  intro b hb
  apply rep_injective_of_eval₂Hom_injective q t hqt n
  rw [map_one]
  refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun c => hinj ?_))
  rw [Matrix.toLin'_apply, h.krammerMap_rep q t φ b c, hb, one_smul, Units.val_one,
    Matrix.toLin'_one, LinearMap.id_apply]

end Ring

/-- Faithfulness from a Krammer vector, over a field of fractions `F` of the ring of Laurent
polynomials `ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ` over `ℤ`, with `q` and `t` the group
elements `(1, 0)` and `(0, 1)`: a homomorphism from the braid group on `n` strands to the
automorphisms of a vector space over `F` is injective as soon as the space has a non-zero
Krammer vector for the images of the Artin generators. -/
theorem injective_of_isFractionRing {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {V : Type*} [AddCommGroup V]
    [Module F V] {n : ℕ} (φ : Braid.BraidGroup n →* (Module.End F V)ˣ) {y : V} (hy : y ≠ 0)
    (h : KrammerVector
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))))
      (fun k => φ (Braid.BraidGroup.σNat n k)) y n) :
    Function.Injective φ := by
  obtain ⟨A, hq, ht⟩ := exists_valuationSubring_laurent (F := F)
  have hq0 : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))) ≠ 0 :=
    (((Group.isUnit _).map _).map _).ne_zero
  have ht0 : algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))) ≠ 0 :=
    (((Group.isUnit _).map _).map _).ne_zero
  exact injective_of_krammerMap_injective (Units.mk0 _ hq0) (Units.mk0 _ ht0)
    eval₂Hom_algebraMap_of_injective φ h (h.krammerMap_injective A hq ht ht0 hy)

end KrammerVector

end LawrenceKrammer
