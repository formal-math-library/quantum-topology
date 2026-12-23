/-
Homomorphisms to nilpotent quotients of free groups given by exponents of longitudes.
-/
import Canon.Lemmas.GroupTheory.FreeGroup.LetterCentraliser
import Canon.Lemmas.HomologyCylinder.RealisedValues

/-!
# Homomorphisms given by longitudes

For elements `l a` in the term `k` of the lower central series of a free group, a homomorphism to
the free group and exponents give a homomorphism to the quotient by the term `k + 1`, as that term
is central there.  An element of the quotient by the term `k + 2` that conjugates a letter like
`l a` does is `l a` times a power of the letter modulo the term `k + 1`.

## Main results

* `FreeGroup.exists_monoidHom_mk_mul_powProd`: the homomorphism.
* `FreeGroup.exists_mk_eq_mul_zpow_of_conj_eq`: the conjugators of a letter.
-/

noncomputable section

open scoped commutatorElement

namespace FreeGroup

variable {X : Type*} {m k : ℕ}

/-- The exponent vector with one entry `1` gives the element itself modulo the next term. -/
theorem mk_powProd_single [DecidableEq X]
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k)
    (a : Fin m) :
    (QuotientGroup.mk (powProd (Pi.single a 1) l).1 :
        _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (l a).1 := by
  have h : (powProd (Pi.single a 1) l)⁻¹ * l a ∈ (leadingLie X k).ker := by
    refine MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective ?_)
    rw [_root_.map_mul, _root_.map_inv, toAdd_mul, toAdd_inv, toAdd_one, leadingLie_powProd,
      Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
        (fun h => absurd (Finset.mem_univ a) h),
      Pi.single_eq_same, one_smul, neg_add_cancel]
  rw [leadingLie_ker] at h
  exact QuotientGroup.eq.2 h

/-- The exponent vector `0` gives the unit modulo the next term. -/
theorem mk_powProd_zero (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    (QuotientGroup.mk (powProd 0 l).1 :
        _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) = 1 := by
  have h : powProd (0 : Fin m → ℤ) l = 1 :=
    List.prod_eq_one fun d hd => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
      exact zpow_zero _
  rw [h]
  rfl

/-- A homomorphism and exponents give a homomorphism to the quotient by the term `k + 1`. -/
theorem exists_monoidHom_mk_mul_powProd {P : Type*} [Group P] (I : P →* FreeGroup X)
    (χ : P →* Multiplicative (Fin m → ℤ))
    (l : Fin m → (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries k) :
    ∃ η : P →* FreeGroup X ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1),
      ∀ c, η c = QuotientGroup.mk (I c * (powProd (χ c).toAdd l).1) := by
  refine ⟨MonoidHom.mk' (fun c => QuotientGroup.mk (I c * (powProd (χ c).toAdd l).1))
    fun c d => ?_, fun c => rfl⟩
  set π := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1))
  show π (I (c * d) * _) = π (I c * _) * π (I d * _)
  have hadd : π (powProd ((χ c).toAdd + (χ d).toAdd) l).1 =
      π ((powProd (χ c).toAdd l).1 * (powProd (χ d).toAdd l).1) := mk_powProd_add _ _ l
  have hcent : π (powProd (χ c).toAdd l).1 * π (I d) = π (I d) * π (powProd (χ c).toAdd l).1 := by
    rw [← _root_.map_mul, ← _root_.map_mul]
    refine QuotientGroup.eq.2 ?_
    have h := Subgroup.commutator_mem_commutator (inv_mem (powProd (χ c).toAdd l).2)
      (Subgroup.mem_top (I d)⁻¹)
    rw [← Subgroup.lowerCentralSeries_succ] at h
    have h3 := inv_mem h
    convert h3 using 1
    simp only [commutatorElement_def]
    group
  rw [_root_.map_mul I, _root_.map_mul χ, toAdd_mul]
  simp only [_root_.map_mul] at hadd ⊢
  rw [hadd, mul_assoc, mul_assoc, ← mul_assoc (π (I d)), ← hcent, mul_assoc]

/-- An element of the quotient by the term `k + 2` that conjugates a letter like `l` does is
`l` times a power of the letter modulo the term `k + 1`. -/
theorem exists_mk_eq_mul_zpow_of_conj_eq {a : X} (l y : FreeGroup X)
    (h : (QuotientGroup.mk (y * of a * y⁻¹) :
        _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2)) =
      QuotientGroup.mk (l * of a * l⁻¹)) :
    ∃ t : ℤ, (QuotientGroup.mk y : _ ⧸ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (l * of a ^ t) := by
  have h1 : ⁅l⁻¹ * y, of a⁆ ∈ (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries (k + 2) := by
    have h2 := Subgroup.Normal.conj_mem inferInstance _ (QuotientGroup.eq.1 h.symm) ((of a * l⁻¹))
    convert h2 using 1
    simp only [commutatorElement_def]
    group
  obtain ⟨t, ht⟩ := exists_mul_zpow_mem_lowerCentralSeries h1
  refine ⟨-t, (QuotientGroup.eq.2 ?_).symm⟩
  have h3 := Subgroup.Normal.conj_mem inferInstance _ ht (of a ^ t)
  convert h3 using 1
  group

end FreeGroup
