/-
Counting chains, boundaries and classes of a graded complex on a basis, degree by degree.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.DeltaHomology
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Dimensions in one degree

For a complex on a basis with finitely many elements in each degree the number of elements of
degree `k` is the dimension of the cycles there plus that of the boundaries one degree below.  So
the alternating count of the basis in the degrees up to `m` is that of the Betti numbers, up to
the boundaries of degree `m`.

## Main definitions

* `KnotFloer.PlusCone.gradedBoundaries`, `gradedCycles`, `gradedBetti`.

## Main results

* `KnotFloer.PlusCone.natCard_homologyPiece`: a piece has `2 ^ gradedBetti` elements.
* `KnotFloer.PlusCone.sum_gradedBetti`: the alternating counts.
-/

noncomputable section

open Finsupp Module HeegaardFloer HeegaardFloer.PolynomialHomology

namespace KnotFloer.PlusCone

open SurgeryFormula

variable {B : Type*} (δ : Module.End (ZMod 2) (B →₀ ZMod 2)) (gr : B → ℤ)

/-- The combinations of basis elements of degree `k`. -/
abbrev gradedChains (k : ℤ) : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  supported (ZMod 2) (ZMod 2) {b | gr b = k}

/-- The cycles of degree `k`. -/
def gradedCycles (k : ℤ) : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  gradedChains gr k ⊓ LinearMap.ker δ

/-- The boundaries of the chains of degree `k + 1`. -/
def gradedBoundaries (k : ℤ) : Submodule (ZMod 2) (B →₀ ZMod 2) :=
  (gradedChains gr (k + 1)).map δ

/-- The dimension of the homology in degree `k`. -/
def gradedBetti (k : ℤ) : ℤ :=
  (finrank (ZMod 2) (gradedCycles δ gr k) : ℤ) - finrank (ZMod 2) (gradedBoundaries δ gr k)

variable {δ gr}

/-- A degree with finitely many basis elements has finite-dimensional chains. -/
theorem finite_gradedChains {k : ℤ} (hfin : {b | gr b = k}.Finite) :
    Module.Finite (ZMod 2) (gradedChains gr k) :=
  have := hfin.to_subtype
  Module.Finite.equiv (Finsupp.supportedEquivFinsupp _).symm

/-- The dimension of the chains of a degree is the number of basis elements. -/
theorem finrank_gradedChains {k : ℤ} (hfin : {b | gr b = k}.Finite) :
    finrank (ZMod 2) (gradedChains gr k) = {b | gr b = k}.ncard := by
  have := hfin.fintype
  rw [(Finsupp.supportedEquivFinsupp _).finrank_eq, Module.finrank_finsupp_self,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- Boundaries are cycles of their degree. -/
theorem gradedBoundaries_le (hsq : ∀ v, δ (δ v) = 0) (hd : IsHomogeneous gr gr (-1) δ) (k : ℤ) :
    gradedBoundaries δ gr k ≤ gradedCycles δ gr k := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨?_, hsq v⟩
  have h := apply_mem_supported hd hv
  rwa [add_neg_cancel_right] at h

/-- The cycles of degree `k` and the boundaries one degree below share out the chains of degree
`k`. -/
theorem finrank_cycles_add_boundaries {k : ℤ} (hfin : {b | gr b = k}.Finite) :
    finrank (ZMod 2) (gradedCycles δ gr k) + finrank (ZMod 2) (gradedBoundaries δ gr (k - 1)) =
      {b | gr b = k}.ncard := by
  have := finite_gradedChains hfin
  have h := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2)
    (V := gradedChains gr k) (δ.domRestrict (gradedChains gr k))
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, finrank_gradedChains hfin] at h
  rw [← h, gradedBoundaries, sub_add_cancel, add_comm, gradedCycles,
    (Submodule.comapSubtypeEquivOfLe (inf_le_left :
      gradedChains gr k ⊓ LinearMap.ker δ ≤ gradedChains gr k)).symm.finrank_eq,
    Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]

/-- **The alternating counts.**  With no basis elements below `L`, the alternating sum of the Betti
numbers up to `m` is that of the numbers of basis elements less the boundaries of degree `m`. -/
theorem sum_gradedBetti (hd : IsHomogeneous gr gr (-1) δ) (hfin : ∀ k, {b | gr b = k}.Finite) {L : ℤ} (hL : ∀ b, L ≤ gr b) {m : ℤ}
    (hm : L ≤ m + 1) :
    ∑ k ∈ Finset.Icc L m, (k.negOnePow : ℤ) * gradedBetti δ gr k =
      ∑ k ∈ Finset.Icc L m, (k.negOnePow : ℤ) * {b | gr b = k}.ncard -
        (m.negOnePow : ℤ) * finrank (ZMod 2) (gradedBoundaries δ gr m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j - 1 := ⟨m + 1, (add_sub_cancel_right m 1).symm⟩
  rw [sub_add_cancel] at hm
  induction j, hm using Int.leInduction with
  | base =>
    have h0 := finrank_cycles_add_boundaries (δ := δ) (hfin (L - 1))
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Finset.sum_empty]
    have hb : gradedBoundaries δ gr (L - 1) = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      have hv' : v ∈ gradedChains gr (L - 1) := by
        obtain ⟨w, hw, rfl⟩ := hv
        have h := apply_mem_supported hd hw
        rwa [show L - 1 + 1 + -1 = L - 1 by ring] at h
      refine (Submodule.mem_bot _).2 (support_eq_empty.1 (Finset.eq_empty_of_forall_notMem
        fun b hb => ?_))
      have h1 : gr b = L - 1 := hv' hb
      have := hL b
      omega
    rw [hb, finrank_bot]
    simp
  | succ j hj ih =>
    rw [show j + 1 - 1 = j by ring, show Finset.Icc L j = insert j (Finset.Icc L (j - 1)) by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih,
      ← finrank_cycles_add_boundaries (δ := δ) (hfin j), gradedBetti, Int.negOnePow_sub,
      Int.negOnePow_one]
    push_cast
    ring

variable {U : Module.End (ZMod 2) (B →₀ ZMod 2)}

/-- **A piece of the homology has `2 ^ gradedBetti` elements.** -/
theorem natCard_homologyPiece (hc : Commute U δ) (hsq : ∀ v, δ (δ v) = 0)
    (hd : IsHomogeneous gr gr (-1) δ) {k : ℤ} (hfin : {b | gr b = k}.Finite) :
    Nat.card (homologyPiece U δ gr k) = 2 ^ (gradedBetti δ gr k).toNat ∧
      0 ≤ gradedBetti δ gr k := by
  have hle := gradedBoundaries_le hsq hd k
  have := finite_gradedChains hfin
  have : Module.Finite (ZMod 2) (gradedCycles δ gr k) :=
    Submodule.finiteDimensional_of_le (inf_le_left : _ ≤ gradedChains gr k)
  have : Module.Finite (ZMod 2) (gradedBoundaries δ gr k) := Submodule.finiteDimensional_of_le hle
  let φ : gradedCycles δ gr k →+ homologyPiece U δ gr k :=
    { toFun := fun v => ⟨cycleClass hc v.1 v.2.2, cycleClass_mem_piece hc v.2.1⟩
      map_zero' := Subtype.ext ((cycleClass_eq_zero hc (v := 0) (hv := map_zero δ)).2 (zero_mem _))
      map_add' := fun v w => Subtype.ext (rfl) }
  have hsurj : Function.Surjective φ := fun ⟨c, hcm⟩ => by
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece hc hcm
    exact ⟨⟨v, hs, hv⟩, rfl⟩
  have hker : (φ.ker : Set (gradedCycles δ gr k)) =
      {v | v.1 ∈ gradedBoundaries δ gr k} := by
    ext v
    refine Iff.trans Subtype.ext_iff ((cycleClass_eq_zero hc (v := v.1) (hv := v.2.2)).trans ⟨fun h => ?_, ?_⟩)
    · obtain ⟨w, hw, hwv⟩ := exists_homogeneous_preimage hd v.2.1 (e := k + 1) (by ring) h
      exact ⟨w, hw, hwv⟩
    · rintro ⟨w, -, hwv⟩
      exact ⟨w, hwv⟩
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv,
    Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
    show Nat.card φ.ker = Nat.card (gradedBoundaries δ gr k) from Nat.card_congr
      ((Equiv.setCongr hker).trans (Submodule.comapSubtypeEquivOfLe hle).toEquiv),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := gradedBoundaries δ gr k),
    Nat.card_zmod] at hcard
  have hnum := Submodule.finrank_mono hle
  refine ⟨?_, by rw [gradedBetti]; omega⟩
  refine Nat.eq_of_mul_eq_mul_right (pow_pos two_pos (finrank (ZMod 2) (gradedBoundaries δ gr k))) ?_
  rw [← pow_add, ← hcard]
  congr 1
  rw [gradedBetti]
  omega

end KnotFloer.PlusCone
