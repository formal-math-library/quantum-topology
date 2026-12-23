/-
The Weyl characters of the minuscule weights and of the highest short root.
-/
import Canon.Lemmas.FurtherProofs.LevelVacua.SmallWeights
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.OrbitSums

/-!
# The characters of the small representations

Let `C` be the Cartan datum of a simple Lie algebra.  The Weyl character of a minuscule weight is
the sum of its conjugates (`QuantumGroup.CartanDatum.IsSimple.coeff_weylCharacter_minuscule`).  The
Weyl character of the highest short root is the sum of the short roots and of as many zeros as there
are short simple roots
(`QuantumGroup.CartanDatum.IsSimple.coeff_weylCharacter_highestShortRoot`).

Both are computations with Weyl's formula `A_ρ χ_x = A_(x + ρ)`: the product of `A_ρ` with the sum
of the weights `ν` is the sum of the `A_(ρ + ν)`, and `ρ + ν` lies on a wall unless `ν` is dominant
or the negative of a simple root.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

omit [DecidableEq I] in
/-- The Weyl character is determined by the product with the alternant of `ρ`. -/
private theorem weylCharacter_eq_sum (hC : C.IsFiniteType) {S : Finset (I → ℤ)}
    (hS : ∀ i, ∀ y ∈ S, C.simpleReflection i y ∈ S) {x : I → ℤ} {m : ℤ}
    (h : ∑ y ∈ S, C.weylAlternant (C.rho + y) + m • C.weylAlternant C.rho =
      C.weylAlternant (x + C.rho)) (μ : I → ℤ) :
    (C.weylCharacter x).coeff μ = (if μ ∈ S then 1 else 0) + if μ = 0 then m else 0 := by
  have h1 := C.weylCharacter_eq_of_weylAlternant_mul_eq (x := x) hC.weylAlternant_rho_ne_zero
    (χ := ∑ y ∈ S, AddMonoidAlgebra.single y (1 : ℤ) + AddMonoidAlgebra.single 0 m) (by
      have h2 : AddMonoidAlgebra.single (0 : I → ℤ) m =
          m • (1 : AddMonoidAlgebra ℤ (I → ℤ)) := by
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [mul_add, hC.weylAlternant_mul_sum_single hS, h2, mul_smul_comm, mul_one, h])
  rw [h1]
  simp [Finsupp.single_apply, AddMonoidAlgebra.coeff_add, eq_comm]

open Classical in
/-- **The character of a minuscule weight.** -/
theorem IsSimple.coeff_weylCharacter_minuscule (hC : C.IsSimple) {i : I}
    (hi : C.corootPairing C.highestShortRoot (Pi.single i 1) = 1) (μ : I → ℤ) :
    (C.weylCharacter (Pi.single i 1)).coeff μ =
      if ∃ w ∈ C.weylGroup, μ = w (Pi.single i 1) then 1 else 0 := by
  have := hC.1.finite_weylGroup
  have := Fintype.ofFinite C.weylGroup
  have hdom : C.IsDominant (Pi.single i 1) := fun j => by
    rw [Pi.single_apply]
    split_ifs <;> simp
  let S : Finset (I → ℤ) :=
    Finset.univ.image fun w : C.weylGroup => (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (Pi.single i 1)
  have hmem (ν : I → ℤ) : ν ∈ S ↔ ∃ w ∈ C.weylGroup, ν = w (Pi.single i 1) := by
    simp [S, eq_comm]
  rw [weylCharacter_eq_sum hC.1 (S := S) (m := 0), ite_self, add_zero]
  · exact if_congr (hmem μ) rfl rfl
  · intro j y hy
    obtain ⟨w, hw, rfl⟩ := (hmem y).1 hy
    exact (hmem _).2 ⟨C.simpleReflectionEquiv j * w, mul_mem (C.simpleReflectionEquiv_mem j) hw,
      (C.simpleReflectionEquiv_apply j _).symm⟩
  · rw [zero_smul, add_zero, Finset.sum_eq_single (Pi.single i 1), add_comm]
    · intro y hy hne
      obtain ⟨w, hw, rfl⟩ := (hmem y).1 hy
      have hnd : ¬C.IsDominant (w (Pi.single i 1)) := fun h =>
        hne (hC.1.apply_eq_of_isDominant hw hdom h)
      obtain ⟨j, hj⟩ := not_forall.1 hnd
      have h := hC.corootPairing_apply_le_highestShortRoot hdom hw
        (neg_mem_roots (C.single_mem_roots j))
      rw [C.corootPairing_neg_of_mem_roots (C.single_mem_roots j), corootPairing_single_left,
        hi] at h
      refine C.weylAlternant_eq_zero_of_apply_eq_zero (i := j) ?_
      rw [Pi.add_apply, show C.rho j = 1 from rfl]
      omega
    · exact fun h => absurd ((hmem _).2 ⟨1, one_mem _, rfl⟩) h

omit [DecidableEq I] in
/-- The highest short root is the only short root whose weight is dominant. -/
theorem IsSimple.eq_highestShortRoot (hC : C.IsSimple) {β : I → ℤ} (hβ : β ∈ C.shortRoots)
    (hdom : C.IsDominant (C.toWeight β)) : β = C.highestShortRoot := by
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have h1 := C.rootNorm_add (C.highestShortRoot - β) β
  have h2 := C.form_nonneg (sub_nonneg.2 (hφ.2 hβ)) hdom
  rw [sub_add_cancel, le_antisymm (hφ.1.2 _ hβ.1) (hβ.2 _ hφ.1.1)] at h1
  have h3 := hC.1.rootNorm_nonneg (C.highestShortRoot - β)
  exact (sub_eq_zero.1 (hC.1.eq_zero_of_rootNorm_eq_zero (by omega))).symm

open Classical in
/-- **The character of the highest short root.** -/
theorem IsSimple.coeff_weylCharacter_highestShortRoot (hC : C.IsSimple) (μ : I → ℤ) :
    (C.weylCharacter (C.toWeight C.highestShortRoot)).coeff μ =
      if μ = 0 then ((Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card : ℤ)
      else if ∃ β ∈ C.shortRoots, μ = C.toWeight β then 1 else 0 := by
  have hφ := hC.1.isGreatest_highestShortRoot hC.2.1
  have hfin : C.shortRoots.Finite := hC.1.finite_roots.subset fun β hβ => hβ.1
  have hinj := hC.1.toWeight_injective
  let S : Finset (I → ℤ) := hfin.toFinset.image C.toWeight
  have hmem (ν : I → ℤ) : ν ∈ S ↔ ∃ β ∈ C.shortRoots, ν = C.toWeight β := by
    simp [S, eq_comm]
  rw [weylCharacter_eq_sum hC.1 (S := S)
    (m := (Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).card)]
  · have h0 : (0 : I → ℤ) ∉ S := fun h => by
      obtain ⟨β, hβ, h⟩ := (hmem 0).1 h
      exact ne_zero_of_mem_roots hβ.1 (hinj (h.symm.trans C.toWeight_zero.symm))
    by_cases hμ : μ = 0
    · rw [hμ, if_neg h0, if_pos rfl, if_pos rfl, zero_add]
    · rw [if_neg hμ, if_neg hμ, add_zero]
      exact if_congr (hmem μ) rfl rfl
  · intro j y hy
    obtain ⟨β, hβ, rfl⟩ := (hmem y).1 hy
    exact (hmem _).2 ⟨_, C.rootReflection_mem_shortRoots j hβ, (C.toWeight_rootReflection j β).symm⟩
  · -- the short roots that contribute: the highest one and the negatives of the simple ones
    have hinj' : Function.Injective fun i : I => -(Pi.single i 1 : I → ℤ) := fun i j h =>
      (Pi.basisFun ℤ I).injective (by simpa using h)
    rw [Finset.sum_image fun _ _ _ _ h => hinj h, ← Finset.sum_subset (s₁ := insert
      C.highestShortRoot ((Finset.univ.filter fun i => Pi.single i 1 ∈ C.shortRoots).image
        fun i => -(Pi.single i 1 : I → ℤ))), Finset.sum_insert,
      Finset.sum_image fun _ _ _ _ h => hinj' h]
    · have h1 (i : I) : C.weylAlternant (C.rho + C.toWeight (-Pi.single i 1)) =
          -C.weylAlternant C.rho := by
        rw [toWeight_neg, toWeight_single, ← sub_eq_add_neg, ← simpleReflection_rho,
          weylAlternant_simpleReflection_apply]
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const, add_comm C.rho, smul_neg,
        natCast_zsmul, neg_add_cancel_right]
    · intro h
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      have h1 := hC.1.highestShortRoot_pos C hC.2.1 i
      rw [← hi] at h1
      simp at h1
    · intro β hβ
      rw [hfin.mem_toFinset]
      rcases Finset.mem_insert.1 hβ with rfl | hβ
      · exact hφ.1
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hβ
        exact neg_mem_shortRoots.2 (Finset.mem_filter.1 hi).2
    · intro β hβ hβ'
      rw [hfin.mem_toFinset] at hβ
      rw [Finset.mem_insert, Finset.mem_image, not_or] at hβ'
      obtain ⟨i, hi⟩ := not_forall.1 fun h => hβ'.1 (hC.eq_highestShortRoot hβ h)
      have h1 := neg_one_le_corootPairing_toWeight hC.1 hβ (C.single_mem_roots i) fun h =>
        hβ'.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i,
          neg_mem_shortRoots.1 (h ▸ hβ)⟩, h.symm⟩
      rw [corootPairing_single_left] at h1
      refine C.weylAlternant_eq_zero_of_apply_eq_zero (i := i) ?_
      rw [Pi.add_apply, show C.rho i = 1 from rfl]
      omega

end QuantumGroup.CartanDatum
