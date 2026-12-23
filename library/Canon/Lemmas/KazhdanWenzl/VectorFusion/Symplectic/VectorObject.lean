/-
The relations of the vector object for the symplectic quantum groups of all ranks.
-/
import Canon.KazhdanWenzl.AssociatedFusionCategory.QuantumGroup
import Canon.Lemmas.KazhdanWenzl.VectorFusion.SimpleDatum
import Canon.Lemmas.FurtherNotions.MathlibLinks.ReductiveRootDatum
import Canon.Lemmas.Tilting.TypeC.VectorRankOne

/-!
# The vector object of the symplectic quantum groups

* `TubaWenzl.exists_crossingData_vector`: in the category of the quantum group of `𝔰𝔭_{2n}` at a
  root of unity the vector representation satisfies the Kauffman relations with `r = -q ^ (2n + 1)`.
-/

open CategoryTheory MonoidalCategory QuantumGroup Tilting

/-- The Cartan datum of a simple Lie algebra is determined by the Cartan matrix. -/
theorem QuantumGroup.CartanDatum.IsSimple.eq_of_cartan_eq {I : Type*} [Fintype I]
    {C C' : CartanDatum I} (hC : C.IsSimple) (hC' : C'.IsSimple) (h : C'.cartan = C.cartan) :
    C' = C := by
  have key : ∀ {E : CartanDatum I}, E.IsSimple → E.IsNormalized := fun {E} hE S hS hT => by
    obtain ⟨j, hj⟩ := hE.2.2
    exact ⟨j, hE.2.1.2 S hS (fun i hi j hj => (E.cartan_nonpos i j
      (ne_of_mem_of_not_mem hi hj)).lt_or_eq.resolve_left (hT i hi j hj)) ▸ Finset.mem_univ j, hj⟩
  exact FurtherNotions.QuantumGroup.CartanDatum.IsNormalized.eq_of_cartan_eq (key hC) (key hC') h

namespace TubaWenzl

open ClassicalSeries FurtherTheory.ClassicalRMatrix

/-- In rank at least two the Cartan datum of type `C` is normalised. -/
theorem isSimple_cartanDatum_C {n : ℕ} (hn : 2 ≤ n) :
    (ClassicalSeries.C.cartanDatum n).IsSimple :=
  ⟨CartanDatum.FiniteTypes.isFiniteType_typeC n,
    isIndecomposable_cartanDatum (by decide) (one_le_two.trans hn) (by simp),
    ⟨0, by change 0 < n; omega⟩, if_neg (by simp only; omega)⟩

/-- The square length of the highest weight of the vector representation of `𝔰𝔭_{2n}`, times the
determinant of the Cartan matrix. -/
theorem scaledWeightForm_vector {n : ℕ} (hn : 1 ≤ n) {D : CartanDatum (Fin n)} (hD : D.IsSimple)
    (hcartan : D.cartan = (CartanMatrix.C n).transpose) :
    n = 1 ∧ D.scaledWeightForm (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1) = 1 ∧ D.index = 2 ∨
      2 ≤ n ∧ D.scaledWeightForm (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1) = D.index := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · obtain rfl : D = CartanDatum.typeA 1 := (CartanDatum.isSimple_typeA le_rfl).eq_of_cartan_eq hD
      (hcartan.trans (by decide))
    have h1 : (CartanDatum.typeA 1).scaledWeightForm (Pi.single 0 1) (Pi.single 0 1) = 1 := by
      decide
    exact Or.inl ⟨rfl, h1, CartanDatum.index_typeA_one⟩
  · obtain rfl : D = ClassicalSeries.C.cartanDatum n :=
      (isSimple_cartanDatum_C h2).eq_of_cartan_eq hD hcartan
    have hdim : ClassicalSeries.C.dim n = 2 * n := rfl
    have hlt : 2 * n - 1 < ClassicalSeries.C.dim n := by omega
    have h1 := scaledWeightForm_of_ne_A (S := ClassicalSeries.C) (by decide) hn ⟨2 * n - 1, hlt⟩
      ⟨2 * n - 1, hlt⟩
    rw [TypeCVector.coordinate_last hn (by simp only; omega), if_pos rfl,
      if_neg (by simp only [Fin.ext_iff, Fin.val_rev]; omega)] at h1
    exact Or.inr ⟨h2, h1.trans (mul_one _)⟩

/-- **The vector object.** In the category of the quantum group of `𝔰𝔭_{2n}` at a root of unity the
vector representation is its own dual and satisfies the Kauffman relations. -/
theorem exists_crossingData_vector {n : ℕ} (hn : 1 ≤ n) {D : CartanDatum (Fin n)}
    (hD : D.IsSimple) (hcartan : D.cartan = (CartanMatrix.C n).transpose) {s : ℂˣ}
    (hx : Pi.single ⟨0, hn⟩ 1 ∈ D.alcove (orderOf ((s ^ D.index) ^ 2)))
    [hB : BraidedCategory (quantumGroupCategory D (s ^ D.index))]
    {θ : 𝟭 (quantumGroupCategory D (s ^ D.index)) ≅ 𝟭 (quantumGroupCategory D (s ^ D.index))}
    (hθ : quantumGroupCategory.IsRMatrixRibbon D s θ) {q : ℂ}
    (hq : q = (s ^ D.scaledWeightForm (Pi.single ⟨0, hn⟩ 1) (Pi.single ⟨0, hn⟩ 1) : ℂˣ))
    (hq2 : q ^ 2 - 1 ≠ 0) :
    ∃ V : quantumGroupCategory D (s ^ D.index),
      quantumGroupCategory.HasHighestWeight D (s ^ D.index) (Pi.single ⟨0, hn⟩ 1) V ∧
      ∃ _ : ExactPairing V V, KazhdanWenzl.SelfDual.CrossingData V q (-q⁻¹)
        (-q ^ (2 * n + 1))⁻¹ (1 + (-q ^ (2 * n + 1) - (-q ^ (2 * n + 1))⁻¹) / (q - q⁻¹)) := by
  rcases scaledWeightForm_vector hn hD hcartan with ⟨rfl, h1, -⟩ | ⟨h2, h1⟩
  · rw [h1, zpow_one] at hq
    subst hq
    obtain rfl : D = CartanDatum.typeA 1 := (CartanDatum.isSimple_typeA le_rfl).eq_of_cartan_eq hD
      (hcartan.trans (by decide))
    have hv : (Pi.single 0 1 : Fin 1 → ℤ) = CartanDatum.typeAWeight 1 (Pi.single 0 1) := by decide
    have h := quantumGroupCategory.exists_crossingData_typeA_one s hq2 (hv ▸ hx) hθ
    rw [← hv] at h
    exact h
  · rw [h1] at hq
    subst hq
    have hS := isSimple_cartanDatum_C h2
    obtain rfl : D = ClassicalSeries.C.cartanDatum n := hS.eq_of_cartan_eq hD hcartan
    exact @quantumGroupCategory.exists_crossingData_typeC n s hn hS hq2 hx hB θ hθ

end TubaWenzl
