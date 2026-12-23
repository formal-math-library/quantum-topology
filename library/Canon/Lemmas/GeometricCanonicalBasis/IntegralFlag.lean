import Canon.Lemmas.GeometricCanonicalBasis.BlockUnipotent
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Flags over a valuation ring

Let `K` be the fraction field of a valuation ring `R`. A flag of subspaces of `K^κ` has an adapted
basis that is at the same time a basis of `R^κ`, so it comes from a flag of direct summands of
`R^κ`.
-/

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {J κ R K : Type*} [CommRing R] [IsDomain R] [ValuationRing R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- Over the fraction field of a valuation ring every non-zero vector is a multiple of a vector with
integral coordinates, one of which is `1`. -/
theorem exists_eq_smul_integral [Finite κ] {v : κ → K} (hv : v ≠ 0) :
    ∃ (t : K) (w : κ → R) (a : κ), t ≠ 0 ∧ w a = 1 ∧ v = t • (algebraMap R K ∘ w) := by
  obtain ⟨a₁, ha₁⟩ := Function.ne_iff.1 hv
  have : Nonempty κ := ⟨a₁⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => ValuationRing.valuation R K (v a)
  have hva : v a ≠ 0 := fun h => ha₁ (by
    have := ha a₁
    simpa [h] using this)
  choose w hw using fun b => (ValuationRing.mem_integer_iff R K (v b / v a)).1 (by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ (ha b) zero_le)
  refine ⟨v a, w, a, hva, FaithfulSMul.algebraMap_injective R K ?_, funext fun b => ?_⟩
  · rw [hw, div_self hva, map_one]
  · rw [Pi.smul_apply, Function.comp_apply, hw, smul_eq_mul, mul_div_cancel₀ _ hva]

/-- **Iwasawa decomposition**: a flag over the fraction field of a valuation ring has an adapted
basis of vectors with integral coordinates that form a basis over the valuation ring. -/
theorem exists_integral_basis [Fintype J] [DecidableEq J] [Fintype κ] (ρ : J → ℕ)
    (b : Module.Basis J K (κ → K)) :
    ∃ b' : Module.Basis J R (κ → R),
      ∀ r, flagStep ρ (fun j => algebraMap R K ∘ b' j) r = flagStep ρ b r := by
  classical
  have key (s : Finset J) : ∃ c φ : J → κ → R,
      (∀ i ∈ s, ∀ j ∈ s, φ i ⬝ᵥ c j = if i = j then 1 else 0) ∧
      ∀ r, Submodule.span K ((fun j => algebraMap R K ∘ c j) '' {j | j ∈ s ∧ r ≤ ρ j}) =
        Submodule.span K (b '' {j | j ∈ s ∧ r ≤ ρ j}) := by
    induction s using Finset.induction_on_min_value ρ with
    | empty => exact ⟨0, 0, by simp, by simp⟩
    | insert a s ha hmin ih =>
      obtain ⟨c, φ, hφ, hspan⟩ := ih
      -- subtract the projection to the vectors that are already there and make the rest primitive
      let y (j : J) : K := (algebraMap R K ∘ φ j) ⬝ᵥ b a
      have hsum : ∑ j ∈ s, y j • (algebraMap R K ∘ c j) ∈
          Submodule.span K ((fun j => algebraMap R K ∘ c j) '' s) :=
        Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      have hs0 : Submodule.span K ((fun j => algebraMap R K ∘ c j) '' s) =
          Submodule.span K (b '' s) := by simpa using hspan 0
      have hne : b a - ∑ j ∈ s, y j • (algebraMap R K ∘ c j) ≠ 0 := fun h0 =>
        b.linearIndependent.notMem_span_image (s := (s : Set J)) (x := a) (by simpa using ha)
          (by rw [← hs0, sub_eq_zero.1 h0]; exact hsum)
      obtain ⟨t, w, a₀, ht, hw, hv⟩ := exists_eq_smul_integral (R := R) hne
      have hφw : ∀ i ∈ s, φ i ⬝ᵥ w = 0 := fun i hi => by
        refine FaithfulSMul.algebraMap_injective R K (mul_left_cancel₀ ht ?_)
        have h1 : (algebraMap R K ∘ φ i) ⬝ᵥ ∑ j ∈ s, y j • (algebraMap R K ∘ c j) = y i := by
          rw [dotProduct_sum, Finset.sum_eq_single i (fun j hj hji => ?_) fun h => absurd hi h]
          · rw [dotProduct_smul, ← RingHom.map_dotProduct, hφ i hi i hi, if_pos rfl, map_one,
              smul_eq_mul, mul_one]
          · rw [dotProduct_smul, ← RingHom.map_dotProduct, hφ i hi j hj, if_neg hji.symm, map_zero,
              smul_zero]
        rw [map_zero, mul_zero, RingHom.map_dotProduct, ← smul_eq_mul, ← dotProduct_smul, ← hv,
          dotProduct_sub, h1, sub_self]
      refine ⟨Function.update c a w,
        Function.update φ a (Pi.single a₀ 1 - ∑ j ∈ s, c j a₀ • φ j), fun i hi j hj => ?_,
        fun r => ?_⟩
      · have h1 (v : κ → R) : (Pi.single a₀ 1 - ∑ j ∈ s, c j a₀ • φ j) ⬝ᵥ v =
            v a₀ - ∑ j ∈ s, c j a₀ * (φ j ⬝ᵥ v) := by
          simp [sub_dotProduct, sum_dotProduct]
        rcases eq_or_ne i a with hia | hia
        · rcases eq_or_ne j a with hja | hja
          · rw [hia, hja, Function.update_self, Function.update_self, h1, hw, if_pos rfl,
              Finset.sum_eq_zero fun j hj => by rw [hφw j hj, mul_zero], sub_zero]
          · have hj' := Finset.mem_of_mem_insert_of_ne hj hja
            rw [hia, Function.update_self, Function.update_of_ne hja, h1, if_neg hja.symm,
              Finset.sum_eq_single j (fun l hl hlj => by rw [hφ l hl j hj', if_neg hlj, mul_zero])
                fun h => absurd hj' h, hφ j hj' j hj', if_pos rfl, mul_one, sub_self]
        · have hi' := Finset.mem_of_mem_insert_of_ne hi hia
          rcases eq_or_ne j a with hja | hja
          · rw [hja, Function.update_self, Function.update_of_ne hia, hφw i hi', if_neg hia]
          · rw [Function.update_of_ne hia, Function.update_of_ne hja,
              hφ i hi' j (Finset.mem_of_mem_insert_of_ne hj hja)]
      · have hupd {x : J} (hx : x ∈ s) : Function.update c a w x = c x :=
          Function.update_of_ne (ne_of_mem_of_not_mem hx ha) _ _
        by_cases hr : r ≤ ρ a
        · have h1 : {j | j ∈ insert a s ∧ r ≤ ρ j} = insert a (s : Set J) := by
            ext j
            simp only [Finset.mem_insert, Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_coe]
            refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
            rcases h with rfl | h
            · exact hr
            · exact hr.trans (hmin j h)
          have h2 : (fun j => algebraMap R K ∘ Function.update c a w j) '' (s : Set J) =
              (fun j => algebraMap R K ∘ c j) '' s :=
            Set.image_congr fun j hj => by rw [hupd hj]
          rw [h1, Set.image_insert_eq, Set.image_insert_eq, h2, Submodule.span_insert,
            Submodule.span_insert, hs0, Function.update_self]
          rw [hs0] at hsum
          refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
          · rw [Submodule.span_singleton_le_iff_mem, ← Submodule.smul_mem_iff _ ht, ← hv]
            exact sub_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
              (Submodule.mem_sup_right hsum)
          · rw [Submodule.span_singleton_le_iff_mem, ← sub_add_cancel (b a) _, hv]
            exact add_mem (Submodule.mem_sup_left
              (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
              (Submodule.mem_sup_right hsum)
        · have h1 : {j | j ∈ insert a s ∧ r ≤ ρ j} = {j | j ∈ s ∧ r ≤ ρ j} := by
            ext j
            simp only [Finset.mem_insert, Set.mem_ofPred_eq]
            refine ⟨fun h => ⟨h.1.resolve_left ?_, h.2⟩, fun h => ⟨.inr h.1, h.2⟩⟩
            rintro rfl
            exact hr h.2
          rw [h1, ← hspan]
          congr 1
          exact Set.image_congr fun j hj => by rw [hupd hj.1]
  obtain ⟨c, φ, hφ, hspan⟩ := key Finset.univ
  have h1 : (Matrix.of φ : Matrix J κ R) * (Matrix.of c).transpose = 1 := by
    ext i j
    rw [Matrix.mul_apply', Matrix.one_apply]
    exact hφ i (Finset.mem_univ i) j (Finset.mem_univ j)
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (b.indexEquiv (Pi.basisFun K κ))).1 h1
  let b' : Module.Basis J R (κ → R) := .ofEquivFun (Matrix.toLin'OfInv h2 h1)
  have hb' : ⇑b' = c := by
    funext j
    rw [Module.Basis.coe_ofEquivFun]
    ext a
    simp [Matrix.toLin'OfInv]
  refine ⟨b', fun r => ?_⟩
  have := hspan r
  simp only [Finset.mem_univ, true_and] at this
  rw [flagStep, flagStep, ← this, hb']

end ComparisonTheorems.GeometricCanonicalBasis
