/-
Lemmas only: grid homology over the rationals vanishes where it does over the integers.
-/
import Canon.Grid.Homology
import Canon.Grid.SignAssignment
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Grid homology with rational coefficients

A rational chain has an integral multiple, and the differential commutes with the inclusion of
integral chains in rational ones.  So if a group of integral grid homology vanishes, every rational
cycle of that bidegree is a boundary (`Grid.Diagram.subsingleton_gridHomology_rat`).
-/

namespace Grid.Diagram

variable {n : ℕ} (G : Diagram n)

/-- The inclusion of integral chains in rational ones commutes with the differential. -/
theorem mapRange_gridBoundary_intCast (S : SignAssignment n) (Z : Finset (Fin n))
    (w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ) :
    (G.gridBoundary ℤ S.sign Z w).mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero =
      G.gridBoundary ℚ S.sign Z (w.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero) := by
  classical
  rw [gridBoundary, gridBoundary, if_pos (show IsSignFunction ℤ S.sign from Or.inr ⟨S, rfl⟩),
    if_pos (show IsSignFunction ℚ S.sign from Or.inr ⟨S, rfl⟩)]
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, Finsupp.mapRange_add (by simp), hf, hg, Finsupp.mapRange_add (by simp), map_add]
  | single x a =>
    simp only [Finsupp.mapRange_single, blockedBoundary, Finsupp.linearCombination_single,
      Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
    ext y
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, apply_ite]

/-- **If integral grid homology vanishes in a bidegree, so does rational grid homology.** -/
theorem subsingleton_gridHomology_rat (S : SignAssignment n) (Z : Finset (Fin n)) (d : ℤ)
    (s : G.Component → ℚ) (h : Subsingleton (G.gridHomology ℤ S.sign Z d s)) :
    Subsingleton (G.gridHomology ℚ S.sign Z d s) := by
  classical
  let ι := fun w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ =>
    w.mapRange (fun a : ℤ => (a : ℚ)) Int.cast_zero
  have hι : Function.Injective ι := Finsupp.mapRange_injective _ _ Int.cast_injective
  rw [gridHomology, Submodule.Quotient.subsingleton_iff, Submodule.eq_top_iff'] at h ⊢
  rintro ⟨v, hv, hvA⟩
  obtain ⟨⟨N, hN⟩, hint⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ) v.support
    fun x => v x
  choose! f hf using hint
  let w : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ ℤ :=
    Finsupp.onFinset v.support (fun x => if x ∈ v.support then f x else 0) fun x hx => by
      by_contra hne
      exact hx (if_neg hne)
  have hN0 : (N : ℚ) ≠ 0 := Int.cast_ne_zero.2 (nonZeroDivisors.ne_zero hN)
  have hw : ι w = (N : ℚ) • v := by
    ext x
    by_cases hx : x ∈ v.support
    · simpa [ι, w, hx, zsmul_eq_mul, Finsupp.mem_support_iff.1 hx] using hf x hx
    · simp [ι, w, Finsupp.notMem_support_iff.1 hx]
  have hker : G.gridBoundary ℤ S.sign Z w = 0 := hι (by
    show (G.gridBoundary ℤ S.sign Z w).mapRange _ _ = (0 : _ →₀ ℤ).mapRange _ _
    rw [G.mapRange_gridBoundary_intCast S Z w, Finsupp.mapRange_zero]
    show G.gridBoundary ℚ S.sign Z (ι w) = 0
    rw [hw, map_smul, LinearMap.mem_ker.1 hv, smul_zero])
  have hwA : w ∈ G.gradedPiece ℤ Z d s := by
    refine (Finsupp.mem_supported' ℤ w).2 fun x hx => ?_
    have h0 := (Finsupp.mem_supported' ℚ v).1 hvA x hx
    simp [w, h0]
  obtain ⟨u, hu, he⟩ := h ⟨w, LinearMap.mem_ker.2 hker, hwA⟩
  refine ⟨(N : ℚ)⁻¹ • ι u, Submodule.smul_mem _ _ ((Finsupp.mem_supported' ℚ (ι u)).2 fun x hx => ?_), ?_⟩
  · simp [ι, (Finsupp.mem_supported' ℤ u).1 hu x hx]
  · show G.gridBoundary ℚ S.sign Z ((N : ℚ)⁻¹ • ι u) = v
    rw [map_smul, ← G.mapRange_gridBoundary_intCast S Z u, he]
    show (N : ℚ)⁻¹ • ι w = v
    rw [hw, smul_smul, inv_mul_cancel₀ hN0, one_smul]

end Grid.Diagram
