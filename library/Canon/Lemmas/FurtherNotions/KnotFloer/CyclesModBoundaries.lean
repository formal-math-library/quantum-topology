/-
The homology of complexes with a basis of homogeneous generators.
-/
import Canon.Grid.Homology
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Cycles modulo boundaries on a set of generators

For an endomorphism of the free module on a set and two subsets `S`, `B` of it, the cycles on `S`
modulo the boundaries of the chains on `B`.

## Main results

* `FurtherNotions.KnotFloer.linearCombination_finsum_single_apply`: the coefficients of a sum.
* `FurtherNotions.KnotFloer.subsingleton_cyclesModBoundaries`: it is zero if all cycles are boundaries.
* `FurtherNotions.KnotFloer.nonempty_cyclesModBoundaries_equiv`: it is free on `S` when all chains on
  `S` and on `B` are cycles.
* `FurtherNotions.KnotFloer.cyclesModBoundaries_cancel`: a pair of generators joined by a unit cancels.
-/

namespace FurtherNotions.KnotFloer

variable {R G : Type*} [CommRing R] {d : (G →₀ R) →ₗ[R] (G →₀ R)} {S B : Set G}

/-- The coefficients of the linear map that sends each element of a finite set to a sum over it. -/
theorem linearCombination_finsum_single_apply [Finite G] (c : G → G → R)
    (x y : G) : Finsupp.linearCombination R (fun x => ∑ᶠ y, Finsupp.single y (c x y))
      (Finsupp.single x 1) y = c x y := by
  classical
  have := Fintype.ofFinite G
  rw [Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single y (fun y' _ hy' => Finsupp.single_eq_of_ne (Ne.symm hy'))
      fun h => absurd (Finset.mem_univ _) h, Finsupp.single_eq_same]

/-- When every cycle is a boundary there is no homology. -/
theorem subsingleton_cyclesModBoundaries
    (h : ∀ c ∈ Finsupp.supported R R S, d c = 0 → ∃ b ∈ Finsupp.supported R R B, d b = c) :
    Subsingleton (Grid.cyclesModBoundaries d (Finsupp.supported R R S) (Finsupp.supported R R B)) :=
  Submodule.Quotient.subsingleton_iff.2 (Submodule.comap_subtype_eq_top.2 fun c hc => by
    obtain ⟨b, hb, hbc⟩ := h c hc.2 hc.1
    exact ⟨b, hb, hbc⟩)

/-- When the chains of both sets are cycles the homology is free. -/
theorem nonempty_cyclesModBoundaries_equiv (hS : ∀ x ∈ S, d (Finsupp.single x 1) = 0)
    (hB : ∀ x ∈ B, d (Finsupp.single x 1) = 0) :
    Nonempty (Grid.cyclesModBoundaries d (Finsupp.supported R R S) (Finsupp.supported R R B) ≃ₗ[R]
      (S →₀ R)) := by
  have h : ∀ {T : Set G}, (∀ x ∈ T, d (Finsupp.single x 1) = 0) →
      Finsupp.supported R R T ≤ LinearMap.ker d := fun hT => by
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact hT x hx
  exact ⟨Submodule.quotEquivOfEqBot _ (by rw [(LinearMap.le_ker_iff_map (f := d)).1 (h hB),
    Submodule.comap_bot, Submodule.ker_subtype]) ≪≫ₗ
      LinearEquiv.ofEq _ _ (inf_eq_right.2 (h hS)) ≪≫ₗ Finsupp.supportedEquivFinsupp S⟩

/-- **A cancelling pair.**  On three generators where `d` joins the second to the third by a unit,
with gradings `M` and `A`, the first alone is left. -/
theorem cyclesModBoundaries_cancel {g : Fin 3 → G} (hg : Function.Bijective g) {u : R}
    (hu : u * u = 1)
    (hd : ∀ i, d (Finsupp.single (g i) 1) = if i = 1 then Finsupp.single (g 2) u else 0)
    {M A : G → ℤ} (hM : ∀ i, M (g i) = ![0, -1, -2] i) (hA : ∀ i, A (g i) = ![0, -1, -1] i) :
    Nonempty (Grid.cyclesModBoundaries d (Finsupp.supported R R {x | M x = 0 ∧ A x = 0})
        (Finsupp.supported R R {x | M x = 0 + 1 ∧ A x = 0}) ≃ₗ[R] R) ∧
      ∀ m s, ¬ (m = 0 ∧ s = 0) →
        Subsingleton (Grid.cyclesModBoundaries d (Finsupp.supported R R {x | M x = m ∧ A x = s})
          (Finsupp.supported R R {x | M x = m + 1 ∧ A x = s})) := by
  have hinj : ∀ i j, g i = g j ↔ i = j := fun i j => hg.1.eq_iff
  have hd' : ∀ i (r : R), d (Finsupp.single (g i) r) =
      if i = 1 then Finsupp.single (g 2) (r * u) else 0 := fun i r => by
    rw [← mul_one r, ← Finsupp.smul_single', map_smul, hd, mul_one]
    split_ifs
    exacts [Finsupp.smul_single' _ _ _, smul_zero _]
  constructor
  · have hS : {x | M x = 0 ∧ A x = 0} = {g 0} := by
      ext x
      obtain ⟨j, rfl⟩ := hg.2 x
      fin_cases j <;> simp [hM, hA, hinj]
    have hB : {x | M x = 0 + 1 ∧ A x = 0} = ∅ := by
      ext x
      obtain ⟨j, rfl⟩ := hg.2 x
      fin_cases j <;> simp [hM, hA]
    rw [hS, hB]
    obtain ⟨e⟩ := nonempty_cyclesModBoundaries_equiv (d := d) (S := {g 0}) (B := ∅)
      (by simp [hd]) (by simp)
    exact ⟨e ≪≫ₗ Finsupp.uniqueLinearEquiv R R ⟨g 0, rfl⟩⟩
  · refine fun m s hms => subsingleton_cyclesModBoundaries fun c hc hdc => ?_
    have hsupp : ∀ i, c (g i) ≠ 0 → ![0, -1, -2] i = m ∧ ![0, -1, -1] i = s := fun i hi => by
      obtain ⟨h1, h2⟩ := hc (Finsupp.mem_support_iff.2 hi)
      exact ⟨(hM i).symm.trans h1, (hA i).symm.trans h2⟩
    have h0 : c (g 0) = 0 := by
      by_contra h
      exact hms ⟨(hsupp 0 h).1.symm, (hsupp 0 h).2.symm⟩
    have hc' : c = Finsupp.single (g 1) (c (g 1)) + Finsupp.single (g 2) (c (g 2)) :=
      Finsupp.ext fun y => by
        obtain ⟨j, rfl⟩ := hg.2 y
        fin_cases j <;> simp [hinj, h0]
    have h1 : c (g 1) = 0 := by
      have h : d c (g 2) = 0 := DFunLike.congr_fun hdc (g 2)
      rw [hc', map_add, hd', hd', if_pos rfl, if_neg (by decide), add_zero,
        Finsupp.single_eq_same] at h
      rw [← mul_one (c (g 1)), ← hu, ← mul_assoc, h, zero_mul]
    refine ⟨Finsupp.single (g 1) (u * c (g 2)), ?_, ?_⟩
    · by_cases h2 : c (g 2) = 0
      · simp [h2]
      · obtain ⟨h3, h4⟩ := hsupp 2 h2
        refine Finsupp.single_mem_supported R _ ⟨(hM 1).trans ?_, (hA 1).trans h4⟩
        rw [← h3]
        simp
    · rw [hd', if_pos rfl]
      conv_rhs => rw [hc', h1, Finsupp.single_zero, zero_add]
      rw [mul_right_comm, hu, one_mul]

end FurtherNotions.KnotFloer
