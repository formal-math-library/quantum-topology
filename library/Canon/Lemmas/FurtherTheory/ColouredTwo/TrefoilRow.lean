/-
The row of lowest degree in `a` of the coloured trefoil.
-/
import Canon.Lemmas.FurtherTheory.ColouredTwo.MultiplicationSequence
import Canon.Lemmas.FoamCategories.KRSS.TrefoilTwo

/-!
# The row of lowest degree in `a` of the trefoil in the colour two

If unreduced homology in Hochschild degree zero is finite and vanishes in odd homological
degrees, then at every internal degree and every even homological degree the reduced homology
there less that one homological degree lower is the unreduced homology less that two internal
degrees lower: reduced is unreduced with the base variable killed. For the trefoil in the colour
two this difference is one on the four classes and zero elsewhere, so at `t = -1` its row in
`a⁻⁴` is exactly `q⁴ + q⁻² + q⁻⁴ + q⁻⁸`.

## Main results

* `FurtherTheory.finrank_reduced_sub_eq`: the difference for a general complex.
* `FurtherTheory.finrank_trefoilTwo_reduced_sub`: the trefoil in the colour two.
-/

noncomputable section

namespace FurtherTheory

open Soergel Soergel.BimoduleComplex Soergel.Symmetrizer KnotsQuivers FoamCat

/-- In a four-term exact sequence `0 → A → B → C → D → 0` the alternating sum of the ranks
vanishes. -/
theorem finrank_fourTerm {K A B C D : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    [FiniteDimensional K B] [FiniteDimensional K C] {f : A →ₗ[K] B} {g : B →ₗ[K] C}
    {h : C →ₗ[K] D} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hgh : Function.Exact g h) (hh : Function.Surjective h) :
    (Module.finrank K D : ℤ) - Module.finrank K A = Module.finrank K C - Module.finrank K B := by
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  have h2 := LinearMap.finrank_range_add_finrank_ker h
  rw [LinearMap.exact_iff.mp hfg, LinearMap.finrank_range_of_inj hf] at h1
  rw [LinearMap.exact_iff.mp hgh, LinearMap.range_eq_top.mpr hh, finrank_top] at h2
  omega

/-- The symmetrizer's rank less the one two internal degrees lower is one at its first class. -/
theorem symmetrizerRank_sub (l : ℕ) (i b : ℤ) :
    (KFamily.symmetrizerRank l i b : ℤ) - KFamily.symmetrizerRank l (i - 2) b =
      if i = -((l : ℤ) * (l - 1)) ∧ b = (l : ℤ) * (l - 1) then 1 else 0 := by
  obtain ⟨m, hm⟩ : Even ((l : ℤ) * (l - 1)) := Int.even_mul_pred_self l
  simp only [KFamily.symmetrizerRank, Int.even_iff]
  split_ifs <;> omega

variable {n : ℕ} {M : BimoduleComplex ℚ n}

/-- If the unreduced homology of Hochschild degree zero is finite and lives in even homological
degrees, the reduced homology at `(a, b)` less that at `(a, b - 1)`, for `b` even, is the
unreduced homology at `(a, b)` less that at `(a - 2, b)`. -/
theorem finrank_reduced_sub_eq (hn : 0 < n) (hM : M.RightFreeUpToHtpy)
    (hfin : ∀ a b, Module.Finite ℚ (HHH M a 0 b))
    (hodd : ∀ a b, Odd b → Subsingleton (HHH M a 0 b)) (r : ℕ) (a b : ℤ) (hb : Even b) :
    (Module.finrank ℚ (ReducedBlockHomology M r a 0 b) : ℤ) -
        Module.finrank ℚ (ReducedBlockHomology M r a 0 (b - 1)) =
      Module.finrank ℚ (HHH M a 0 b) - Module.finrank ℚ (HHH M (a - 2) 0 b) := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hM
  have eH : ∀ a b, HHH M a 0 b ≃ₗ[ℚ] HHH X a 0 b := fun a b =>
    (HtpyEquiv.sim ⟨e⟩ a 0 b).some
  have eS : ∀ a b, HHH (X.shift 2 (-1)) a 0 b ≃ₗ[ℚ] HHH X (a - 2) 0 (b + 1) := fun a b =>
    (HHH.nonempty_linearEquiv_shift X 2 (-1) a 0 b _ _ rfl (sub_neg_eq_add b 1).symm).some
  rw [(reducedBlockHomologyEquiv r e a 0 b).finrank_eq,
    (reducedBlockHomologyEquiv r e a 0 (b - 1)).finrank_eq, (eH a b).finrank_eq,
    (eH (a - 2) b).finrank_eq]
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by ring⟩
  rw [add_sub_cancel_right]
  have hc : Odd c := by
    obtain ⟨m, hm⟩ := hb
    exact ⟨m - 1, by omega⟩
  obtain ⟨α, β, δ, h1, h2, h3⟩ := exists_reduced_exact hn hX r a
  have := hodd a c hc
  have := (eH a c).symm.toEquiv.subsingleton
  have := hodd (a - 2) (c + 1 + 1) (hb.add_one)
  have := ((eH (a - 2) (c + 1 + 1)).symm.toEquiv).subsingleton
  have := (eS a (c + 1)).toEquiv.subsingleton
  have hS : FiniteDimensional ℚ (HHH (X.shift 2 (-1)) a 0 c) :=
    have := hfin (a - 2) (c + 1)
    Module.Finite.equiv ((eH (a - 2) (c + 1)).trans (eS a c).symm)
  have hH : FiniteDimensional ℚ (HHH X a 0 (c + 1)) :=
    have := hfin a (c + 1)
    Module.Finite.equiv (eH a (c + 1))
  rw [← (eS a c).finrank_eq]
  refine finrank_fourTerm (f := β c) (g := δ c) (h := α (c + 1))
    ((injective_iff_map_eq_zero (β c)).mpr fun x hx => ?_) (h2 c) (h3 c) fun y => ?_
  · obtain ⟨u, rfl⟩ := (h1 c x).mp hx
    rw [Subsingleton.elim u 0, map_zero]
  · exact (h1 (c + 1) y).mp (Subsingleton.elim _ _)

/-- In the colour two and in Hochschild degree zero the trefoil has, at every even homological
degree, reduced homology less that one degree lower equal to one on the four classes and zero
elsewhere. -/
theorem finrank_trefoilTwo_reduced_sub {S : (l : ℕ) → BimoduleComplex ℚ l}
    (hS : IsSymmetrizerFamily S) (a b : ℤ) (hb : Even b) :
    (Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 a 0 b) : ℤ) -
      Module.finrank ℚ (ReducedBlockHomology (colouredComplex S 2
        (List.replicate 3 ((0 : Fin (2 - 1)), true))) 2 a 0 (b - 1)) =
      if (a, b) ∈ ({(-14, 14), (-8, 10), (-6, 8), (-2, 6)} : Finset (ℤ × ℤ)) then 1 else 0 := by
  obtain ⟨fam, hfam, hfree⟩ := exists_kFamily_isSymmetrizerFamily ℚ
  set w : List (Fin (2 - 1) × Bool) := List.replicate 3 ((0 : Fin (2 - 1)), true)
  obtain ⟨e⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hS hfam (r := 2) one_le_two
    (n := 2) one_le_two w a 0 b
  obtain ⟨e'⟩ := reducedBlockHomology_equiv_of_isSymmetrizerFamily hS hfam (r := 2) one_le_two
    (n := 2) one_le_two w a 0 (b - 1)
  rw [e.finrank_eq, e'.finrank_eq]
  have hF : (colouredComplex fam.KE 2 w).RightFreeUpToHtpy :=
    rightFreeUpToHtpy_colouredComplex (K := fam.KE) (r := 2) ((hfree 2).shift _ _) one_le_two _
  rw [finrank_reduced_sub_eq (by norm_num) hF (fun a b => (finrank_HHH_trefoilTwo fam a b).1)
    (fun a b hb => ?_) 2 a b hb, (finrank_HHH_trefoilTwo fam a b).2,
    (finrank_HHH_trefoilTwo fam (a - 2) b).2]
  · have h4 := symmetrizerRank_sub 4 (a + 2) (b - 2)
    have h3 := symmetrizerRank_sub 3 a (b - 2)
    have h3' := symmetrizerRank_sub 3 (a + 2) (b - 4)
    have h2 := symmetrizerRank_sub 2 a (b - 4)
    simp only [Nat.cast_ofNat] at h4 h3 h3' h2
    norm_num at h4 h3 h3' h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    push_cast
    rw [show (if a = -14 ∧ b = 14 ∨ a = -8 ∧ b = 10 ∨ a = -6 ∧ b = 8 ∨ a = -2 ∧ b = 6 then (1 : ℤ)
        else 0) = (if a = -14 ∧ b = 14 then 1 else 0) + (if a = -8 ∧ b = 10 then 1 else 0) +
          (if a = -6 ∧ b = 8 then 1 else 0) + (if a = -2 ∧ b = 6 then 1 else 0) by
      split_ifs <;> omega]
    have e4 : (a + 2 = -12 ∧ b - 2 = 12) ↔ (a = -14 ∧ b = 14) := by omega
    have e3 : (a = -6 ∧ b - 2 = 6) ↔ (a = -6 ∧ b = 8) := by omega
    have e3' : (a + 2 = -6 ∧ b - 4 = 6) ↔ (a = -8 ∧ b = 10) := by omega
    have e2 : (a = -2 ∧ b - 4 = 2) ↔ (a = -2 ∧ b = 6) := by omega
    simp only [e4, e3, e3', e2] at h4 h3 h3' h2
    rw [show a - 2 + 2 = a by ring]
    linarith
  · have := (finrank_HHH_trefoilTwo fam a b).1
    refine (Module.finrank_zero_iff (R := ℚ)).mp ?_
    rw [(finrank_HHH_trefoilTwo fam a b).2]
    obtain ⟨m, rfl⟩ := hb
    simp only [KFamily.symmetrizerRank, Nat.cast_ofNat]
    norm_num
    omega

end FurtherTheory

end
