import Canon.Lemmas.LowDimensionalTopology.MoveBound.Packing.Cusp
import Canon.Lemmas.Hyperbolic.ParabolicPair
import Canon.Lemmas.Links3.Hyperbolic.NormalisedCusp

/-!
# Groups normalised at a cusp

The proof that counts elements of a discrete group at a cusp uses a notion of a normalised group in
terms of matrices.  It asks for the translation by one, but not for the one by `τ`, and it
constrains the upper right entry only of the matrices `(1 b; 0 1)`, not of their negatives.  Every
group with a normalised cusp is normalised in this sense.  A group that contains `-1`, such as the
preimage of a group of Möbius transformations, has a normalised cusp exactly when it is normalised
in this sense and contains the translation by `τ`.  Neither condition can be left out, as two
examples show.

## Main results

In the namespace `Published3.Links.NormalisedCusp`:

* `hasNormalisedCusp_iff`: the relation of the two notions for groups that contain `-1`.
* `isNormalised_of_hasNormalisedCusp`: one implication holds for all groups.
* `isNormalised_modularGroup`, `exists_isNormalised_not_hasNormalisedCusp`: the two examples.
-/

open LowDimensionalTopology.CuspPacking Hyperbolic Hyperbolic.Jorgensen Matrix
open Published3.Hyperbolic (HasNormalisedCusp hasNormalisedCusp_iff_entries)
open scoped MatrixGroups

namespace Published3.Links.NormalisedCusp

variable {Γ : Subgroup SL(2, ℂ)} {τ : ℂ}

/-- The elements of the lattice `ℤ + ℤ τ`. -/
theorem mem_lattice_iff {z : ℂ} :
    z ∈ AddSubgroup.closure {1, τ} ↔ ∃ m k : ℤ, z = m + k * τ := by
  simp [AddSubgroup.mem_closure_pair, eq_comm]

/-- The translation by one belongs to a group up to sign exactly when one of the matrices
`(s 1; 0 s)` with `s = 1` or `s = -1` does. -/
theorem exists_jordanBlock_mem_iff : (∃ (s : ℂ) (hs : s ^ 2 = 1), jordanBlock s hs ∈ Γ) ↔
    translationMatrix 1 ∈ Γ ∨ -translationMatrix 1 ∈ Γ := by
  have h1 : jordanBlock (-1) (by norm_num) = (-translationMatrix 1)⁻¹ := by
    rw [inv_neg, translationMatrix_inv]
    ext i j
    fin_cases i <;> fin_cases j
    exacts [rfl, (neg_neg (1 : ℂ)).symm, neg_zero.symm, rfl]
  refine ⟨fun ⟨s, hs, hJ⟩ => ?_, ?_⟩
  · rcases eq_or_eq_neg_of_sq_eq_sq s 1 (hs.trans (one_pow 2).symm) with rfl | rfl
    · exact .inl hJ
    · exact .inr (inv_mem_iff.1 (h1 ▸ hJ))
  · rintro (h | h)
    · exact ⟨1, one_pow 2, h⟩
    · exact ⟨-1, by norm_num, h1 ▸ inv_mem h⟩

/-- A group with a normalised cusp is normalised in the sense of the proof. -/
theorem isNormalised_of_hasNormalisedCusp (h : HasNormalisedCusp Γ τ) : IsNormalised Γ τ := by
  obtain ⟨h1, h2, -, h3⟩ := hasNormalisedCusp_iff_entries.1 h
  exact ⟨h1, exists_jordanBlock_mem_iff.2 h2, fun g hg h0 => (h3 g hg h0).1.imp And.left And.left,
    fun g hg h0 _ => mem_lattice_iff.1 (h3 g hg h0).2⟩

/-- **Normalised groups.**  A group that contains `-1` has a normalised cusp if and only if it is
normalised in the sense of the proof and contains the translation by `τ`. -/
theorem hasNormalisedCusp_iff (hneg : -1 ∈ Γ) :
    HasNormalisedCusp Γ τ ↔ IsNormalised Γ τ ∧ translationMatrix τ ∈ Γ := by
  have hn {g : SL(2, ℂ)} (hg : g ∈ Γ) : -g ∈ Γ := neg_one_mul g ▸ Γ.mul_mem hneg hg
  refine ⟨fun h => ⟨isNormalised_of_hasNormalisedCusp h, ?_⟩, fun ⟨h, hτ⟩ =>
    hasNormalisedCusp_iff_entries.2 ⟨h.im_ne, exists_jordanBlock_mem_iff.1 h.translation_mem,
      .inl hτ, fun g hg h0 => ?_⟩⟩
  · exact (hasNormalisedCusp_iff_entries.1 h).2.2.1.elim id fun h' =>
      neg_neg (translationMatrix τ) ▸ hn h'
  have hdet := det_eq g
  rcases h.diag g hg h0 with h1 | h1
  · exact ⟨.inl ⟨h1, by simpa [h0, h1] using hdet⟩, mem_lattice_iff.2 (h.lattice g hg h0 h1)⟩
  · refine ⟨.inr ⟨h1, ?_⟩, neg_mem_iff.1 (mem_lattice_iff.2 (h.lattice (-g) (hn hg) ?_ ?_))⟩
    · simpa [h0, h1, neg_eq_iff_eq_neg] using hdet
    · simp [h0]
    · simp [h1]

/-- The modular group `SL(2, ℤ)`, which contains `-1`, is normalised in the sense of the proof for
every `τ` that is not real, but it contains no translation by such a number. -/
theorem isNormalised_modularGroup (hτ : τ.im ≠ 0) :
    IsNormalised (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range τ ∧
      ¬ HasNormalisedCusp (SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)).range τ := by
  refine ⟨⟨hτ, exists_jordanBlock_mem_iff.2 (.inl ⟨⟨!![1, 1; 0, 1], by simp⟩, ?_⟩), ?_, ?_⟩,
    fun h => hτ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j
    exacts [Int.cast_one, Int.cast_one, Int.cast_zero, Int.cast_one]
  · rintro _ ⟨A, rfl⟩ h0
    have hdet := A.det_coe
    rw [det_fin_two, Int.cast_eq_zero.1 h0, mul_zero, sub_zero] at hdet
    exact (Int.eq_one_or_neg_one_of_mul_eq_one hdet).imp (fun h => (congrArg Int.cast h).trans
      Int.cast_one) fun h => (congrArg Int.cast h).trans (by simp)
  · rintro _ ⟨A, rfl⟩ - -
    exact ⟨A 0 1, 0, by simp⟩
  · rcases (hasNormalisedCusp_iff_entries.1 h).2.2.1 with ⟨A, hA⟩ | ⟨A, hA⟩
    · exact (congrArg (fun g : SL(2, ℂ) => (g 0 1).im) hA).symm.trans (Complex.intCast_im (A 0 1))
    · exact neg_eq_zero.1 ((congrArg (fun g : SL(2, ℂ) => (g 0 1).im) hA).symm.trans
        (Complex.intCast_im (A 0 1)))

/-- The group generated by the translation by one and by `-(1 i; 0 1)` is normalised for `2 i` in
the sense of the proof and contains the translation by `2 i`, but it acts at infinity by
translations outside of the lattice. -/
theorem exists_isNormalised_not_hasNormalisedCusp : ∃ (Γ : Subgroup SL(2, ℂ)) (τ : ℂ),
    IsNormalised Γ τ ∧ translationMatrix τ ∈ Γ ∧ ¬ HasNormalisedCusp Γ τ := by
  obtain ⟨M, hM⟩ : ∃ M : ℤ → ℤ → SL(2, ℂ), ∀ m k, (M m k : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(-1) ^ k, (-1) ^ k * (m + k * Complex.I); 0, (-1) ^ k] :=
    ⟨fun m k => ⟨_, by simp [← mul_zpow]⟩, fun _ _ => rfl⟩
  let f : Multiplicative (ℤ × ℤ) →* SL(2, ℂ) :=
    MonoidHom.mk' (fun x => M x.toAdd.1 x.toAdd.2) fun x y => Subtype.ext <| by
      rw [Matrix.SpecialLinearGroup.coe_mul, hM, hM, hM]
      simp [zpow_add₀]
      ring
  refine ⟨f.range, 2 * Complex.I, ⟨by simp, ⟨1, one_pow 2, .ofAdd (1, 0), ?_⟩, ?_, ?_⟩,
    ⟨.ofAdd (0, 2), Subtype.ext ((hM 0 2).trans (by simp [translationMatrix]))⟩, fun h => ?_⟩
  · exact Subtype.ext ((hM 1 0).trans (by simp [jordanBlock]))
  · rintro _ ⟨x, rfl⟩ -
    change M _ _ 0 0 = 1 ∨ M _ _ 0 0 = -1
    rw [hM]
    exact x.toAdd.2.even_or_odd.imp Even.neg_one_zpow Odd.neg_one_zpow
  · rintro _ ⟨x, rfl⟩ -
    change M _ _ 0 0 = 1 → ∃ m k : ℤ, M _ _ 0 1 = _
    rw [hM]
    intro h1
    obtain ⟨k, hk⟩ | ho := x.toAdd.2.even_or_odd
    · refine ⟨x.toAdd.1, k, ?_⟩
      simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h1 ⊢
      rw [h1, hk]
      push_cast
      ring
    · exact absurd (h1.symm.trans ho.neg_one_zpow) (by norm_num)
  · obtain ⟨-, h2⟩ := (hasNormalisedCusp_iff_entries.1 h).2.2.2 (M 0 1) ⟨.ofAdd (0, 1), rfl⟩
      (by simp [hM])
    obtain ⟨m, k, hmk⟩ := mem_lattice_iff.1 h2
    have h3 := congrArg Complex.im hmk
    have h4 : ((k * 2 : ℤ) : ℝ) = (-1 : ℤ) := by simpa [hM] using h3.symm
    rw [Int.cast_inj] at h4
    omega

end Published3.Links.NormalisedCusp
