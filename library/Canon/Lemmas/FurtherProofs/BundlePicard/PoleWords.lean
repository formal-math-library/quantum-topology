/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.OppositeWord
import Canon.Lemmas.FurtherProofs.BundlePicard.ScaledWords

/-!
# Words whose pole cancels

## Main results

* `HopfAlgebra.CellDatum.isRegularWord_poleWord`: **words whose simple pole cancels.**
* `HopfAlgebra.CellDatum.IsWordCharacter.eq_one_of_mem`: characters at words without pole.
-/

noncomputable section

open AlgebraicGeometry (ArcGroup)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace LaurentSeries

/-- The lowest coefficient of a product. -/
theorem coeff_mul_add {m n : ℤ} {f g : LaurentSeries ℂ} (hf : f ∈ degreeGE m)
    (hg : g ∈ degreeGE n) : (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  classical
  rw [HahnSeries.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨j, l⟩ hjl hne
    obtain ⟨-, -, h⟩ := Finset.mem_antidiagonal.1 hjl
    rcases lt_trichotomy j m with h1 | h1 | h1
    · rw [hf _ h1, zero_mul]
    · exact (hne (Prod.ext h1 (by simp only at h ⊢; omega))).elim
    · rw [hg _ (by simp only at h ⊢; omega), mul_zero]
  · intro h
    by_contra h1
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul h1, right_ne_zero_of_mul h1, rfl⟩)

variable {A : Type} [CommRing A] [Algebra ℂ A] {e : A →ₐ[ℂ] LaurentSeries ℂ}

/-- The coefficients of the expansions of multiples. -/
theorem coeff_algHom_smul (c : ℂ) (a : A) (n : ℤ) :
    (e (c • a)).coeff n = c * (e a).coeff n := by
  rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← AlgHom.commutes (ofPowerSeriesAlgHom ℂ ℂ) c,
    PowerSeries.algebraMap_eq]
  refine (congrArg (fun f => (f * e a).coeff n) (HahnSeries.ofPowerSeries_C c)).trans ?_
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

/-- The expansions of multiples have the same poles. -/
theorem algHom_smul_mem_degreeGE (c : ℂ) {a : A} {n : ℤ} (h : e a ∈ degreeGE n) :
    e (c • a) ∈ degreeGE n := fun m hm => by
  rw [coeff_algHom_smul, h m hm, mul_zero]

end LaurentSeries

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {A S : Type} [CommRing A] [Algebra ℂ A]
  {ε : S → A →ₐ[ℂ] LaurentSeries ℂ} {φ : List (ι × A) → ℂˣ}

/-- The leading coefficients of a dual pair are inverse to each other. -/
theorem IsDualPair.coeff_mul_coeff {s : S} {p z : A} (h : IsDualPair ε s p z) :
    (ε s p).coeff (-1) * (ε s z).coeff 1 = 1 := by
  rw [← coeff_mul_add h.pole_mem h.zero_mem, neg_add_cancel, h.coeff_mul]

/-- Functions with inverse leading coefficients are a dual pair. -/
theorem isDualPair_of_coeff {s : S} {p z : A} (hp : ε s p ∈ degreeGE (-1))
    (hz : ε s z ∈ degreeGE 1) (h : (ε s p).coeff (-1) * (ε s z).coeff 1 = 1)
    (h' : ∀ s', s' ≠ s → ε s' p ∈ degreeGE 0 ∧ ε s' z ∈ degreeGE 0) : IsDualPair ε s p z :=
  ⟨hp, hz, by rw [← neg_add_cancel (1 : ℤ), coeff_mul_add hp hz, h], h'⟩

/-- Words whose letters have no pole at a point have no pole there. -/
theorem pointsMap_word_mem_range {e : A →ₐ[ℂ] LaurentSeries ℂ} {w : List (ι × A)}
    (h : ∀ q ∈ w, e q.2 ∈ degreeGE 0) :
    pointsMap ℂ H e (D.word w) ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range := by
  rw [map_word]
  refine D.word_mem_range fun q hq => ?_
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact HahnSeries.le_orderTop_iff_forall.2 fun m hm => h q' hq' m (WithTop.coe_lt_coe.1 hm)

/-- A character is `1` at the words whose letters have no pole. -/
theorem IsWordCharacter.eq_one_of_mem (hφ : D.IsWordCharacter ε φ) {w : List (ι × A)}
    (h : ∀ q ∈ w, ∀ s, ε s q.2 ∈ degreeGE 0) : φ w = 1 := hφ.eq_one_of_scale fun s => by
  rw [map_word, List.map_map]
  refine D.word_mem_range fun q hq => ?_
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact le_orderTop_expand (ε s) _ (h q' hq' s)

/-- Words of three letters have no pole if the simple pole of the outer ones cancels. -/
theorem pointsMap_word_mem_range_of_pole {e : A →ₐ[ℂ] LaurentSeries ℂ} {i : ι} {a b c : A} {v : ℂ}
    (hv : v ≠ 0) (ha : e a ∈ degreeGE (-1)) (hb : e b ∈ degreeGE 1)
    (hab : 1 + (e a * e b).coeff 0 = v) (hc : e (c + v⁻¹ • a) ∈ degreeGE 0) :
    pointsMap ℂ H e (D.word [(i, a), (D.opp i, b), (i, c)]) ∈
      (ArcGroup.toLoopGroup ℂ H ℂ).range := by
  have hx (i : ι) {f : LaurentSeries ℂ} (hf : f ∈ degreeGE 0) :
      D.x i f ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range := by
    obtain ⟨f, rfl⟩ := mem_degreeGE_zero_iff.1 hf
    exact ⟨D.x i f, D.map_x _ i f⟩
  obtain ⟨f, hf⟩ := mem_degreeGE_zero_iff.1 (by simpa using mul_mem_degreeGE ha hb)
  have hfv : PowerSeries.constantCoeff (1 + f) = v := by
    rw [map_add, map_one, ← hab, ← hf]
    congr 1
    exact ((PowerSeries.coeff_coe f 0).trans (by simp)).symm
  obtain ⟨u, hu⟩ : IsUnit (1 + f) := PowerSeries.isUnit_iff_constantCoeff.2 (hfv ▸ hv.isUnit)
  have hu' : ofPowerSeriesAlgHom ℂ ℂ u = 1 + e a * e b := by rw [hu, map_add, map_one, hf]
  have hne : 1 + e a * e b ≠ 0 := hu' ▸ (u.isUnit.map _).ne_zero
  have hinv : (1 + e a * e b)⁻¹ = ofPowerSeriesAlgHom ℂ ℂ ↑u⁻¹ := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← hu', ← map_mul, Units.mul_inv, map_one]
  have h1 : pointsMap ℂ H e (D.word [(i, a), (D.opp i, b), (i, c)]) =
      D.x i (e a) * D.x (D.opp i) (e b) * D.x i (e c) := by
    simp [word, map_x, mul_assoc]
  rw [h1, D.x_swap i _ _ hne, mul_assoc, ← D.x_add]
  refine mul_mem (mul_mem (hx _ ?_) ?_) (hx _ ?_)
  · rw [div_eq_mul_inv]
    exact degreeGE_anti (by norm_num)
      (mul_mem_degreeGE hb (mem_degreeGE_zero_iff.2 ⟨_, hinv.symm⟩))
  · refine ⟨D.cotor i u, ?_⟩
    rw [ArcGroup.toLoopGroup, map_cotor]
    exact congrArg (D.cotor i) (Units.ext hu')
  · have h2 : PowerSeries.constantCoeff (↑u⁻¹ - PowerSeries.C v⁻¹ : PowerSeries ℂ) = 0 := by
      have h3 := congrArg PowerSeries.constantCoeff u.mul_inv
      rw [map_mul, hu, hfv, map_one] at h3
      rw [map_sub, PowerSeries.constantCoeff_C, sub_eq_zero]
      exact eq_inv_of_mul_eq_one_right h3
    obtain ⟨g, hg⟩ := PowerSeries.X_dvd_iff.2 h2
    have h3 : (1 + e a * e b)⁻¹ - algebraMap ℂ (LaurentSeries ℂ) v⁻¹ =
        HahnSeries.single 1 1 * ofPowerSeriesAlgHom ℂ ℂ g := by
      rw [hinv, ← AlgHom.commutes (ofPowerSeriesAlgHom ℂ ℂ) v⁻¹, PowerSeries.algebraMap_eq,
        ← map_sub, hg, map_mul]
      exact congrArg (· * _) HahnSeries.ofPowerSeries_X
    have h4 : e a / (1 + e a * e b) + e c = e (c + v⁻¹ • a) +
        e a * ((1 + e a * e b)⁻¹ - algebraMap ℂ (LaurentSeries ℂ) v⁻¹) := by
      rw [map_add, Algebra.smul_def, map_mul, AlgHom.commutes]
      ring
    rw [h4, h3]
    have h5 := mul_mem_degreeGE ha
      (mul_mem_degreeGE (single_mem_degreeGE 1 1) (mem_degreeGE_zero_iff.2 ⟨g, rfl⟩))
    exact add_mem hc (by simpa using h5)

/-- **Words whose simple pole cancels** have no pole. -/
theorem isRegularWord_poleWord {s : S} {p z : A} (h : IsDualPair ε s p z) (i : ι) {α β : ℂ}
    (hαβ : 1 + α * β ≠ 0) : D.IsRegularWord ε (D.poleWord i p z α β) := fun s' => by
  by_cases hs : s' = s
  · subst hs
    have hp := algHom_smul_mem_degreeGE α h.pole_mem
    have hz := algHom_smul_mem_degreeGE β h.zero_mem
    refine pointsMap_word_mem_range_of_pole hαβ hp hz ?_ ?_
    · rw [← neg_add_cancel (1 : ℤ), coeff_mul_add hp hz, coeff_algHom_smul, coeff_algHom_smul,
        mul_mul_mul_comm, h.coeff_mul_coeff, mul_one]
    · rw [neg_smul, smul_smul, inv_mul_eq_div, neg_add_cancel, map_zero]
      exact zero_mem _
  · have h1 := h.mem_of_ne s' hs
    refine pointsMap_word_mem_range fun q hq => ?_
    simp only [poleWord, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain rfl | rfl | rfl := hq
    exacts [algHom_smul_mem_degreeGE _ h1.1, algHom_smul_mem_degreeGE _ h1.2,
      algHom_smul_mem_degreeGE _ h1.1]

end HopfAlgebra.CellDatum
