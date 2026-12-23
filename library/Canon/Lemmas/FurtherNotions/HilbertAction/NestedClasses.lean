/-
The classes of the direct images from the nested Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.DirectImageAdditive
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedPointExpansion
import Canon.Lemmas.FurtherNotions.HilbertAction.SkyscraperImages

/-!
# The classes of the direct images

## Main results

* `Supplements.HilbertKTheory.lof_sum_directImage_eq_sum`: the classes of the direct images of
  coherent sheaves.
* `Supplements.HilbertKTheory.lof_sum_directImage`: those of the products of the structure sheaf
  with tautological bundles.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site YoungDiagram FurtherNotions.HilbertAction

variable {K : Type*} [Field K] {q t : K}

theorem exists_sdiff_eq_singleton {ν μ : YoungDiagram} (h : μ ∈ ν.upperCovers) :
    ∃ b, μ.cells \ ν.cells = {b} := by
  obtain ⟨h, h'⟩ := mem_upperCovers.1 h
  refine Finset.card_eq_one.1 ?_
  rw [Finset.card_sdiff_of_subset (cells_subset_iff.2 h)]
  exact Nat.sub_eq_of_eq_add (h'.trans (Nat.add_comm _ _))

open scoped Classical in
/-- The class of the direct images of a coherent sheaf in terms of its values under the functions of
the fixed points. -/
theorem lof_sum_directImage_eq_sum [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t]) {d : ℕ}
    {χ : FixedFlag {d, d + 1} → (Site {d, d + 1} ⥤ ModuleCat.{0} ℂ) → K}
    (hχ : ∀ c, IsAdditive q t (χ c)) (hχ' : ∀ c c', χ c c'.skyscraper = if c = c' then 1 else 0)
    {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F) :
    DirectSum.lof K ℕ (fun d => KTheory q t {d}) (d + 1)
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) =
    ∑ ν : ofCard d, ∑ μ : ν.1.upperCovers, χ (coverFlag ⟨ν, μ⟩) F • fixedPointClass q t μ.1 := by
  have := Fintype.ofFinite (FixedFlag {d, d + 1})
  rw [(isAdditive_directImage (n := d)).eq_sum_skyscraper hqt hχ hχ' hF, map_sum,
    ← (Equiv.ofBijective _ bijective_coverFlag).sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [Equiv.ofBijective_apply, map_smul, sum_directImage_skyscraper, lof_skyscraper]

/-- The classes of the direct images of the products of the structure sheaf with tautological
bundles. -/
theorem lof_sum_directImage [CharZero K] (hqt : AlgebraicIndependent ℚ ![q, t]) {d k n n' : ℕ}
    {F : Site {d, d + 1} ⥤ ModuleCat.{0} ℂ} (hF : IsCoherent F)
    (i : (lineForms d)^[n'] F ≅ (lineForms d)^[n] ((forms d)^[k] (structureSheaf {d, d + 1}))) :
    DirectSum.lof K ℕ (fun d => KTheory q t {d}) (d + 1)
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • sheafClass q t (directImage i F)) =
    ∑ ν : ofCard d, ∑ μ : ν.1.upperCovers, ((∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k *
      (∑ b ∈ μ.1.cells \ ν.1.cells, (q ^ b.2 * t ^ b.1) ^ ((n : ℤ) - n')) *
        (nestedTangentClass q t ν.1 μ.1)⁻¹) • fixedPointClass q t μ.1 := by
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {d, d + 1}
  have hO := isCoherent_structureSheaf {d, d + 1}
  have hd : d ∈ ({d, d + 1} : Finset ℕ) := by simp
  have hd' : d + 1 ∈ ({d, d + 1} : Finset ℕ) := by simp
  have h (p : (ν : ofCard d) × ν.1.upperCovers) : χ (coverFlag p) F =
      (∑ b ∈ p.1.1.cells, q ^ b.2 * t ^ b.1) ^ k *
      (∑ b ∈ p.2.1.cells \ p.1.1.cells, (q ^ b.2 * t ^ b.1) ^ ((n : ℤ) - n')) *
        (nestedTangentClass q t p.1.1 p.2.1)⁻¹ := by
    obtain ⟨b, hb⟩ := exists_sdiff_eq_singleton p.2.2
    let B : (coverFlag p).frames := ⟨_, mem_frames (mem_coverFlag.2 (.inl rfl))⟩
    let C : (coverFlag p).frames := ⟨_, mem_frames (mem_coverFlag.2 (.inr rfl))⟩
    have hB : B.1.card = d := mem_ofCard.1 p.1.2
    have hC : C.1.card = d + 1 := (mem_upperCovers.1 p.2.2).2.trans (by rw [mem_ofCard.1 p.1.2])
    obtain ⟨L, -, -, hL⟩ := exists_lineFrame hB hC
    have hw : L.weight = degree b := by
      have h1 : ∑ c ∈ p.2.1.cells, degree c = degree b + ∑ c ∈ p.1.1.cells, degree c := by
        rw [← Finset.sum_sdiff (cells_subset_iff.2 (mem_upperCovers.1 p.2.2).1), hb,
          Finset.sum_singleton]
      rw [hL, Finset.sum_coe_sort C.1 degree, Finset.sum_coe_sort B.1 degree]
      exact sub_eq_of_eq_add h1
    have hχF := (hχ (coverFlag p)).2.1 _ _ (hF.iterate_lineForms hd hd' n')
      ((hO.iterate_forms hd k).iterate_lineForms hd hd' n) (IsoOver.ofIso i _)
    rw [(hχ _).1.eq_iterate_lineForms (hχ _).2.1 hF hd hd' L,
      (hχ _).1.eq_iterate_lineForms (hχ _).2.1 (hO.iterate_forms hd k) hd hd' L,
      (hχ _).1.eq_iterate_forms (hχ _).2.1 hO hd B hB, sum_degree, hw, eq_structureSheaf_pair
      hqt p (hχ _).1 (hχ _).2.2] at hχF
    have hb0 : q ^ b.2 * t ^ b.1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (hqt.ne_zero 0)) (pow_ne_zero _ (hqt.ne_zero 1))
    rw [hb, Finset.sum_singleton, zpow_sub₀ hb0]
    have hdeg : q ^ (degree b).1 * t ^ (degree b).2 = q ^ b.2 * t ^ b.1 := by simp [degree]
    rw [hdeg] at hχF
    simp only [smul_eq_mul] at hχF
    rw [zpow_natCast, zpow_natCast, ← mul_right_inj' (pow_ne_zero n' hb0), hχF]
    show _ * ((∑ b ∈ p.1.1.cells, q ^ b.2 * t ^ b.1) ^ k * _) = _
    have hn := pow_ne_zero n' hb0
    generalize (q ^ b.2 * t ^ b.1) ^ n' = x at hn
    field_simp
  rw [lof_sum_directImage_eq_sum hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2) hF]
  exact Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => by rw [h]

end Supplements.HilbertKTheory

end
