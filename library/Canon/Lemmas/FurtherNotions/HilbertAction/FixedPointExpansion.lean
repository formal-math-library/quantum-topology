/-
The localisation theorem for the Hilbert schemes of the plane.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.LineForms
import Canon.Lemmas.FurtherNotions.HilbertAction.PointFunctions
import Canon.FurtherNotions.HilbertAction.Correspondence

/-!
# The localisation theorem

The classes of the skyscraper sheaves at the fixed points are a basis of the equivariant K-theory,
and the coefficients of the class of a sheaf are its values under the functions of the fixed points.

## Main results

* `Supplements.HilbertKTheory.IsAdditive.eq_sum_skyscraper`: the values of additive functions.
* `Supplements.HilbertKTheory.linearIndependent_fixedPointClass`: linear independence.
* `Supplements.HilbertKTheory.lof_sheafClass_forms`: the classes of the tautological bundles.
-/

noncomputable section

open CategoryTheory

namespace Supplements.HilbertKTheory

open Functions Site YoungDiagram FurtherNotions.HilbertAction

variable {s : Finset ℕ} {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {q t : K}
  {e : (Site s ⥤ ModuleCat.{0} ℂ) → V} {F : Site s ⥤ ModuleCat.{0} ℂ}

open scoped Classical in
/-- The value of an additive function in terms of those at the skyscraper sheaves. -/
theorem IsAdditive.eq_sum_skyscraper (hqt : AlgebraicIndependent ℚ ![q, t])
    {χ : FixedFlag s → (Site s ⥤ ModuleCat.{0} ℂ) → K} (hχ : ∀ c, IsAdditive q t (χ c))
    (hχ' : ∀ c c', χ c c'.skyscraper = if c = c' then 1 else 0) (he : IsAdditive q t e)
    (hF : IsCoherent F) [Fintype (FixedFlag s)] : e F = ∑ c, χ c F • e c.skyscraper := by
  obtain ⟨φ, hφ⟩ := he.exists_linearMap
  choose ψ hψ using fun c => (hχ c).exists_linearMap
  have h : φ = ∑ c, (ψ c).smulRight (e c.skyscraper) := by
    refine LinearMap.ext_on (span_sheafClass_skyscraper (fun w hw => Prod.ext_iff.2
      (FurtherTheory.eq_zero_of_zpow_mul_zpow_eq_one hqt hw)) (hqt.ne_zero 0) (hqt.ne_zero 1)) ?_
    rintro _ ⟨c, rfl⟩
    rw [hφ _ c.isCoherent_skyscraper, LinearMap.sum_apply, Finset.sum_eq_single c]
    · rw [LinearMap.smulRight_apply, hψ c _ c.isCoherent_skyscraper, hχ', if_pos rfl, one_smul]
    · intro c' _ h
      rw [LinearMap.smulRight_apply, hψ c' _ c.isCoherent_skyscraper, hχ', if_neg h, zero_smul]
    · simp
  rw [← hφ F hF, h, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by rw [LinearMap.smulRight_apply, hψ c F hF]

variable {d : ℕ}

omit [CharZero K] in
/-- The class of a fixed point in the sum over the Hilbert schemes. -/
theorem lof_skyscraper (ν : ofCard d) : DirectSum.lof K ℕ (fun d => KTheory q t {d}) d
    (sheafClass q t (diagramFlag ν).skyscraper) = fixedPointClass q t ν.1 := by
  obtain ⟨ν, hν⟩ := ν
  obtain rfl := mem_ofCard.1 hν
  rfl

/-- The classes of the fixed points are linearly independent. -/
theorem linearIndependent_fixedPointClass (hqt : AlgebraicIndependent ℚ ![q, t]) :
    LinearIndependent K (fixedPointClass q t) := by
  classical
  refine fun v v' hv => Finsupp.ext fun ν => ?_
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {ν.card}
  let ν' : ofCard ν.card := ⟨ν, mem_ofCard.2 rfl⟩
  obtain ⟨ψ, hψ⟩ := (hχ (diagramFlag ν')).1.exists_linearMap
  let Ψ := ψ ∘ₗ DirectSum.component K ℕ (fun d => KTheory q t {d}) ν.card
  have h (μ : YoungDiagram) : Ψ (fixedPointClass q t μ) = if μ = ν then 1 else 0 := by
    rw [LinearMap.comp_apply]
    by_cases hμ : μ.card = ν.card
    · rw [← lof_skyscraper ⟨μ, mem_ofCard.2 hμ⟩, DirectSum.component.lof_self,
        hψ _ (FixedFlag.isCoherent_skyscraper _), (hχ _).2.2, bijective_diagramFlag.1.eq_iff]
      simp [ν', eq_comm]
    · rw [← lof_skyscraper ⟨μ, mem_ofCard.2 rfl⟩, DirectSum.component.of, dif_neg hμ, map_zero,
        if_neg fun h => hμ (congrArg YoungDiagram.card h)]
  have h1 (v : YoungDiagram →₀ K) :
      Ψ (Finsupp.linearCombination K (fixedPointClass q t) v) = v ν := by
    rw [Finsupp.apply_linearCombination]
    simp +contextual [Finsupp.linearCombination_apply, h, Finsupp.sum, eq_comm]
  rw [← h1 v, ← h1 v', hv]

omit [CharZero K] in
theorem sum_degree (B : Finset (ℕ × ℕ)) :
    ∑ b : B, q ^ (degree b).1 * t ^ (degree b).2 = ∑ b ∈ B, q ^ b.2 * t ^ b.1 := by
  rw [Finset.univ_eq_attach, Finset.sum_attach B fun b => q ^ (degree b).1 * t ^ (degree b).2]
  exact Finset.sum_congr rfl fun b _ => by simp [degree]

omit [CharZero K] in
theorem mem_frames {c : FixedFlag s} {ν : YoungDiagram} (h : ν ∈ c.1) : ν.cells ∈ c.frames :=
  Finset.mem_image_of_mem _ h

/-- The classes of the products of the structure sheaf with tautological bundles. -/
theorem lof_sheafClass_forms (hqt : AlgebraicIndependent ℚ ![q, t]) (d k : ℕ) :
    DirectSum.lof K ℕ (fun d => KTheory q t {d}) d
      (sheafClass q t ((forms d)^[k] (structureSheaf {d}))) =
    ∑ ν : ofCard d, ((∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k * (tangentClass q t ν.1)⁻¹) •
      fixedPointClass q t ν.1 := by
  have := Fintype.ofFinite (FixedFlag {d})
  obtain ⟨χ, hχ⟩ := exists_pointFunctions hqt {d}
  have hO := isCoherent_structureSheaf {d}
  have hd := Finset.mem_singleton_self d
  have h (ν : ofCard d) : χ (diagramFlag ν) ((forms d)^[k] (structureSheaf {d})) =
      (∑ b ∈ ν.1.cells, q ^ b.2 * t ^ b.1) ^ k * (tangentClass q t ν.1)⁻¹ := by
    rw [(hχ _).1.eq_iterate_forms (hχ _).2.1 hO hd ⟨_, mem_frames (Finset.mem_singleton_self ν.1)⟩
      (mem_ofCard.1 ν.2) k, sum_degree, smul_eq_mul, eq_structureSheaf_singleton hqt ν
      (hχ _).1 (hχ _).2.2]
  rw [(isAdditive_sheafClass {d}).eq_sum_skyscraper hqt (fun c => (hχ c).1) (fun c => (hχ c).2.2)
    (hO.iterate_forms hd k), map_sum, ← (Equiv.ofBijective _ bijective_diagramFlag).sum_comp]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Equiv.ofBijective_apply, map_smul, lof_skyscraper, h]

end Supplements.HilbertKTheory

end
