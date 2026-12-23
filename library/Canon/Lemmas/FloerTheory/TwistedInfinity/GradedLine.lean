/-
Graded complexes with one line over the Laurent polynomials on which the variable acts trivially.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.LineAtOne
import Canon.Lemmas.HeegaardFloer.FoldedPlus

/-!
# The character of a line from the plus homology

The counts of a graded complex are refined to a complex over the Laurent polynomials in one variable
whose homology is the integers.  The variable acts trivially, unless `HF⁺` has no towers and is not
finitely generated.

## Main results

* `FloerAnalysis.GradedTower.IsGradedBy.levelDifferential_comp_self`: square zero from the folded
  complex.
* `FloerTheory.TwistedInfinity.HasOneLine.map_laurentUnit_eq_one`: the variable acts trivially.
-/

open scoped Matrix
open HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

/-- **The differential squares to zero** if that of the folded complex does. -/
theorem FloerAnalysis.GradedTower.IsGradedBy.levelDifferential_comp_self {R G : Type*} [CommRing R]
    [Finite G] {c : G → G → ℤ → R} {M : G → ℤ} (H : IsGradedBy c M)
    (h : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) :
    levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0 := by
  refine Finsupp.lhom_ext fun p r => eq_of_fold_eq (k := levelDegree M p - 1 - 1)
    (differential_mem H (differential_mem H (Finsupp.single_mem_supported R r rfl)))
    (Submodule.zero_mem _) ?_
  rw [LinearMap.comp_apply, mapDomain_fst_levelDifferential H, mapDomain_fst_levelDifferential H, h]
  simp

namespace FloerTheory.TwistedInfinity

variable {G : Type*} [Fintype G] {c : G → G → ℤ → ℤ} {M : G → ℤ} {D : Matrix G G (Laurent 1)}
  {χ θ : Laurent 1 →+* ℤ}

/-- **The variable acts trivially on the line** of a complex that refines a graded one, if `HF⁺` of
this is finitely generated or has towers. -/
theorem HasOneLine.map_laurentUnit_eq_one (h : HasOneLine χ D) (hD : D * D = 0)
    (hθ : θ (laurentUnit 0 : (Laurent 1)ˣ) = 1) (H : IsGradedBy c M)
    (hc : ∀ y x, θ (D y x) = ∑ᶠ n, c x y n)
    (hplus : ¬ Module.Finite ℤ (levelHomology c Flavour.plus.levels) →
      ¬ HasNoTowers (levelHomology c Flavour.plus.levels)) :
    χ (laurentUnit 0 : (Laurent 1)ˣ) = 1 := by
  classical
  have hfold (v : G →₀ ℤ) : ⇑(foldedDifferential c v) = D.map θ *ᵥ v := by
    ext y
    rw [← Finsupp.univ_sum_single v, map_sum, Finsupp.finsetSum_apply]
    simp only [foldedDifferential_single_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, hc,
      Finsupp.univ_sum_single]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  have hsq (v : G →₀ ℤ) : foldedDifferential c (foldedDifferential c v) = 0 := by
    refine DFunLike.coe_injective ?_
    rw [hfold, hfold, Matrix.mulVec_mulVec, ← Matrix.map_mul, hD]
    ext
    simp
  by_contra hχ
  refine hplus (fun hfin => h.not_isExact_map hD hθ fun v hv => ?_)
    (hasNoTowers_of_folded H (H.levelDifferential_comp_self hsq) fun v hv => ?_)
  · obtain ⟨w, hw⟩ := mem_range_folded_of_finite H hfin (v := Finsupp.equivFunOnFinite.symm v)
      (DFunLike.coe_injective ((hfold _).trans hv))
    exact ⟨w, (hfold w).symm.trans (congrArg _ hw)⟩
  · obtain ⟨w, hw⟩ := h.exists_map_eq_two_smul hD hθ hχ (v := v)
      ((hfold v).symm.trans (congrArg _ hv))
    exact ⟨Finsupp.equivFunOnFinite.symm w, DFunLike.coe_injective ((hfold _).trans hw)⟩

end FloerTheory.TwistedInfinity
