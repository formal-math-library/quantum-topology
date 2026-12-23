/-
Positive forms on cell modules from Hilbert representations of the affine Temperley-Lieb category.
-/
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.CellForm
import Canon.Lemmas.FurtherNotions.AffineHilbertRep.Invariant

/-!
# Positive forms on cell modules from representations of the affine category

Let `V` have lowest weight `k ≥ 1`, the rotation of `[k]` acting as `z ^ 2`. Then the invariant form
on the cell modules `W_{2k,z}` is positive semidefinite: on the classes of shaded diagrams, which
span, it is the inner product of the images of a unit vector in the space at `[k]`.

## Main results

* `FurtherNotions.AffineHilbertRep.HasInvariant.carriesPositiveCellForm`.
* `FurtherNotions.AffineHilbertRep.HasInvariant.exists_carriesPositiveCellForm`: the same for the
  scalar of the rotation.
-/

universe u

open scoped InnerProductSpace
open AnnularTL AnnularTL.CellModule

namespace FurtherNotions

open CellForm

variable {δ : ℝ} {k : ℕ+} {z : ℂˣ}

/-- The cell modules of the invariant of a representation carry a positive semidefinite invariant
form. -/
theorem AffineHilbertRep.HasInvariant.carriesPositiveCellForm {V : AffineHilbertRep.{u} δ}
    (hi : V.HasInvariant (.rotation k ((z : ℂ) ^ 2))) : CarriesPositiveCellForm (2 * k) z δ := by
  have := hi.2.1
  have ht : 0 < (ShadedObj.marked k).size := Nat.mul_pos Nat.two_pos k.pos
  have hz : ‖(z : ℂ)‖ = 1 := by
    have h := norm_rotation_scalar hi.2.2
    rwa [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h
  obtain ⟨ξ, hξ⟩ := exists_norm_eq_one (E := V.space (.marked k))
  obtain ⟨e, he⟩ := exists_coefficient z ht
  obtain ⟨B, hB, hval⟩ := exists_cellForm δ ht hz e
  have hR : ∀ R : ShadedDiagram (.marked k) (.marked k), e (value z R.1) = ⟪ξ, V.map R ξ⟫_ℂ := by
    intro R
    by_cases h : R.1.throughCount = (ShadedObj.marked k).size
    · obtain ⟨j, rfl⟩ := exists_eq_turn R h
      rw [map_turn_apply hi.2.2 (pow_ne_zero 2 z.ne_zero), inner_smul_right,
        inner_self_eq_norm_sq_to_K, hξ]
      show e (value z (Diagram.shiftInner (2 * j) _)) = _
      rw [value_shiftInner_zpow ht, map_smul, he]
      simp [zpow_mul]
    · rw [V.map_eq_zero_of_throughCount_ne (x := .marked k) hi.1 R h, value, dif_neg h]
      simp
  have hS : ∀ {y} (D E : ShadedDiagram (.marked k) y),
      B y.size (value z D.1) (value z E.1) = ⟪V.map D ξ, V.map E ξ⟫_ℂ := by
    intro y D E
    have h := congr($(V.map_comp ⟨E.1.adjoint, E.2.adjoint⟩ D) ξ)
    simp only [ContinuousLinearMap.comp_apply, smul_apply] at h
    rw [hval, act_value, map_smul, hR ⟨E.1.adjoint.comp D.1, E.2.adjoint.comp D.2⟩, smul_eq_mul,
      ← inner_smul_right, ← h, ← V.inner_map E, inner_conj_symm]
  suffices h : CarriesPositiveCellForm (ShadedObj.marked k).size z δ from h
  refine ⟨B, hB, fun n v => ?_, ?_⟩
  · obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
    · obtain ⟨y, hy⟩ : ∃ y : ShadedObj, 2 * m = y.size := by
        rcases m with _ | m
        exacts [⟨.empty false, rfl⟩, ⟨.marked ⟨m + 1, m.succ_pos⟩, rfl⟩]
      revert v
      rw [hy]
      intro v
      have h := span_value_shaded z k y
      rw [← Finsupp.range_linearCombination, LinearMap.range_eq_top] at h
      obtain ⟨f, rfl⟩ := h v
      have key : ∀ f g, B y.size (Finsupp.linearCombination ℂ (fun D => value z D.1) f)
          (Finsupp.linearCombination ℂ (fun D => value z D.1) g) =
          ⟪Finsupp.linearCombination ℂ (fun D : ShadedDiagram (.marked k) y => V.map D ξ) f,
            Finsupp.linearCombination ℂ (fun D => V.map D ξ) g⟫_ℂ := fun f g => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add f f' hf hf' => simp [inner_add_left, hf, hf']
        | single D a =>
          induction g using Finsupp.induction_linear with
          | zero => simp
          | add g g' hg hg' => simp only [map_add, inner_add_right, hg, hg']
          | single E b => simp [inner_smul_left, inner_smul_right, hS]
      rw [key]
      exact ⟨inner_self_nonneg (𝕜 := ℂ), inner_self_im (𝕜 := ℂ) _⟩
    · have : IsEmpty (CellDiagram (ShadedObj.marked k).size (2 * m + 1)) := ⟨fun D => by
        obtain ⟨i, hi⟩ := even_add_of_diagram D.diagram
        have h : 2 * (k : ℕ) + (2 * m + 1) = i + i := hi
        omega⟩
      have h := span_value z (ShadedObj.marked k).size (2 * m + 1)
      rw [Set.range_eq_empty, Submodule.span_empty] at h
      rw [(Submodule.mem_bot ℂ).1 (h.ge (Submodule.mem_top (x := v)))]
      simp
  · rw [hval, Diagram.adjoint_id, act_id, Module.End.one_apply, he, map_one]

/-- The scalar of the rotation has a square root at which the cell modules carry a positive
semidefinite invariant form. -/
theorem AffineHilbertRep.HasInvariant.exists_carriesPositiveCellForm {V : AffineHilbertRep.{u} δ}
    {ω : ℂ} (hi : V.HasInvariant (.rotation k ω)) :
    ∃ z : ℂˣ, (z : ℂ) ^ 2 = ω ∧ CarriesPositiveCellForm (2 * k) z δ := by
  have := hi.2.1
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq ω two_pos
  have hz : z ≠ 0 := fun h => rotation_scalar_ne_zero hi.2.2 (by rw [h, zero_pow two_ne_zero])
  exact ⟨Units.mk0 z hz, rfl, hi.carriesPositiveCellForm (z := Units.mk0 z hz)⟩

end FurtherNotions
