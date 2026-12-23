/-
Orientations in normal form for a path of one-forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EqualSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CylinderFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.FieldCorners
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.MetricLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.PathsOfForms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TwoEnds

/-!
# Orientations in normal form and paths of one-forms

Orientations of the linearised equations over the cylinder over a slice may be in normal form with
respect to a one-form of length one.  If the one-form moves, they stay in normal form.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.IsNormal.exists_of_path`
-/

open scoped Manifold ContDiff
open Set Filter Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold.SliceDatum

open InstantonKnot (ImaginaryForm IsMultiple IsOperatorClass Orients corner hull subset_hull)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {N : SliceDatum I}

/-- **The linearised equations** over the cylinder at connections which tend to `B` and `C`. -/
private theorem operator_mem_hull (hN : N.term.IsRegular) (v : N.UnitForm)
    {B C : {B // N.term.IsCritical B}} {A : ℝ × N.Slice → FormSpace}
    (hA : N.bundle.cylinder.theory.IsField A)
    (hB : A ∈ N.cylinder.near (fun | .inl _ => B | .inr _ => C)) :
    (N.family Unit).operator () A ∈
      hull (N.lines (-1) (N.term.limitTerm C.2.1) (N.term.limitTerm B.2.1)) := by
  have h1 := (N.isCylindrical_family Unit).operator_mem_labelClass (v := v.atEnds) (l := ()) hA hB
  have h2 := labelClass_atEnds hN (.inl B : Label v) (.inl C)
  have h3 : (Label.atEnds (.inl B : Label v) (.inl C)) = fun k => .inl
      ((fun | .inl _ => B | .inr _ => C : ∀ k : Fin 1 ⊕ Fin 1, {B // (Sum.elim (fun _ : Fin 1 => N)
        (fun _ : Fin 1 => N) k).term.IsCritical B}) k) := by
    funext k
    rcases k with k | k <;> rfl
  rw [h3] at h2
  have h4 := h2.subset h1
  rwa [← lines_neg] at h4

/-- **Orientations in normal form** for one one-form are in normal form for all others on a path.
The signs between critical connections stay the same. -/
theorem IsNormal.exists_of_path (hN : N.term.IsRegular) {f : Icc (0 : ℝ) 1 → N.UnitForm}
    (h : Continuous fun s => (f s).product) (h' : Continuous fun s => (f s).jetStructure)
    {o : N.Signs} {σ : LabelSigns (f ⟨0, by simp⟩)} (hσ : IsNormal (f ⟨0, by simp⟩) o σ) :
    ∃ σ' : LabelSigns (f ⟨1, by simp⟩), IsNormal (f ⟨1, by simp⟩) o σ' ∧
      ∀ X Y : {B // N.term.IsCritical B},
        IsMultiple 1 (N.lines (-1) (N.term.limitTerm X.2.1) (N.term.limitTerm Y.2.1))
          (σ (.inl X) (.inl Y)) (σ' (.inl X) (.inl Y)) := by
  have hτ : LabelSigns.IsNormal σ := hσ.isNormalLine
  obtain ⟨τ, hτ, h1⟩ := hτ.exists_of_path hN h h'
  have hG (r s t : Label (f ⟨1, by simp⟩)) (a : ℝ) := isGlueing_lines (ε := -1) (by norm_num)
    (Label.isInvertible_line hN) a r s t
  choose σ' hσ' h2 using fun s t => (hτ.orients s t).exists_hull (hG s s t 0).whole
  have h3 (X Y : {B // N.term.IsCritical B}) :
      IsMultiple 1 (N.lines (-1) (N.term.limitTerm X.2.1) (N.term.limitTerm Y.2.1))
        (σ (.inl X) (.inl Y)) (σ' (.inl X) (.inl Y)) := fun p q S hS i =>
    (h2 (.inl X) (.inl Y) S hS i).trans (congrArg (1 * ·) ((h1 X Y S hS i).trans (one_mul _)))
  refine ⟨σ', ⟨hτ.of_isMultiple_one (fun r s t => .of_forall fun a => hG r s t a)
    (fun g s t T hT => Label.conjugate_mem_lines g hT) h2, hσ',
    fun B B' A hA hB p q S hS i => ?_⟩, h3⟩
  have h4 := operator_mem_hull hN (f ⟨1, by simp⟩)
    ((N.family Unit).isField_of_isInvertible (z := ((), A)) hS i) hB
  obtain ⟨m, n, S₀, hS₀, i₀⟩ := (hG (.inl B') (.inl B') (.inl B) 0).whole.exists_isInvertible
  have hS₀ : corner S₀ ∈ N.lines (-1) (N.term.limitTerm B'.2.1) (N.term.limitTerm B.2.1) := hS₀
  rw [hσ.sign_eq B B' hA hB hS i,
    (hσ.orients (.inl B') (.inl B)).eq_mul_sign (subset_hull _ hS₀) (hS ▸ h4) i₀ i,
    (hσ' (.inl B') (.inl B)).eq_mul_sign (subset_hull _ hS₀) (hS ▸ h4) i₀ i, h3 B' B S₀ hS₀ i₀,
    one_mul]

end FurtherProofs.Orbifold.SliceDatum
