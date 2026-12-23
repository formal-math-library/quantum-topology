/-
Coherent signs in normal form over the cylinder of a closed three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.LabelParity
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.LineParities

/-!
# Signs for a slice

The linearised equations over the cylinder of a closed three-orbifold have coherent signs which are
in normal form.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.AreNormalSigns.isNormal`: orientations which are given by
  signs in normal form.
* `FurtherProofs.Orbifold.SliceDatum.exists_isNormal`: these signs.
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold MeasureTheory
open FurtherProofs.InstantonKnot (BorderFunction ImaginaryForm Orients hull)
open FurtherProofs.PropertyP (FormSpace)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

variable {N : SliceDatum (𝓡 3)}

/-- Orientations at equal limits are equal. -/
private theorem sign_congr (o : N.Signs)
    {x y : ∀ k : Fin 1 ⊕ Fin 1, (Sum.elim (fun _ => N) (fun _ => N) k).CriticalClass} (h : x = y)
    {A : ℝ × N.Slice → FormSpace} (hx : A ∈ N.cylinder.withLimits x)
    (hy : A ∈ N.cylinder.withLimits y) {p q : ℕ}
    (S : N.bundle.cylinder.imaginaryForms.jets × (Fin p → ℝ) →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume × (Fin q → ℝ)) :
    (o x).sign ⟨((), A), hx⟩ S = (o y).sign ⟨((), A), hy⟩ S := by
  subst h
  rfl

/-- **Orientations which are given by signs in normal form** are in normal form. -/
theorem AreNormalSigns.isNormal {v : N.UnitForm} {d : Label v → ZMod 2}
    {σ : Label v → Label v → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (h : AreNormalSigns d σ) {o : N.Signs}
    (ho : ∀ x : ∀ j, {B // (Sum.elim (fun _ : Fin 1 => N)
        (fun _ : Fin 1 => N) j).term.IsCritical B}, ((N.cylinder.nearSigns o univ x).comap
          (continuous_subtype_val (p := fun y => N.bundle.cylinder.theory.IsField
            y.1.2))).IsGivenBy (fun _ => hull (N.lines 1 (N.term.limitTerm (x (.inl 0)).2.1)
              (N.term.limitTerm (x (.inr 0)).2.1)))
                fun _ => σ (.inl (x (.inr 0))) (.inl (x (.inl 0)))) : N.IsNormal v o σ := by
  refine ⟨h.isNormalLine (by norm_num), fun s t => ?_, fun B B' A hA hB p q S hS i => ?_⟩
  · exact (congrArg (fun D => Orients (hull D) (σ s t)) SliceDatum.lines_neg).mpr (h.orients t s)
  · refine (sign_congr o (funext (Sum.rec (fun _ => rfl) fun _ => rfl)) hA
      (N.cylinder.near_subset _ hB) S).trans ?_
    exact (ho fun | .inl _ => B | .inr _ => B').sign_eq
      (y := ⟨⟨((), A), trivial, hB⟩, (N.family Unit).isField_of_isInvertible hS i⟩) hS i

/-- **Coherent orientations in normal form** exist over the cylinder. -/
theorem exists_isNormal (hN : N.term.IsRegular) (v : N.UnitForm) {d : N.CriticalClass → ZMod 2}
    (hd : N.cylinder.HasParity (N.family Unit) fun x => d (x (.inl 0)) + d (x (.inr 0))) :
    ∃ σ o, N.IsNormal v o σ ∧ IsCoherent d o := by
  obtain ⟨e, h1, h2, h3⟩ := exists_labelDegree hN v (hasParity_limitLines hN hd)
  have h : (-1 : ℝ) * -1 = 1 := by norm_num
  obtain ⟨_, hσ⟩ := exists_isNormalLine hN v h
  obtain ⟨σ, o, -, h4, h5, h6⟩ := exists_isCoherent hσ hN h3 h2 h1
  exact ⟨σ, o, h4.isNormal h5, h6⟩

end FurtherProofs.Orbifold.SliceDatum
