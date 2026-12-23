/-
Automorphisms of a slice act on the limits at an end.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.CarriedHessian
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Bordism
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.CylinderAction
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.OrbitCounts
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.LimitAction

/-!
# Automorphisms of a slice act on the limits at an end

The limits of the linearised equations at an end are critical connections or complex linear
operators.  An automorphism of the bundle of a slice which commutes with its term acts on both
kinds, and it carries the operators over the cylinder along.

## Main definition

* `FurtherProofs.Orbifold.SliceDatum.NormalSigns.IsAction D h a b g`: it acts on the limits by `g`
  and keeps their degrees and their signs.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsFreeSymmetry.exists_isAction`: **the action on the
  limits**.
-/

open scoped Quaternion
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm IsMultiple carried corner_carried endSigns
  isInvertible_carried isMultiple_carried_endSigns_of_neg)

noncomputable section

namespace FurtherProofs.Orbifold

namespace SliceDatum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

variable {N : SliceDatum I} {u : N.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {c : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- The automorphism `u` acts on the limits by `g`, and on the forms over the cylinder by `a` and
`b`.  It keeps the degrees and the signs `D` of the limits. -/
structure NormalSigns.IsAction (D : N.NormalSigns) (h : N.bundle.IsTurn N.bundle u c)
    (a : N.bundle.cylinder.imaginaryForms.jets ≃L[ℝ] N.bundle.cylinder.imaginaryForms.jets)
    (b : Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume ≃L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)
    (g : Label D.unitForm → Label D.unitForm) : Prop extends N.IsCylinderAction u a b where
  apply_inl (B : {B // N.term.IsCritical B}) :
    ∃ hB : N.term.IsCritical (h.carry B.1), g (.inl B) = .inl ⟨h.carry B.1, hB⟩
  apply_inr (C : ComplexTerm D.unitForm) : ∃ C', g (.inr C) = .inr C'
  line_comp (s : Label D.unitForm) : N.line (.const ℝ (g s).term) ∘L a.toContinuousLinearMap =
    b.toContinuousLinearMap ∘L N.line (.const ℝ s.term)
  mem_lines {ε : ℝ} {s t : Label D.unitForm} {K : N.bundle.cylinder.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume} : K ∈ N.lines ε s.term t.term →
    b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈ N.lines ε (g s).term (g t).term
  degree_eq (s : Label D.unitForm) : D.degree (g s) = D.degree s
  isMultiple {ε : ℝ} (hε : ε * ε = 1) (s t : Label D.unitForm) :
    IsMultiple 1 (N.lines ε s.term t.term) (endSigns ε D.signs s t)
      ((endSigns ε D.signs (g s) (g t)).carried a.symm b.symm)

variable (h : N.bundle.IsTurn N.bundle u c)
include h

/-- **An automorphism which keeps the signs acts on the limits**, and it carries the operators over
the cylinder along. -/
theorem IsFreeSymmetry.exists_isAction (hs : N.IsFreeSymmetry h) (hN : N.term.IsRegular)
    {D : N.NormalSigns} (hD : D.IsKeptBy u) : ∃ a b g, D.IsAction h a b g := by
  obtain ⟨a, b, hab⟩ := exists_isCylinderAction h
  obtain ⟨g, h0, h0', h2, h3⟩ := hab.exists_labels h hs D.unitForm
  have h1 (s : Label D.unitForm) : N.CarriesLabel u s (g s) := by
    rcases s with B | C
    · obtain ⟨hB, hB'⟩ := h0 B
      rw [hB']
      exact ⟨c, h, rfl⟩
    · obtain ⟨C', hC'⟩ := h0' C
      rw [hC']
      trivial
  refine ⟨a, b, g, hab, h0, h0', h2, h3 _ _ _ _, fun s => ?_, fun {ε} hε s t => ?_⟩
  · obtain ⟨β⟩ := (inferInstance : Nonempty (ComplexTerm D.unitForm))
    obtain ⟨p, q, S, hS, i⟩ :=
      (isGlueing_lines (one_mul 1) (Label.isInvertible_line hN) 0 s s
        (.inr β : Label D.unitForm)).second.exists_isInvertible
    have h4 := D.areNormalSigns.hasParity (g s) (g (.inr β)) (S := carried a b S)
      (by rw [corner_carried]; exact h3 _ _ _ _ hS) (isInvertible_carried i)
    obtain ⟨β', hβ'⟩ := h0' β
    have h7 := D.areNormalSigns.hasParity s (.inr β) hS i
    rw [h4, hβ', D.degree_inr, D.degree_inr] at h7
    exact add_right_cancel h7
  · exact isMultiple_carried_endSigns_of_neg
      (𝒟 := fun ε _ (s t : Label D.unitForm) => N.lines ε s.term t.term) hε
      (fun _ _ _ _ => lines_neg)
      (fun _ => hD a b hab.toForm_apply hab.jetValue_apply s t _ _ (h1 s) (h1 t) (h2 s) (h2 t))
      fun _ => hD a b hab.toForm_apply hab.jetValue_apply t s _ _ (h1 t) (h1 s) (h2 t) (h2 s)

end SliceDatum

end FurtherProofs.Orbifold
