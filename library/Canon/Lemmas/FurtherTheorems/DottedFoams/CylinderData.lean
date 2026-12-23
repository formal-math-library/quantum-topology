/-
Data on the cylinder of a web whose data have no generators.
-/
import Canon.Lemmas.FurtherTheorems.DottedFoams.ZeroSection
import Canon.Lemmas.StatementNotions.ConicalBifold.CylinderData

/-!
# Data on cylinders without instantons

If the data of a web have no generators, then there are data for its cylinder, on which there are no
instantons.  So dots at different times have sections that cut down its moduli spaces.

## Main results

* `FurtherTheorems.DottedFoams.exists_cylinderData`: the data of the cylinder.
* `FurtherTheorems.DottedFoams.exists_cylinderCut`: sections for dots on it.
-/

open Set InstantonWeb

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {K : Web} {a : SharpData K}

/-- **Data of a cylinder.**  If the data of the web have no generators there are data for its
cylinder, without instantons. -/
theorem exists_cylinderData (ha : IsEmpty a.data.CriticalClass) :
    ∃ C : CobordismData (Foam.cylinder K) a a, ∀ T, ¬ C.cobordism.IsInstanton T :=
  have ⟨C⟩ := StatementNotions.ConicalBifold.nonempty_cobordismData a fun T hT =>
    (ha.false (Quot.mk _ ⟨T.2.1, hT.1⟩)).elim
  ⟨C, fun T hT => ha.false (Quot.mk _ ⟨T.2.1, hT.1⟩)⟩

/-- **Sections for dots on a cylinder.**  If the data of the web have no generators then dots at
different times on the cylinder have sections that cut down the moduli spaces, with balls at times
as close to theirs as one likes. -/
theorem exists_cylinderCut (ha : IsEmpty a.data.CriticalClass) {ι : Type} [Finite ι]
    {δ : ι → SpaceTime} (hδ : Function.Injective fun i => (δ i).1)
    (hF : ∀ i, 0 < (δ i).1 ∧ (δ i).1 < 1 ∧
      HasLocalModel (Foam.cylinder K).carrier (δ i) facetModel) {η : ℝ} (hη : 0 < η) :
    ∃ (C : CobordismData (Foam.cylinder K) a a)
      (D : DotCut C.cobordism fun i => ((δ i).1, toSphere (δ i).2)),
      ∀ i, ∀ p ∈ (D.dotSection i).ball, |p.1 - (δ i).1| < η := by
  obtain ⟨C, hC⟩ := exists_cylinderData ha
  obtain ⟨D, hD, -⟩ := exists_zeroCut C.ball.2 C.cobordism hC hδ hF hη
  exact ⟨C, D, hD⟩

end FurtherTheorems.DottedFoams
