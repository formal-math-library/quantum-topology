/-
Signs of solutions over a bordism at which the linearised equation is complex linear.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ComplexSolutions
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.KeptSigns

/-!
# Complex solutions over a bordism

The sign of a solution over a bordism at which the linearised equation is complex linear only
depends on its limits.  It is the product of their relative signs.

## Main result

* `FurtherProofs.Orbifold.Bordism.solutionSign_eq_prod`: **the sign of a solution** at which the
  linearised equation is complex linear.
-/

open scoped Manifold Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open SliceDatum (ComplexTerm)

section Slices

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*}
  [Fintype κ] [DecidableEq κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {D : ∀ k, (N k).NormalSigns} {r : κ → ℕ} {w : F.TwoForm} {P : Family F Unit}
  {o : ∀ x, P.Signs (W.withLimits x)} {A : M → FormSpace}

open QuaternionBundle.Ends in
/-- **The sign of a solution** at which the linearised equation is complex linear. -/
theorem QuaternionBundle.Ends.IsOrientedBy.sgn_eq_prod (ho : W.IsOrientedBy D r w o)
    (hP : P.IsCylindrical W) (hPm : P.metric () = 1) (hA : F.theory.IsField A)
    (hR : (P.problem fun _ _ => ()).IsRegular ((), A)) {B : ∀ k, {B // (N k).term.IsCritical B}}
    (hB : A ∈ W.near B) {C : ∀ k, ComplexTerm (D k).unitForm}
    (hC : ∀ k, (C k).1 = (N k).term.limitTerm (B k).2.1)
    (hw : P.operator () A ∘L w.jetStructure = w.lpStructure ∘L P.operator () A) :
    (o fun k => ⟦B k⟧).sgn ((), A) ((P.problem fun _ _ => ()).linearization ((), A)) =
      ∏ k, (D k).relativeSign (C k) (B k) := by
  obtain ⟨σ, hσ, S, hS, i, h1⟩ := ho.exists_sgn_eq hPm hA hB hR
  have hm : hP.metricAt () = 1 := (MetricFrame.Metric.mk.injEq ..).mpr hPm
  have h2 := hP.operator_mem_labelClass (v := fun k => (D k).unitForm) (l := ()) hA hB
  rw [hm, labelClass_one] at h2
  exact h1.trans (hσ.eq_prod hC (by rwa [hS, funext hC]) i rfl rfl (by rw [hS, hw]))

end Slices

namespace Bordism

variable {ι κ : Type} {N : ι → FloerSlice} {N' : κ → FloerSlice} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {X : Bordism N N'} {S : ∀ i, (N i).Symmetry}
  {S' : ∀ k, (N' k).Symmetry} {r : ι → ℕ} {r' : κ → ℕ} {m : X.Model} {w : m.bundle.TwoForm}
  {P : Family m.bundle Unit} {o : ∀ x, P.Signs (m.ends.withLimits x)} {A : X.Space → FormSpace}

/-- **The sign of a solution** at which the linearised equation is complex linear. -/
theorem solutionSign_eq_prod (hP : P.IsCylindrical m.ends) (hPm : P.metric () = 1)
    (ho : m.ends.IsOrientedBy (normalSigns S S') (Sum.elim r r') w o)
    (hA : m.bundle.theory.IsField A) (hR : (P.problem fun _ _ => ()).IsRegular ((), A))
    {B : ∀ e, {B // (slice N N' e).term.IsCritical B}} (hB : A ∈ m.ends.near B)
    {C : ∀ e, ComplexTerm (normalSigns S S' e).unitForm}
    (hC : ∀ e, (C e).1 = (slice N N' e).term.limitTerm (B e).2.1)
    (hw : P.operator () A ∘L w.jetStructure = w.lpStructure ∘L P.operator () A) :
    solutionSign o ((), A) = ∏ e, (normalSigns S S' e).relativeSign (C e) (B e) := by
  have hx : ∃ x, A ∈ m.ends.withLimits x := ⟨_, m.ends.near_subset B hB⟩
  have h1 := hx.choose_spec
  rw [solutionSign, dif_pos hx]
  generalize hx.choose = x at h1 ⊢
  obtain rfl : x = fun e => ⟦B e⟧ :=
    QuaternionBundle.Ends.eq_of_mem_withLimits h1 (m.ends.near_subset B hB)
  exact ho.sgn_eq_prod hP hPm hA hR hB hC hw

end Bordism

end FurtherProofs.Orbifold
