/-
The dimension of static solutions on four-orbifolds with a static part.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.VertexPairs.StaticRegular

/-!
# The dimension of static solutions

A solution without curvature in the direction of the time has no charge.  So its dimension only
depends on its limits.  On a four-orbifold with a static part this number is not positive, and if it
is not negative, then the solution is regular.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.nonpos_of_hasIndices`: the number.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasStaticPart.isRegular_of_nonneg`: regular
  solutions.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  [∀ k, ConnectedSpace (N k).Slice] {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F}
  {A : M → FormSpace}
  {c : (∀ k, (N k).CriticalClass) → ℝ} {x : ∀ k, (N k).CriticalClass}
  (hc : W.HasIndices P c) (hN : ∀ k, (N k).term.IsRegular)
  (hP : ∀ k, ∃ R, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (h0 : ∀ x, ∀ l : Fin 3, F.curvature A 0 l.succ x = 0) (hA : P.problem.IsSolution ((), A))
  (hx : A ∈ W.withLimits x)
include hc hN hP h0 hA hx

/-- **The dimension of a solution without curvature in the direction of the time** is the number of
its limits. -/
theorem HasIndices.exists_hasDimension_of_zero :
    ∃ d : ℤ, (d : ℝ) = c x ∧ P.problem.HasDimension ((), A) d := by
  choose R hR using hP
  obtain ⟨R₀, hR₀⟩ := Finite.exists_le R
  obtain ⟨d, hd, h1⟩ := HasIndices.exists_hasDimension (P := P.family Unit) hN hc
    ⟨R₀, fun k A hA t y ht => hR k A hA t y ((hR₀ k).trans_lt ht)⟩
    (F.theory.isCondition_of_subsingleton fun (_ : Unit) _ => ()) (fun _ => .one) hA.isField
    hA.equation_eq_zero hx
  refine ⟨d, ?_, hd⟩
  rw [h1, add_sub_cancel_right, show F.charge A = 0 by simp [charge, chargeDensity, h0], mul_zero,
    zero_add]

variable {Y : SliceDatum J} {j : OpenPartialHomeomorph (ℝ × Y.Slice) M}
  {O K : Set Y.Slice} {e : Bool → κ} {i : ∀ b, Y.Slice → (N (e b)).Slice}
  (h : W.HasStaticPart P.toFun Y j O K e i) {μ : Type*} {Z : μ → Set M} {k : κ}
  (hZ : W.HasRigidParts j K k Z)
include h hZ

/-- **The number of the limits** of a solution without curvature in the direction of the time is not
positive. -/
theorem HasStaticPart.nonpos_of_hasIndices : c x ≤ 0 := by
  obtain ⟨d, hd, h1⟩ := hc.exists_hasDimension_of_zero hN hP h0 hA hx
  rw [← hd]
  exact_mod_cast h.nonpos_of_hasDimension hZ hN hP h0 hA h1

/-- **Solutions without curvature in the direction of the time** are regular if the number of their
limits is not negative. -/
theorem HasStaticPart.isRegular_of_nonneg (hcx : 0 ≤ c x) : P.problem.IsRegular ((), A) := by
  obtain ⟨d, hd, h1⟩ := hc.exists_hasDimension_of_zero hN hP h0 hA hx
  have h2 : d = 0 := le_antisymm (h.nonpos_of_hasDimension hZ hN hP h0 hA h1)
    (by exact_mod_cast hd.symm ▸ hcx)
  exact h.isRegular hZ hN hP h0 hA (h2 ▸ h1)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
