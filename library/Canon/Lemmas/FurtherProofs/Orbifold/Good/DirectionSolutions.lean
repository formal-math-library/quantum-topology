/-
Solutions for perturbations which are changed in some directions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Dimensions
import Canon.Lemmas.FurtherProofs.Orbifold.Count.PathEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Directions

/-!
# Solutions for perturbations in given directions

A perturbation of the equation on a four-orbifold is changed in finitely many directions.  The
solutions for fixed coefficients are solutions of the family of all such equations, and each
direction raises their dimension by one.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.isSolution_iff`
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections.mem_solutions_iff`
-/

open scoped ContDiff
open Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {K : Set M} {β : Type} [Fintype β] {R : β → Perturbation F} (h : W.AreDirections K R)
  {Q Q' : Perturbation F} {c : β → ℝ} {A : M → FormSpace}
  (hQ : ∀ A, F.IsConnection A → Q'.toFun A = Q.toFun A + ∑ j, c j • (R j).toFun A)
include hQ

/-- The equation for fixed coefficients of the directions. -/
private theorem coincides :
    (((h.family Q).comp (contDiff_const (𝕜 := ℝ) (E := Unit) (n := ∞) (c := c))).problem
      fun _ _ => ()).Coincides Q'.problem :=
  Family.coincides fun l => ⟨rfl, fun A hA => by
    rw [Perturbation.family_term]
    exact (hQ A hA).trans (h.family_term Q c A).symm⟩

/-- The solutions for fixed coefficients of the directions. -/
theorem isSolution_iff :
    ((h.family Q).problem fun _ _ => ()).IsSolution (c, A) ↔ Q'.problem.IsSolution ((), A) :=
  ⟨fun hA => (h.coincides hQ).isSolution_iff.2 ⟨hA.1, hA.2, rfl⟩, fun hA =>
    have h1 := (h.coincides hQ).isSolution_iff.1 hA
    ⟨h1.1, h1.2, rfl⟩⟩

/-- **The directions raise the dimension** of a solution by their number. -/
theorem mem_solutions_iff [J.Boundaryless] [T2Space M] [Finite κ]
    [∀ k, ConnectedSpace (N k).Slice] (hN : ∀ k, (N k).term.IsRegular)
    (hW : (Q.family Unit).IsAdapted W) {x : ∀ k, (N k).CriticalClass} {d : ℤ} :
    (c, A) ∈ ((h.family Q).problem fun _ _ => ()).solutions
        (W.ofDimension ((h.family Q).problem fun _ _ => ()) x (Fintype.card β + d)) ↔
      ((), A) ∈ Q'.problem.solutions (W.ofDimension Q'.problem x d) := by
  refine (and_congr_left' (h.isSolution_iff hQ)).trans (and_congr_right fun hA =>
    and_congr_right fun hx => ?_)
  obtain ⟨c₀, -, h₀, -⟩ := exists_hasIndices W hN hW (Q := fun k => (N k).perturbation)
    fun k => (N k).isAdapted_family Unit
  have h1 := (h.isSolution_iff hQ).2 hA
  have h2 := (h.coincides hQ).isSolution_iff.1 hA
  obtain ⟨d₁, hd₁, h3⟩ := HasIndices.exists_hasDimension (P := h.family Q) (z := (c, A)) hN h₀ hW
    (F.theory.isCondition_of_subsingleton fun _ _ => ()) (fun _ => .one) hA.isField
      h1.equation_eq_zero hx
  obtain ⟨d₂, hd₂, h4⟩ := HasIndices.exists_hasDimension
    (P := (h.family Q).comp (contDiff_const (𝕜 := ℝ) (E := Unit) (n := ∞) (c := c)))
    (z := ((), A)) hN h₀ hW (F.theory.isCondition_of_subsingleton fun _ _ => ()) (fun _ => .one)
      hA.isField h2.equation_eq_zero hx
  have h5 : (d₁ : ℝ) = ((Fintype.card β + d₂ : ℤ) : ℝ) := by
    push_cast
    rw [h3, h4, finrank_fintype_fun_eq_card, finrank_zero_of_subsingleton (M := Unit)]
    ring
  obtain rfl : d₁ = Fintype.card β + d₂ := by exact_mod_cast h5
  have h6 : Q'.problem.HasDimension ((), A) d₂ := hd₂.imp fun L hL =>
    ⟨((h.coincides hQ).isLinearization_iff hA.isField).2 hL.1, hL.2⟩
  refine ⟨fun hd => ?_, fun hd => ?_⟩
  · obtain rfl : d = d₂ := add_left_cancel (hasDimension_eq hd hd₁)
    exact h6
  · obtain rfl := hasDimension_eq hd h6
    exact hd₁

end FurtherProofs.Orbifold.QuaternionBundle.Ends.AreDirections
