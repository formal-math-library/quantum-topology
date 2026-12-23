/-
Problems whose conditions are in a space of dimension zero, over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.CoordinateChange
import Canon.Lemmas.FurtherProofs.Orbifold.Count.SignSystem
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.LevelSigns

/-!
# Trivial conditions over orbifolds

If the conditions of a problem are in a space of dimension zero, then it does not matter in which
one.

## Main results

* `FurtherProofs.Orbifold.Family.isRegularTo_of_subsingleton`: regular solutions.
* `FurtherProofs.Orbifold.Family.Signs.IsInvariant.number_eq_of_subsingleton`: the number of
  solutions.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (basisSign_of_subsingleton basisSign_refl)

noncomputable section

namespace FurtherProofs.Orbifold

/-- The coordinates of a space of dimension zero. -/
private def zeroEquiv (Φ : Type*) [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ] :
    Unit ≃L[ℝ] Φ :=
  .equivOfInverse 0 0 (fun _ => rfl) fun _ => Subsingleton.elim _ _

/-- The sign of a linearised problem with conditions in another space of dimension zero. -/
private theorem sgn_changeOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {𝒯 : Theory T V D} {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    [Subsingleton Φ] {P : Problem 𝒯 Λ Unit} {K : Set (Λ × (M → V))} (o : P.Signs K)
    {z : Λ × (M → V)} {L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Unit}
    (hL : .fst ℝ _ Unit ∘L L ∘L .inr ℝ Λ _ = P.fieldOperator z) (hi : L.IsInvertible) :
    o.sgn z (Problem.changeOperator (.refl ℝ Λ) (zeroEquiv Φ) L) = 1 * o.sgn z L := by
  by_cases hz : z ∈ K
  · refine (dif_pos hz).trans (Eq.trans ?_ (congrArg (1 * ·) (dif_pos hz).symm))
    refine (InstantonKnot.Orientation.signOf_comp_equiv o (z := ⟨z, hz⟩) hL hi (.refl ℝ Λ)
      (zeroEquiv Φ)).trans ?_
    rw [basisSign_refl, basisSign_of_subsingleton, one_mul]
  · rw [Problem.Signs.sgn, Problem.Signs.sgn, dif_neg hz, dif_neg hz, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [Subsingleton Φ]
  {P : Family F Λ}

variable (P) in
private theorem problem_eq (C : Λ → (M → FormSpace) → Φ) :
    P.problem C = (P.problem fun _ _ => ()).change (.refl ℝ Λ) (zeroEquiv Φ) :=
  congrArg P.problem (funext₂ fun _ _ => Subsingleton.elim _ _)

/-- **Regular solutions** if the conditions are in a space of dimension zero. -/
theorem Family.isRegularTo_of_subsingleton {C : Λ → (M → FormSpace) → Φ}
    {K : Set (Λ × (M → FormSpace))} {k : ℤ} (h : (P.problem C).IsRegularTo K k) :
    (P.problem fun _ _ => ()).IsRegularTo K k :=
  Problem.IsRegularTo.of_change (.refl ℝ Λ) (zeroEquiv Φ) (problem_eq P C ▸ h)

variable [T2Space M] [FiniteDimensional ℝ Λ] {S : Set (M → FormSpace)} {o : P.Signs S}

/-- **The number of solutions** if the conditions are in a space of dimension zero. -/
theorem Family.Signs.IsInvariant.number_eq_of_subsingleton (ho : o.IsInvariant)
    (C : Λ → (M → FormSpace) → Φ) (U : Set Λ) :
    (P.problem C).number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn =
      (P.problem fun _ _ => ()).number {z | z.2 ∈ S ∧ z.1 ∈ U} o.sgn := by
  have h1 : F.theory.IsCondition fun (_ : Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_contDiff (f := fun _ => ()) contDiff_const
  rw [problem_eq P C]
  exact (Problem.number_change (P := P.problem fun _ _ => ()) (.refl ℝ Λ) (zeroEquiv Φ)
    (K := {z | z.2 ∈ S ∧ z.1 ∈ U})
    (fun z hz w hw => ho.sgn_eq h1 hz.1.isField hw.1.isField hz.2.1 hw.2.1)
      fun z hz L hL hi => sgn_changeOperator o (fst_comp_eq_fieldOperator hL hz.1.isField)
        hi).trans (one_mul _)

end FurtherProofs.Orbifold
