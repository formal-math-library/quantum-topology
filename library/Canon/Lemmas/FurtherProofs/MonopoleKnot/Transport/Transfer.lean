/-
Monopole equations on four-manifolds with isomorphic spin-c structures.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Transport.Basic

/-!
# Equations which correspond to each other

Families of perturbed Seiberg-Witten equations over two four-manifolds with isomorphic spin-c
structures correspond to each other if their metrics and perturbations do.  Then their solutions,
linearisations and dimensions correspond to each other.

## Main definitions

* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.transfer`: the correspondence of equations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Transport.Carries P' P`: such families.
-/

open scoped ContDiff Quaternion RealInnerProductSpace
open WithLp

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Transport

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] {T' : MetricFrame I' M' 4}
  {S' : SpincBundle T'} {S : SpincBundle T} (F : S'.Transport S)

/-- The gauge fixing at the variation zero. -/
private theorem fixing_zero (u : M → PairSpace) (y : M) : fixing T u 0 y = 0 := by
  have h1 := (MetricBundle.trivial T ℝ).divergence_smul (φ := fun _ => 0) (a := 0)
    (mdifferentiableAt_const (x := y)) (MetricBundle.isSmooth_zero.isDiffAt y)
  have h2 : (MetricBundle.trivial T ℝ).divergence (fun y => ((0 : M → PairSpace) y).fst) y +
      ⟪MonopoleKnot.phase Complex.I (u y).snd, (0 : ℍ[ℝ])⟫ = 0 := by
    rw [inner_zero_right, add_zero]
    simpa using h1
  exact ofLp_injective 2 (Prod.ext (PiLp.ext (Fin.cases h2 fun _ => rfl)) rfl)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace M'] [BorelSpace M'] [BoundarylessManifold I M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I' M'] [SigmaCompactSpace M'] [T2Space M']
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- **Problems** whose metrics and perturbations correspond to each other. -/
def transfer {P' : Problem S'.theory Λ Unit} {P : Problem S.theory Λ Unit}
    (h1 : ∀ l, P'.metric l = 1) (h2 : ∀ l, P.metric l = F.metric)
    (h3 : ∀ (l : Λ) {u : M → PairSpace} (x : M'), S.pairs.IsSmooth u →
      P'.term l (F.carry u) x = F.value x (P.term l u (F.map x))) : P.Transfer P' where
  map := F.equiv
  linear := F.linear
  shift x := -toLp 2 (F.form x, 0)
  variation := F.linear
  value _ := F.value
  jets := F.exists_jets.choose
  values _ := F.exists_values.choose
  continuous_value _ := continuous_const
  continuous_value_symm _ := continuous_const
  ae_iff := F.ae_iff
  linear_inclusion _ _ := rfl
  isJet_iff := F.exists_jets.choose_spec
  coeFn_values _ := F.exists_values.choose_spec
  isField_iff _ := F.isField_carry_iff
  isGaugeEquivalent_iff _ _ := F.isGaugeEquivalent_carry_iff
  condition_eq _ _ := rfl
  equation_eq {A w} l x hA hw := by
    have h4 : S.pairs.IsSmooth (A + fun y => S.theory.inclusion (w y)) := hA.1.add hw
    have h5 := F.equation_carry h4 x
    rw [← h1 l, ← h2 l] at h5
    exact (congrArg₂ (· + ·) h5 (h3 l x h4)).trans (map_add _ _ _).symm
  fixing_zero {A} l y _ := by
    have h4 : stretchPair (P.metric l) 0 = 0 := funext fun y =>
      (matrixMap_apply (P.metric l) 0 y).symm.trans (map_zero _)
    exact (congrArg (fixing _ _ · y) h4).trans (fixing_zero _ y)
  fixing_eq {A w} l _ x _ hw := by
    have h4 := F.fixing_carry (u := A) hw x
    rw [← h1 l, ← h2 l] at h4
    exact h4

/-- The perturbations of the families correspond to each other.  The metrics do not depend on the
parameter. -/
structure Carries (P' : S'.Family Λ) (P : S.Family Λ) : Prop where
  metric_eq_one (l : Λ) : P'.metric l = 1
  metric_eq (l : Λ) : P.metric l = F.metric
  term_eq (l : Λ) {u : M → PairSpace} (x : M') : S.pairs.IsSmooth u →
    P'.term l (F.carry u) x = F.value x (P.term l u (F.map x))

/-- The equations of such families. -/
def Carries.transfer {F : S'.Transport S} {P' : S'.Family Λ} {P : S.Family Λ}
    (h : F.Carries P' P) : (P.problem fun _ _ => ()).Transfer (P'.problem fun _ _ => ()) :=
  F.transfer h.metric_eq_one h.metric_eq h.term_eq

end FurtherProofs.MonopoleKnot.SpincBundle.Transport
