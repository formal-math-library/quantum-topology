/-
An acyclic connection has no harmonic forms with values in the adjoint bundle.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.Existence
import Canon.Lemmas.Gauge.AxelrodSinger.Hodge.Correspondence
import Canon.Lemmas.Manifold.HodgeDecomposition.Flat.Complex

/-!
# Acyclicity in orthonormal parallel frames

A family of tuples of one degree is the family of coordinates of a form with values in the
adjoint bundle, so for an acyclic connection the operator `d + δ` in frames has no kernel.

## Main results

* `Gauge.AxelrodSinger.AdjointFrames.toTuple_injective`: forms are determined by coordinates.
* `Gauge.AxelrodSinger.AdjointFrames.exists_toTuple_eq`: a family of one degree comes from a form.
* `Gauge.AxelrodSinger.AdjointFrames.eq_zero_of_isAcyclic`: the kernel is zero.
-/

open MulOpposite Set Filter Module Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP} {B : LinearMap.BilinForm ℝ E}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x)}
  {o : Manifold.Orientation (𝓡 3) M}

namespace AdjointFrames

variable (F : AdjointFrames Θ B) {k : ℕ}

omit [T2Space M] in
/-- The zero form has coordinates zero. -/
theorem toTuple_zero :
    F.toTuple (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) = 0 := by
  funext x a
  show Pi.single k ((F.coordinate a).compContinuousAlternatingMap
      (sectionForm (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (F.sec x) x)) =
    (0 : FormsAt 3 x)
  have h : (F.coordinate a).compContinuousAlternatingMap
      (sectionForm (0 : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) (F.sec x) x) = 0 :=
    ContinuousAlternatingMap.ext fun _ => map_zero (F.coordinate a)
  rw [h]
  exact Pi.single_zero (M := fun q => TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ) k

omit [T2Space M] in
/-- The coordinates of a sum. -/
theorem toTuple_add (η η' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E) :
    F.toTuple (η + η') = F.toTuple η + F.toTuple η' := by
  funext x a
  refine Eq.trans ?_ (Pi.single_add (f := fun q => TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ) k _ _)
  exact congrArg (Pi.single (M := fun q => TangentSpace (𝓡 3) x [⋀^Fin q]→L[ℝ] ℝ) k)
    (ContinuousAlternatingMap.ext fun _ => map_add (F.coordinate a) _ _)

omit [T2Space M] in
/-- Equivariant families with the same coordinates are equal. -/
theorem toTuple_injective {η η' : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E}
    (he : IsEquivariantFamily I η) (he' : IsEquivariantFamily I η')
    (h : F.toTuple η = F.toTuple η') : η = η' := by
  rw [← F.fromTuple_toTuple he, h, F.fromTuple_toTuple he']

/-- A smooth family of one degree is that of a form. -/
theorem exists_toTuple_eq {p : (flatCharts g o F.flatFrames).sections}
    (hp : flatDegree g o F.flatFrames k p = p) :
    ∃ η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E,
      IsAdjointForm Θ η ∧ F.toTuple η = flatTuple p := by
  refine ⟨F.fromTuple k (flatTuple p), F.isAdjointForm_fromTuple (isSmoothTuple_flatTuple p),
    funext fun x => funext fun a => ?_⟩
  rw [F.toTuple_fromTuple, ← flatTuple_flatDegree, hp]

/-- A closed family of one degree is that of a closed form. -/
theorem exists_toTuple_eq_closed {p : (flatCharts g o F.flatFrames).sections}
    (hp : flatDegree g o F.flatFrames k p = p) (hd : flatDeriv g o F.flatFrames p = 0) :
    ∃ η : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] E,
      IsAdjointForm Θ η ∧ IsTwistedDeriv Θ η 0 ∧ F.toTuple η = flatTuple p := by
  obtain ⟨η, hη, hηp⟩ := F.exists_toTuple_eq hp
  have h : twistedDeriv Θ η = 0 := by
    refine F.toTuple_injective (isAdjointForm_twistedDeriv hη).1 (isAdjointForm_zero (Θ := Θ)).1 (Eq.trans ?_
      F.toTuple_zero.symm)
    rw [← F.twistOp_totalD_toTuple hη, hηp]
    exact congrArg flatTuple hd
  exact ⟨η, hη, h ▸ isTwistedDeriv_twistedDeriv hη, hηp⟩

variable [T2Space G] [CompactSpace G] [CompactSpace M]

/-- **An acyclic connection leaves `d + δ` without kernel.** -/
theorem eq_zero_of_isAcyclic (hΘ : IsAcyclic Θ) (p : (flatCharts g o F.flatFrames).sections)
    (hp : flatOperator g o F.flatFrames p = 0) : p = 0 := by
  refine eq_zero_of_flatOperator_eq_zero (fun q hq hd => ?_) (fun k q hq hd => ?_) hp
  · obtain ⟨η, hη, hclosed, hηq⟩ := F.exists_toTuple_eq_closed hq hd
    refine flatTuple_injective (hηq.symm.trans ?_)
    rw [hΘ.1 η hη hclosed, F.toTuple_zero]
    rfl
  · obtain ⟨η, hη, hclosed, hηq⟩ := F.exists_toTuple_eq_closed hq hd
    obtain ⟨ζ, hζ, hdζ⟩ := hΘ.2 k η hη hclosed
    refine ⟨flatSection g o _ (F.isSmoothTuple_toTuple g o hζ), flatTuple_injective ?_⟩
    show F.flatFrames.twistOp totalD (F.toTuple ζ) = flatTuple q
    rw [F.twistOp_totalD_toTuple hζ, ← eq_twistedDeriv hζ hdζ, hηq]

end AdjointFrames

end Gauge.AxelrodSinger

end
