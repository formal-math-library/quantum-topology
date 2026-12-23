/-
The volume of the spaces of solutions with given limits.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Moduli.ExistsVolume

/-!
# The volume of the spaces of solutions with given limits

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lindelofSpace_orbitSpace`: countable
  subcovers.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

/-- **The orbits of the solutions with given limits** have countable subcovers. -/
theorem lindelofSpace_orbitSpace (W : F.Ends N ε) {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [SecondCountableTopology Λ] [NormedAddCommGroup Φ] {P : Problem F.theory Λ Φ}
    {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K] {x : ∀ k, (N k).CriticalClass}
    (hK : ∀ z ∈ K, z.2 ∈ W.withLimits x) :
    LindelofSpace (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) := by
  obtain ⟨𝒜, h𝒜, hA₀, hA⟩ := exists_countable_inClass W.isEndSystem (Φ := W.toEnd) x
  let f (A₀ : M → FormSpace) (z : {z : P.SolutionSpace K // T.IsNear z.field A₀}) :
      OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K) := OrbitSpace.mk z.1
  have hf (A₀ : M → FormSpace) : IsLindelof (range (f A₀)) := by
    have := Problem.SolutionSpace.secondCountableTopology (P := P) (K := K) A₀
    rw [← image_univ]
    exact isLindelof_univ.image (OrbitSpace.continuous_mk.comp continuous_subtype_val)
  refine isLindelof_univ_iff.1 ?_
  rw [← eq_univ_of_forall (s := ⋃ A₀ ∈ 𝒜, range (f A₀)) fun q => ?_]
  · exact h𝒜.isLindelof_biUnion fun A₀ _ => hf A₀
  · obtain ⟨z, rfl⟩ := q.exists_mk_eq
    obtain ⟨A₀, h₀, u, hu, hn⟩ := hA z.field (hK _ z.mem)
    have hB : F.IsGaugeEquivalent z.field (F.gaugeTransform u z.field) := ⟨u, hu, rfl⟩
    obtain ⟨h1, R, hR⟩ := hA₀ A₀ h₀
    obtain ⟨C, hC⟩ := W.exists_norm_le h1 hR
    obtain ⟨C', hC'⟩ := hn.exists_norm_le
    have hB' : F.theory.IsField (F.gaugeTransform u z.field) :=
      ⟨z.isSolution.isField.1.gaugeTransform hu, C' + C, fun y =>
        (norm_le_norm_sub_add _ (A₀ y)).trans (add_le_add (hC' y) (hC y))⟩
    let w : P.SolutionSpace K :=
      ⟨(z.parameter, F.gaugeTransform u z.field), Problem.IsInvariant.mem_solutions z.2 hB' hB⟩
    refine mem_iUnion₂.2 ⟨A₀, h₀, ⟨w, hn⟩, OrbitSpace.mk_eq_iff.2 ?_⟩
    exact Problem.SolutionSpace.exists_smul_eq_iff.2 ⟨rfl, hB.symm⟩

variable {W : F.Ends N ε} {P : Perturbation F} {d : ℤ} {x : ∀ k, (N k).CriticalClass} {k : ℕ}

omit [T2Space M] [SigmaCompactSpace M] [Finite κ] in
theorem IsRegularUpTo.mono (hW : W.IsRegularUpTo P d) {d' : ℤ} (h : d' ≤ d) :
    W.IsRegularUpTo P d' :=
  ⟨hW.isMorse, hW.isCylindrical, fun x z hz L hL hF hi =>
    hW.isRegularTo x z hz L hL hF (hi.trans h), fun k s t z hz L hL hF hi =>
      hW.isRegularTo_perturbation k s t z hz L hL hF (hi.trans h)⟩

omit [T2Space M] [SigmaCompactSpace M] [Finite κ] in
/-- The solutions of dimension at most `d` are regular. -/
theorem IsRegularUpTo.isRegularPoint (hW : W.IsRegularUpTo P d) (hk : k ≤ d)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : P.IsRegularPoint k z.field := by
  obtain ⟨L, hL, hF, hi⟩ := z.mem.2
  exact ⟨L, hL, hF, hi, hW.isRegularTo x _ ⟨z.isSolution, z.mem.1⟩ L hL hF (hi.trans_le hk)⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
