/-
The volume of the spaces of solutions with given limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.CountableClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.DualGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FrameChange
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# The volume of the spaces of solutions with given limits

On a four-manifold with ends the solutions with given limits lie in countably many classes.  So they
have a volume up to gauge equivalence if the equation is regular.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.lindelofSpace_orbitSpace`: countable
  subcovers.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_hasSlices`: slices.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.isVolume_volume`: the volume.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.value_eq`: the values of basic
  forms.
-/

open scoped Manifold ContDiff NNReal ENNReal RealInnerProductSpace Topology Quaternion
open Set Manifold MeasureTheory Function Module
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ}

omit [J.Boundaryless] in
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

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite κ] in
theorem IsRegularUpTo.mono (hW : W.IsRegularUpTo P d) {d' : ℤ} (h : d' ≤ d) :
    W.IsRegularUpTo P d' :=
  ⟨hW.isMorse, hW.isCylindrical, fun x z hz L hL hF hi =>
    hW.isRegularTo x z hz L hL hF (hi.trans h), fun k s t z hz L hL hF hi =>
      hW.isRegularTo_perturbation k s t z hz L hL hF (hi.trans h)⟩

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [Finite κ] in
/-- The solutions of dimension at most `d` are regular. -/
theorem IsRegularUpTo.isRegularPoint (hW : W.IsRegularUpTo P d) (hk : k ≤ d)
    (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : P.IsRegularPoint k z.field := by
  obtain ⟨L, hL, hF, hi⟩ := z.mem.2
  exact ⟨L, hL, hF, hi, hW.isRegularTo x _ ⟨z.isSolution, z.mem.1⟩ L hL hF (hi.trans_le hk)⟩

/-- **The spaces of the solutions with given limits have slices**, for the inner product of `L²`. -/
theorem IsRegularUpTo.exists_hasSlices (hW : W.IsRegularUpTo P d) :
    ∃ S : SliceSpaces F.theory Unit F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume),
      (∀ a b, ⟪S.embedding () a, S.embedding () b⟫ = ⟪a, b⟫) ∧
        ∀ (x : ∀ k, (N k).CriticalClass) (k : ℕ), k ≤ d → P.problem.HasSlices S
          (W.ofDimension P.problem x k) F.boundedGaugeGroup
            fun z : P.problem.SolutionSpace (W.ofDimension P.problem x k) =>
              (z.parameter, z.field) := by
  have hc : F.theory.IsCondition fun (_ : Unit) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_contDiff (contDiff_const (c := ()))
  refine ⟨F.sliceSpaces (P.family Unit).isSmoothFamily_metric (P.family Unit).isCompact_core
    fun l _ hx => (P.family Unit).metric_eq_one l hx, fun a b => ?_, fun x k hk =>
      ⟨Subtype.range_val, Problem.SolutionSpace.exists_smul_eq_iff, fun z => ?_⟩⟩
  · have h1 (a : Lp (ImaginaryForm 4) 2 T.volume) : (F.sliceSpaces
        (P.family Unit).isSmoothFamily_metric (P.family Unit).isCompact_core
          fun l _ hx => (P.family Unit).metric_eq_one l hx).embedding () a = a := by
      refine Lp.ext ?_
      filter_upwards [F.coeFn_embedding (P.family Unit).isSmoothFamily_metric
        (P.family Unit).isCompact_core (fun l _ hx => (P.family Unit).metric_eq_one l hx) () a]
        with x hx
      have h2 : ((P.family Unit).metric () : T.Stretch).toFun x = 1 := rfl
      rw [hx, h2, Matrix.det_one, inv_one, Real.sqrt_one, one_smul]
      refine toForm.injective (PiLp.ext fun i => ?_)
      rw [MetricFrame.Stretch.toForm_formMap,
        MetricFrame.Stretch.componentMap_apply _ fun _ => toForm (a x)]
      simp [MetricFrame.Stretch.components_apply, h2, Matrix.one_apply]
    rw [h1, h1]
  · obtain ⟨B, hB⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    have hC := F.imaginaryForms.isEmbedded hB
    have hA := z.isSolution.isField
    obtain ⟨Ψ, hΨ, hΨ'⟩ := (P.family Unit).exists_isSliceMap hc hA (by
      rw [z.isSolution.equation_eq_zero]
      exact .zero) hC
    obtain ⟨c, hc'⟩ := Perturbation.IsOntoAt.exists_hasDualBound ⟨hA.1, hA.2, fun _ hC =>
      ((hW.isRegularPoint hk z).isFredholm_sliceDeriv hA.1 hA.2 hC).2.1⟩ hC
    exact ⟨Ψ, Family.exists_isSlice hc W z (hc'.hasGap hA.1)
      (Family.eventually_mem_ofDimension hc W z.isSolution z.mem) hΨ' (hΨ.of_le one_le_two)⟩

/-- **The space of the solutions with given limits has a volume** up to the dimension `d`. -/
theorem IsRegularUpTo.isVolume_volume (hW : W.IsRegularUpTo P d) (hk : k ≤ d) :
    SFinite (P.problem.volume (W.ofDimension P.problem x k) k) ∧
      Problem.IsVolume k (P.problem.volume (W.ofDimension P.problem x k) k) := by
  have := W.lindelofSpace_orbitSpace (P := P.problem) (K := W.ofDimension P.problem x k)
    fun z hz => hz.1
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨S, hS, hs⟩ := hW.exists_hasSlices
  exact Perturbation.isVolume_volume (fun z => hW.isRegularPoint hk z)
    (F.imaginaryForms.isEmbedded hC) hS (hs x k hk)

/-- **The value of a basic form** is the same at all solutions of an orbit. -/
theorem IsRegularUpTo.value_eq (hW : W.IsRegularUpTo P d) (hk : k ≤ d)
    {o : (P.family Unit).Signs (W.withLimits x)} (ho : o.IsInvariant)
    {Ω : SectionForm M FormSpace k} {𝒟 : Set (M → FormSpace)} (hΩ : F.IsBasic 𝒟 Ω)
    {z w : P.problem.SolutionSpace (W.ofDimension P.problem x k)} (h𝒟 : z.field ∈ 𝒟)
    (h : (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup _) = OrbitSpace.mk w) :
    P.problem.value o.sgn (Ω.onPairs Unit) (w.parameter, w.field) =
      P.problem.value o.sgn (Ω.onPairs Unit) (z.parameter, z.field) := by
  obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  obtain ⟨g, rfl⟩ := OrbitSpace.mk_eq_iff.1 h
  exact Perturbation.value_gaugeTransform (hW.isRegularPoint hk z) z.isSolution.isField
    (F.imaginaryForms.isEmbedded hC) g ho z.mem.1 (g • z).mem.1 hΩ h𝒟

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
