/-
The values of forms on the spaces of solutions are continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.FarIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.PositiveCharts

/-!
# The values of forms on the spaces of solutions are continuous

In a positive parametrisation the value of a form is the quotient of a smooth function and the
density.  So the value of a basic form is a continuous function on the space of the solutions up to
gauge equivalence.

## Main results

* `FurtherProofs.InstantonKnot.Problem.IsPositiveChart.continuousOn_value`: the values in a
  parametrisation.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.continuous_value`: the values
  on the orbits.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.integrable_value`: the values
  are integrable.
-/

open scoped Manifold ContDiff NNReal ENNReal Topology Quaternion
open Set Manifold MeasureTheory Module Metric
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {k : ℕ} {Ω : SectionForm M FormSpace k}
  {Ω' : SectionForm M FormSpace (k + 1)}

/-- **The values of a basic form** in a positive parametrisation of solutions. -/
theorem Problem.IsPositiveChart.continuousOn_value {Λ Φ : Type*} [NormedAddCommGroup Λ]
    [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]
    {sgn : Λ × (M → FormSpace) → (Λ × F.imaginaryForms.jets →L[ℝ]
      Lp (ImaginaryForm 4) 2 T.volume × (Φ × EuclideanSpace ℝ (Fin k))) → ℤ}
    {V : Set (EuclideanSpace ℝ (Fin k))} {γ : EuclideanSpace ℝ (Fin k) → P.SolutionSpace K}
    (h : IsPositiveChart sgn V γ) {𝒟 : Set (M → FormSpace)} (hΩ : F.forms.IsExtDeriv 𝒟 Ω Ω')
    (hΩ' : F.IsBasic 𝒟 Ω) (h𝒟 : ∀ s ∈ V, (γ s).field ∈ 𝒟) :
    ContinuousOn (fun s => P.value sgn (Ω.onPairs Λ) ((γ s).parameter, (γ s).field)) V := by
  have h1 : ContinuousOn (fun s => Ω.pullback (fun s => (γ s).field) s fun i =>
      EuclideanSpace.single i 1) V :=
    (ContinuousAlternatingMap.apply ℝ _ ℝ _).continuous.comp_continuousOn
      (hΩ.contDiffOn h.isOpen h.isSmoothFamily h𝒟).continuousOn
  have h2 : ∀ s ∈ V, orbitDensity (coordinates k) γ s ≠ 0 := fun s hs => by
    obtain ⟨L, hL⟩ := h.velocity s hs
    rw [orbitDensity, hL.fderiv]
    exact abs_ne_zero.2 L.toLinearEquiv.isUnit_det'.ne_zero
  refine (h1.div h.continuousOn_density h2).congr fun s hs => ?_
  refine eq_div_of_mul_eq (h2 s hs) ((mul_comm _ _).trans (h.density_mul_value hs ?_))
  exact fun y i ξ hξ hξ' hy => hΩ'.apply_eq_zero (h𝒟 s hs) (γ s).isSolution.isField.1 hξ hξ'
    (i := i) (congrArg Prod.snd hy)

namespace QuaternionBundle.Ends

variable [SigmaCompactSpace M] [I.Boundaryless] {P : Perturbation F} {E' : Type}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {x : ∀ k, (N k).CriticalClass} {o : (P.family Unit).Signs (W.withLimits x)}
  (hW : W.IsRegularUpTo P k) (hP : P.IsSmoothTerm) (hE : finrank ℝ E = 4)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) (ho : o.IsInvariant)
  (hΩ : F.IsIntegrand (W.solutions P) Ω Ω')

include hW hP hE hM ho hΩ

/-- **The value of a basic form** is continuous on the space of the solutions up to gauge
equivalence. -/
theorem IsRegularUpTo.continuous_value : Continuous fun q : OrbitSpace F.boundedGaugeGroup
    (P.problem.SolutionSpace (W.ofDimension P.problem x k)) =>
      P.problem.value o.sgn (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter,
        q.exists_mk_eq.choose.field) := by
  obtain ⟨𝒟, hΩ1, hΩ2, -, h𝒟⟩ := hΩ.exists_isExtDeriv
  have h0 (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : z.field ∈ 𝒟 := by
    obtain ⟨K, -, m, δ, -, h1⟩ := h𝒟 z.field ⟨x, z.isSolution, z.mem.1⟩
    refine h1 _ z.isSolution.isField.1 fun y _ => ?_
    rw [sub_self, MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)]
    exact zero_le
  let f (q : OrbitSpace F.boundedGaugeGroup
      (P.problem.SolutionSpace (W.ofDimension P.problem x k))) : ℝ :=
    P.problem.value o.sgn (Ω.onPairs Unit) (q.exists_mk_eq.choose.parameter,
      q.exists_mk_eq.choose.field)
  have hf (z : P.problem.SolutionSpace (W.ofDimension P.problem x k)) : f (OrbitSpace.mk z) =
      P.problem.value o.sgn (Ω.onPairs Unit) (z.parameter, z.field) :=
    hW.value_eq le_rfl ho hΩ2 (h0 z) (OrbitSpace.exists_mk_eq _).choose_spec.symm
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨z, rfl⟩ := q.exists_mk_eq
  obtain rfl | hk := eq_or_ne k 0
  · obtain ⟨C, hC⟩ := W.isEndSystem.exists_isSobolevPiece_univ
    obtain ⟨S, -, hS⟩ := hW.exists_hasSlices
    obtain ⟨V, γ, h1, s, hs, rfl⟩ := Perturbation.exists_isOrbitChart_coordinates
      (fun z => hW.isRegularPoint le_rfl z) (F.imaginaryForms.isEmbedded hC) (hS x 0 le_rfl) z
    exact (h1.isOpenEmbedding.continuousAt_iff (x := ⟨s, hs⟩) (g := f)).1
      continuous_of_discreteTopology.continuousAt
  · obtain ⟨r, hr, γ, h1, h2, -⟩ := hW.exists_isPositiveChart hP hE hM o hk z
    rw [← h1]
    have h3 := continuousOn_iff_continuous_domRestrict.1
      (h2.continuousOn_value hΩ1 hΩ2 fun s _ => h0 _)
    exact (h2.isOpenEmbedding.continuousAt_iff (x := ⟨0, mem_ball_self hr⟩) (g := f)).1
      (h3.congr fun s => (hf (γ s)).symm).continuousAt

/-- **The value of a basic form** is integrable on the space of the solutions up to gauge
equivalence. -/
theorem IsRegularUpTo.integrable_value (hk : k ≤ 7) (hE' : finrank ℝ E' = 3) :
    Integrable (fun q => P.problem.value o.sgn (Ω.onPairs Unit)
      (q.exists_mk_eq.choose.parameter, q.exists_mk_eq.choose.field))
        (P.problem.volume (W.ofDimension P.problem x k) k) :=
  ⟨(hW.continuous_value hP hE hM ho hΩ).aestronglyMeasurable,
    (hW.lintegral_value_ne_top hk hE hE' hM o hΩ).lt_top⟩

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
