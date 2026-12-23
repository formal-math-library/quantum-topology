/-
Framings of the orientation operators over a bifold on weighted Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PairSymbol
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.PathLimit
import Canon.Lemmas.FurtherProofs.Orbifold.SobolevSpaces.Borders
import Canon.Lemmas.FurtherProofs.SingularSigns.Framings

/-!
# Framings on weighted Sobolev spaces over a bifold

The orientation operators over the cylinder on a closed bifold act on smooth sections which decay
late and grow slowly early, and on Sobolev spaces with a small exponential weight.  Vectors and
functions with compact support frame such an operator on the Sobolev spaces if and only if they
frame it on the smooth sections, and then the relative signs agree.  So framings exist and do not
depend on the weight.

## Main definition

* `FurtherProofs.Orbifold.Official.IsSlidingFamily`: operators whose terms of order zero depend on
  two times.

## Main results

* `FurtherProofs.Orbifold.continuous_slidingOperator`: the operators over the cylinder.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.eventually_realises`: the operators on the
  Sobolev spaces are Fredholm.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.isFraming_iff`: framings.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.exists_isFraming`: framings exist.
* `FurtherProofs.Orbifold.Official.IsSlidingFamily.eventually_relSign_eq`: relative signs.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold MeasureTheory Module UniformSpace InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible
open FloerAnalysis.Orientation (Realisation)
open SingularInstanton (Border IsLinearOn relSign)
open SpectralFlow (SolvableOperator)
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot (HasSmoothCore IsPathOperator IsSlidingTerm IsSlowSpace
  continuous_diagonal fasterPart fasterPart_le hasSmoothCore_of_isDirac hessianMap_hessianMap
  imaginary inner_pairSymbol isDirac_neg pairSymbol pairsIn relSign_eq_of_le valuesIn)
open FurtherProofs.InstantonKnot.Official (isLinearMap_testForms sobolevSubmodule testClass
  testSections_subset testSubmodule)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.Orbifold

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
private local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V}

/-- **The operators over the cylinder** depend continuously on the times of their terms. -/
theorem continuous_slidingOperator (β : Fin n → V →L[ℝ] V)
    (B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)))
    (δ : ℝ) {p q : ℝ → ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x => slidingOperator β B δ (p x) (q x) :=
  continuous_const.add ((continuous_const.clm_comp ((F.sliceTerm.continuous.comp
    ((continuous_diagonal _).comp (hp.prodMk hq))).clm_comp continuous_const)).clm_comp
      continuous_const)

end Continuity

namespace Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Coord 3) H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}
  {P : BifoldBundle A} [CompactSpace M] [T2Space M]

/-- The manifold carries the Borel sets. -/
private local instance : MeasurableSpace M := borel M

/-- The manifold carries the Borel sets. -/
private local instance : BorelSpace M := ⟨rfl⟩

variable (g : BifoldMetric A) (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i))
  {B : FrameOneForm A} (hB : P.IsConnection B)

/-- The smooth pairs of a section and a 1-form. -/
abbrev SmoothPair : Type _ := SmoothSection (quaternionBundle g ho hA hB).imaginaryPairs

/-- The Hessian of the reference connection, up to its sign. -/
abbrev referenceOperator : End ℝ (SmoothPair g ho hA hB) :=
  -(quaternionBundle g ho hA hB).hessian (quaternionBundle g ho hA hB).isConnection_zero.1

/-- The operators `D p q` on sections over the cylinder have the terms `K (t + p, t + q)`. -/
def IsSlidingFamily (K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
      Completion (SmoothPair g ho hA hB)))
    (D : EReal → EReal → FramePairPath A → FramePairPath A) : Prop :=
  ∃ (hT : SolvableOperator (referenceOperator g ho hA hB))
    (k k' : EReal → EReal → End ℝ (SmoothPair g ho hA hB)), IsSlidingTerm hT k K ∧
      (∀ p q (v : SmoothPair g ho hA hB), (K (p, q)).adjoint v = k' p q v) ∧
        ∀ p q, IsPathOperator (referenceOperator g ho hA hB)
          (fun t => k (t + p) (t + q)) (orientingPath g ho hA hB) (D p q)

variable {g ho hA hB}

private theorem exists_isDirac : ∃ b c,
    (quaternionBundle g ho hA hB).imaginaryPairs.readings.IsDirac
      (finBasis ℝ (EuclideanSpace ℝ (Fin 3))) (referenceOperator g ho hA hB) b c :=
  let ⟨_, _, h⟩ := QuaternionBundle.exists_isDirac_hessian
    (quaternionBundle g ho hA hB).isConnection_zero.1
  ⟨_, _, isDirac_neg h⟩

variable (hT : SolvableOperator (referenceOperator g ho hA hB))

/-- **The sections of the orientation operators** are the slow paths. -/
theorem isSlowSpace_referenceOperator : IsSlowSpace hT (orientingPath g ho hA hB) 0 :=
  let ⟨_, _, h⟩ := exists_isDirac (hB := hB)
  isSlowSpace_orientingPath g ho hA hB h

private theorem hasSmoothCore_referenceOperator : HasSmoothCore hT :=
  let ⟨_, _, h⟩ := exists_isDirac (hB := hB)
  hasSmoothCore_of_isDirac h

private theorem pairSymbol_pairSymbol (i j : Fin 3)
    (p : pairsIn imaginary (valuesIn 3 imaginary)) : pairSymbol i (pairSymbol j p) +
      pairSymbol j (pairSymbol i p) = (if i = j then (-2 : ℝ) else 0) • p :=
  Subtype.ext (hessianMap_hessianMap i j p.1)

variable (g ho hA hB) in
/-- **Smooth sections with compact support** are dense. -/
private theorem dense_testSections [IsManifold I ∞ M] [BoundarylessManifold I M] (δ : ℝ) :
    Dense {w | ∃ f : sobolevSubmodule P δ 0,
      (f : SectionClass A) ∈ Submodule.Quotient.mk '' testSections P ∧
        (sobolevRealisation g ho hA hB δ).tgt f = w} := by
  refine ((MetricBundle.denseRange_jetValue _).comp (denseRange_emb_testClass g ho hA hB δ)
    (ContinuousLinearMap.continuous _)).mono ?_
  rintro _ ⟨φ, rfl⟩
  exact ⟨testClass P δ 0 φ, ⟨φ, φ.2, rfl⟩,
    ((exists_realisation g ho hA hB δ).choose_spec.2.2.2.1 (testClass P δ 1 φ)).symm⟩

namespace IsSlidingFamily

variable {K : C(EReal × EReal, Completion (SmoothPair g ho hA hB) →L[ℝ]
    Completion (SmoothPair g ho hA hB))}
  {D : EReal → EReal → FramePairPath A → FramePairPath A}
  (h : IsSlidingFamily g ho hA hB K D)

include h

/-- The operators keep smooth sections with compact support. -/
theorem mem_testSections (p q : EReal) {φ : FramePairPath A} (hφ : φ ∈ testSections P) :
    D p q φ ∈ testSections P := by
  obtain ⟨hT, k, k', h1, -, h2⟩ := h
  let u : orientingSubmodule P := ⟨φ, testSections_subset hφ⟩
  obtain ⟨w, hw⟩ := (isSlowSpace_referenceOperator hT).exists_solvesPath
    (hasSmoothCore_referenceOperator hT) (h1.isOrderZero p q) u
  rw [h2 p q u w hw]
  obtain ⟨-, -, R, hR⟩ := id hφ
  refine ⟨w.2.1, fun i => (w.2.2.1 i).1.prodMk (contDiffOn_pi.2 (w.2.2.1 i).2), R, fun t ht => ?_⟩
  have h3 {s : ℝ} (hs : R < |s|) : orientingPath g ho hA hB u s = 0 :=
    (congrArg (pairEquiv g ho hA hB) (Subtype.ext (hR s hs))).trans (map_zero _)
  have h4 := (hw t).unique ((hasDerivAt_const t 0).congr_of_eventuallyEq
    ((continuous_abs.continuousAt.eventually_const_lt ht).mono fun s hs =>
      (congrArg _ (h3 hs)).trans Completion.coe_zero))
  rw [h3 ht, map_zero, map_zero, add_zero, sub_zero, ← Completion.coe_zero] at h4
  exact (symm_orientingPath g ho hA hB w t).symm.trans (congrArg Subtype.val
    ((congrArg (pairEquiv g ho hA hB).symm (Completion.coe_injective _ h4)).trans (map_zero _)))

/-- The operators are linear on smooth sections. -/
theorem isLinearMap (p q : EReal) : IsLinearMap ℝ fun u : orientingSubmodule P => D p q u := by
  obtain ⟨hT, k, k', h1, -, h2⟩ := h
  exact (isSlowSpace_referenceOperator hT).isLinearMap (hasSmoothCore_referenceOperator hT)
    (h1.isOrderZero p q) (h2 p q)

variable {hT}

/-- **The operators on fast paths** are realised by Fredholm operators. -/
theorem eventually_realises_fasterSpaces
    (hΦ : IsSlowSpace hT (orientingPath g ho hA hB) 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) (p q : EReal),
      IsFredholm (slidingOperator pairSymbol K δ p q) ∧
        (IsSlowSpace.fasterSpaces hΦ hδ).Realises (D p q) (slidingOperator pairSymbol K δ p q) := by
  obtain ⟨_, k, k', h1, h2, h3⟩ := h
  exact IsSlidingTerm.eventually_realises h1 h2 (hasSmoothCore_referenceOperator hT) hΦ h3
    (quaternionBundle g ho hA hB).isParallelSymbol_imaginaryPairs inner_pairSymbol
    pairSymbol_pairSymbol (congrArg Neg.neg (QuaternionBundle.hessian_eq_operator _).symm)

variable (hT) in
/-- Framings of fast paths are framings of all slow paths. -/
private theorem eventually_isFraming_fasterPart_iff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal)
    {b : Border (FramePairPath A) (FramePairPath A)}, IsTestBorder P b →
      (b.IsFraming (D p q) (fasterPart hT (orientingPath g ho hA hB) δ)
          (fasterPart hT (orientingPath g ho hA hB) δ) (testForms A) ↔
        b.IsFraming (D p q) (weightedSections P) (weightedSections P) (testForms A)) := by
  obtain ⟨_, k, k', h1, h2, h3⟩ := h
  filter_upwards [IsSlidingTerm.eventually_isFraming h1 h2 (hasSmoothCore_referenceOperator hT)
      (isSlowSpace_referenceOperator hT) h3
      (quaternionBundle g ho hA hB).isParallelSymbol_imaginaryPairs inner_pairSymbol
      pairSymbol_pairSymbol (congrArg Neg.neg (QuaternionBundle.hessian_eq_operator _).symm)
      fun l => isLinearMap_testForms, h1.eventually_gains h2 (hasSmoothCore_referenceOperator hT)
      (isSlowSpace_referenceOperator hT) h3] with δ h4 h5 p q b hb
  exact ⟨h4 p q, fun h6 => (h5 p q).isFraming fasterPart_le h6 fun j =>
    testSections_subset_fasterPart (isSlowSpace_referenceOperator hT) (hb.1 j)⟩

variable [IsManifold I ∞ M] [BoundarylessManifold I M]

/-- **The operators on the Sobolev spaces** are Fredholm for all small weights. -/
theorem eventually_realises : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q,
    IsFredholm (slidingOperator pairSymbol K δ p q) ∧
      (sobolevRealisation g ho hA hB δ).Realises (extend P δ (D p q))
        (slidingOperator pairSymbol K δ p q) := by
  obtain ⟨hT, -⟩ := id h
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces
    (isSlowSpace_referenceOperator hT)] with δ hδ h1 p q
  exact ⟨(h1 hδ p q).1, realises_extend g ho hA hB (isSlowSpace_referenceOperator hT) hδ
    (h1 hδ p q).2 fun φ => h.mem_testSections p q⟩

/-- The operators on the Sobolev spaces are linear for all small weights. -/
theorem eventually_isLinearOn (p q : EReal) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    IsLinearOn (extend P δ (D p q)) (sobolevSpace P δ 1) (sobolevSpace P δ 0) :=
  h.eventually_realises.mono fun _ h =>
    (sobolevRealisation g ho hA hB _).isLinearOn (h p q).2

/-- **Framings for a small weight** are framings of smooth sections. -/
theorem eventually_isFraming_iff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal)
    {b : Border (FramePairPath A) (FramePairPath A)}, IsTestBorder P b →
      ((classBorder b).IsFraming (extend P δ (D p q)) (sobolevSpace P δ 1) (sobolevSpace P δ 0)
          (classForms A) ↔
        b.IsFraming (D p q) (weightedSections P) (weightedSections P) (testForms A)) := by
  obtain ⟨hT, -⟩ := id h
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces
    (isSlowSpace_referenceOperator hT), h.eventually_isFraming_fasterPart_iff hT]
    with δ hδ h1 h2 p q b hb
  exact (isFraming_classBorder_iff g ho hA hB (isSlowSpace_referenceOperator hT) hδ (h1 hδ p q).2
    (h1 hδ p q).1 (fun φ => h.mem_testSections p q) hb).trans (h2 p q hb)

/-- **Framings for all small weights** are framings of smooth sections. -/
theorem isFraming_iff (p q : EReal) {b : Border (FramePairPath A) (FramePairPath A)} :
    IsFraming P (D p q) b ↔ IsTestBorder P b ∧
      b.IsFraming (D p q) (weightedSections P) (weightedSections P) (testForms A) :=
  and_congr_right fun hb => ⟨fun h1 =>
    let ⟨_, h2, h3⟩ := (h1.and h.eventually_isFraming_iff).exists
    (h3 p q hb).1 h2, fun h1 => h.eventually_isFraming_iff.mono fun _ h2 => (h2 p q hb).2 h1⟩

/-- **Framings exist.** -/
theorem exists_isFraming (p q : EReal) : ∃ b, IsFraming P (D p q) b := by
  obtain ⟨δ, h1, h2⟩ := (h.eventually_realises.and h.eventually_isFraming_iff).exists
  obtain ⟨c, hc, hψ, hQ⟩ := Realisation.exists_isFraming_of_dense (h1 p q).2 (h1 p q).1
    (dense_testSections g ho hA hB δ) subset_rfl (sobolevRealisation g ho hA hB δ).forms_separate
  choose φ hφ hψ using hψ
  choose r hr hQ using hQ
  refine ⟨⟨c.m, c.n, φ, fun u i => r i u, c.M⟩, (h.isFraming_iff p q).2 ⟨⟨hφ, hr⟩,
    (h2 p q ⟨hφ, hr⟩).1 ?_⟩⟩
  have h3 : classBorder ⟨c.m, c.n, φ, fun u i => r i u, c.M⟩ = c :=
    congrArg₂ (fun ψ Q => (⟨c.m, c.n, ψ, Q, c.M⟩ : Border (SectionClass A) (SectionClass A)))
      (funext hψ) (funext fun u => funext fun i => (congrFun (hQ i) u).symm)
  rwa [h3]

/-- **Relative signs for a small weight** are those of smooth sections. -/
theorem eventually_relSign_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (p q : EReal)
    {b c : Border (FramePairPath A) (FramePairPath A)}, IsTestBorder P b → IsTestBorder P c →
      relSign (extend P δ (D p q)) (sobolevSpace P δ 1) (sobolevSpace P δ 0) (classForms A)
          (classBorder b) (classBorder c) =
        relSign (D p q) (weightedSections P) (weightedSections P) (testForms A) b c := by
  obtain ⟨hT, -⟩ := id h
  have hΦ := isSlowSpace_referenceOperator hT
  filter_upwards [self_mem_nhdsWithin, h.eventually_realises_fasterSpaces hΦ, h.eventually_realises,
    h.eventually_isFraming_iff, h.eventually_isFraming_fasterPart_iff hT]
    with δ hδ h1 h2 h3 h4 p q b c hb hc
  by_cases h5 : b.IsFraming (D p q) (weightedSections P) (weightedSections P) (testForms A) ∧
      c.IsFraming (D p q) (weightedSections P) (weightedSections P) (testForms A)
  · have h6 := (h4 p q hb).2 h5.1
    have h7 := (h4 p q hc).2 h5.2
    obtain ⟨hL, hD⟩ := h1 hδ p q
    obtain ⟨σ, s, s', hσ, hs, hs', h8⟩ := hD.exists_relSign_eq_mul hL h6 h7
    exact (Realisation.HasSign.relSign_eq
      ((hasSign_classBorder_iff g ho hA hB hΦ hδ hD hσ rfl hb).2 hs)
      ((hasSign_classBorder_iff g ho hA hB hΦ hδ hD hσ rfl hc).2 hs') (h2 p q).2 hσ rfl
      (fun i => ⟨_, hb.2 i, rfl⟩) fun i => ⟨_, hc.2 i, rfl⟩).trans
        (h8.symm.trans (relSign_eq_of_le fasterPart_le h5.1 h5.2 h6 h7))
  · rw [relSign, relSign, if_neg fun h6 => h5 ⟨(h3 p q hb).1 h6.1, (h3 p q hc).1 h6.2.1⟩,
      if_neg fun h6 => h5 ⟨h6.1, h6.2.1⟩]

end IsSlidingFamily

end Official

end FurtherProofs.Orbifold
