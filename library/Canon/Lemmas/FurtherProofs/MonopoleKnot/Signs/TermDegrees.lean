/-
Degrees of the limits of the linearised monopole equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LineDegrees
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Orientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedLabels
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceSigns

/-!
# Degrees of the limits over a cylinder

The parity of an operator over a cylinder is the sum of the degrees of its two limits.  The operator
which orients a critical point has a complex linear early limit, and its late limit is connected
with the linearised equations at the monopole below the point.  So the degree of a monopole is the
parity of the framing.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.toTerm`: operators on triples as terms over the slice.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDegree d`: the function `d` gives the degrees.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.isComplexTerm_toTerm`: **the early limits** of the
  operators which orient critical points are complex linear.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isDegree`: **degrees exist**.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsDegree.eq_framing`: **the degree of a monopole**.
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace MonopoleFloer Module
open FarTopology.InstantonClosed (FrameFields)
open FarTopology.InstantonClosed.Cylinder (completionCongr completionCongr_coe)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction contMDiff_direction)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Complex

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- The complex linear part of the operator of a point commutes with the complex structure. -/
theorem exists_commute_extendedI
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsTame he u q)
    {c : BlownUp Y} (hc : IsConfiguration e c) (hr : c.radius ≠ 0) :
    ∃ J : End ℝ (FrameFields he SpinorPair),
      (∀ (w : Extended Y) (v : FrameFields he SpinorPair), extendedSection w = ⇑v →
        extendedSection (extendedI he u w) = ⇑(J v)) ∧
      ∀ K : End ℝ (FrameFields he SpinorPair), (∀ v : FrameFields he SpinorPair,
        extendedSection (deformedHessian he u q 1 c (extendedSection.symm ⇑v)) =
          ⇑(K v - freeOperator hn v)) →
        ∀ v, K (J v) - freeOperator hn (J v) = J (K v - freeOperator hn v) := by
  obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
  obtain ⟨J, -, hJJ, -, hI⟩ :=
    exists_extendedI_eq hu hu0 hn (solvableOperator_freeOperator hu hu0 hn)
  refine ⟨J, hI, fun K hK v => ?_⟩
  have key (v : FrameFields e.isFrame SpinorPair) := DFunLike.coe_injective ((hK v).symm.trans
    (extendedSection_deformedHessian hn (fun _ _ => extendedSection_extendedHessian hn
      hq.isSmoothMap hc hr) hI hJJ 1 v))
  have h (v : FrameFields e.isFrame SpinorPair) : J (J v) = -v := LinearMap.congr_fun hJJ v
  rw [key, key]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply,
    h, map_neg, map_sub, map_add, map_smul]
  module

end Complex

/-- An operator which commutes with a complex structure, carried along an isometry. -/
private theorem termCongr_sub_smul_add {S S' : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℝ S] [NormedAddCommGroup S'] [InnerProductSpace ℝ S'] {U : S ≃ₗᵢ[ℝ] S'}
    {T K J : End ℝ S} {A : End ℝ S'} {J' : S' → S'} {L : Completion S' → Completion S'}
    {B : Completion S →L[ℝ] Completion S} (hA : ∀ v, U (T v) = -A (U v)) (hB : ∀ v : S, B v = K v)
    (hJ : ∀ v, J' (U v) = U (J v)) (hL : ∀ v : S', L v = J' v)
    (h : ∀ v, K (J v) - T (J v) = J (K v - T v)) (η : ℝ) (v : S') :
    termCongr U (B - η • .id ℝ _) (J' v) + (A (J' v) : Completion S') =
      L (termCongr U (B - η • .id ℝ _) v + (A v : Completion S')) := by
  have h1 (v : S) : termCongr U (B - η • .id ℝ _) (U v) + (A (U v) : Completion S') =
      (U (K v - T v - η • v) : Completion S') := by
    rw [← completionCongr_coe, termCongr_apply, sub_apply, hB, smul_apply,
      ContinuousLinearMap.id_apply, ← Completion.coe_smul, ← Completion.coe_sub,
      completionCongr_coe, ← neg_neg (A (U v)), ← hA, ← Completion.coe_add, ← map_neg, ← map_add]
    congr 2
    abel
  obtain ⟨v, rfl⟩ := U.surjective v
  rw [hJ, h1, h1, hL, hJ, h, ← map_smul, ← map_sub]

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable (N : SliceDatum)

/-- Bounded operators on triples. -/
abbrev TripleTerm : Type := Completion (FrameFields N.isLocalFrameOn SpinorPair) →L[ℝ]
  Completion (FrameFields N.isLocalFrameOn SpinorPair)

/-- A bounded operator on triples as one on the sections over the slice. -/
def toTerm : N.TripleTerm →L[ℝ] N.ZeroTerm := termCongr N.sectionEquiv

variable {N} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction N.isLocalFrameOn N.field)}

/-- **The early limits** of the operators that orient critical points are complex linear, also after
a weight. -/
theorem isComplexTerm_toTerm {c : BlownUp N.Slice} (hc : IsConfiguration N.frame c)
    (hr : c.radius ≠ 0) {K : End ℝ (FrameFields N.isLocalFrameOn SpinorPair)}
    (hK : ∀ v : FrameFields N.isLocalFrameOn SpinorPair, extendedSection
      (deformedHessian N.isLocalFrameOn N.field N.perturbation 1 c (extendedSection.symm ⇑v)) =
        ⇑(K v - freeOperator hn v))
    {B : N.TripleTerm} (hB : ∀ v : FrameFields N.isLocalFrameOn SpinorPair, B v = K v) (η : ℝ) :
    N.IsComplexTerm (N.toTerm (B - η • .id ℝ _)) := by
  obtain ⟨J, hJ, h⟩ := exists_commute_extendedI N.contMDiff_field N.field_ne_zero hn N.isTame hc hr
  have h1 (v : FrameFields N.isLocalFrameOn SpinorPair) :
      N.isComplexField.sections (N.sectionEquiv v) = N.sectionEquiv (J v) := by
    have h2 := extendedSection.eq_symm_apply.2 (hJ _ v (extendedSection.apply_symm_apply ⇑v))
    refine DFunLike.ext _ _ fun y => (toSection_extendedI (extendedSection.symm ⇑v) y).symm.trans ?_
    exact congrArg (N.toSection · y) h2
  exact termCongr_sub_smul_add (U := N.sectionEquiv) (sectionEquiv_freeOperator (hn := hn)) hB h1
    N.isComplexField.term_coe (h K hK) η

/-- Operators which are bounded below are invertible over the cylinder. -/
theorem isInvertible_line_toTerm {B : N.TripleTerm} {c : ℝ} (hc : 0 < c)
    (h : IsHyperbolic (-freeOperator hn) B c) : (N.line (.const ℝ (N.toTerm B))).IsInvertible := by
  refine (isInvertible_line_iff _).2 (N.isParallelSymbol_slicePairSymbol.isInvertible_evolution
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol hc (h.termCongr fun v => ?_))
  exact (neg_eq_iff_eq_neg.1 (sectionEquiv_freeOperator v).symm).trans
    (map_neg N.sectionEquiv _).symm

/-- The operators over the cylinder with the terms `b` belong to the limits of `b`. -/
private theorem line_mem_lines {b : ℝ →ᵇ N.ZeroTerm} {β₀ β₁ : N.ZeroTerm}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁)) :
    N.line b ∈ N.lines 1 (one_mul 1) β₀ β₁ :=
  ⟨b, h₀.congr fun t => congrArg b (one_mul t).symm, h₁.congr fun t => congrArg b (one_mul t).symm,
    rfl⟩

/-- An invertible operator which extends an evolution operator gives the parity. -/
private theorem natCast_eq_of_corner_eq {b : ℝ →ᵇ N.ZeroTerm} {β₀ β₁ : N.ZeroTerm}
    (h₀ : Tendsto b atBot (𝓝 β₀)) (h₁ : Tendsto b atTop (𝓝 β₁)) {p q : ℕ}
    {S : N.pairs.cylinder.jets × (Fin p → ℝ) →L[ℝ]
      Lp SlicePair 2 N.metric.cylinder.volume × (Fin q → ℝ)}
    (hS : corner S = N.pairs.evolution slicePairSymbol b) (i : S.IsInvertible) {e : ZMod 2}
    (h : HasParity (N.lines 1 (one_mul 1) β₀ β₁) e) : ((p + q : ℕ) : ZMod 2) = e := by
  have h2 (x : N.pairs.cylinder.jets) : N.line b (N.pairJets.symm x) =
      N.pairLp.symm (N.pairs.evolution slicePairSymbol b x) :=
    (N.pairLp.symm_apply_eq.2 ((congrArg (N.pairs.evolution slicePairSymbol b)
      (N.pairJets.apply_symm_apply x).symm).trans (evolution_pairJets b _))).symm
  have h3 := Orientation.corner_carried_eq (a := N.pairJets.symm) (b := N.pairLp.symm)
    (D := fun _ : Unit => N.pairs.evolution slicePairSymbol b) (D' := fun _ : Unit => N.line b)
    (z := ()) (z' := ()) h2 hS
  exact h (mem_of_eq_of_mem h3 (line_mem_lines h₀ h₁)) (isInvertible_carried i)

variable (N) in
/-- The terms of order zero whose operators over the cylinder are invertible. -/
abbrev InvertibleTerm : Type := {β : N.ZeroTerm // (N.line (.const ℝ β)).IsInvertible}

/-- **The degrees of limits**: the parity of an operator over the cylinder is the sum of the degrees
of its limits. -/
structure IsDegree (d : N.InvertibleTerm → ZMod 2) : Prop where
  isLocallyConstant : IsLocallyConstant d
  hasParity (s t : N.InvertibleTerm) : HasParity (N.lines 1 (one_mul 1) s.1 t.1) (d s + d t)
  eq_zero (s : N.InvertibleTerm) :
    N.line (.const ℝ s.1) ∘L N.jetsI = N.lpI ∘L N.line (.const ℝ s.1) → d s = 0

variable (N) in
/-- Degrees exist. -/
theorem exists_isDegree : ∃ d : N.InvertibleTerm → ZMod 2, N.IsDegree d := by
  let β := Classical.arbitrary N.ComplexTerm
  have h := MetricBundle.exists_degree (Ψ := N.metric.cylinderEnd 1 (one_mul 1)) (F := N.pairs)
    (F' := N.spinc.pairs) (γ := pairSymbol) (L := slicePair.toContinuousLinearEquiv)
    (L' := slicePair.symm.toContinuousLinearEquiv) N.isIdentification_pairs (A := N.jetsI)
    (A' := N.lpI) (Y := fun _ => pairI) (Y' := fun _ => pairI) coeFn_jetValue_jetsI coeFn_lpI
    jetsI_comp_jetsI lpI_comp_lpI (β := fun s : N.InvertibleTerm => s.1) continuous_subtype_val
    (fun s => s.2) (s₀ := ⟨β.1, β.2.2⟩) (line_comp_jetsI β.2.1)
  exact h.imp fun d hd => ⟨hd.1, hd.2.1, hd.2.2⟩

variable {hT : SolvableOperator (freeOperator hn)} {d : N.InvertibleTerm → ZMod 2}

/-- **A framing of the operator of a critical point** gives the degree of its late limit. -/
private theorem IsDegree.eq_of_isFraming (hd : N.IsDegree d) {c : BlownUp N.Slice}
    (hc : IsConfiguration N.frame c) (hr : c.radius ≠ 0)
    {K₀ K₁ K₀' K₁' : End ℝ (FrameFields N.isLocalFrameOn SpinorPair)}
    {K K' : ℝ → End ℝ (FrameFields N.isLocalFrameOn SpinorPair)}
    (h : IsConvergingTerm hT K₀ K₁ K₀' K₁' K K')
    (hgap : ∀ τ x y, IsWeakEigenvector (-freeOperator hn + K₁') 0 τ x y → x = 0 ∧ y = 0)
    {s : ℝ → ℝ} (hK : ∀ t (v : FrameFields N.isLocalFrameOn SpinorPair),
      extendedSection (deformedHessian N.isLocalFrameOn N.field N.perturbation (s t) c
        (extendedSection.symm ⇑v)) = ⇑(K t v - freeOperator hn v))
    (hK₀ : ∀ v : FrameFields N.isLocalFrameOn SpinorPair,
      extendedSection (deformedHessian N.isLocalFrameOn N.field N.perturbation 1 c
        (extendedSection.symm ⇑v)) = ⇑(K₀ v - freeOperator hn v))
    {f : SingularInstanton.Border (ExtendedPath N.Slice) (ExtendedPath N.Slice)}
    (hf : f.IsFraming (pathOperator N.isLocalFrameOn N.field N.perturbation (fun _ => c) s)
      (weightedPaths N.Slice) (weightedPaths N.Slice) (evalForms N.Slice))
    {B₁ : N.TripleTerm} (hB₁ : ∀ v : FrameFields N.isLocalFrameOn SpinorPair, B₁ v = K₁ v)
    {t : N.InvertibleTerm} (ht : N.toTerm B₁ = t) : ((f.m + f.n : ℕ) : ZMod 2) = d t := by
  obtain ⟨C, -, C₁, hC, -, hC₁, -, hK₁, -⟩ := h.exists_isOrderZero
  obtain ⟨B₀, B, hB, hQ, hQ'⟩ := h.exists_isGappedTerm hgap
  have hBC : B = C := BoundedContinuousFunction.ext fun t => eq_of_forall_coe fun v =>
    (hB.isOrderZero.apply_coe t v).trans (hC.apply_coe t v).symm
  have hBC₁ : C₁ = B₁ := eq_of_forall_coe fun v => (hK₁ v).trans (hB₁ v).symm
  obtain ⟨η₁, hη₁, h1⟩ := exists_isFredholm hT B₀ hQ hQ'
  obtain ⟨η₂, hη₂, h2⟩ := exists_realises hT B₀
  obtain ⟨η₃, hη₃, h3⟩ := exists_isHyperbolic_sub_smul hT.toRegularOperator.neg hQ hQ'
  obtain ⟨η, hη, hle₁, hle₂, hle₃⟩ : ∃ η > 0, η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ :=
    ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), by simp, by simp, by simp⟩
  have hφ := hasRates_weightExponent η 0
  have h4 := h1 0 K B hB η hη hle₁ hφ
  have h5 := h2 0 K B hB η hη hle₂ hφ _
    (isLinearMap_pathOperator N.contMDiff_field N.field_ne_zero hK)
    (pathOperator_eq_iff N.contMDiff_field N.field_ne_zero hK)
  obtain ⟨b, hb, h6⟩ := h3 η hη hle₃
  obtain ⟨_, S, hS, -⟩ := h5.exists_hasSign h4 hf ⟨fun _ => 0⟩
  have h7 : C₁ - (0 : ℝ) • .id ℝ _ = B₁ :=
    (congrArg (C₁ - ·) (zero_smul ℝ _)).trans ((sub_zero C₁).trans hBC₁)
  have h8 := (tendsto_weightedTerm_atTop (U := N.sectionEquiv) hφ (hBC ▸ hC₁)).trans_eq
    (congrArg 𝓝 ((congrArg N.toTerm h7).trans ht))
  refine (natCast_eq_of_corner_eq (tendsto_weightedTerm_atBot hφ hB.tendsto_atBot) h8
    hS.toHasVectors.corner_eq hS.isInvertible
    (hd.hasParity ⟨_, isInvertible_line_toTerm hb h6⟩ t)).trans ?_
  exact (congrArg (· + d t) (hd.eq_zero _ (line_comp_jetsI
    (isComplexTerm_toTerm hc hr hK₀ hQ η)))).trans (zero_add _)

/-- Terms with a gap have an invertible operator over the cylinder. -/
private theorem isInvertible_line_of_hasGap (hT : SolvableOperator (freeOperator hn))
    {B : N.TripleTerm} (h : HasGap (freeOperator hn) 0 B) :
    (N.line (.const ℝ (N.toTerm B))).IsInvertible := by
  obtain ⟨c, hc, h⟩ := h.exists_isHyperbolic hT.toRegularOperator abs_zero.le
  have h1 : B - (0 : ℝ) • .id ℝ _ = B := (congrArg (B - ·) (zero_smul ℝ _)).trans (sub_zero _)
  exact isInvertible_line_toTerm hc (h1 ▸ h)

/-- The degree does not change along a path. -/
private theorem IsDegree.eq_of_continuous (hd : N.IsDegree d)
    (hT : SolvableOperator (freeOperator hn)) {b : unitInterval → N.TripleTerm} (hb : Continuous b)
    (hgap : ∀ z, HasGap (freeOperator hn) 0 (b z)) {s t : N.InvertibleTerm}
    (hs : N.toTerm (b 0) = s) (ht : N.toTerm (b 1) = t) : d s = d t := by
  have h1 (z : unitInterval) := isInvertible_line_of_hasGap hT (hgap z)
  have h2 : Continuous fun z => N.toTerm (b z) := N.toTerm.continuous.comp hb
  have h3 :=
    (hd.isLocallyConstant.comp_continuous (h2.subtype_mk h1)).apply_eq_of_preconnectedSpace 0 1
  have hs : s = ⟨_, h1 0⟩ := Subtype.ext hs.symm
  have ht : t = ⟨_, h1 1⟩ := Subtype.ext ht.symm
  exact (congrArg d hs).trans (h3.trans (congrArg d ht).symm)

/-- **The framing of a critical point** gives the degree of the pair below it. -/
theorem IsDegree.eq_framing (hd : N.IsDegree d) {c : BlownUp N.Slice}
    (hc : MonopoleFloer.IsNondegenerate N.isLocalFrameOn N.field N.perturbation c)
    (hr : c.radius ≠ 0) {f : SingularInstanton.Border (ExtendedPath N.Slice) (ExtendedPath N.Slice)}
    (hf : f.IsFraming (endOperator N.isLocalFrameOn N.field N.perturbation c)
      (weightedPaths N.Slice) (weightedPaths N.Slice) (evalForms N.Slice))
    (hx : IsSmoothField c.blowDown) {t : N.InvertibleTerm} (ht : N.limitTerm hx = t) :
    ((f.m + f.n : ℕ) : ZMod 2) = d t := by
  have hn := contMDiff_direction N.isLocalFrameOn N.field N.contMDiff_field N.field_ne_zero
  have h0 := exists_isConvergingTerm_endOperator N.contMDiff_field N.field_ne_zero hn N.isTame hc hr
  obtain ⟨hT, K₀, K₁, K₀', K₁', K, K', h, hgap, hK, hK'⟩ := h0
  have h1 := exists_isTrajectoryPath N.contMDiff_field N.field_ne_zero hT N.isTame
  obtain ⟨b, hb, -⟩ := h1
  obtain ⟨hb, hp, hg⟩ := hb c hc hr
  have h2 (v : FrameFields N.isLocalFrameOn SpinorPair) : b c 1 v = K₁ v :=
    hp.apply_one v _ ((hK' v).2 ▸ by simp [deformedHessian])
  refine (hd.eq_of_isFraming hc.1.1 hr h hgap hK (fun v => (hK' v).1) hf h2
    (t := ⟨_, isInvertible_line_of_hasGap hT (hg 1)⟩) rfl).trans ?_
  exact (hd.eq_of_continuous hT hb hg (s := t) ((termCongr_apply_zero hx rfl hp).trans ht) rfl).symm

end SliceDatum

end FurtherProofs.MonopoleKnot
