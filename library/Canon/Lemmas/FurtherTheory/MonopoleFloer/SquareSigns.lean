/-
The signs of four trajectories which form a square.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SwitchedPoints
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.TrajectorySigns

/-!
# Signs of the sides of a square

Four paths in the blow-up of the configuration space join four critical points like the sides of a
square.  Framings of the operators of the critical points give signs of the paths.  The product of
the four signs does not depend on these framings: it is the product of the coherent signs of the
borders of the paths.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasGappedTerms hT q γ B`: the terms along a path.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_trajectorySigns_square`
-/

open Set Module Filter Topology UniformSpace Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open Supplements (IsGluingSign)
open SpectralFlow (SolvableOperator)
open SeibergWitten (direction)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Terms

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
  {hT : SolvableOperator (freeOperator (he := he) hn)}
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {γ γ' : EReal → BlownUp Y}
  {K N K' N' : EReal → End ℝ (FrameFields he SpinorPair)}
  {k k' : EReal → EReal → End ℝ (FrameFields he SpinorPair)}
  {B B' : C(EReal × EReal, Completion (FrameFields he SpinorPair) →L[ℝ]
    Completion (FrameFields he SpinorPair))}

omit [T2Space Y]

omit [CompactSpace Y] in
/-- The operators of a point are determined. -/
theorem HaveOperators.eq_of_eq {s : ℝ} (h : HaveOperators q γ hn s K)
    (h' : HaveOperators q γ' hn s K') {b b' : EReal} (hb : γ b = γ' b') : K b = K' b' :=
  LinearMap.ext fun v => sub_left_inj.1 <| FrameFields.ext' <|
    (h b v).symm.trans ((congrArg (fun c => extendedSection (deformedHessian he u q s c
      (extendedSection.symm ⇑v))) hb).trans (h' b' v))

/-- The terms of a point are determined. -/
theorem AreSwitchedTerms.eq_of_eq (h : AreSwitchedTerms hT q γ K N k B)
    (h' : AreSwitchedTerms hT q γ' K' N' k' B') {b b' : EReal} (hb : γ b = γ' b') (a : EReal) :
    B (a, b) = B' (a, b') := by
  refine ContinuousLinearMap.ext fun x => ?_
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (B (a, b)).continuous (B' (a, b')).continuous
  | ih v =>
    rw [h.isSquareTerm.apply_coe, h'.isSquareTerm.apply_coe,
      h.haveOperators_zero.eq_of_eq h'.haveOperators_zero hb,
      h.haveOperators_one.eq_of_eq h'.haveOperators_one hb]

end Terms

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {β : Fin n → V →L[ℝ] V} {𝓛 𝓒 : Type*}
  {b : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- Coherent signs between complex linear limits are complex signs, up to one sign for each. -/
private theorem areLineSigns_multiple
    {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
    (hσ : AreLineSigns (cylinderSymbol β) (.id ℝ V) (.id ℝ V) F.isIdentification_translate b σ)
    {A : F.cylinder.jets →L[ℝ] F.cylinder.jets}
    {A' : Lp V 2 Ψ.frame.cylinder.volume →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume}
    {Y : Ψ.Slice → V →L[ℝ] V} (hA : ∀ u, F.cylinder.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume]
      fun p => Y p.2 (F.cylinder.jetValue u p))
    (hA' : ∀ f, A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (f p))
    (hAA : A ∘L A = -.id ℝ F.cylinder.jets) (hAA' : A' ∘L A' = -.id ℝ _) (c : 𝓒 → 𝓛)
    (hc : ∀ s, F.evolution β (.const ℝ (b (c s))) ∘L A =
      A' ∘L F.evolution β (.const ℝ (b (c s)))) :
    ∃ ρ : 𝓒 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (F.lineOperators F.cylinder (cylinderSymbol β) (.id ℝ V) (.id ℝ V) (b (c s)) (b (c t)))
        (complexSigns A A') (σ (c s) (c t)) := by
  simp only [MetricBundle.evolution_eq_lineOperator] at hc
  obtain ⟨ρ, hρ, h⟩ := MetricBundle.exists_isMultiple_complexSigns F.isIdentification_translate hA
    hA' hAA hAA' (β := fun s => b (c s)) (fun s => hσ.isInvertible (c s)) hc
      (σ := fun s t => σ (c s) (c t)) (fun s t => hσ.orients _ _) fun r s t => hσ.multiplies _ _ _
  exact ⟨ρ, hρ, fun s t => (h s t).symm (by rw [mul_mul_mul_comm, hρ, hρ, one_mul])⟩

end Lines

namespace SliceDatum

attribute [local instance] normedSections innerSections

variable {D : SliceDatum} {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞
    (direction D.isLocalFrameOn D.field)} {hT : SolvableOperator (freeOperator hn)}
  {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}

/-- The terms `B` belong to the path `γ`, and there is a gap at its late end. -/
def HasGappedTerms (hT : SolvableOperator (freeOperator hn))
    (q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice) (γ : EReal → BlownUp D.Slice)
    (B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))) : Prop :=
  ∃ K N k, AreSwitchedTerms hT q γ K N k B ∧
    ∀ τ x y, IsWeakEigenvector (-freeOperator hn + k ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0

section Equal

variable {B B' : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
    Completion (FrameFields D.isLocalFrameOn SpinorPair))}

/-- Equal terms are equal on the slice. -/
theorem sliceTerms_congr {z z' : EReal × EReal} (h : B z = B' z') (δ : ℝ) :
    D.sliceTerms B δ z = D.sliceTerms B' δ z' := by
  have h1 : D.sliceTerms B δ z = termCongr D.sectionEquiv (B z - δ • .id ℝ _) :=
    weightedTerms_apply (Ψ := D.metric.earlyEnd) (F := D.pairs) δ _
  rw [h] at h1
  exact h1.trans (weightedTerms_apply (Ψ := D.metric.earlyEnd) (F := D.pairs) δ _).symm

/-- Equal terms give equal operators over the cylinder. -/
theorem cylinderOperator_congr {a b a' b' : EReal}
    (h : ∀ t : ℝ, B (t + a, t + b) = B' (t + a', t + b')) (δ : ℝ) :
    D.cylinderOperator B δ a b = D.cylinderOperator B' δ a' b' := by
  rw [SliceDatum.cylinderOperator_eq, SliceDatum.cylinderOperator_eq,
    show diagonal B a b = diagonal B' a' b' from BoundedContinuousFunction.ext fun t => by
      rw [diagonal_apply, diagonal_apply, h]]

private theorem HasGappedTerms.eq_of_eq {γ γ' : EReal → BlownUp D.Slice}
    (h : HasGappedTerms hT q γ B) (h' : HasGappedTerms hT q γ' B') {b b' : EReal} (hb : γ b = γ' b')
    (a : EReal) : B (a, b) = B' (a, b') := by
  obtain ⟨K, N, k, h, -⟩ := h
  obtain ⟨K', N', k', h', -⟩ := h'
  exact h.eq_of_eq h' hb a

end Equal

/-- Coherent signs between complex linear limits are complex signs, up to one sign for each. -/
private theorem AreSigns.exists_forall_isMultiple {𝓛 𝓒 : Type} {β : 𝓛 → D.ZeroTerm}
    {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets (Lp SlicePair 2 D.metric.cylinder.volume)}
    (hσ : D.AreSigns β σ) (c : 𝓒 → 𝓛) (hc : ∀ s, D.IsComplexTerm (β (c s))) :
    ∃ ρ : 𝓒 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (D.cylinderOperators (β (c s)) (β (c t)))
        (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) (σ (c s) (c t)) := by
  have h1 (s : 𝓒) := D.isComplexField.evolution_comp_jetsI D.isParallelSymbol_slicePairSymbol
    inner_slicePairSymbol slicePairSymbol_slicePairSymbol (b := .const ℝ (β (c s))) fun _ => hc s
  have h2 := D.isComplexField.coeFn_jetValue_jetsI
  have h3 := D.isComplexField.jetsI_comp_jetsI
  have h4 := D.isComplexField.lpI_comp_lpI
  exact areLineSigns_multiple (Ψ := D.metric.earlyEnd) (F := D.pairs)
    (β := slicePairSymbol) (b := β) (σ := σ) hσ (A := D.isComplexField.jetsI)
      (A' := D.isComplexField.lpI) (Y := fun _ => slicePairI) h2 coeFn_lpI_isComplexField h3 h4
        c h1

section Sides

variable {γ : EReal → BlownUp D.Slice}
  {B : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))}
  {b f g : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}
  (h : HasGappedTerms hT q γ B)
  (hb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γ t) fun _ => 0)
    (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
  (hf : f.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊥)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))
  (hg : g.IsFraming (endOperator D.isLocalFrameOn D.field q (γ ⊤)) (weightedPaths D.Slice)
    (weightedPaths D.Slice) (evalForms D.Slice))

include h

/-- The corners of a path are invertible, and the first of them are complex linear. -/
private theorem HasGappedTerms.eventually_corners : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r j : Bool,
    (D.pairs.evolution slicePairSymbol
      (.const ℝ (D.sliceTerms B δ (cond r ⊤ ⊥, cond j ⊤ ⊥)))).IsInvertible ∧
    D.IsComplexTerm (D.sliceTerms B δ (⊥, cond j ⊤ ⊥)) := by
  obtain ⟨K, N, k, h, -⟩ := h
  filter_upwards [eventually_all.2 fun r => eventually_all.2 fun j =>
    eventually_isInvertible_sliceTerms h.isSquareTerm h.adjoint_apply (cond r ⊤ ⊥, cond j ⊤ ⊥)]
    with δ hδ r j
  exact ⟨hδ r j, isComplexTerm_sliceTerms h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    δ _⟩

include hb in
private theorem HasGappedTerms.eventually_isSigned : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ,
    ∃ s, IsSigned hδ (D.cylinderOperator B δ ⊤ 0) σ b s := by
  obtain ⟨K, N, k, h, -⟩ := h
  rw [← switchedOperator_top_zero] at hb
  exact eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    h.adjoint_apply _ _ hb

include hf hg in
private theorem HasGappedTerms.eventually_isSigned_ends : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) σ τ,
    (∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊥) σ f s) ∧
      ∃ s, IsSigned hδ (D.cylinderOperator B δ 0 ⊤) τ g s := by
  obtain ⟨K, N, k, h, -⟩ := h
  rw [← switchedOperator_zero_bot] at hf
  rw [← switchedOperator_zero_top] at hg
  filter_upwards [eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    h.adjoint_apply _ _ hf, eventually_exists_isSigned h.haveOperators_zero h.haveOperators_one
      h.isSquareTerm h.adjoint_apply _ _ hg] with δ h1 h2 hδ σ τ
  exact ⟨h1 hδ σ, h2 hδ τ⟩

include hb hf hg in
private theorem HasGappedTerms.eventually_iff : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type}
    {β : 𝓛 → D.ZeroTerm} {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets
      (Lp SlicePair 2 D.metric.cylinder.volume)},
    D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms B δ (⊤, ⊥) →
    β x' = D.sliceTerms B δ (⊥, ⊥) → β y = D.sliceTerms B δ (⊤, ⊤) →
    β y' = D.sliceTerms B δ (⊥, ⊤) →
    ∀ {e sb sf sg : ℤ}, IsMultiple e (D.cylinderOperators (β y') (β x'))
        (complexSigns D.isComplexField.jetsI D.isComplexField.lpI) (σ y' x') →
      IsSigned hδ (D.cylinderOperator B δ ⊤ 0) (σ y x) b sb →
      IsSigned hδ (D.cylinderOperator B δ 0 ⊥) (σ x x') f sf →
      IsSigned hδ (D.cylinderOperator B δ 0 ⊤) (σ y y') g sg → ∀ s,
        IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γ t) b f g s ↔
          s = (-1) ^ (b.m * (f.m + f.n)) * (sb * sf * (e * sg)) := by
  obtain ⟨K, N, k, h, hgap⟩ := h
  exact eventually_isGluingSign_iff.{0} h.haveOperators_zero h.haveOperators_one h.isSquareTerm
    h.adjoint_apply hgap hb hf hg

end Sides

variable {γb γc γf γg : EReal → BlownUp D.Slice}
  {Bb Bc Bf Bg : C(EReal × EReal, Completion (FrameFields D.isLocalFrameOn SpinorPair) →L[ℝ]
      Completion (FrameFields D.isLocalFrameOn SpinorPair))}
  {b c f g f₀₀ f₁₀ f₀₁ f₁₁ : Border (ExtendedPath D.Slice) (ExtendedPath D.Slice)}

/-- **The product of the signs of the sides of a square.**  The paths `γf` and `γb` lead from one
critical point to the opposite one, and so do the paths `γc` and `γg`.  The product of their signs
is the product `R` of the coherent signs of their borders, up to the parities of the framings. -/
theorem exists_trajectorySigns_square (hb : HasGappedTerms hT q γb Bb)
    (hc : HasGappedTerms hT q γc Bc) (hf : HasGappedTerms hT q γf Bf)
    (hg : HasGappedTerms hT q γg Bg) (h₀₀ : γf ⊥ = γc ⊥) (h₁₀ : γf ⊤ = γb ⊥) (h₀₁ : γg ⊥ = γc ⊤)
    (h₁₁ : γg ⊤ = γb ⊤)
    (lb : b.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γb t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (lc : c.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γc t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (lf : f.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γf t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (lg : g.IsFraming (pathOperator D.isLocalFrameOn D.field q (fun t : ℝ => γg t) fun _ => 0)
      (weightedPaths D.Slice) (weightedPaths D.Slice) (evalForms D.Slice))
    (l₀₀ : f₀₀.IsFraming (endOperator D.isLocalFrameOn D.field q (γc ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (l₁₀ : f₁₀.IsFraming (endOperator D.isLocalFrameOn D.field q (γb ⊥)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (l₀₁ : f₀₁.IsFraming (endOperator D.isLocalFrameOn D.field q (γc ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice))
    (l₁₁ : f₁₁.IsFraming (endOperator D.isLocalFrameOn D.field q (γb ⊤)) (weightedPaths D.Slice)
      (weightedPaths D.Slice) (evalForms D.Slice)) {R : ℤ}
    (hR : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {β : 𝓛 → D.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction D.pairs.cylinder.jets
        (Lp SlicePair 2 D.metric.cylinder.volume)},
      D.AreSigns β σ → ∀ {x x' y y' : 𝓛}, β x = D.sliceTerms Bb δ (⊤, ⊥) →
      β x' = D.sliceTerms Bc δ (⊤, ⊥) → β y = D.sliceTerms Bb δ (⊤, ⊤) →
      β y' = D.sliceTerms Bc δ (⊤, ⊤) → ∀ {sb sc sf sg : ℤ},
        IsSigned hδ (D.cylinderOperator Bb δ ⊤ 0) (σ y x) b sb →
        IsSigned hδ (D.cylinderOperator Bc δ ⊤ 0) (σ y' x') c sc →
        IsSigned hδ (D.cylinderOperator Bf δ ⊤ 0) (σ x x') f sf →
        IsSigned hδ (D.cylinderOperator Bg δ ⊤ 0) (σ y y') g sg → sb * sf * (sc * sg) = R) :
    ∃ εb εc εf εg : ℤ,
      ((∀ s, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γb t) b f₁₀ f₁₁ s ↔
        s = εb) ∧
      (∀ s, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γc t) c f₀₀ f₀₁ s ↔
        s = εc) ∧
      (∀ s, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γf t) f f₀₀ f₁₀ s ↔
        s = εf) ∧
      ∀ s, IsGluingSign D.isLocalFrameOn D.field q (fun t : ℝ => γg t) g f₀₁ f₁₁ s ↔
        s = εg) ∧
      εb * εf * (εc * εg) = (-1) ^ (b.m * (f₁₀.m + f₁₀.n) + f.m * (f₀₀.m + f₀₀.n) +
        (c.m * (f₀₀.m + f₀₀.n) + g.m * (f₀₁.m + f₀₁.n))) * R := by
  have k1 := hb.eventually_iff lb l₁₀ l₁₁
  have k2 := hc.eventually_iff lc l₀₀ l₀₁
  have k3 := hf.eventually_iff lf (f := f₀₀) (g := f₁₀) (by rwa [h₀₀]) (by rwa [h₁₀])
  have k4 := hg.eventually_iff lg (f := f₀₁) (g := f₁₁) (by rwa [h₀₁]) (by rwa [h₁₁])
  obtain ⟨δ, ⟨⟨k1, k2, k3, k4⟩, hR⟩, ⟨c1, c2⟩, ⟨⟨s1, s2, s3, s4⟩, s5, s6⟩, hδ⟩ :=
    (((k1.and (k2.and (k3.and k4))).and hR).and ((hb.eventually_corners.and
      hc.eventually_corners).and (((hb.eventually_isSigned lb).and ((hc.eventually_isSigned lc).and
        ((hf.eventually_isSigned lf).and (hg.eventually_isSigned lg)))).and
          (hb.eventually_isSigned_ends l₁₀ l₁₁ |>.and (hc.eventually_isSigned_ends l₀₀ l₀₁))
            |>.and self_mem_nhdsWithin))).exists
  have hδ : 0 < δ := hδ
  let β (z : Bool × Bool × Bool) : D.ZeroTerm :=
    D.sliceTerms (cond z.2.1 Bb Bc) δ (cond z.1 ⊤ ⊥, cond z.2.2 ⊤ ⊥)
  have hβ (z) : (D.pairs.evolution slicePairSymbol (.const ℝ (β z))).IsInvertible ∧
      D.IsComplexTerm (β (false, z.2)) := by
    obtain ⟨r, i, j⟩ := z
    cases i
    · exact c2 r j
    · exact c1 r j
  obtain ⟨σ, hσ⟩ : ∃ σ, D.AreSigns β σ := exists_areLineSigns (Ψ := D.metric.earlyEnd)
    (F := D.pairs) (β := slicePairSymbol) (b := β) fun z => (hβ z).1
  obtain ⟨ρ, hρ, h1⟩ := AreSigns.exists_forall_isMultiple hσ (fun z : Bool × Bool => (false, z))
    fun z => (hβ (false, z)).2
  obtain ⟨sb, hsb⟩ := s1 hδ (σ (true, true, true) (true, true, false))
  obtain ⟨sc, hsc⟩ := s2 hδ (σ (true, false, true) (true, false, false))
  obtain ⟨sf, hsf⟩ := s3 hδ (σ (true, true, false) (true, false, false))
  obtain ⟨sg, hsg⟩ := s4 hδ (σ (true, true, true) (true, false, true))
  obtain ⟨⟨t₁₀, ht₁₀⟩, t₁₁, ht₁₁⟩ := s5 hδ (σ (true, true, false) (false, true, false))
    (σ (true, true, true) (false, true, true))
  obtain ⟨⟨t₀₀, ht₀₀⟩, t₀₁, ht₀₁⟩ := s6 hδ (σ (true, false, false) (false, false, false))
    (σ (true, false, true) (false, false, true))
  have e1 := k1 hδ hσ (x := (true, true, false)) (x' := (false, true, false))
    (y := (true, true, true)) (y' := (false, true, true)) rfl rfl rfl rfl (h1 _ _) hsb ht₁₀ ht₁₁
  have e2 := k2 hδ hσ (x := (true, false, false)) (x' := (false, false, false))
    (y := (true, false, true)) (y' := (false, false, true)) rfl rfl rfl rfl (h1 _ _) hsc ht₀₀ ht₀₁
  have h3 {B B'} {γ γ' : EReal → BlownUp D.Slice} (h : HasGappedTerms hT q γ B)
      (h' : HasGappedTerms hT q γ' B') {b b' : EReal} (hb : γ b = γ' b') (a : EReal) :
      D.sliceTerms B δ (a, b) = D.sliceTerms B' δ (a, b') := sliceTerms_congr (h.eq_of_eq h' hb a) δ
  have h4 {B B'} {b b' : EReal} (h : ∀ t : ℝ, B (t + 0, t + b) = B' (t + 0, t + b')) :
      D.cylinderOperator B δ 0 b = D.cylinderOperator B' δ 0 b' := cylinderOperator_congr h δ
  have e3 := k3 hδ hσ (x := (true, false, false)) (x' := (false, false, false))
    (y := (true, true, false)) (y' := (false, true, false)) (h3 hc hf h₀₀.symm ⊤)
      (h3 hc hf h₀₀.symm ⊥) (h3 hb hf h₁₀.symm ⊤) (h3 hb hf h₁₀.symm ⊥) (h1 _ _) hsf
        (h4 (b := ⊥) (b' := ⊥) (fun _ => hc.eq_of_eq hf h₀₀.symm _) ▸ ht₀₀)
          (h4 (b := ⊥) (b' := ⊤) (fun _ => hb.eq_of_eq hf h₁₀.symm _) ▸ ht₁₀)
  have e4 := k4 hδ hσ (x := (true, false, true)) (x' := (false, false, true))
    (y := (true, true, true)) (y' := (false, true, true)) (h3 hc hg h₀₁.symm ⊤)
      (h3 hc hg h₀₁.symm ⊥) (h3 hb hg h₁₁.symm ⊤) (h3 hb hg h₁₁.symm ⊥) (h1 _ _) hsg
        (h4 (b := ⊤) (b' := ⊥) (fun _ => hc.eq_of_eq hg h₀₁.symm _) ▸ ht₀₁)
          (h4 (b := ⊤) (b' := ⊤) (fun _ => hb.eq_of_eq hg h₁₁.symm _) ▸ ht₁₁)
  have h2 := hR hδ hσ (x := (true, true, false)) (x' := (true, false, false))
    (y := (true, true, true)) (y' := (true, false, true)) rfl rfl rfl rfl hsb hsc hsf hsg
  refine ⟨_, _, _, _, ⟨e1, e2, e3, e4⟩, ?_⟩
  have h3 {p s t e t' : ℤ} (h : IsUnit (p * (s * t * (e * t')))) : t * t = 1 ∧ t' * t' = 1 :=
    ⟨Int.isUnit_mul_self (isUnit_of_dvd_unit ⟨p * s * e * t', by ring⟩ h),
      Int.isUnit_mul_self (isUnit_of_dvd_unit ⟨p * s * e * t, by ring⟩ h)⟩
  obtain ⟨q₁₀, q₁₁⟩ := h3 ((e1 _).2 rfl).1
  obtain ⟨q₀₀, q₀₁⟩ := h3 ((e2 _).2 rfl).1
  rw [← h2, pow_add, pow_add, pow_add]
  refine Eq.trans ?_ (mul_one _)
  rw [← show t₁₀ * t₁₀ * (t₁₁ * t₁₁) * (t₀₀ * t₀₀ * (t₀₁ * t₀₁)) *
    (ρ (true, true) * ρ (true, true) * (ρ (true, false) * ρ (true, false)) *
      (ρ (false, true) * ρ (false, true) * (ρ (false, false) * ρ (false, false)))) = 1 by
        simp only [q₁₀, q₁₁, q₀₀, q₀₁, hρ, mul_one]]
  ring

end SliceDatum

end FurtherProofs.MonopoleKnot
