/-
The signs of framings of two operators of a critical connection which stand for one orientation.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowOrientations

/-!
# Signs of matching framings

The operator which orients a critical connection over a closed three-orbifold is complex linear at
early times: there it is the complex linear part of the linearised equation, or another complex
linear operator.  Complex framings of the operators between the two relate the framings of the two
operators.  Framings which are related have the same coherent sign after each small weight.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.eventually_realises_dolbeaultPart`: the operator with the
  end `∂̄ + ∂̄*` over the cylinder.
* `FurtherProofs.Orbifold.SlowOperators.eventually_exists_hasWeightedSign`: **the common sign.**
-/

open Filter Module Set UniformSpace
open SingularInstanton (Border)
open scoped BoundedContinuousFunction Manifold Quaternion RealInnerProductSpace Topology

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm IsBoundedTerm IsMultiple IsPathOperator
  IsSlidingTerm IsWeakEigenvector diagonal diagonal_apply hessianMap_hessianMap inner_pairSymbol
  isFraming_of_isComplexFraming pairSymbol switchTime tendsto_coe_add_atBot tendsto_coe_add_atTop
  tendsto_diagonal)

/-- Signs of one operator. -/
private theorem isMultiple_singleton {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℤ} {𝒟 : Set (E →L[ℝ] F)} {L : E →L[ℝ] F}
    {σ τ : BorderFunction E F} (h : IsMultiple r 𝒟 σ τ) (hL : L ∈ 𝒟) : IsMultiple r {L} σ τ :=
  fun _ _ R hR => h R (mem_singleton_iff.1 hR ▸ hL)

/-- Operators which agree on a dense subspace. -/
private theorem eq_of_coe {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {β γ : Completion S →L[ℝ] Completion S} (h : ∀ u : S, β u = γ u) : β = γ :=
  DFunLike.coe_injective (Completion.ext β.continuous γ.continuous h)

/-- The extensions of terms which change twice. -/
private theorem eq_of_isSlidingTerm {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
    {T P : End ℝ S} {hT : SpectralFlow.SolvableOperator T} {k : EReal → EReal → End ℝ S}
    {K M : C(EReal × EReal, Completion S →L[ℝ] Completion S)}
    (hK : IsSlidingTerm hT (fun p q => switchTime q • ((1 - switchTime p) • k ⊥ ⊥ +
      switchTime p • P) + (1 - switchTime q) • k ⊤ ⊤) K) (hM : IsSlidingTerm hT k M)
    {β β' γ : Completion S →L[ℝ] Completion S} (h1 : M (⊥, ⊥) = β') (h2 : M (⊤, ⊤) = β)
    (hγ : ∀ u : S, γ u = P u) (p q : EReal) : K (p, q) =
      switchTime q • ((1 - switchTime p) • β' + switchTime p • γ) + (1 - switchTime q) • β := by
  subst h1 h2
  refine eq_of_coe fun u => ?_
  rw [hK.apply_eq]
  simp only [_root_.add_apply, _root_.smul_apply, hγ, hM.apply_eq,
    LinearMap.add_apply, LinearMap.smul_apply, Completion.coe_add, Completion.coe_smul]

private theorem one_sub_smul_add {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℝ} (hr : r = 1)
    (x y : V) : (1 - r) • x + r • y = y := by
  simp [hr]

private theorem one_sub_smul_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℝ} (hr : r = 0)
    (x y : V) : (1 - r) • x + r • y = x := by
  simp [hr]

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth} {A : {B // N.term.IsCritical B}}
  {C : End ℝ (SmoothSection N.bundle.imaginaryPairs)} {K : C(EReal × EReal, N.ZeroTerm)}
  {γ₀ : N.ZeroTerm}

/-- The extensions of the terms of the operators between the two. -/
private theorem apply_eq (hK : IsSlidingTerm N.solvableOperator (hv.splitTerm A C) K)
    (hγ : ∀ u : SmoothSection N.bundle.imaginaryPairs, γ₀ u =
      ((C - N.bundle.hessian N.bundle.isConnection_zero.1) u :
        SmoothSection N.bundle.imaginaryPairs)) (p q : EReal) :
    K (p, q) = switchTime q • ((1 - switchTime p) • v.complexPart (N.term.limitTerm A.2.1) +
      switchTime p • γ₀) + (1 - switchTime q) • N.term.limitTerm A.2.1 :=
  (hv.exists_isTrajectoryTerm A.2.isTrajectory).elim fun _ hM => eq_of_isSlidingTerm hK
    hM.isSlidingTerm ((hM.apply_eq ⊥ ⊥).trans (one_sub_smul_add rfl _ _))
      ((hM.apply_eq ⊤ ⊤).trans (one_sub_smul_zero rfl _ _)) hγ p q

/-- Terms which change twice at late, early and finite times. -/
private theorem eq_diagonal {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : C(EReal × EReal, Z)} {x y z : Z} (h : ∀ p q, K (p, q) =
      switchTime q • ((1 - switchTime p) • y + switchTime p • z) + (1 - switchTime q) • x)
    {c d : ℝ →ᵇ Z} (hc : ∀ t : ℝ, c t = (1 - switchTime t) • x + switchTime t • y)
    (hd : ∀ t : ℝ, d t = (1 - switchTime t) • x + switchTime t • z) :
    (K (⊤, ⊤) = x ∧ K (⊤, ⊥) = y ∧ K (⊥, ⊥) = z) ∧ diagonal K ⊤ 0 = c ∧
      diagonal K (-1 : ℝ) 0 = d := by
  have h0 : switchTime ⊤ = 0 := rfl
  have h1 : switchTime ⊥ = 1 := rfl
  refine ⟨by simp [h, h0, h1], ?_, ?_⟩ <;> refine BoundedContinuousFunction.ext fun t => ?_ <;>
    rw [diagonal_apply, h, add_zero]
  · rw [EReal.coe_add_top, h0, hc]
    module
  · rw [hd]
    rcases le_total t 0 with ht | ht
    · have h2 : switchTime (t + (-1 : ℝ)) = 1 :=
        Real.smoothTransition.one_of_one_le (show 1 ≤ -(t + -1) by linarith)
      rw [h2]
      module
    · have h2 : switchTime t = 0 := Real.smoothTransition.zero_of_nonpos (neg_nonpos.2 ht)
      rw [h2]
      module

/-- The operators between two complex linear ones as operators with given limits. -/
private theorem line_mem_lines {ε : ℝ} {x y : N.ZeroTerm} (hx : x = K (⊤, ⊥) - ε • .id ℝ _)
    (hy : y = K (⊥, ⊥) - ε • .id ℝ _) :
    N.line (diagonal K 0 ⊥ - .const ℝ (ε • .id ℝ _)) ∈ N.lines (-1) x y := by
  subst hx hy
  have h1 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
  · exact ((tendsto_diagonal (tendsto_coe_add_atTop EReal.zero_ne_bot) h1).comp
      tendsto_neg_atBot_atTop).sub_const _
  · exact ((tendsto_diagonal (tendsto_coe_add_atBot EReal.zero_ne_top) h1).comp
      tendsto_neg_atTop_atBot).sub_const _

namespace SlowOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}
  {D : EReal → EReal → X → X} {b f c : Border X X}

/-- Framings of operators which split have a common sign if those of the early operator have the
sign one. -/
private theorem IsFamily.eventually_exists_hasSign_of_splitsWithSign
    {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (h : 𝒮.IsFamily k k' K D) (hgap : ∀ τ x y, IsWeakEigenvector
      (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0) {p : ℝ}
    (hb : b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hf : f.IsFraming (D p 0) 𝒮.space 𝒮.space 𝒮.forms) (hcQ : ∀ k, (fun u => c.Q u k) ∈ 𝒮.forms)
    (hm : Even c.m ∧ Even c.n) (hs : SplitsWithSign D 𝒮.shift 𝒮.space 𝒮.forms p f c b 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (MeasureTheory.Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns v γ 𝒞 σ → ∀ {x y z : 𝓛}, γ x = K (⊤, ⊤) - δ • .id ℝ _ →
        γ y = K (⊤, ⊥) - δ • .id ℝ _ → γ z = K (⊥, ⊥) - δ • .id ℝ _ →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊥) (σ y z) c 1 → ∃ s,
          𝒮.HasWeightedSign hδ (diagonal K ⊤ 0) (σ x y) b s ∧
            𝒮.HasWeightedSign hδ (diagonal K p 0) (σ x z) f s := by
  refine (𝒮.exists_areLocalForms N.solvableOperator).elim fun m hm' => ?_
  have h0 := (IsSlidingTerm.eventually_exists_hasSign_of_splitsWithSign h.isSlidingTerm
    h.adjoint_coe N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) N.hasSmoothCore
    (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator hgap hm' (fun c u w => 𝒮.eq_shift)
    𝒮.isTimeShift.zero (fun q hq c => 𝒮.comp_shift_mem c hq) (fun u hu => 𝒮.eq_zero hu) hb hf hcQ
    hm.1 hm.2 hs).mono fun δ h (hδ : 0 < δ) (𝓛 : Type) => @h hδ 𝓛
  refine h0.mono fun δ h1 hδ 𝓛 γ 𝒞 σ hσ x y z ex ey ez hc => ?_
  exact (h1 hδ 𝓛 (SliceDatum.areLineSigns_of_multiplies (by norm_num) hσ.isInvertible hσ.orients
    hσ.multiplies) ex ey ez (hasWeightedSign_iff.1 hc)).imp fun s hs =>
      ⟨hasWeightedSign_iff.2 hs.1, hasWeightedSign_iff.2 hs.2⟩

/-- Complex framings of operators between two complex linear ones have the sign one. -/
private theorem IsFamily.eventually_hasWeightedSign_one
    {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (h : 𝒮.IsFamily k k' K D) (hJ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
      (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
          k (t + 0) (t + ⊥) (hv.isComplexField.sections u) =
        hv.isComplexField.sections
          ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k (t + 0) (t + ⊥) u))
    (hc : c.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (MeasureTheory.Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns v γ 𝒞 σ → ∀ {y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 →
        γ y = K (⊤, ⊥) - δ • .id ℝ _ → γ z = K (⊥, ⊥) - δ • .id ℝ _ →
          𝒮.HasWeightedSign hδ (diagonal K 0 ⊥) (σ y z) c 1 :=
  (h.eventually_hasSign_one hJ hc).mono fun _ h1 hδ _ _ _ _ hσ _ _ hy hz ey ez =>
    h1 hδ (isMultiple_singleton (hσ.isMultiple hy hz) (line_mem_lines ey ez))

/-- The two statements together. -/
private theorem IsFamily.eventually_exists_hasWeightedSign
    {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    (h : 𝒮.IsFamily k k' K D) (hgap : ∀ τ x y, IsWeakEigenvector
      (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hJ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
      (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
          k (t + 0) (t + ⊥) (hv.isComplexField.sections u) =
        hv.isComplexField.sections
          ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k (t + 0) (t + ⊥) u)) {p : ℝ}
    (hb : b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hf : f.IsFraming (D p 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hc : c.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hs : SplitsWithSign D 𝒮.shift 𝒮.space 𝒮.forms p f c b 1) {x₀ y₀ z₀ : N.ZeroTerm}
    {c₁ c₂ : ℝ →ᵇ N.ZeroTerm} (h2 : (K (⊤, ⊤) = x₀ ∧ K (⊤, ⊥) = y₀ ∧ K (⊥, ⊥) = z₀) ∧
      diagonal K ⊤ 0 = c₁ ∧ diagonal K p 0 = c₂) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (MeasureTheory.Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns v γ 𝒞 σ → ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 →
        γ x = x₀ - δ • .id ℝ _ → γ y = y₀ - δ • .id ℝ _ → γ z = z₀ - δ • .id ℝ _ → ∃ s,
          𝒮.HasWeightedSign hδ c₁ (σ x y) b s ∧ 𝒮.HasWeightedSign hδ c₂ (σ x z) f s := by
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩ := h2
  exact ((h.eventually_exists_hasSign_of_splitsWithSign hgap hb hf
    (isFraming_of_isComplexFraming hc).2.1 (even_of_isComplexFraming hc) hs).and
      (h.eventually_hasWeightedSign_one hJ hc)).mono fun _ h1 hδ _ _ _ _ hσ _ _ _ hy hz ex ey ez =>
        h1.1 hδ hσ ex ey ez (h1.2 hδ hσ hy hz ey ez)

section General

variable {R : End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  (hC : IsBoundedTerm N.solvableOperator (C - N.bundle.hessian N.bundle.isConnection_zero.1))
  (hR : ∀ u w : SmoothSection N.bundle.imaginaryPairs,
    ⟪(C - N.bundle.hessian N.bundle.isConnection_zero.1) u, w⟫ = ⟪u, R w⟫)
  (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun t => hv.splitTerm A C (t + p) (t + q)) 𝒮.path (D p q))
  (hγ : ∀ u : SmoothSection N.bundle.imaginaryPairs, γ₀ u =
    ((C - N.bundle.hessian N.bundle.isConnection_zero.1) u :
      SmoothSection N.bundle.imaginaryPairs))
  {c₀ : ℝ →ᵇ N.ZeroTerm} (hc₀ : ∀ t, c₀ t =
    (1 - switchTime t) • N.term.limitTerm A.2.1 + switchTime t • γ₀)

include hC hR hD hγ hc₀

/-- The operator with another complex linear end over the cylinder. -/
private theorem eventually_realises_of_splitTerm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
    (𝒮.fasterSpaces hε).Realises (D (-1 : ℝ) 0) (N.pairLine (c₀ - .const ℝ (ε • .id ℝ _))) := by
  refine (𝒮.exists_isFamily_splitTerm A hC hR hD).elim fun k h1 => h1.elim fun K h1 => ?_
  have h2 := (eq_diagonal (apply_eq h1.1.isSlidingTerm hγ)
    (c := v.switch (N.term.limitTerm A.2.1)) (fun _ => rfl) hc₀).2.2
  refine h1.1.eventually_realises.mono fun ε h hε => ?_
  rw [← h2, ← slidingOperator_eq]
  exact (h hε _ _).2

/-- Framings which are related have the same coherent sign. -/
private theorem eventually_exists_hasWeightedSign_of_splitTerm (hN : N.term.IsRegular)
    (hCJ : ∀ u, C (hv.isComplexField.sections u) = hv.isComplexField.sections (C u))
    (hb : b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hf : f.IsFraming (D (-1 : ℝ) 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hc : c.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hs : SplitsWithSign D 𝒮.shift 𝒮.space 𝒮.forms (-1) f c b 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (MeasureTheory.Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns v γ 𝒞 σ → ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 →
        γ x = N.term.limitTerm A.2.1 - ε • .id ℝ _ →
        γ y = v.complexPart (N.term.limitTerm A.2.1) - ε • .id ℝ _ →
        γ z = γ₀ - ε • .id ℝ _ → ∃ s,
          𝒮.HasWeightedSign hε (v.switch (N.term.limitTerm A.2.1)) (σ x y) b s ∧
            𝒮.HasWeightedSign hε c₀ (σ x z) f s := by
  refine (𝒮.exists_isFamily_splitTerm A hC hR hD).elim fun k h1 => h1.elim fun K h1 => ?_
  refine (hv.exists_isTrajectoryTerm A.2.isTrajectory).elim fun M hM => ?_
  exact h1.1.eventually_exists_hasWeightedSign (h1.2 ▸ hM.eq_zero_of_isWeakEigenvector hN A.2)
    (splitTerm_comm hCJ) hb hf hc hs
      (eq_diagonal (apply_eq h1.1.isSlidingTerm hγ) (fun _ => rfl) hc₀)

end General

variable (𝒮) (hD : ∀ p q, IsPathOperator (-N.bundle.hessian N.bundle.isConnection_zero.1)
    (fun t => hv.splitTerm A (hv.dolbeaultHessian A.2.1.1) (t + p) (t + q)) 𝒮.path (D p q))
  {β : N.ZeroTerm} (hβ : ∀ u : SmoothSection N.bundle.imaginaryPairs, β u =
    ((N.bundle.hessian A.2.1.1 u - N.bundle.isParallelSymbol_imaginaryPairs.operator u :
      SmoothSection N.bundle.imaginaryPairs) :
        Completion (SmoothSection N.bundle.imaginaryPairs)))
  {c₀ : ℝ →ᵇ N.ZeroTerm} (hc₀ : ∀ t, c₀ t = (1 - switchTime t) • N.term.limitTerm A.2.1 +
    switchTime t • v.dolbeaultPart β)

include hD hβ hc₀

/-- **The operator with the end `∂̄ + ∂̄*`** over the cylinder after each small weight. -/
theorem eventually_realises_dolbeaultPart : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hε : 0 < ε,
    (𝒮.fasterSpaces hε).Realises (D (-1 : ℝ) 0) (N.pairLine (c₀ - .const ℝ (ε • .id ℝ _))) :=
  have h := hv.isBoundedTerm_dolbeaultHessian A.2.1.1
  eventually_realises_of_splitTerm h.1 h.2.choose_spec.2 hD
    (fun u => by rw [hv.dolbeaultPart_apply hβ, QuaternionBundle.hessian_eq_operator]; rfl) hc₀

/-- **Framings which are related** have the same coherent sign after each small weight.  One of them
belongs to the complex linear part of the linearised equation, the other one to `∂̄ + ∂̄*`. -/
theorem eventually_exists_hasWeightedSign (hN : N.term.IsRegular)
    (hb : b.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hf : f.IsFraming (D (-1 : ℝ) 0) 𝒮.space 𝒮.space 𝒮.forms)
    (hc : c.IsComplexFraming (D 0 ⊥) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hs : SplitsWithSign D 𝒮.shift 𝒮.space 𝒮.forms (-1) f c b 1) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (MeasureTheory.Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      SliceDatum.AreCoherentSigns v γ 𝒞 σ → ∀ {x y z : 𝓛}, y ∈ 𝒞 → z ∈ 𝒞 →
        γ x = N.term.limitTerm A.2.1 - ε • .id ℝ _ →
        γ y = v.complexPart (N.term.limitTerm A.2.1) - ε • .id ℝ _ →
        γ z = v.dolbeaultPart β - ε • .id ℝ _ → ∃ s,
          𝒮.HasWeightedSign hε (v.switch (N.term.limitTerm A.2.1)) (σ x y) b s ∧
            𝒮.HasWeightedSign hε c₀ (σ x z) f s :=
  have h := hv.isBoundedTerm_dolbeaultHessian A.2.1.1
  eventually_exists_hasWeightedSign_of_splitTerm h.1 h.2.choose_spec.2 hD
    (fun u => by rw [hv.dolbeaultPart_apply hβ, QuaternionBundle.hessian_eq_operator]; rfl) hc₀ hN
    (hv.dolbeaultHessian_comm _) hb hf hc hs

end SlowOperators

end FurtherProofs.Orbifold
