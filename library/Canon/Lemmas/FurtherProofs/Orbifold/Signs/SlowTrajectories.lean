/-
The transported signs of the framings of a trajectory over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ShiftedTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowComplex
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SwitchedHessians

/-!
# Transported signs of trajectories

The linearised equation along a trajectory over a closed three-orbifold is moved to its complex
linear part from late to early times.  At both ends of this path the operator is glued from an
operator along the whole trajectory and one at a limit.  So transport along the path compares the
framings of the trajectory with those of its limits.

## Main results

* `FurtherProofs.Orbifold.SlowOperators.IsFamily.eventually_transportSign_iff`: the transported
  sign of a family which is switched at another time.
* `FurtherProofs.Orbifold.SlowOperators.transportSign_iff`: **the transported sign** is the
  product of the signs of the framings.
-/

open scoped BoundedContinuousFunction Manifold Quaternion Topology
open Filter MeasureTheory Set
open FarTopology.Excision.TwistedFloerData (slideTime)
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm IsWeakEigenvector cylinderSymbol diagonal
  diagonal_apply hessianMap_hessianMap inner_pairSymbol pairSymbol switchTime withEnds)
open SliceDatum (AreEndSigns endTerm)

/-- Terms which are switched at the time `p` at late, early and finite times. -/
theorem diagonal_of_switchTime {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {K : C(EReal × EReal, Z)} {β P : EReal → Z}
    (h : ∀ p q, K (p, q) = (1 - switchTime p) • β q + switchTime p • P q) :
    (∀ q, K (⊤, q) = β q ∧ K (⊥, q) = P q) ∧ ∀ t : ℝ, diagonal K ⊤ 0 t = β t ∧
      diagonal K ⊥ 0 t = P t ∧
      diagonal K 0 ⊥ t = (1 - switchTime t) • β ⊥ + switchTime t • P ⊥ ∧
      diagonal K 0 ⊤ t = (1 - switchTime t) • β ⊤ + switchTime t • P ⊤ := by
  have h0 (q : EReal) : K (⊤, q) = β q := by
    rw [h, show switchTime ⊤ = 0 from rfl, sub_zero, one_smul, zero_smul, add_zero]
  have h1 (q : EReal) : K (⊥, q) = P q := by
    rw [h, show switchTime ⊥ = 1 from rfl, sub_self, one_smul, zero_smul, zero_add]
  refine ⟨fun q => ⟨h0 q, h1 q⟩, fun t => ⟨?_, ?_, ?_, ?_⟩⟩ <;> rw [diagonal_apply, add_zero]
  · rw [EReal.coe_add_top, h0]
  · rw [EReal.add_bot, h1]
  · rw [EReal.add_bot, h]
  · rw [EReal.coe_add_top, h]

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {A B : {B // N.term.IsCritical B}}

namespace SlowOperators

variable {hv : v.IsSmooth} {X : Type*} [AddCommGroup X] [Module ℝ X] {𝒮 : SlowOperators hv X}
  {a : ℝ → N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {b b' e c : Border X X} {τ : ℤ}

private theorem shift_mem (r : ℝ) {u : X} (hu : u ∈ 𝒮.space) : 𝒮.shift r u ∈ 𝒮.space := by
  obtain ⟨w, hw, -⟩ := ((𝒮.isSlowSpace N.solvableOperator).arePaths
    (fun c u w => 𝒮.eq_shift) 0).exists_move r ⟨u, hu⟩
  exact hw ▸ w.2

section Family

variable {k k' : EReal → EReal → Module.End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K : C(EReal × EReal, N.ZeroTerm)} {D : EReal → EReal → X → X} (h : 𝒮.IsFamily k k' K D)
  (hgap : ∀ τ x y, IsWeakEigenvector (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k' ⊤ ⊤)
    0 τ x y → x = 0 ∧ y = 0) {O : ℝ → ℝ → X → X} (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
  {f g : Border X X} (he : ∀ k, (fun u => e.Q u k) ∈ 𝒮.forms)
  (hc : ∀ k, (fun u => c.Q u k) ∈ 𝒮.forms) (hf : ∀ k, (fun u => f.Q u k) ∈ 𝒮.forms)
  (hg : ∀ k, (fun u => g.Q u k) ∈ 𝒮.forms) (hm : e.m = 0) (hcm : Even c.m ∧ Even c.n)

include h hgap hO he hc hf hg hm hcm

/-- The transported sign of framings of operators whose terms depend on two times. -/
private theorem IsFamily.eventually_transportSign_iff_diagonal (𝓛 : Type*) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {γ : 𝓛 → N.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      AreLineSigns (Ψ := N.frame.earlyEnd) (F := N.bundle.imaginaryPairs)
        (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
        N.bundle.imaginaryPairs.isIdentification_translate γ
        (fun s t => (σ s t).carried N.bundle.toPairJets (toPairs N.frame)) →
      ∀ {x x' y y' : 𝓛}, γ x = K (⊤, ⊥) - δ • .id ℝ _ → γ x' = K (⊥, ⊥) - δ • .id ℝ _ →
      γ y = K (⊤, ⊤) - δ • .id ℝ _ → γ y' = K (⊥, ⊤) - δ • .id ℝ _ →
      ∀ {s t r z : ℤ}, 𝒮.HasWeightedSign hδ (diagonal K ⊤ 0) (σ y x) e s →
        𝒮.HasWeightedSign hδ (diagonal K ⊥ 0) (σ y' x') c t →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊥) (σ x x') f r →
        𝒮.HasWeightedSign hδ (diagonal K 0 ⊤) (σ y y') g z →
        ∀ τ, (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
          ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
            (f.transport (𝒮.shift (-T)) (𝒮.shift T)))
          ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
            (g.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔ τ = s * r * (t * z) := by
  refine (𝒮.exists_areLocalForms N.solvableOperator).elim fun m hQ => ?_
  have h1 := (IsSlidingTerm.eventually_transportSign_iff h.isSlidingTerm h.adjoint_coe
    N.hasSmoothCore (𝒮.isSlowSpace N.solvableOperator) h.isPathOperator
    N.bundle.isParallelSymbol_imaginaryPairs inner_pairSymbol
    (fun i j p => Subtype.ext (hessianMap_hessianMap i j p.1))
    (congrArg _ (QuaternionBundle.hessian_eq_operator _).symm) hgap hQ (τ := 𝒮.shift)
    (fun c u w => 𝒮.eq_shift) (fun q hq c => 𝒮.comp_shift_mem c hq) (fun u hu => 𝒮.eq_zero hu)
    𝒮.isTimeShift (fun c u => shift_mem c) hO).mono fun δ h (hδ : 0 < δ) => @h hδ 𝓛
  refine h1.mono fun δ h2 hδ γ σ hσ x x' y y' hx hx' hy hy' s t r z h3 h4 h5 h6 τ => ?_
  exact h2 hδ hσ hx hx' hy hy' (hasWeightedSign_iff.1 h3) (hasWeightedSign_iff.1 h4)
    (hasWeightedSign_iff.1 h5) (hasWeightedSign_iff.1 h6) he hc hf hg hm hcm.1 hcm.2 τ

omit h hgap hO he hc hf hg hm hcm in
private theorem HasWeightedSign.congr {δ : ℝ} {hδ : 0 < δ} {b : Border X X} {s : ℤ}
    {c c' : ℝ →ᵇ N.ZeroTerm} {σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (h : 𝒮.HasWeightedSign hδ c σ b s)
    (hc : ∀ t, c' t = c t) : 𝒮.HasWeightedSign hδ c' σ b s :=
  BoundedContinuousFunction.ext hc ▸ h

/-- **The transported sign** of framings of operators which are switched at another time. -/
theorem IsFamily.eventually_transportSign_iff {β P : EReal → N.ZeroTerm}
    (hK : ∀ p q, K (p, q) = (1 - switchTime p) • β q + switchTime p • P q)
    {c₀ c₁ d d' : ℝ →ᵇ N.ZeroTerm} (hc₀ : ∀ t : ℝ, c₀ t = β t) (hc₁ : ∀ t : ℝ, c₁ t = P t)
    (hd : ∀ t : ℝ, d t = (1 - switchTime t) • β ⊥ + switchTime t • P ⊥)
    (hd' : ∀ t : ℝ, d' t = (1 - switchTime t) • β ⊤ + switchTime t • P ⊤) (𝓛 : Type*) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {γ : 𝓛 → N.ZeroTerm}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)},
      AreLineSigns (Ψ := N.frame.earlyEnd) (F := N.bundle.imaginaryPairs)
        (cylinderSymbol pairSymbol) (.id ℝ _) (.id ℝ _)
        N.bundle.imaginaryPairs.isIdentification_translate γ
        (fun s t => (σ s t).carried N.bundle.toPairJets (toPairs N.frame)) →
      ∀ {x x' y y' : 𝓛}, γ x = β ⊥ - δ • .id ℝ _ → γ x' = P ⊥ - δ • .id ℝ _ →
      γ y = β ⊤ - δ • .id ℝ _ → γ y' = P ⊤ - δ • .id ℝ _ →
      ∀ {s t r z : ℤ}, 𝒮.HasWeightedSign hδ c₀ (σ y x) e s →
        𝒮.HasWeightedSign hδ c₁ (σ y' x') c t → 𝒮.HasWeightedSign hδ d (σ x x') f r →
        𝒮.HasWeightedSign hδ d' (σ y y') g z →
        ∀ τ, (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
          ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
            (f.transport (𝒮.shift (-T)) (𝒮.shift T)))
          ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
            (g.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔ τ = r * z * (s * t) := by
  have h0 := diagonal_of_switchTime hK
  have h1 := h.eventually_transportSign_iff_diagonal hgap hO he hc hf hg hm hcm 𝓛
  have e₀ {q : EReal} {γ : N.ZeroTerm} {δ : ℝ} (h : γ = β q - δ • .id ℝ _) :
      γ = K (⊤, q) - δ • .id ℝ _ := h.trans (congrArg (· - _) (h0.1 q).1.symm)
  have e₁ {q : EReal} {γ : N.ZeroTerm} {δ : ℝ} (h : γ = P q - δ • .id ℝ _) :
      γ = K (⊥, q) - δ • .id ℝ _ := h.trans (congrArg (· - _) (h0.1 q).2.symm)
  refine h1.mono fun δ h2 hδ γ σ hσ x x' y y' hx hx' hy hy' s t r z h3 h4 h5 h6 τ => ?_
  have h7 := h2 hδ hσ (e₀ hx) (e₁ hx') (e₀ hy) (e₁ hy')
    (h3.congr fun t => (h0.2 t).1.trans (hc₀ t).symm)
    (h4.congr fun t => (h0.2 t).2.1.trans (hc₁ t).symm)
    (h5.congr fun t => (h0.2 t).2.2.1.trans (hd t).symm)
    (h6.congr fun t => (h0.2 t).2.2.2.trans (hd' t).symm) τ
  rwa [show s * r * (t * z) = r * z * (s * t) by ring] at h7

end Family

/-- The operators along a trajectory after a change of time. -/
theorem pathOperator_shift (T r : ℝ) (u : X) :
    𝒮.pathOperator A.1 B.1 a (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) =
      𝒮.shift (-T) (𝒮.operator (fun t => a (slideTime T r t))
        (fun t => Real.smoothTransition (-slideTime (-T) r t)) u) := by
  rw [pathOperator, 𝒮.operator_shift]
  simp only [← EReal.coe_add]
  refine congrArg (𝒮.shift (-T)) (congrFun (congrArg₂ 𝒮.operator (funext fun t => ?_)
    (funext fun t => ?_)) u)
  · exact congrArg a (by rw [slideTime]; ring)
  · exact congrArg (fun t => Real.smoothTransition (-t)) (by rw [slideTime]; ring)

variable {l : Ultrafilter ℝ} (hl : (l : Filter ℝ) ≤ 𝓝[>] 0) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
  {ς : ℝ → N.EndLabel → N.EndLabel → BorderFunction N.bundle.cylinder.imaginaryForms.jets
    (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)} (hς : AreEndSigns v (Ioc 0 ε₀) ς)
  {s s' t t' : ℤ} (hN : N.term.IsRegular) (ha : N.term.IsTrajectory A.1 B.1 a)
  {c₀ c₁ : ℝ →ᵇ N.ZeroTerm} (hc₀ : ∀ t (h : N.bundle.IsConnection (a t)), c₀ t = N.term.limitTerm h)

include hl hε₀ hς hN ha hc₀

/-- **The transported sign** of the framings of a trajectory and of its limits. -/
theorem transportSign_iff (hc₁ : ∀ t, c₁ t = v.complexPart (c₀ t))
    (hs : 𝒮.HasSign l (v.switch (N.term.limitTerm A.2.1)) (fun ε => ς ε (.inl A) (.inr A)) b s)
    (hs' : 𝒮.HasSign l (v.switch (N.term.limitTerm B.2.1)) (fun ε => ς ε (.inl B) (.inr B)) b' s')
    (ht : 𝒮.HasSign l c₀ (fun ε => ς ε (.inl B) (.inl A)) e t)
    (ht' : 𝒮.HasSign l c₁ (fun ε => ς ε (.inr B) (.inr A)) c t')
    (hb : ∀ k, (fun u => b.Q u k) ∈ 𝒮.forms) (hb' : ∀ k, (fun u => b'.Q u k) ∈ 𝒮.forms)
    (he : ∀ k, (fun u => e.Q u k) ∈ 𝒮.forms) (hc : ∀ k, (fun u => c.Q u k) ∈ 𝒮.forms)
    (hem : e.m = 0) (hcm : Even c.m) (hcn : Even c.n) :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign
        (fun r => 𝒮.operator (fun t => a (slideTime T r t))
          fun t => Real.smoothTransition (-slideTime (-T) r t))
        𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (b.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (b'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔ τ = s * s' * (t * t') := by
  refine (hv.exists_isTrajectoryTerm ha).elim fun K hK => ?_
  have h1 := (isFamily_pathOperator 𝒮 hK).eventually_transportSign_iff
    (hK.eq_zero_of_isWeakEigenvector hN B.2) pathOperator_shift he hc hb hb' hem ⟨hcm, hcn⟩
    hK.apply_eq
    (fun t => hc₀ t (ha.isConnection_withEnds t))
    (fun t => (hc₁ t).trans (congrArg v.complexPart (hc₀ t (ha.isConnection_withEnds t))))
    (d := v.switch _) (d' := v.switch _) (fun _ => rfl) (fun _ => rfl) N.EndLabel
  have h2 : ∀ᶠ δ in (l : Filter ℝ), δ ∈ Ioc 0 ε₀ :=
    Filter.Eventually.filter_mono hl (Ioc_mem_nhdsGT hε₀)
  refine ((h1.filter_mono hl).and (h2.and (hs.and (hs'.and (ht.and ht'))))).exists.elim
    fun δ h2 => ?_
  have hδ := h2.2.1
  have h3 := h2.1
  exact h3 hδ.1 (SliceDatum.areLineSigns_carried (by norm_num) (hς.isInvertible hδ)
    (hς.isNormalLine hδ)) (x := .inl A) (x' := .inr A) (y := .inl B) (y' := .inr B) rfl rfl rfl rfl
    h2.2.2.2.2.1.choose_spec h2.2.2.2.2.2.choose_spec h2.2.2.1.choose_spec
    h2.2.2.2.1.choose_spec τ

end SlowOperators

end FurtherProofs.Orbifold
