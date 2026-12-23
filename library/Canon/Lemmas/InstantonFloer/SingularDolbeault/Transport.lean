/-
The signs of framings over a cobordism by transport to the operator `∂̄ + ∂̄*`.
-/
import Canon.Lemmas.InstantonFloer.SingularDolbeault.Reading
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitSigns
import Canon.Lemmas.FurtherProofs.SingularSigns.BordismTransport

/-!
# Signs by the standard homotopy

The linearised operator `D_A` of a connection over a cobordism is carried along the standard
homotopy to the operator `∂̄_A + ∂̄_A*`, from the incoming to the outgoing end.  This transport
gives the framings of `D_A` the same signs as the transport to the complex linear part of `D_A`, if
the framings of the limits fit to each other.

## Main result

* `FurtherProofs.Orbifold.hasTransportSign_iff_hasHomotopySign`: **transport to the complex linear
  part and along the standard homotopy.**
-/

open scoped Manifold Quaternion Topology BoundedContinuousFunction Matrix
open Set SingularInstanton MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open InstantonKnot (BorderFunction ImaginaryForm)

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 4} {F : QuaternionBundle T} [T2Space X]

/-- The part of order zero of the operator `∂̄ + ∂̄*`. -/
theorem QuaternionBundle.IsDiracOver.dolbeaultPart {τ : X → ℝ}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume} (hL : F.IsDiracOver τ L)
    (w : F.TwoForm) : F.IsDiracOver τ (w.dolbeaultPart L) := by
  have h1 {θ : X → ℝ} (hθ : T.IsBoundedCutoff θ) (f : Lp (ImaginaryForm 4) 2 T.volume) :
      functionPart.compLpL 2 T.volume (lpSmul (ImaginaryForm 4) hθ f) =
        lpSmul (ImaginaryForm 4) hθ (functionPart.compLpL 2 T.volume f) := by
    refine Lp.ext ?_
    filter_upwards [functionPart.coeFn_compLpL (μ := T.volume) (lpSmul (ImaginaryForm 4) hθ f),
      functionPart.coeFn_compLpL (μ := T.volume) f, coeFn_lpSmul hθ f,
      coeFn_lpSmul hθ (functionPart.compLpL 2 T.volume f)] with x e1 e2 e3 e4
    rw [e1, e3, e4, e2, map_smul]
  obtain ⟨B, hB, e⟩ := hL
  obtain ⟨B', hB', e'⟩ := IsDiracOver.complexPart ⟨B, hB, e⟩ w
  refine IsDiracOver.complexPart ⟨B + (2 : ℝ) • functionPart.compLpL 2 T.volume ∘L (B - B'),
    fun hθ f => ?_, ContinuousLinearMap.ext fun K => ?_⟩ w
  · simp [hB hθ, hB' hθ, ← map_sub, h1 hθ]
  · rw [e', e]
    simp [MetricBundle.diracOperator_eq_add (B := B), MetricBundle.diracOperator_eq_add (B := B'),
      MetricBundle.diracOperator_eq_add (B := B + _), add_assoc]

variable {V : ℝ → Set ℍ[ℝ]} {G R J : Gram4} {A₀ : PairPath} {r : X → ℝ × ℍ[ℝ]}
  {𝒮 : BordismSpaces F V G R r} {N₁ N₀ : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N₁) fun _ : Fin 1 => N₀} {c : Fin 1 ⊕ Fin 1 → ℝ}
  (hr : QuaternionBundle.Ends.IsClock W (fun x => (r x).1) c)
  {V₁ V₀ : Set ℍ[ℝ]} {G₁ G₀ R₁ R₀ : Gram} {M₁ M₀ : Form} {r₁ : N₁.Slice → ℍ[ℝ]}
  {r₀ : N₀.Slice → ℍ[ℝ]} {𝒮₁ : WeightedSpaces N₁ V₁ G₁} {𝒮₀ : WeightedSpaces N₀ V₀ G₀}
  {w : F.TwoForm} {v₁ : N₁.UnitForm} {v₀ : N₀.UnitForm} {β₁ β₁' : N₁.ZeroTerm}
  {β₀ β₀' : N₀.ZeroTerm} {L L₀ : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
  {ι : Type*} {x₁ : ι → N₁.ZeroTerm} {x₀ : ι → N₀.ZeroTerm} {ε₁ ε₀ : ℝ}
  {ς₁ : ι ⊕ ι → ι ⊕ ι → N₁.WeightSigns} {ς₀ : ι ⊕ ι → ι ⊕ ι → N₀.WeightSigns}

/-- A framing has signs relative to all complex linear operators. -/
private theorem exists_signs {𝓛 : Type*} {y₁ : 𝓛 → N₁.ZeroTerm} {y₀ : 𝓛 → N₀.ZeroTerm} {C : Set 𝓛}
    {σ₁ : 𝓛 → 𝓛 → BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
    {σ₀ : 𝓛 → 𝓛 → BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
    (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (h₁ : SliceDatum.AreCoherentSigns v₁ y₁ C σ₁) (h₀ : SliceDatum.AreCoherentSigns v₀ y₀ C σ₀)
    {i k₀ : 𝓛} (hk₀ : k₀ ∈ C) {ε : ℝ}
    (hL : F.withWeight (hr.isExponent.const_mul ε) L ∈ W.operators (y₁ i) (y₀ i))
    {D : PairPath → PairPath} (hD : 𝒮.IsOperator hr.isExponent D L) {b : Border PairPath PairPath}
    (hb : (classBorder b).IsFraming ((cobordismSpaces V G).extend D ε)
      ((cobordismSpaces V G).domain D ε) ((cobordismSpaces V G).values ε)
        (cobordismSpaces V G).forms) :
    ∃ (δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) (s : ℤ),
      (∀ k ∈ C, W.AreRelativeSigns w (y₁ i) (y₁ k) (y₀ i) (y₀ k) (σ₁ i k) (σ₀ i k) δ) ∧
        (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) δ
          (classBorder b) s := by
  obtain ⟨δ, hδ⟩ := QuaternionBundle.Cobordism.exists_forall_areRelativeSigns (v₁ := v₁) (v₀ := v₀)
    hwv h₁ h₀ i i
  rw [hD.domain_eq, ← 𝒮.coe_values] at hb
  obtain ⟨s, -, hs⟩ := exists_hasSign_of_isFraming (hD.realises ε)
    (QuaternionBundle.Cobordism.isGlueing_inl (W := W) (h₁.isInvertible i) (h₁.isInvertible i)
      (h₀.isInvertible i)).first (hδ k₀ hk₀ k₀ hk₀).orients hL hb
  exact ⟨δ, s, fun k hk => hδ k hk k hk, hs⟩

/-- The limits with a weight. -/
private theorem areRelativeSigns_of_limit {ε : ℝ} {i k : ι}
    {σ₁ : BorderFunction N₁.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₁.frame.cylinder.volume)}
    {σ₀ : BorderFunction N₀.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N₀.frame.cylinder.volume)}
    {δ : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)}
    (h : W.AreRelativeSigns w (v₁.limit x₁ ε (.inl i)) (v₁.limit x₁ ε (.inr k))
      (v₀.limit x₀ ε (.inl i)) (v₀.limit x₀ ε (.inr k)) σ₁ σ₀ δ) :
    W.AreRelativeSigns w (x₁ i - ε • .id ℝ _) (v₁.complexPart (x₁ k) - ε • .id ℝ _)
      (x₀ i - ε • .id ℝ _) (v₀.complexPart (x₀ k) - ε • .id ℝ _) σ₁ σ₀ δ := h

section Weights

variable (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
  (hς₁ : SliceDatum.AreLimitSigns v₁ x₁ ε₁ ς₁) (hς₀ : SliceDatum.AreLimitSigns v₀ x₀ ε₀ ς₀)
  {i : ι} (hL : L ∈ W.operators (x₁ i) (x₀ i)) {D : PairPath → PairPath}
  (hD : 𝒮.IsOperator hr.isExponent D L) {b : Border PairPath PairPath}
  (hb : (cobordismSpaces V G).IsFraming D b)
include hwv hς₁ hς₀ hL hD hb

private theorem eventually_exists_signs : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ p : BorderFunction F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) × ℤ,
      (∀ k, W.AreRelativeSigns w (x₁ i - ε • .id ℝ _) (v₁.complexPart (x₁ k) - ε • .id ℝ _)
        (x₀ i - ε • .id ℝ _) (v₀.complexPart (x₀ k) - ε • .id ℝ _) (ς₁ (.inl i) (.inr k) ε)
        (ς₀ (.inl i) (.inr k) ε) p.1) ∧ (𝒮.realisation ε).HasSign
          (F.withWeight (hr.isExponent.const_mul ε) L) p.1 (classBorder b) p.2 := by
  filter_upwards [Ioc_mem_nhdsGT hς₁.pos, Ioc_mem_nhdsGT hς₀.pos, hb.2] with ε e₁ e₀ hb
  have h1 := exists_signs hr hwv (hς₁.areCoherentSigns e₁) (hς₀.areCoherentSigns e₀)
    (mem_range_self i) (i := .inl i) (QuaternionBundle.Cobordism.withWeight_mem hr hL ε) hD hb
  obtain ⟨δ, s, h2, h3⟩ := h1
  exact ⟨(δ, s), fun k => areRelativeSigns_of_limit (h2 _ (mem_range_self k)), h3⟩

/-- A framing has signs relative to all complex linear operators for all small weights. -/
private theorem exists_weightSigns : ∃ (δ : F.WeightSigns) (s : ℝ → ℤ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∀ k, W.AreRelativeSigns w (x₁ i - ε • .id ℝ _) (v₁.complexPart (x₁ k) - ε • .id ℝ _)
      (x₀ i - ε • .id ℝ _) (v₀.complexPart (x₀ k) - ε • .id ℝ _) (ς₁ (.inl i) (.inr k) ε)
      (ς₀ (.inl i) (.inr k) ε) (δ ε)) ∧ (𝒮.realisation ε).HasSign
        (F.withWeight (hr.isExponent.const_mul ε) L) (δ ε) (classBorder b) (s ε) := by
  have h1 := (eventually_exists_signs hr hwv hς₁ hς₀ hL hD hb).choice
  exact h1.elim fun f hf => ⟨fun ε => (f ε).1, fun ε => (f ε).2, hf⟩

end Weights

/-- Products of signs without the sign of an exchange. -/
private theorem signs_iff {p σ : ℤ} (hp : IsUnit p) {l : Filter ℝ} {q : ℝ → ℤ} :
    ((p * σ = 1 ∨ p * σ = -1) ∧ ∀ᶠ ε in l, p * σ = p * q ε) ↔ IsUnit σ ∧ ∀ᶠ ε in l, σ = q ε := by
  rw [← Int.isUnit_iff]
  exact and_congr ⟨fun h => isUnit_of_mul_isUnit_right h, hp.mul⟩
    (eventually_congr (.of_forall fun ε => hp.mul_right_inj))

/-- The limits of the operator `∂̄ + ∂̄*` over a cobordism. -/
private theorem dolbeaultPart_mem
    (hw : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
    (hL : L ∈ W.operators β₁ β₀) :
    w.dolbeaultPart L ∈ W.operators (v₁.dolbeaultPart β₁) (v₀.dolbeaultPart β₀) := by
  refine (congrArg (_ ∈ QuaternionBundle.Ends.operators W ·) (funext ?_)).mp
    (hw.dolbeaultPart_mem hL)
  rintro (k | k) <;> rfl

section Main

variable (h : IsCobordism V G A₀ R F r) (h₁ : IsSphere V₁ G₁ M₁ R₁ N₁.bundle r₁)
  (h₀ : IsSphere V₀ G₀ M₀ R₀ N₀.bundle r₀)
  (hk₁ : QuaternionBundle.Ends.IsReadAt W (.inl 0) V R r V₁ R₁ r₁ (c (.inl 0)))
  (hk₀ : QuaternionBundle.Ends.IsReadAt W (.inr 0) V R r V₀ R₀ r₀ (c (.inr 0)))
  (h𝒮₁ : 𝒮₁.IsReadBy R₁ r₁) (h𝒮₀ : 𝒮₀.IsReadBy R₀ r₀) (hw : w.IsOf V G R r J)
  (hwv : QuaternionBundle.Ends.IsAtEnds W (fun | .inl _ => v₁ | .inr _ => v₀) w)
include h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv

/-- Transport to one of the complex linear operators. -/
private theorem hasHomotopySign_iff_isUnit (hς₁ : SliceDatum.AreLimitSigns v₁ x₁ ε₁ ς₁)
    (hς₀ : SliceDatum.AreLimitSigns v₀ x₀ ε₀ ς₀) {i k : ι} (hL : L ∈ W.operators (x₁ i) (x₀ i))
    {C : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (hC : C ∈ W.operators (v₁.complexPart (x₁ k)) (v₀.complexPart (x₀ k)))
    (hC' : F.IsDiracOver (fun x => (r x).1) C) (hc : C ∘L w.jetStructure = w.lpStructure ∘L C)
    {D : (ℝ → ℝ) → PairPath → PairPath}
    (hD : ∀ {s : ℝ → ℝ} (hs : T.IsBoundedCutoff fun x => s (r x).1),
      𝒮.IsOperator hr.isExponent (D s) (F.switch hs L C))
    {b b₁ b₀ : Border PairPath PairPath} {δ : F.WeightSigns} {s : ℝ → ℤ} {s₁ s₀ : ℤ}
    (hδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∀ k, W.AreRelativeSigns w (x₁ i - ε • .id ℝ _)
      (v₁.complexPart (x₁ k) - ε • .id ℝ _) (x₀ i - ε • .id ℝ _)
      (v₀.complexPart (x₀ k) - ε • .id ℝ _) (ς₁ (.inl i) (.inr k) ε) (ς₀ (.inl i) (.inr k) ε)
      (δ ε)) ∧ (𝒮.realisation ε).HasSign (F.withWeight (hr.isExponent.const_mul ε) L) (δ ε)
        (classBorder b) (s ε))
    (hb : ∀ i, (fun u => b.Q u i) ∈ (cobordismSpaces V G).testForms)
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁) (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀)
    {a₁ : ℝ →ᵇ N₁.ZeroTerm} {a₀ : ℝ →ᵇ N₀.ZeroTerm}
    (ha₁ : ∀ t, a₁ t = (1 - endTransition t) • x₁ i + endTransition t • v₁.complexPart (x₁ k))
    (ha₀ : ∀ t, a₀ t = (1 - endTransition t) • x₀ i + endTransition t • v₀.complexPart (x₀ k))
    (hs₁ : 𝒮₁.HasSign a₁ (ς₁ (.inl i) (.inr k)) b₁ s₁)
    (hs₀ : 𝒮₀.HasSign a₀ (ς₀ (.inl i) (.inr k)) b₀ s₀) {σ : ℤ} :
    HasHomotopySign V G J D (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀
      (b.productSign b₁ * σ) ↔ IsUnit σ ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), σ = s ε * s₁ * s₀ := by
  have h1 := hasHomotopySign_iff hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hL hC hC' hc hD ?_
    (hδ.mono fun ε h => h.1 k) hb hb₁ hb₀ (hδ.mono fun ε h => h.2) ha₁ ha₀ hs₁ hs₀
    (τ := b.productSign b₁ * σ)
  · exact h1.trans (signs_iff (isUnit_neg_one.pow _))
  · refine areWeightSigns_complexSigns hwv ?_
    filter_upwards [Ioc_mem_nhdsGT hς₁.pos, Ioc_mem_nhdsGT hς₀.pos] with ε e₁ e₀
    exact ⟨hς₁.isInvertible e₁ (.inr k), hς₀.isInvertible e₀ (.inr k)⟩

include hr in
/-- **Transport to the complex linear part and along the standard homotopy** to `∂̄_A + ∂̄_A*` give
the framings of `D_A` the same signs, if the framings `b₁`, `b₁'` and `b₀`, `b₀'` of the limits have
the same signs. -/
theorem hasTransportSign_iff_hasHomotopySign
    (hJ : ∀ t, ∀ x ∈ V t, J t x * J t x = -1 ∧ IsPositive (J t x) ∧
      (J t x)ᵀ * G t x * J t x = G t x) {P : ℝ → Form → Form} {A : PairPath}
    (hL : IsReadAs F V G R r (cobordismOperator V G P A) L)
    (hL₀ : IsReadAs F V G R r (cobordismOperator V G 0 A) L₀)
    (hL' : F.IsDiracOver (fun x => (r x).1) L) (hL₀' : F.IsDiracOver (fun x => (r x).1) L₀)
    (hLW : L ∈ W.operators β₁ β₀) (hL₀W : L₀ ∈ W.operators β₁' β₀')
    {ς₁ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → N₁.WeightSigns}
    {ς₀ : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2 → N₀.WeightSigns}
    (hς₁ : SliceDatum.AreLimitSigns v₁ ![β₁, v₁.dolbeaultPart β₁'] ε₁ ς₁)
    (hς₀ : SliceDatum.AreLimitSigns v₀ ![β₀, v₀.dolbeaultPart β₀'] ε₀ ς₀)
    {b b₁ b₀ b₁' b₀' : Border PairPath PairPath}
    (hb : (cobordismSpaces V G).IsFraming (cobordismOperator V G P A) b)
    (hb₁ : (cylinderData V₁ G₁).IsTestBorder b₁) (hb₀ : (cylinderData V₀ G₀).IsTestBorder b₀)
    (hb₁' : (cylinderData V₁ G₁).IsTestBorder b₁') (hb₀' : (cylinderData V₀ G₀).IsTestBorder b₀')
    {s₁ s₀ : ℤ} {a₁ : ℝ →ᵇ N₁.ZeroTerm} {a₀ : ℝ →ᵇ N₀.ZeroTerm}
    (ha₁ : ∀ t, a₁ t = (1 - endTransition t) • β₁ + endTransition t • v₁.dolbeaultPart β₁')
    (ha₀ : ∀ t, a₀ t = (1 - endTransition t) • β₀ + endTransition t • v₀.dolbeaultPart β₀')
    (hs₁ : 𝒮₁.HasSign (v₁.switch β₁) (ς₁ (.inl 0) (.inr 0)) b₁ s₁)
    (hs₀ : 𝒮₀.HasSign (v₀.switch β₀) (ς₀ (.inl 0) (.inr 0)) b₀ s₀)
    (hs₁' : 𝒮₁.HasSign a₁ (ς₁ (.inl 0) (.inr 1)) b₁' s₁)
    (hs₀' : 𝒮₀.HasSign a₀ (ς₀ (.inl 0) (.inr 1)) b₀' s₀) {σ : ℤ} :
    HasTransportSign V G P J (fun T => b.append (b₁.transport (shift (-T)) (shift T))) b₀ A
        (b.productSign b₁ * σ) ↔
      HasHomotopySign V G J (standardHomotopy V G P J A)
        (fun T => b.append (b₁'.transport (shift (-T)) (shift T))) b₀' (b.productSign b₁' * σ) := by
  obtain ⟨𝒮⟩ := h.nonempty_bordismSpaces
  have h1 := exists_weightSigns (𝒮 := 𝒮) hr hwv hς₁ hς₀ (i := 0) hLW (hL.isOperator hr h hL') hb
  obtain ⟨δ, s, h2⟩ := h1
  have e₁ := v₁.complexPart_dolbeaultPart β₁'
  have e₀ := v₀.complexPart_dolbeaultPart β₀'
  refine (hasHomotopySign_iff_isUnit hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hς₁ hς₀ (i := 0) (k := 0)
    hLW (QuaternionBundle.Cobordism.complexPart_mem hLW hwv) (hL'.complexPart w)
    (w.complexPart_comp_jetStructure L) (D := deformedOperator V G P J A)
    (fun hs => (hL.deformedOperator h hw hs).isOperator hr h (hL'.deform w hs)) h2 hb.1.2 hb₁ hb₀
    (fun _ => rfl) (fun _ => rfl) hs₁ hs₀).trans
    (hasHomotopySign_iff_isUnit hr h h₁ h₀ hk₁ hk₀ h𝒮₁ h𝒮₀ hw hwv hς₁ hς₀ (i := 0) (k := 1) hLW
      ?_ (hL₀'.dolbeaultPart w) (w.dolbeaultPart_comp_jetStructure L₀)
      (fun hs => (hL.standardHomotopy h hw hJ hL₀ hs).isOperator hr h
        (hL'.switch (hL₀'.dolbeaultPart w) hs)) h2 hb.1.2 hb₁' hb₀' ?_ ?_ hs₁' hs₀').symm
  · change _ ∈ W.operators (v₁.complexPart (v₁.dolbeaultPart β₁'))
      (v₀.complexPart (v₀.dolbeaultPart β₀'))
    rw [e₁, e₀]
    exact dolbeaultPart_mem hwv hL₀W
  · exact fun t => (ha₁ t).trans (congrArg (_ + endTransition t • ·) e₁.symm)
  · exact fun t => (ha₀ t).trans (congrArg (_ + endTransition t • ·) e₀.symm)

end Main

end FurtherProofs.Orbifold
