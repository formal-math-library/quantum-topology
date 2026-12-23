/-
Two families of operators over an orbifold give a trajectory the same sign.
-/
import Canon.Lemmas.FurtherNotions.JoinedSigns.LimitTransport
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.CoherentLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.SlowTrajectories

/-!
# Signs of two families of operators

The linearised equation along a trajectory over a closed three-orbifold is moved to a complex linear
operator, and transport along this path gives the sign of the trajectory.  Let two such families
start at the same operator, and let the framings of the limits for the two families have the same
coherent signs.  Then both families give the same sign.

## Main definition

* `FurtherProofs.Orbifold.SlowOperators.HaveSameSigns`: framings of two operators with the same
  coherent sign.

## Main result

* `FurtherProofs.Orbifold.SlowOperators.transportSign_iff_of_families`: **the two signs.**
-/

open scoped BoundedContinuousFunction Manifold Topology
open Filter MeasureTheory Module Set
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FurtherProofs.Orbifold

set_option maxSynthPendingDepth 3

open InstantonKnot (BorderFunction ImaginaryForm IsWeakEigenvector diagonal
  isFraming_of_isComplexFraming switchTime tendsto_coe_add_atBot tendsto_coe_add_atTop
  tendsto_diagonal)
open SliceDatum (AreCoherentSigns)

variable {N : SliceDatum (𝓡 3)} {v : N.UnitForm} {hv : v.IsSmooth}

/-- The operators between two complex linear ones as operators with given limits. -/
private theorem line_mem_lines {K : C(EReal × EReal, N.ZeroTerm)} {δ : ℝ} {β β' : N.ZeroTerm}
    (hβ : β = K (⊥, ⊥) - δ • .id ℝ _) (hβ' : β' = K (⊥, ⊤) - δ • .id ℝ _) :
    N.line (diagonal K ⊥ 0 - .const ℝ (δ • .id ℝ _)) ∈ N.lines (-1) β' β := by
  subst hβ hβ'
  have h1 {l : Filter ℝ} : Tendsto (fun t : ℝ => (t : EReal) + ⊥) l (𝓝 ⊥) :=
    tendsto_const_nhds.congr fun t => (EReal.add_bot (t : EReal)).symm
  refine ⟨_, ?_, ?_, rfl⟩ <;> simp only [neg_one_mul]
  · exact ((tendsto_diagonal h1 (tendsto_coe_add_atTop EReal.zero_ne_bot)).comp
      tendsto_neg_atBot_atTop).sub_const _
  · exact ((tendsto_diagonal h1 (tendsto_coe_add_atBot EReal.zero_ne_top)).comp
      tendsto_neg_atTop_atBot).sub_const _

namespace SlowOperators

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The framings `b` and `f` of the operators with the terms `c` and `d`, which change from `y` and
from `z` to `x`, have the same coherent sign after each small weight. -/
def HaveSameSigns (𝒮 : SlowOperators hv X) (x y z : N.ZeroTerm) (c d : ℝ →ᵇ N.ZeroTerm)
    (b f : Border X X) : Prop :=
  ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {𝓛 : Type} {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
    {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
      (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, AreCoherentSigns v γ 𝒞 σ →
    ∀ {i j k : 𝓛}, j ∈ 𝒞 → k ∈ 𝒞 → γ i = x - δ • .id ℝ _ → γ j = y - δ • .id ℝ _ →
      γ k = z - δ • .id ℝ _ →
        ∃ s, 𝒮.HasWeightedSign hδ c (σ i j) b s ∧ 𝒮.HasWeightedSign hδ d (σ i k) f s

variable {𝒮 : SlowOperators hv X} {b b' f f' e c c' : Border X X} {D : EReal → EReal → X → X}
  {O : ℝ → ℝ → X → X}

/-- The transported sign if the operator is moved to a complex linear one. -/
private theorem IsFamily.eventually_transportSign_iff_of_comm
    {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    {K : C(EReal × EReal, N.ZeroTerm)} (h : 𝒮.IsFamily k k' K D) (hgap : ∀ τ x y, IsWeakEigenvector
      (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (hJ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
      (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
          k (t + ⊥) (t + 0) (hv.isComplexField.sections u) =
        hv.isComplexField.sections
          ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k (t + ⊥) (t + 0) u))
    (he : ∀ k, (fun u => e.Q u k) ∈ 𝒮.forms) (hm : e.m = 0)
    (hc : c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hf : ∀ k, (fun u => f.Q u k) ∈ 𝒮.forms) (hf' : ∀ k, (fun u => f'.Q u k) ∈ 𝒮.forms)
    {β P : EReal → N.ZeroTerm}
    (hK : ∀ p q, K (p, q) = (1 - switchTime p) • β q + switchTime p • P q)
    {c₀ d d' : ℝ →ᵇ N.ZeroTerm} (hc₀ : ∀ t : ℝ, c₀ t = β t)
    (hd : ∀ t : ℝ, d t = (1 - switchTime t) • β ⊥ + switchTime t • P ⊥)
    (hd' : ∀ t : ℝ, d' t = (1 - switchTime t) • β ⊤ + switchTime t • P ⊤) (𝓛 : Type*) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ) {γ : 𝓛 → N.ZeroTerm} {𝒞 : Set 𝓛}
      {σ : 𝓛 → 𝓛 → BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)}, AreCoherentSigns v γ 𝒞 σ →
      ∀ {x x' y y' : 𝓛}, x' ∈ 𝒞 → y' ∈ 𝒞 → γ x = β ⊥ - δ • .id ℝ _ → γ x' = P ⊥ - δ • .id ℝ _ →
      γ y = β ⊤ - δ • .id ℝ _ → γ y' = P ⊤ - δ • .id ℝ _ →
      ∀ {s r z : ℤ}, 𝒮.HasWeightedSign hδ c₀ (σ y x) e s → 𝒮.HasWeightedSign hδ d (σ x x') f r →
        𝒮.HasWeightedSign hδ d' (σ y y') f' z →
        ∀ τ, (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
          ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
            (f.transport (𝒮.shift (-T)) (𝒮.shift T)))
          ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
            (f'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔ τ = r * z * s := by
  have k := diagonal_of_switchTime hK
  have h1 := h.eventually_transportSign_iff hgap hO he (isFraming_of_isComplexFraming hc).2.1 hf hf'
    hm (even_of_isComplexFraming hc) hK hc₀ (fun t => (k.2 t).2.1) hd hd' 𝓛
  have e₁ {q : EReal} {γ : N.ZeroTerm} {δ : ℝ} (h : γ = P q - δ • .id ℝ _) :
      γ = K (⊥, q) - δ • .id ℝ _ := h.trans (congrArg (· - _) (k.1 q).2.symm)
  refine (h1.and (h.eventually_hasSign_one hJ hc)).mono fun δ h2 hδ γ 𝒞 σ hσ x x' y y' hx' hy' gx
    gx' gy gy' s r z h3 h4 h5 τ => ?_
  have h6 := h2.1 hδ (SliceDatum.areLineSigns_of_multiplies (by norm_num) hσ.isInvertible
    hσ.orients hσ.multiplies) gx gx' gy gy' h3 (h2.2 hδ fun _ _ R hR => hσ.isMultiple hy' hx' R
      (mem_of_eq_of_mem (mem_singleton_iff.1 hR) (line_mem_lines (e₁ gx') (e₁ gy')))) h4 h5 τ
  rwa [mul_one] at h6

/-- Each framing has a sign after each small weight. -/
private theorem IsFamily.eventually_exists_hasWeightedSign
    {k k' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
    {K : C(EReal × EReal, N.ZeroTerm)} (h : 𝒮.IsFamily k k' K D) {p q : EReal}
    (hb : b.IsFraming (D p q) 𝒮.space 𝒮.space 𝒮.forms) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (hδ : 0 < δ)
      (σ : BorderFunction N.bundle.cylinder.imaginaryForms.jets
        (Lp (ImaginaryForm 4) 2 N.frame.cylinder.volume)),
        ∃ s, 𝒮.HasWeightedSign hδ (diagonal K p q) σ b s :=
  (h.eventually_exists_hasSign hb).mono fun _ h1 hδ _ => (h1 hδ _).imp fun _ hs =>
    hasWeightedSign_iff.2 hs

variable {k k' k₁ k₁' : EReal → EReal → End ℝ (SmoothSection N.bundle.imaginaryPairs)}
  {K K₁ : C(EReal × EReal, N.ZeroTerm)} {D₁ : EReal → EReal → X → X} {O₁ : ℝ → ℝ → X → X}
  {β P P₁ : EReal → N.ZeroTerm}

/-- **Two families of operators** that start at the same operator and end at complex linear ones
give the same sign, if the framings of the limits have the same signs. -/
theorem transportSign_iff_of_families (h : 𝒮.IsFamily k k' K D) (h₁ : 𝒮.IsFamily k₁ k₁' K₁ D₁)
    (hgap : ∀ τ x y, IsWeakEigenvector
      (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hgap₁ : ∀ τ x y, IsWeakEigenvector
      (-(-N.bundle.hessian N.bundle.isConnection_zero.1) + k₁' ⊤ ⊤) 0 τ x y → x = 0 ∧ y = 0)
    (hO : ∀ T r u,
      D (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O T r u))
    (hO₁ : ∀ T r u,
      D₁ (2 * T * (1 - r) : ℝ) (2 * T * r : ℝ) (𝒮.shift (-T) u) = 𝒮.shift (-T) (O₁ T r u))
    (hJ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
      (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
          k (t + ⊥) (t + 0) (hv.isComplexField.sections u) =
        hv.isComplexField.sections
          ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k (t + ⊥) (t + 0) u))
    (hJ₁ : ∀ (t : ℝ) (u : SmoothSection N.bundle.imaginaryPairs),
      (-N.bundle.hessian N.bundle.isConnection_zero.1) (hv.isComplexField.sections u) -
          k₁ (t + ⊥) (t + 0) (hv.isComplexField.sections u) =
        hv.isComplexField.sections
          ((-N.bundle.hessian N.bundle.isConnection_zero.1) u - k₁ (t + ⊥) (t + 0) u))
    (hK : ∀ p q, K (p, q) = (1 - switchTime p) • β q + switchTime p • P q)
    (hK₁ : ∀ p q, K₁ (p, q) = (1 - switchTime p) • β q + switchTime p • P₁ q)
    (hσ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ σ, AreCoherentSigns v (fun s : Fin 3 ⊕ Fin 3 =>
      Sum.elim ![β ⊥, P ⊥, P₁ ⊥] ![β ⊤, P ⊤, P₁ ⊤] s - δ • .id ℝ _)
        {.inl 1, .inl 2, .inr 1, .inr 2} σ)
    {d d' d₁ d₁' : ℝ →ᵇ N.ZeroTerm}
    (hd : ∀ t : ℝ, d t = (1 - switchTime t) • β ⊥ + switchTime t • P ⊥)
    (hd' : ∀ t : ℝ, d' t = (1 - switchTime t) • β ⊤ + switchTime t • P ⊤)
    (hd₁ : ∀ t : ℝ, d₁ t = (1 - switchTime t) • β ⊥ + switchTime t • P₁ ⊥)
    (hd₁' : ∀ t : ℝ, d₁' t = (1 - switchTime t) • β ⊤ + switchTime t • P₁ ⊤)
    (hb : 𝒮.HaveSameSigns (β ⊥) (P ⊥) (P₁ ⊥) d d₁ b f)
    (hb' : 𝒮.HaveSameSigns (β ⊤) (P ⊤) (P₁ ⊤) d' d₁' b' f')
    (qb : ∀ k, (fun u => b.Q u k) ∈ 𝒮.forms) (qb' : ∀ k, (fun u => b'.Q u k) ∈ 𝒮.forms)
    (qf : ∀ k, (fun u => f.Q u k) ∈ 𝒮.forms) (qf' : ∀ k, (fun u => f'.Q u k) ∈ 𝒮.forms)
    (he : e.IsFraming (D ⊤ 0) 𝒮.space 𝒮.space 𝒮.forms) (hm : e.m = 0)
    (hc : c.IsComplexFraming (D ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms)
    (hc' : c'.IsComplexFraming (D₁ ⊥ 0) 𝒮.product 𝒮.product 𝒮.space 𝒮.space 𝒮.forms) (τ : ℤ) :
    (∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O T) 𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (b.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (b'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ) ↔
    ∃ T₀ : ℝ, ∀ T ≥ T₀, TransportSign (O₁ T) 𝒮.space 𝒮.space 𝒮.forms
        ((e.transport (𝒮.shift T) (𝒮.shift (-T))).append
          (f.transport (𝒮.shift (-T)) (𝒮.shift T)))
        ((c'.transport (𝒮.shift (-T)) (𝒮.shift T)).append
          (f'.transport (𝒮.shift T) (𝒮.shift (-T)))) τ := by
  have k := diagonal_of_switchTime hK
  have h1 := h.eventually_transportSign_iff_of_comm hgap hO hJ he.2.1 hm hc qb qb' hK
    (fun t => (k.2 t).1) hd hd' (Fin 3 ⊕ Fin 3)
  have h2 := h₁.eventually_transportSign_iff_of_comm hgap₁ hO₁ hJ₁ he.2.1 hm hc' qf qf' hK₁
    (fun t => (k.2 t).1) hd₁ hd₁' (Fin 3 ⊕ Fin 3)
  have h3 := h.eventually_exists_hasWeightedSign he
  refine ((((h1.and h2).and (h3.and hσ)).and (hb.and hb')).and self_mem_nhdsWithin).exists.elim
    fun δ h => ?_
  have hδ : 0 < δ := h.2
  refine h.1.1.2.2.elim fun σ hσ => ?_
  refine (h.1.1.2.1 hδ (σ (.inr 0) (.inl 0))).elim fun s hs => ?_
  refine (h.1.2.1 hδ hσ (i := .inl 0) (j := .inl 1) (k := .inl 2) (by simp) (by simp) rfl rfl
    rfl).elim fun z hz => ?_
  refine (h.1.2.2 hδ hσ (i := .inr 0) (j := .inr 1) (k := .inr 2) (by simp) (by simp) rfl rfl
    rfl).elim fun z' hz' => ?_
  exact (h.1.1.1.1 hδ hσ (x := .inl 0) (x' := .inl 1) (y := .inr 0) (y' := .inr 1) (by simp)
    (by simp) rfl rfl rfl rfl hs hz.1 hz'.1 τ).trans
      (h.1.1.1.2 hδ hσ (x := .inl 0) (x' := .inl 2) (y := .inr 0) (y' := .inr 2) (by simp)
        (by simp) rfl rfl rfl rfl hs hz.2 hz'.2 τ).symm

end SlowOperators

end FurtherProofs.Orbifold
