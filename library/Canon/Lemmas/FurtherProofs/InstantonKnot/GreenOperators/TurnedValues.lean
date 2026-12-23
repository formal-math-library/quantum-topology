/-
Operators over a line when their values are turned.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Rebased

/-!
# Turned values

Let `R` be a Green operator, and let isomorphisms of the values which depend on the time commute
with its inverse up to a bounded term.  Operators `1 + b R` are conjugate by them to operators with
other terms.  Coherent signs are carried along if the isomorphisms are joined to the identity.

## Main definitions

* `FurtherProofs.InstantonKnot.IsTurn R γ c`: the isomorphisms `γ` and the term `c`.
* `FurtherProofs.InstantonKnot.turnUnknowns R γ c`: the isomorphism of the unknowns.
* `FurtherProofs.InstantonKnot.IsTurnPath`: paths of such isomorphisms.

## Main results

* `FurtherProofs.InstantonKnot.IsTurn.comp_greenOperator`: the terms of turned operators.
* `FurtherProofs.InstantonKnot.IsGreenLine.exists_turned`: **the signs of turned operators.**
-/

open scoped Topology BoundedContinuousFunction
open Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open FurtherProofs.PropertyP (comp_mem_approximable mem_approximable_comp)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The isomorphisms `γ` of the values commute with `R⁻¹` up to the terms `c`. -/
structure IsTurn (R : PathOperator H) (γ c : ℝ →ᵇ H →L[ℝ] H) : Prop where
  comm (f : SquarePaths H) : fibreMul volume 2 γ (R f) =
    R (fibreMul volume 2 γ f + fibreMul volume 2 c (R f))
  exists_inverse : ∃ γ' c' : ℝ →ᵇ H →L[ℝ] H, (∀ t, γ t ∘L γ' t = .id ℝ H) ∧
    (∀ t, γ' t ∘L γ t = .id ℝ H) ∧ (∀ t, γ t ∘L c' t + c t ∘L γ' t = 0) ∧
      ∀ f, fibreMul volume 2 γ' (R f) = R (fibreMul volume 2 γ' f + fibreMul volume 2 c' (R f))

/-- The isomorphism `R⁻¹ γ R` of the unknowns. -/
def turnUnknowns (R : PathOperator H) (γ c : ℝ →ᵇ H →L[ℝ] H) : PathOperator H :=
  fibreMul volume 2 γ + fibreMul volume 2 c ∘L R

/-- Terms act one after the other. -/
private theorem fibreMul_fibreMul {b b' : ℝ →ᵇ H →L[ℝ] H} (h : ∀ t, b t ∘L b' t = .id ℝ H)
    (f : SquarePaths H) : fibreMul volume 2 b (fibreMul volume 2 b' f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b (fibreMul volume 2 b' f), coeFn_fibreMul b' f] with t h1 h2
  rw [h1, h2]
  exact DFunLike.congr_fun (h t) (f t)

/-- Sums of products of terms. -/
private theorem fibreMul_add_fibreMul {b₀ b₁ b₂ b₃ b₄ b₅ : ℝ →ᵇ H →L[ℝ] H}
    (h : ∀ t, b₀ t ∘L b₁ t + b₂ t ∘L b₃ t = b₄ t ∘L b₅ t) (f : SquarePaths H) :
    fibreMul volume 2 b₀ (fibreMul volume 2 b₁ f) + fibreMul volume 2 b₂ (fibreMul volume 2 b₃ f) =
      fibreMul volume 2 b₄ (fibreMul volume 2 b₅ f) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_fibreMul b₀ (fibreMul volume 2 b₁ f), coeFn_fibreMul b₁ f,
    coeFn_fibreMul b₂ (fibreMul volume 2 b₃ f), coeFn_fibreMul b₃ f,
    coeFn_fibreMul b₄ (fibreMul volume 2 b₅ f), coeFn_fibreMul b₅ f,
    Lp.coeFn_add (fibreMul volume 2 b₀ (fibreMul volume 2 b₁ f))
      (fibreMul volume 2 b₂ (fibreMul volume 2 b₃ f))] with t h1 h2 h3 h4 h5 h6 h7
  rw [h7, Pi.add_apply, h1, h2, h3, h4, h5, h6]
  exact DFunLike.congr_fun (h t) (f t)

variable {R : PathOperator H} {γ c : ℝ →ᵇ H →L[ℝ] H}

theorem turnUnknowns_apply (R : PathOperator H) (γ c : ℝ →ᵇ H →L[ℝ] H) (f : SquarePaths H) :
    turnUnknowns R γ c f = fibreMul volume 2 γ f + fibreMul volume 2 c (R f) := rfl

/-- The isomorphism for the inverse. -/
private theorem turnUnknowns_turnUnknowns {γ' c' : ℝ →ᵇ H →L[ℝ] H}
    (h1 : ∀ t, γ t ∘L γ' t = .id ℝ H) (h2 : ∀ t, γ t ∘L c' t + c t ∘L γ' t = 0)
    (h3 : ∀ f, fibreMul volume 2 γ' (R f) = R (turnUnknowns R γ' c' f)) (f : SquarePaths H) :
    turnUnknowns R γ c (turnUnknowns R γ' c' f) = f := by
  have h4 := fibreMul_add_fibreMul (b₄ := 0) (b₅ := 0)
    (fun t => (h2 t).trans (ContinuousLinearMap.zero_comp 0).symm) (R f)
  rw [map_zero, zero_apply] at h4
  rw [turnUnknowns_apply R γ, ← h3, turnUnknowns_apply, map_add, fibreMul_fibreMul h1, add_assoc,
    h4, add_zero]

theorem IsTurn.apply_turnUnknowns (h : IsTurn R γ c) (f : SquarePaths H) :
    R (turnUnknowns R γ c f) = fibreMul volume 2 γ (R f) := (h.comm f).symm

theorem IsTurn.isInvertible_fibreMul (h : IsTurn R γ c) :
    (fibreMul volume 2 γ : PathOperator H).IsInvertible := by
  obtain ⟨γ', -, h1, h2, -⟩ := h.exists_inverse
  exact ⟨.equivOfInverse' (fibreMul volume 2 γ) (fibreMul volume 2 γ')
    (ContinuousLinearMap.ext (fibreMul_fibreMul h1))
    (ContinuousLinearMap.ext (fibreMul_fibreMul h2)), rfl⟩

theorem IsTurn.isInvertible_turnUnknowns (h : IsTurn R γ c) :
    (turnUnknowns R γ c).IsInvertible := by
  obtain ⟨γ', c', h1, h2, h3, h4⟩ := h.exists_inverse
  have h5 (t : ℝ) : γ' t ∘L c t + c' t ∘L γ t = 0 := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h6 := DFunLike.congr_fun (h2 t)
    have h7 : γ' t (γ t (c' t (γ t x)) + c t (γ' t (γ t x))) = γ' t 0 :=
      congrArg (γ' t) (DFunLike.congr_fun (h3 t) (γ t x))
    change ∀ x, γ' t (γ t x) = x at h6
    rwa [map_add, h6, h6, map_zero, add_comm] at h7
  exact ⟨.equivOfInverse (turnUnknowns R γ c) (turnUnknowns R γ' c')
    (turnUnknowns_turnUnknowns h2 h5 h.comm) (turnUnknowns_turnUnknowns h1 h3 h4), rfl⟩

/-- **The terms of turned operators.** -/
theorem IsTurn.comp_greenOperator (h : IsTurn R γ c) {b b' : ℝ →ᵇ H →L[ℝ] H}
    (hb : ∀ t, γ t ∘L b' t = c t + b t ∘L γ t) :
    fibreMul volume 2 γ ∘L greenOperator R b' = greenOperator R b ∘L turnUnknowns R γ c := by
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 := fibreMul_add_fibreMul (b₀ := c) (b₁ := .const ℝ (.id ℝ H)) (fun t => (hb t).symm) (R f)
  change fibreMul volume 2 γ (f + fibreMul volume 2 b' (R f)) =
    turnUnknowns R γ c f + fibreMul volume 2 b (R (turnUnknowns R γ c f))
  have h2 : fibreMul volume 2 (.const ℝ (.id ℝ H)) (R f) = R f :=
    Lp.ext ((coeFn_fibreMul _ _).mono fun _ h => h)
  rw [h2] at h1
  rw [h.apply_turnUnknowns, turnUnknowns_apply, map_add, add_assoc, h1]

variable {σ : ℝ}

/-- The limits of the inverse. -/
private theorem tendsto_inverse {ι : Type*} {l : Filter ι} {g g' : ι → H →L[ℝ] H} {K : ℝ}
    {k k' : H →L[ℝ] H} (hg : ∀ i, g' i ∘L g i = .id ℝ H) (hK : ∀ i, ‖g' i‖ ≤ K)
    (hk : k ∘L k' = .id ℝ H) (h : Tendsto g l (𝓝 k)) : Tendsto g' l (𝓝 k') := by
  have h1 (i : ι) : g' i - k' = g' i ∘L (k - g i) ∘L k' := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, hk,
      ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc, hg,
      ContinuousLinearMap.id_comp]
  have h2 := ((tendsto_iff_norm_sub_tendsto_zero.1 h).const_mul K).mul_const ‖k'‖
  rw [mul_zero, zero_mul] at h2
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    h2)
  rw [h1, norm_sub_rev, mul_assoc]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hK i)
    (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) ((norm_nonneg _).trans (hK i)))

/-- The limits of a turned term. -/
private theorem tendsto_turned {ι : Type*} {l : Filter ι} {g g' c b : ι → H →L[ℝ] H} {K : ℝ}
    {k d β β' : H →L[ℝ] H} (hg : ∀ i, g' i ∘L g i = .id ℝ H) (hK : ∀ i, ‖g' i‖ ≤ K)
    (hk : IsTurn R (.const ℝ k) (.const ℝ d)) (hβ : k ∘L β' = d + β ∘L k)
    (h : Tendsto (fun i => (g i, c i)) l (𝓝 (k, d))) (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun i => g' i ∘L (c i + b i ∘L g i)) l (𝓝 β') := by
  obtain ⟨κ, -, h1, h2, -⟩ := hk.exists_inverse
  have h3 : Tendsto g l (𝓝 k) := (continuous_fst.tendsto _).comp h
  have h4 : Tendsto g' l (𝓝 (κ 0)) := tendsto_inverse hg hK (h1 0) h3
  have h5 : κ 0 ∘L (d + β ∘L k) = β' := by
    rw [← hβ, ← ContinuousLinearMap.comp_assoc]
    exact congrArg (· ∘L β') (h2 0)
  have h6 : Tendsto c l (𝓝 d) := (continuous_snd.tendsto _).comp h
  have h7 : Continuous fun p : (H →L[ℝ] H) × (H →L[ℝ] H) × (H →L[ℝ] H) × (H →L[ℝ] H) =>
      p.1 ∘L (p.2.1 + p.2.2.1 ∘L p.2.2.2) :=
    continuous_fst.clm_comp ((continuous_fst.comp continuous_snd).add
      ((continuous_fst.comp (continuous_snd.comp continuous_snd)).clm_comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  exact h5 ▸ (h7.tendsto (κ 0, d, β, k)).comp
    (h4.prodMk_nhds (h6.prodMk_nhds (hb.prodMk_nhds h3)))

/-- **The limits of turned operators.** -/
theorem IsTurn.mem_greenHull (h : IsTurn R γ c) {β₀ β₁ β₀' β₁' g₀ g₁ c₀ c₁ : H →L[ℝ] H}
    (h₀ : Tendsto (fun t => (γ (σ * t), c (σ * t))) atBot (𝓝 (g₀, c₀)))
    (h₁ : Tendsto (fun t => (γ (σ * t), c (σ * t))) atTop (𝓝 (g₁, c₁)))
    (hg₀ : IsTurn R (.const ℝ g₀) (.const ℝ c₀)) (hg₁ : IsTurn R (.const ℝ g₁) (.const ℝ c₁))
    (hβ₀ : g₀ ∘L β₀' = c₀ + β₀ ∘L g₀) (hβ₁ : g₁ ∘L β₁' = c₁ + β₁ ∘L g₁) {T T' : PathOperator H}
    (hT : T ∈ greenHull σ R β₀ β₁)
    (hT' : fibreMul volume 2 γ ∘L T' = T ∘L turnUnknowns R γ c) : T' ∈ greenHull σ R β₀' β₁' := by
  obtain ⟨_, ⟨b, hb₀, hb₁, rfl⟩, hK⟩ := hT
  obtain ⟨γ', -, h1, h2, -⟩ := h.exists_inverse
  have hγ' (t : ℝ) := γ'.norm_coe_le_norm (σ * t)
  refine ⟨_, ⟨γ' * (c + b * γ), tendsto_turned (fun t => h2 _) hγ' hg₀ hβ₀ h₀ hb₀,
    tendsto_turned (fun t => h2 _) hγ' hg₁ hβ₁ h₁ hb₁, rfl⟩, ?_⟩
  have h5 := h.comp_greenOperator (b := b) (b' := γ' * (c + b * γ)) fun t => by
    change γ t ∘L (γ' t ∘L (c t + b t ∘L γ t)) = _
    rw [← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.id_comp]
  have h6 : T' - greenOperator R (γ' * (c + b * γ)) = fibreMul volume 2 γ' ∘L
      (T - greenOperator R b) ∘L turnUnknowns R γ c := by
    rw [ContinuousLinearMap.sub_comp, ← hT', ← h5, ← ContinuousLinearMap.comp_sub]
    exact ContinuousLinearMap.ext fun f => (fibreMul_fibreMul h2 _).symm
  rw [h6]
  exact comp_mem_approximable _ (mem_approximable_comp hK _)

/-- **The limits of turned operators** if the map of the values does not depend on the time. -/
theorem IsTurn.comp_mem_greenHull {g c β₀ β₁ β₀' β₁' : H →L[ℝ] H}
    (h : IsTurn R (.const ℝ g) (.const ℝ c)) (h₀ : g ∘L β₀ = c + β₀' ∘L g)
    (h₁ : g ∘L β₁ = c + β₁' ∘L g) {T T' : PathOperator H} (hT : T ∈ greenHull σ R β₀ β₁)
    (hT' : g.compLpL 2 volume ∘L T = T' ∘L turnUnknowns R (.const ℝ g) (.const ℝ c)) :
    T' ∈ greenHull σ R β₀' β₁' := by
  obtain ⟨_, ⟨b, hb₀, hb₁, rfl⟩, hK⟩ := hT
  obtain ⟨γ', -, h2, h3, -⟩ := h.exists_inverse
  obtain ⟨a, ha⟩ := h.isInvertible_turnUnknowns
  let b' : ℝ →ᵇ H →L[ℝ] H := (.const ℝ g * b - .const ℝ c) * .const ℝ (γ' 0)
  have h4 {β β' : H →L[ℝ] H} (hβ : g ∘L β = c + β' ∘L g) : (g ∘L β - c) ∘L γ' 0 = β' := by
    rw [hβ, add_sub_cancel_left, ContinuousLinearMap.comp_assoc]
    exact (congrArg (β' ∘L ·) (h2 0)).trans (ContinuousLinearMap.comp_id β')
  have h5 : Continuous fun β : H →L[ℝ] H => (g ∘L β - c) ∘L γ' 0 := by fun_prop
  refine ⟨_, ⟨b', h4 h₀ ▸ (h5.tendsto β₀).comp hb₀, h4 h₁ ▸ (h5.tendsto β₁).comp hb₁, rfl⟩, ?_⟩
  have h6 := h.comp_greenOperator (b := b') (b' := b) fun t => by
    change g ∘L b t = c + ((g ∘L b t - c) ∘L γ' 0) ∘L g
    rw [ContinuousLinearMap.comp_assoc, show γ' 0 ∘L g = .id ℝ H from h3 0,
      ContinuousLinearMap.comp_id, add_sub_cancel]
  have h7 : T' - greenOperator R b' =
      g.compLpL 2 volume ∘L (T - greenOperator R b) ∘L a.symm.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun f => ?_
    obtain ⟨f, rfl⟩ := a.surjective f
    have h8 : g.compLpL 2 volume (T f) = T' (a f) := by
      rw [← ContinuousLinearEquiv.coe_coe a, ha]
      exact DFunLike.congr_fun hT' f
    have h9 : g.compLpL 2 volume (greenOperator R b f) = greenOperator R b' (a f) := by
      rw [← ContinuousLinearEquiv.coe_coe a, ha, ← fibreMul_const]
      exact DFunLike.congr_fun h6 f
    change T' (a f) - greenOperator R b' (a f) =
      g.compLpL 2 volume (T (a.symm (a f)) - greenOperator R b (a.symm (a f)))
    rw [a.symm_apply_apply, map_sub, h8, h9]
  rw [h7]
  exact comp_mem_approximable _ (mem_approximable_comp hK _)

/-- A path of turns with the terms `c`, which begins at the identity.  It has the limits `g₀` and
`g₁`. -/
structure IsTurnPath (σ : ℝ) (R : PathOperator H) (γ c : unitInterval → ℝ →ᵇ H →L[ℝ] H)
    (g₀ g₁ : unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)) : Prop where
  continuous : Continuous γ
  continuous_term : Continuous c
  apply_zero : γ 0 = .const ℝ (.id ℝ H)
  term_zero : c 0 = 0
  isTurn (z : unitInterval) : IsTurn R (γ z) (c z)
  tendsto_atBot (z : unitInterval) :
    Tendsto (fun t => (γ z (σ * t), c z (σ * t))) atBot (𝓝 (g₀ z))
  tendsto_atTop (z : unitInterval) :
    Tendsto (fun t => (γ z (σ * t), c z (σ * t))) atTop (𝓝 (g₁ z))

/-- Inverse maps depend continuously on the maps. -/
private theorem continuous_inverse {Z E F : Type*} [TopologicalSpace Z] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : Z → E →L[ℝ] F} (hT : Continuous T) (h : ∀ z, (T z).IsInvertible) :
    Continuous fun z => (T z).inverse :=
  continuous_iff_continuousAt.2 fun z =>
    ((h z).contDiffAt_map_inverse (n := 0)).continuousAt.comp hT.continuousAt

variable [CompleteSpace H] {hσ : σ * σ = 1} {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}
  {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths H) (SquarePaths H)}

/-- Conjugates of invertible operators are bounded below. -/
private theorem isBelow_of_comp {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] {S : E →L[ℝ] F} {S' : E' →L[ℝ] F'} {a : F' →L[ℝ] F}
    {u : E' →L[ℝ] E} (ha : a.IsInvertible) (hS : S.IsInvertible) (hu : u.IsInvertible)
    (h : a ∘L S' = S ∘L u) : IsBelow S' := by
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨u, rfl⟩ := hu
  have h1 : IsBelow (.id ℝ E') := ⟨1, one_pos, fun x => (one_mul _).le⟩
  convert h1.comp_comp (.refl ℝ E') ((u.trans S).trans a.symm) using 1
  exact ContinuousLinearMap.ext fun x => (a.symm_apply_eq.2 (DFunLike.congr_fun h x).symm).symm

/-- **The signs of turned operators.** -/
theorem IsGreenLine.exists_turned (h : IsGreenLine hσ R β τ)
    {g : 𝓛 → unitInterval → (H →L[ℝ] H) × (H →L[ℝ] H)} (hg : ∀ s, IsTurnPath σ R
      (fun z => .const ℝ (g s z).1) (fun z => .const ℝ (g s z).2) (g s) (g s))
    {β' : 𝓛 → H →L[ℝ] H} (hβ : ∀ s, (g s 1).1 ∘L β' s = (g s 1).2 + β s ∘L (g s 1).1) :
    ∃ τ', IsGreenLine hσ R β' τ' ∧ ∀ {s t p q}
      {S S' : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
      {γ c : unitInterval → ℝ →ᵇ H →L[ℝ] H}, IsTurnPath σ R γ c (g s) (g t) →
        corner S ∈ greenHull σ R (β s) (β t) → S.IsInvertible →
          (fibreMul volume 2 (γ 1)).prodMap (.id ℝ _) ∘L S' =
            S ∘L (turnUnknowns R (γ 1) (c 1)).prodMap (.id ℝ _) → τ' s t S' = τ s t S := by
  have h1 (s : 𝓛) (z : unitInterval) : (g s z).1.IsInvertible := by
    obtain ⟨κ, -, h1, h2, -⟩ := ((hg s).isTurn z).exists_inverse
    exact ⟨.equivOfInverse' _ (κ 0) (h1 0) (h2 0), rfl⟩
  have h2 (s : 𝓛) : Continuous (g s) :=
    ((continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp (hg s).continuous).prodMk
      ((continuous_eval_const (F := ℝ →ᵇ H →L[ℝ] H) 0).comp (hg s).continuous_term)
  let b (z : unitInterval) (s : 𝓛) : H →L[ℝ] H :=
    (g s z).1.inverse ∘L ((g s z).2 + β s ∘L (g s z).1)
  have h3 (s : 𝓛) (z : unitInterval) : (g s z).1 ∘L b z s = (g s z).2 + β s ∘L (g s z).1 := by
    rw [← ContinuousLinearMap.comp_assoc, (h1 s z).self_comp_inverse, ContinuousLinearMap.id_comp]
  have h4 (s : 𝓛) : Continuous fun z => b z s :=
    (continuous_inverse (continuous_fst.comp (h2 s)) (h1 s)).clm_comp
      ((continuous_snd.comp (h2 s)).add (continuous_const.clm_comp (continuous_fst.comp (h2 s))))
  have hb0 : b 0 = β := funext fun s => by
    have h5 : (g s 0).1 = .id ℝ H := DFunLike.congr_fun (hg s).apply_zero 0
    have h6 : (g s 0).2 = 0 := DFunLike.congr_fun (hg s).term_zero 0
    simp [b, h5, h6]
  have hb1 : b 1 = β' := funext fun s => by
    have h5 := congrArg ((g s 1).1.inverse ∘L ·) (hβ s)
    change (g s 1).1.inverse ∘L (g s 1).1 ∘L β' s = b 1 s at h5
    rw [← h5, ← ContinuousLinearMap.comp_assoc, (h1 s 1).inverse_comp_self,
      ContinuousLinearMap.id_comp]
  rw [← hb0] at h
  obtain ⟨τ', h5, h6⟩ := h.exists_moved (R := fun _ => R) continuous_const (fun _ => h.isGreen) h4
    fun s z => isBelow_of_comp ((hg s).isTurn z).isInvertible_fibreMul (hb0 ▸ h.isInvertible s)
      ((hg s).isTurn z).isInvertible_turnUnknowns
        (((hg s).isTurn z).comp_greenOperator (b := .const ℝ (β s)) fun _ => h3 s z)
  refine ⟨τ', hb1 ▸ h5, fun {s t p q S S' γ c} hγ hS hi hS' => ?_⟩
  have h8 (z) := (hγ.isTurn z).isInvertible_fibreMul
  have h8' (z) := (hγ.isTurn z).isInvertible_turnUnknowns
  let T (z : unitInterval) : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ) :=
    (fibreMul volume 2 (γ z)).inverse.prodMap (.id ℝ _) ∘L S ∘L
      (turnUnknowns R (γ z) (c z)).prodMap (.id ℝ _)
  have h9 (z) : (fibreMul volume 2 (γ z)).prodMap (.id ℝ _) ∘L T z =
      S ∘L (turnUnknowns R (γ z) (c z)).prodMap (.id ℝ _) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ rfl
    exact (h8 z).self_apply_inverse _
  have h10 : T 0 = S := by
    have h11 : fibreMul volume 2 (.const ℝ (.id ℝ H)) = .id ℝ (SquarePaths H) :=
      ContinuousLinearMap.ext fun f => Lp.ext ((coeFn_fibreMul _ f).mono fun _ h => h)
    have h12 : turnUnknowns R (γ 0) (c 0) = .id ℝ (SquarePaths H) := by
      rw [turnUnknowns, hγ.apply_zero, hγ.term_zero, h11, map_zero, ContinuousLinearMap.zero_comp,
        add_zero]
    refine ContinuousLinearMap.ext fun x => ?_
    change ((fibreMul volume 2 (γ 0)).inverse (S (turnUnknowns R (γ 0) (c 0) x.1, x.2)).1,
      (S (turnUnknowns R (γ 0) (c 0) x.1, x.2)).2) = S x
    rw [h12, hγ.apply_zero, h11, ContinuousLinearMap.inverse_id]
    rfl
  have h11 : T 1 = S' := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h12 := DFunLike.congr_fun ((h9 1).trans hS'.symm) x
    exact ((h8 1).prodMap (isInvertible_id _)).injective h12
  have h12 : Continuous fun z => turnUnknowns R (γ z) (c z) :=
    ((fibreMul volume 2).continuous.comp hγ.continuous).add
      (((fibreMul volume 2).continuous.comp hγ.continuous_term).clm_comp continuous_const)
  have h13 (z) : IsBelow (T z) := isBelow_of_comp ((h8 z).prodMap (isInvertible_id _)) hi
    ((h8' z).prodMap (isInvertible_id _)) (h9 z)
  rw [← h11, h6 (s := s) (t := t) (T := T) ?_ (fun z => ?_) (by rwa [h10]) h13, h10]
  · exact (Continuous.prod_mapL ℝ (continuous_inverse ((fibreMul volume 2).continuous.comp
      hγ.continuous) h8) continuous_const).clm_comp
        (continuous_const.clm_comp (.prod_mapL ℝ h12 continuous_const))
  · refine (hγ.isTurn z).mem_greenHull (hγ.tendsto_atBot z) (hγ.tendsto_atTop z) ((hg s).isTurn z)
      ((hg t).isTurn z) (h3 s z) (h3 t z) hS (ContinuousLinearMap.ext fun f => ?_)
    exact congrArg Prod.fst (DFunLike.congr_fun (h9 z) (f, 0))

end FurtherProofs.InstantonKnot
