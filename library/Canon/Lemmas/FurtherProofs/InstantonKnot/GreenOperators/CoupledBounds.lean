/-
Lower bounds for coupled operators over a line.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.EdgeCutoffs
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlaneDense
import Canon.Lemmas.FloerAnalysis.SquareStrip.PlanePaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.DilatedPaths
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SmallRest

/-!
# Lower bounds for coupled operators

Operators on a wide strip are coupled to the adjoints of other operators over a line.  We deduce
that the coupled operators are bounded below, and that they become complex linear beside a static
one, from estimates for smooth functions on the strip and for test fields.

## Main definition

* `FurtherProofs.InstantonKnot.HasCoupledBound`: bounds for two coupled equations.

## Main results

* `FurtherProofs.InstantonKnot.dense_wideGraph`: smooth functions on the strip.
* `FurtherProofs.InstantonKnot.HasCoupledBound.norm_le_coupledOperator`: **coupled operators are
  bounded below.**
* `FurtherProofs.InstantonKnot.isInvertible_coupledOperator`: then they are invertible.
* `FurtherProofs.InstantonKnot.exists_isLinearBeside`: **they become complex linear.**
-/

open ContinuousLinearMap FloerAnalysis MeasureTheory Set Topology
open scoped BoundedContinuousFunction RealInnerProductSpace
open private isInvertible_of_injective from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknown
open private sub_mem_of_corner_eq from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknowns

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

/-- **Smooth functions on the wide strip** are the values of the Green operator on a dense set, and
there the operator on the strip has the values of `1 + b R`. -/
theorem dense_wideGraph {d : ℕ} {α β : ℝ} (hα : α ≤ 0) (hβ : 1 ≤ β)
    (S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (m c : Fin d → ℝ × ℝ →ᵇ ℝ) : Dense {f | (timeGreen (intervalInverse α β) f,
      greenOperator (timeGreen (intervalInverse α β)) (sliceTerm α β (wallField m c) +
        pageStripTerm α β S) f) ∈ wideGraph α β S m c} := by
  have hαβ : α < β := by linarith
  refine (dense_isStripTest hαβ).mono ?_
  rintro x ⟨a, ha, hx⟩
  obtain ⟨u, u', y, hu, hu', hy, h, hG⟩ := ha.exists_path hαβ
  obtain rfl : x = u' + y := by
    refine Lp.ext ?_
    filter_upwards [hx, hu', hy, Lp.coeFn_add u' y] with t h1 h2 h3 h4
    rw [h4, Pi.add_apply]
    refine Lp.ext ?_
    filter_upwards [h1, h2, h3, Lp.coeFn_add (u' t) (y t)] with s h5 h6 h7 h8
    rw [h5, h8, Pi.add_apply, h6, h7]
  have h1 := h.timeGreen_eq (isSymmetric_intervalInverse hαβ subset_rfl) hG
  refine ⟨a, ha, h1.symm ▸ hu, ?_⟩
  have h2 := isPlanePath_wideOperator hα hβ (S := S) (m := m) (c := c) hu hu' hy
  rw [← add_assoc] at h2
  convert h2 using 1
  exact congrArg (fun z => u' + y + fibreMul volume 2 _ z) h1

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] {R₁ : PathOperator H₁}
  {R₂ : PathOperator H₂} {N N' : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁}
  {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {κ : ℝ}

/-- The size of a vector is seen by products with a dense set. -/
private theorem norm_le_of_inner {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {G : X →L[ℝ] X} (hG : DenseRange G) {𝒮 : Set X} (h𝒮 : Dense 𝒮) {d : X} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ f ∈ 𝒮, |⟪G f, d⟫| ≤ c * ‖G f‖) : ‖d‖ ≤ c := by
  have h1 : |⟪d, d⟫| ≤ c * ‖d‖ := by
    refine hG.induction_on (p := fun x => |⟪x, d⟫| ≤ c * ‖x‖) d
      (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    exact h𝒮.induction (P := fun f => |⟪G f, d⟫| ≤ c * ‖G f‖) h
      (isClosed_le (by fun_prop) (by fun_prop)) f
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at h1
  rcases (norm_nonneg d).eq_or_lt with h2 | h2
  exacts [h2 ▸ hc, le_of_mul_le_mul_right h1 h2]

/-- Two equations are coupled by the maps `N` and `N'`, with the factor `κ`. The first one has the
value `ℓ` at `v` and the numbers `y`, for the triples `(v, y, ℓ)` in `𝒱`, and the second one has the
value `x'` at `x`, for the pairs `(x, x')` in `𝒜`. Together they are bounded below with the constant
`C`, also with further terms that are smaller than `ε`. -/
def HasCoupledBound {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {m : ℕ}
    (𝒱 : Set (H × (Fin m → ℝ) × H)) (𝒜 : Set (H' × H')) (N N' : H' →L[ℝ] H) (κ ε C : ℝ) : Prop :=
  ∀ v y ℓ x x' e e₁ e₂, (v, y, ℓ) ∈ 𝒱 → (x, x') ∈ 𝒜 → ‖e‖ ≤ ε * (‖v‖ + ‖y‖ + ‖ℓ‖) →
    ‖e₁‖ ≤ ε * (‖v‖ + ‖y‖ + ‖ℓ‖) → ‖e₂‖ ≤ ε * (‖x‖ + ‖x'‖) →
    ‖v‖ + ‖y‖ + ‖ℓ‖ + κ * (‖x‖ + ‖x'‖) ≤
      C * (‖ℓ + e + κ • (N x + e₂)‖ + ‖x' - κ • (adjoint N' v + e₁)‖)

/-- Bounds for near couplings, on dense sets, are bounds for coupled operators. The triples in `𝒱`
are nearly values of the adjoint of the second operator with the columns `a`. -/
private theorem HasCoupledBound.norm_le {m : ℕ}
    {𝒱 : Set (SquarePaths H₂ × (Fin m → ℝ) × SquarePaths H₂)}
    {𝒜 : Set (SquarePaths H₁ × SquarePaths H₁)} {N₀ N₀' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
    {a : Fin m → SquarePaths H₂} {C C' ε : ℝ} (h : HasCoupledBound 𝒱 𝒜 N₀ N₀' κ ε C)
    (hC' : ‖N₀'‖ ≤ C') (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (h𝒜 : Dense {f | (R₁ f, greenOperator R₁ b₁ f) ∈ 𝒜})
    (h𝒱 : Dense {g | ∀ y, ∃ ℓ, (adjoint R₂ g, y, ℓ) ∈ 𝒱 ∧
      ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + ∑ i, y i • a i - ℓ‖ ≤
        ε * (‖adjoint R₂ g‖ + ‖y‖ + ‖ℓ‖)})
    (hN : ∀ x x', (x, x') ∈ 𝒜 → ‖N x - N₀ x‖ ≤ ε * (‖x‖ + ‖x'‖))
    (hN' : ∀ v y ℓ, (v, y, ℓ) ∈ 𝒱 →
      ‖adjoint N' v - adjoint N₀' v‖ ≤ ε * (‖v‖ + ‖y‖ + ‖ℓ‖))
    (f : SquarePaths H₁) (g : SquarePaths H₂) (y : Fin m → ℝ) :
    ‖adjoint R₂ g‖ + ‖adjoint N' (adjoint R₂ g)‖ + ‖y‖ + κ * ‖R₁ f‖ ≤ (1 + C' + ε) * C *
      (‖greenOperator R₁ b₁ f - κ • adjoint N' (adjoint R₂ g)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (R₁ f) + ∑ i, y i • a i‖) := by
  refine (h𝒜.prod h𝒱).induction (P := fun p => ‖adjoint R₂ p.2‖ + ‖adjoint N' (adjoint R₂ p.2)‖ +
    ‖y‖ + κ * ‖R₁ p.1‖ ≤ (1 + C' + ε) * C *
      (‖greenOperator R₁ b₁ p.1 - κ • adjoint N' (adjoint R₂ p.2)‖ +
        ‖greenOperator (adjoint R₂) (adjointTerm b₂) p.2 + κ • N (R₁ p.1) + ∑ i, y i • a i‖)) ?_
    (isClosed_le (by fun_prop) (by fun_prop)) (f, g)
  rintro ⟨f, g⟩ ⟨hf, hg⟩
  obtain ⟨ℓ, hg, he⟩ := hg y
  have h1 := h _ _ _ _ _ _ _ _ hg hf he (hN' _ _ _ hg) (hN _ _ hf)
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel,
    add_right_comm (greenOperator (adjoint R₂) (adjointTerm b₂) g), add_comm ‖_ + ∑ i, y i • a i‖]
    at h1
  have h2 : ‖adjoint N' (adjoint R₂ g)‖ ≤ C' * ‖adjoint R₂ g‖ +
      ε * (‖adjoint R₂ g‖ + ‖y‖ + ‖ℓ‖) := by
    refine (norm_le_norm_add_norm_sub' _ (adjoint N₀' (adjoint R₂ g))).trans
      (add_le_add ((adjoint N₀').le_of_opNorm_le ?_ _) (hN' _ _ _ hg))
    rwa [LinearIsometryEquiv.norm_map]
  have hC0 : 0 ≤ C' := (norm_nonneg _).trans hC'
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
  have h3 : 0 ≤ κ * ‖greenOperator R₁ b₁ f‖ := by positivity
  have h4 : 0 ≤ C' * (‖y‖ + ‖ℓ‖ + κ * (‖R₁ f‖ + ‖greenOperator R₁ b₁ f‖)) := by positivity
  have h5 : 0 ≤ ε * (κ * (‖R₁ f‖ + ‖greenOperator R₁ b₁ f‖)) := by positivity
  linarith [norm_nonneg ℓ]

variable {c : ℝ} {b₁' : ℝ →ᵇ H₁ →L[ℝ] H₁}

/-- **Coupled operators are bounded below** if there are such bounds for near couplings `N₀` and
`N₀'`, on dense sets. The time of the first operator is `c` times as long as in these bounds. The
second operator has the further columns `a`. -/
theorem HasCoupledBound.norm_le_coupledOperator {m : ℕ}
    {𝒱 : Set (SquarePaths H₂ × (Fin m → ℝ) × SquarePaths H₂)}
    {𝒜 : Set (SquarePaths H₁ × SquarePaths H₁)} {N₀ N₀' : SquarePaths H₁ →L[ℝ] SquarePaths H₂}
    {a : Fin m → SquarePaths H₂} {C C' ε : ℝ} (h : HasCoupledBound 𝒱 𝒜 N₀ N₀' κ ε C)
    (hC' : ‖N₀'‖ ≤ C') (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hc : 0 < c) (hb₁ : ∀ t, b₁' t = b₁ (t / c))
    (hR₁ : DenseRange R₁) (h𝒜 : Dense {f | (R₁ f, greenOperator R₁ b₁ f) ∈ 𝒜})
    (h𝒱 : Dense {g | ∀ y, ∃ ℓ, (adjoint R₂ g, y, ℓ) ∈ 𝒱 ∧
      ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + ∑ i, y i • a i - ℓ‖ ≤
        ε * (‖adjoint R₂ g‖ + ‖y‖ + ‖ℓ‖)})
    (hN : ∀ x x', (x, x') ∈ 𝒜 → ‖N (dilatedPath hc x) - N₀ x‖ ≤ ε * (‖x‖ + ‖x'‖))
    (hN' : ∀ v y ℓ x x', (v, y, ℓ) ∈ 𝒱 → (x, x') ∈ 𝒜 →
      |⟪v, N' (dilatedPath hc x)⟫ - ⟪v, N₀' x⟫| ≤ ε * (‖v‖ + ‖y‖ + ‖ℓ‖) * ‖x‖)
    (f : SquarePaths H₁) (g : SquarePaths H₂) (y : Fin m → ℝ) :
    ‖adjoint R₂ g‖ + ‖adjoint N' (adjoint R₂ g)‖ + ‖y‖ + κ * ‖dilatedOperator hc R₁ f‖ ≤
      (1 + C' + ε) * C *
        (‖greenOperator (dilatedOperator hc R₁) b₁' f - κ • adjoint N' (adjoint R₂ g)‖ +
          ‖greenOperator (adjoint R₂) (adjointTerm b₂) g + κ • N (dilatedOperator hc R₁ f) +
            ∑ i, y i • a i‖) := by
  let U : SquarePaths H₁ ≃ₗᵢ[ℝ] SquarePaths H₁ := dilatedPath hc
  let U' : PathOperator H₁ := U.symm.toContinuousLinearEquiv
  have hU (x : SquarePaths H₁) : U' (U x) = x := U.symm_apply_apply x
  have hU' (x : SquarePaths H₁) : U (U' x) = x := U.apply_symm_apply x
  have hn (x : SquarePaths H₁) : ‖U' x‖ = ‖x‖ := U.symm.norm_map x
  have hadj (v : SquarePaths H₂) : adjoint (N₀' ∘L U') v = U (adjoint N₀' v) := by
    refine ext_inner_right ℝ fun x => ?_
    rw [adjoint_inner_left, ← hU' x, U.inner_map_map, adjoint_inner_left]
    change ⟪v, N₀' (U' (U (U' x)))⟫ = _
    rw [hU]
  refine HasCoupledBound.norm_le (𝒱 := 𝒱) (𝒜 := {p | (U' p.1, U' p.2) ∈ 𝒜}) (C := C) (ε := ε)
    (N₀ := N₀ ∘L U') (N₀' := N₀' ∘L U') ?_ ?_ hκ hε ?_ h𝒱 ?_ ?_ f g y
  · rintro v y ℓ x x' e e₁ e₂ hv hx he he₁ he₂
    have h3 := h v y ℓ _ _ e (U' e₁) e₂ hv hx he (by rwa [hn]) (by rwa [hn, hn])
    rw [hn, hn] at h3
    have h4 : ‖x' - κ • (adjoint (N₀' ∘L U') v + e₁)‖ =
        ‖U' x' - κ • (adjoint N₀' v + U' e₁)‖ := by
      rw [← hn, map_sub, map_smul, map_add, hadj, hU]
    rw [h4]
    exact h3
  · refine (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans hC')
    exact U'.opNorm_le_bound zero_le_one fun x => ((hn x).trans (one_mul _).symm).le
  · refine (U.surjective.denseRange.dense_image U.continuous h𝒜).mono ?_
    rintro _ ⟨f, hf, rfl⟩
    rw [← dilatedOperator_greenOperator hc hb₁]
    change (U' (U (R₁ (U' (U f)))), U' (U (greenOperator R₁ b₁ (U' (U f))))) ∈ 𝒜
    rwa [hU, hU, hU]
  · rintro x x' hx
    have h3 := hN _ _ hx
    rw [hn, hn] at h3
    change ‖N (U (U' x)) - _‖ ≤ _ at h3
    rwa [hU'] at h3
  · intro v y ℓ hv
    rw [hadj, ← hn, map_sub, hU]
    refine norm_le_of_inner hR₁ h𝒜 (by positivity) fun f hf => ?_
    have h3 := hN' v y ℓ _ _ hv hf
    have h4 : ⟪R₁ f, U' (adjoint N' v) - adjoint N₀' v⟫ =
        ⟪v, N' (dilatedPath hc (R₁ f))⟫ - ⟪v, N₀' (R₁ f)⟫ := by
      have h5 : ⟪R₁ f, U' (adjoint N' v)⟫ = ⟪U (R₁ f), adjoint N' v⟫ := by
        rw [← U.inner_map_map, hU']
      rw [inner_sub_right, h5, adjoint_inner_right, adjoint_inner_right, real_inner_comm v,
        real_inner_comm v]
    rwa [h4]

/-- Operators that stay bounded below are invertible if the first one is so with further numbers. -/
private theorem isInvertible_of_corner_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ → X →L[ℝ] X} (hT : Continuous T) (hκ : 0 < κ)
    (h : ∀ z ∈ Ioc 0 κ, IsBelow (T z)) {m n : ℕ} (hmn : m = n)
    {S : X × (Fin m → ℝ) →L[ℝ] X × (Fin n → ℝ)} (hS : S.IsInvertible) (h0 : corner S = T 0) :
    (T κ).IsInvertible := by
  subst hmn
  let S' (z : ℝ) := S + (T z - T 0).prodMap (0 : (Fin m → ℝ) →L[ℝ] Fin m → ℝ)
  have h1 : Continuous S' := continuous_const.add
    (Continuous.prod_mapL ℝ (hT.sub continuous_const) continuous_const)
  have h2 : S' 0 = S := add_eq_left.2 (by rw [sub_self]; rfl)
  have h3 : ∀ᶠ z in 𝓝[>] 0, (S' z).IsInvertible := nhdsWithin_le_nhds <|
    h1.continuousAt.eventually ((h2.symm ▸ hS : (S' 0).IsInvertible).eventually_nhds)
  obtain ⟨z₀, h4, h5⟩ := (h3.and (Ioc_mem_nhdsGT hκ)).exists
  have h6 : Function.Injective (T z₀) := by
    obtain ⟨c, hc, h6⟩ := h z₀ h5
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_le_zero_iff.1 ?_
    have h7 := h6 x
    rw [hx, norm_zero] at h7
    exact nonpos_of_mul_nonpos_right h7 hc
  have h7 : (T z₀).IsInvertible := by
    have h7 : ((T z₀).prodMap (.id ℝ (Fin m → ℝ))).IsInvertible := by
      refine isInvertible_of_injective h4 (sub_mem_of_corner_eq ?_) fun x hx => ?_
      · refine ContinuousLinearMap.ext fun x => ?_
        change T z₀ x = (S (x, 0)).1 + (T z₀ x - T 0 x)
        rw [← h0]
        exact (add_sub_cancel _ _).symm
      · have h8 := congrArg Prod.snd hx
        exact Prod.ext (h6 ((congrArg Prod.fst hx).trans (map_zero _).symm)) h8
    refine ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h6) (LinearMap.range_eq_top.2 fun y => ?_), ?_⟩
    · obtain ⟨x, hx⟩ := h7.surjective (y, 0)
      exact ⟨x.1, congrArg Prod.fst hx⟩
    · rfl
  have := Subtype.preconnectedSpace (isPreconnected_Ioc (a := 0) (b := κ))
  exact isInvertible_of_isBelow (T := fun z : Ioc 0 κ => T z) (hT.comp continuous_subtype_val)
    (fun z => h z z.2) (z₀ := ⟨z₀, h5⟩) h7 ⟨κ, right_mem_Ioc.2 hκ⟩

/-- **Coupled operators are invertible** if they are bounded below, and if both operators are
invertible with further numbers. -/
theorem isInvertible_coupledOperator {p q : ℕ} (hκ : 0 < κ)
    {S₁ : SquarePaths H₁ × (Fin p → ℝ) →L[ℝ] SquarePaths H₁ × (Fin q → ℝ)}
    {S₂ : SquarePaths H₂ × (Fin q → ℝ) →L[ℝ] SquarePaths H₂ × (Fin p → ℝ)} (i₁ : S₁.IsInvertible)
    (i₂ : S₂.IsInvertible) (h₁ : corner S₁ = greenOperator R₁ b₁)
    (h₂ : corner S₂ = greenOperator (adjoint R₂) (adjointTerm b₂))
    (h : ∀ z ∈ Ioc 0 κ, IsBelow (coupledOperator R₁ R₂ N N' b₁ b₂ z)) :
    (coupledOperator R₁ R₂ N N' b₁ b₂ κ).IsInvertible := by
  have h3 : corner (greenTogether S₁ S₂) = coupledOperator R₁ R₂ N N' b₁ b₂ 0 := by
    rw [coupledOperator, zero_smul, add_zero, ← h₁, ← h₂]
    refine ContinuousLinearMap.ext fun f => (DFunLike.congr_fun (corner_carried _) f).trans ?_
    rw [corner_together]
    rfl
  have h4 : Continuous fun z => coupledOperator R₁ R₂ N N' b₁ b₂ z := by
    unfold coupledOperator
    fun_prop
  have h5 : (together S₁ S₂).IsInvertible := isInvertible_together i₁ i₂
  have h6 : (greenTogether S₁ S₂).IsInvertible := isInvertible_carried h5
  exact isInvertible_of_corner_eq h4 hκ h (add_comm p q) h6 h3

/-- Operators stay bounded below when the terms `E` are taken away, as far as this is so for the
terms `Θ E`, and if the rest is small as a form. -/
private theorem exists_norm_le_of_terms {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      {G A E Θ : PathOperator H} {𝒮 𝒯 : Set (SquarePaths H)}, DenseRange G → ‖Θ‖ ≤ C' →
      (.id ℝ _ + A ∘L G).IsInvertible → Dense 𝒮 → Dense 𝒯 →
      (∀ z : unitInterval, ∀ f ∈ 𝒮, ‖G f‖ ≤ C * ‖f + A (G f) - (z / 2 : ℝ) • Θ (E (G f))‖) →
      (∀ f ∈ 𝒮, ‖E (G f)‖ ≤ C' * ‖G f‖) →
      (∀ g ∈ 𝒯, ∃ w, ∀ f ∈ 𝒮,
        |⟪f + A (G f), adjoint G g⟫ - ⟪G f, w⟫| ≤ C' * (‖G f‖ * ‖adjoint G g‖) ∧
        |⟪E (G f) - Θ (E (G f)), adjoint G g⟫| ≤
          ε * ((‖G f‖ + ‖f + A (G f)‖) * (‖adjoint G g‖ + ‖w‖))) →
      ∀ (z : unitInterval) f,
        ‖G f‖ ≤ (2 * C + 1) * ‖f + A (G f) - (z / 2 : ℝ) • E (G f)‖ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_norm_le_id_add_comp_of_forms hC
    (C' := (1 + C') * C') (by positivity)
  refine ⟨ε₁ / ((1 + C' ^ 2) * (1 + C' + C' ^ 2)), by positivity, ?_⟩
  intro H _ _ _ G A E Θ 𝒮 𝒯 hG hΘ hi h𝒮 h𝒯 h2 h3 h4 z f
  have hE : ‖E‖ ≤ C' := by
    refine opNorm_le_bound _ hC' fun x => ?_
    refine hG.induction_on (p := fun x => ‖E x‖ ≤ C' * ‖x‖) x
      (isClosed_le (by fun_prop) (by fun_prop)) fun f => ?_
    exact h𝒮.induction (P := fun f => ‖E (G f)‖ ≤ C' * ‖G f‖) h3
      (isClosed_le (by fun_prop) (by fun_prop)) f
  let B (z : unitInterval) : PathOperator H := A - (z / 2 : ℝ) • Θ ∘L E
  have hB (z : unitInterval) (f) :
      f + B z (G f) = f + A (G f) - (z / 2 : ℝ) • Θ (E (G f)) := (add_sub_assoc _ _ _).symm
  have h5 : (.id ℝ _ + B z ∘L G).IsInvertible := by
    refine isInvertible_of_isBelow (T := fun z => .id ℝ _ + B z ∘L G)
      (continuous_const.add ((continuous_const.sub ((continuous_subtype_val.div_const 2).smul
        continuous_const)).clm_comp continuous_const))
      (fun z => isBelow_id_add_comp h𝒮 (c := C) fun f hf => ?_) (z₀ := 0) ?_ z
    · rw [hB]
      exact h2 z f hf
    · have h5 : B 0 = A := by simp [B]
      rwa [h5]
  have hz : (z / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [z.2.1], by linarith [z.2.2]⟩
  have hΘE (f) : ‖(z / 2 : ℝ) • Θ (E (G f))‖ ≤ C' ^ 2 * ‖G f‖ := by
    rw [norm_smul, Real.norm_of_nonneg hz.1, sq, mul_assoc]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans
      (Θ.le_of_opNorm_le_of_le hΘ (E.le_of_opNorm_le hE _))
  have h6 := h1 (E := -((z / 2 : ℝ) • (.id ℝ _ - Θ) ∘L E)) h𝒮 h𝒯 h5 (fun f => ?_) ?_
    (fun f hf g hg => ?_) f
  · refine h6.trans_eq (congrArg (fun x => (2 * C + 1) * ‖x‖) ?_)
    change f + (B z (G f) + -((z / 2 : ℝ) • (E (G f) - Θ (E (G f))))) = _
    rw [← add_assoc, hB, smul_sub]
    abel
  · refine h𝒮.induction (P := fun f => ‖G f‖ ≤ C * ‖f + B z (G f)‖) (fun f hf => ?_)
      (isClosed_le (by fun_prop) (by fun_prop)) f
    rw [hB]
    exact h2 z f hf
  · rw [norm_neg, norm_smul, Real.norm_of_nonneg hz.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) hz.2).trans ((opNorm_comp_le _ _).trans ?_)
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add norm_id_le hΘ)
  · obtain ⟨w, hw⟩ := h4 g hg
    have h7 : ‖w - (g + adjoint (B z) (adjoint G g))‖ ≤ (C' + C' ^ 2) * ‖adjoint G g‖ := by
      refine norm_le_of_inner hG h𝒮 (by positivity) fun f hf => ?_
      have h8 : ⟪G f, w - (g + adjoint (B z) (adjoint G g))⟫ =
          -(⟪f + A (G f), adjoint G g⟫ - ⟪G f, w⟫) +
            ⟪(z / 2 : ℝ) • Θ (E (G f)), adjoint G g⟫ := by
        have h9 : ⟪G f, g + adjoint (B z) (adjoint G g)⟫ = ⟪f + B z (G f), adjoint G g⟫ := by
          rw [inner_add_right, inner_add_left, adjoint_inner_right (B z), adjoint_inner_right G f g]
        rw [inner_sub_right, h9, hB, inner_sub_left]
        ring
      rw [h8]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg]
      have h9 := (abs_real_inner_le_norm ((z / 2 : ℝ) • Θ (E (G f))) (adjoint G g)).trans
        (mul_le_mul_of_nonneg_right (hΘE f) (norm_nonneg _))
      linarith [(hw f hf).1]
    have h8 : ‖f + A (G f)‖ ≤ ‖f + B z (G f)‖ + C' ^ 2 * ‖G f‖ := by
      rw [hB]
      linarith [norm_le_norm_sub_add (f + A (G f)) ((z / 2 : ℝ) • Θ (E (G f))), hΘE f]
    have h9 := norm_le_norm_sub_add w (g + adjoint (B z) (adjoint G g))
    have h10 : |⟪(-((z / 2 : ℝ) • (.id ℝ _ - Θ) ∘L E)) (G f), adjoint G g⟫| ≤
        |⟪E (G f) - Θ (E (G f)), adjoint G g⟫| := by
      change |⟪-((z / 2 : ℝ) • (E (G f) - Θ (E (G f)))), adjoint G g⟫| ≤ _
      rw [inner_neg_left, abs_neg, real_inner_smul_left, abs_mul, abs_of_nonneg hz.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hz.2
    refine h10.trans ((hw f hf).2.trans ?_)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hε₁.le
    have h11 : ‖G f‖ + ‖f + A (G f)‖ ≤ (1 + C' ^ 2) * (‖G f‖ + ‖f + B z (G f)‖) := by
      have : 0 ≤ C' ^ 2 * ‖f + B z (G f)‖ := by positivity
      linarith
    have h12 : ‖adjoint G g‖ + ‖w‖ ≤
        (1 + C' + C' ^ 2) * (‖adjoint G g‖ + ‖g + adjoint (B z) (adjoint G g)‖) := by
      have : 0 ≤ (C' + C' ^ 2) * ‖g + adjoint (B z) (adjoint G g)‖ := by positivity
      linarith
    exact (mul_le_mul h11 h12 (by positivity) (by positivity)).trans_eq (by ring)

/-- **Operators become complex linear** beside a static one. On the way they are bounded below, as
far as the operator `Θ` sees the terms that are not complex linear. The rest of these terms is small
as a form, for the solutions `adjoint G g` of the adjoint equations, which have the values `w`. -/
theorem exists_isLinearBeside {C C' : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') : ∃ ε > 0,
    ∀ {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H'] {R B : PathOperator H}
      {R' : PathOperator H'} {β' : H' →L[ℝ] H'} {J J' : WithLp 2 (H × H') →L[ℝ] WithLp 2 (H × H')}
      {Θ : PathOperator (WithLp 2 (H × H'))} {𝒮 𝒯 : Set (SquarePaths (WithLp 2 (H × H')))},
      IsComplexFor (greenSum R R') J J' → DenseRange (greenSum R R') → ‖Θ‖ ≤ C' →
      (.id ℝ _ + B ∘L R).IsInvertible → (greenOperator R' (.const ℝ β')).IsInvertible →
      Dense 𝒮 → Dense 𝒯 →
      let G := greenSum R R'
      let T := greenSum (.id ℝ _ + B ∘L R) (greenOperator R' (.const ℝ β'))
      let E f := T f + J.compLpL 2 volume (T (onUnknowns G J J' f))
      (∀ z : unitInterval, ∀ f ∈ 𝒮, ‖G f‖ ≤ C * ‖T f - (z / 2 : ℝ) • Θ (E f)‖) →
      (∀ f ∈ 𝒮, ‖E f‖ ≤ C' * ‖G f‖) →
      (∀ g ∈ 𝒯, ∃ w, ∀ f ∈ 𝒮,
        |⟪T f, adjoint G g⟫ - ⟪G f, w⟫| ≤ C' * (‖G f‖ * ‖adjoint G g‖) ∧
        |⟪E f - Θ (E f), adjoint G g⟫| ≤ ε * ((‖G f‖ + ‖T f‖) * (‖adjoint G g‖ + ‖w‖))) →
      IsLinearBeside R R' J J' β' (withoutBorder (.id ℝ _ + B ∘L R)) := by
  obtain ⟨ε, hε, h1⟩ := exists_norm_le_of_terms hC hC'
  refine ⟨ε, hε, ?_⟩
  intro H H' _ _ _ _ _ _ R B R' β' J J' Θ 𝒮 𝒯 hJ hG hΘ hi hi' h𝒮 h𝒯 G T E h2 h3 h4
  obtain ⟨A, hA⟩ : ∃ A, T = .id ℝ _ + A ∘L G :=
    ⟨greenSum B (fibreMul volume 2 (.const ℝ β')), greenSum_id_add_comp _⟩
  have hT (f) : T f = f + A (G f) := DFunLike.congr_fun hA f
  -- the terms that are not complex linear
  obtain ⟨X, hX⟩ : ∃ X : PathOperator (WithLp 2 (H × H')), ∀ f, E f = X (G f) := by
    refine ⟨A + J.compLpL 2 volume ∘L J'.compLpL 2 volume +
      J.compLpL 2 volume ∘L A ∘L J.compLpL 2 volume, fun f => ?_⟩
    change T f + J.compLpL 2 volume (T (onUnknowns G J J' f)) = A (G f) + J.compLpL 2 volume
      (J'.compLpL 2 volume (G f)) + J.compLpL 2 volume (A (J.compLpL 2 volume (G f)))
    have e1 : onUnknowns G J J' f = J.compLpL 2 volume f + J'.compLpL 2 volume (G f) := rfl
    rw [hT, hT, hJ.apply_onUnknowns, e1, map_add, map_add, hJ.apply_apply]
    abel
  refine isLinearBeside_withoutBorder hJ rfl h𝒮 fun z => ⟨2 * C + 1, fun f _ => ?_⟩
  change ‖G f‖ ≤ (2 * C + 1) * ‖T f - (z / 2 : ℝ) • E f‖
  rw [hT, hX]
  refine h1 (Θ := Θ) hG hΘ ?_ h𝒮 h𝒯 ?_ ?_ ?_ z f
  · rw [← hA]
    exact ContinuousLinearMap.IsInvertible.comp
      (g := (lpProd H H' volume).symm.toContinuousLinearMap) ⟨_, rfl⟩
      ((hi.prodMap hi').comp (f := (lpProd H H' volume).toContinuousLinearMap) ⟨_, rfl⟩)
  · simpa only [hT, hX] using h2
  · simpa only [hX] using h3
  · simpa only [hT, hX] using h4

end FurtherProofs.InstantonKnot
