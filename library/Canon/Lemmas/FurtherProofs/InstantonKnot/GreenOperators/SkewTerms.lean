/-
Skew-adjoint operators over a line.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Glueing
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ConvexSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.EndDegrees
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.RemovedUnknowns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowLines
import Mathlib.Analysis.Convex.Contractible

/-!
# Skew-adjoint operators over a line

Let `D` be an operator over a line with `⟪D u, N u⟫ = 0` for an isometry `N` of the values.  It
becomes invertible if a positive multiple of `N` is added.

## Main definition

* `FurtherProofs.InstantonKnot.IsSkewBy G N`: the operator `G` followed by the isometry `N` is
  skew-adjoint.

## Main results

* `FurtherProofs.InstantonKnot.IsSkewBy.isInvertible`: operators with energy are invertible.
* `FurtherProofs.InstantonKnot.IsSkewBy.exists_isSignedLine`: **signs of skew-adjoint operators
  over a line.**  There are coherent signs which are one on all invertible operators whose further
  unknowns and equations are adjoint to each other.
-/

open scoped Topology BoundedContinuousFunction RealInnerProductSpace
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul coeFn_fibreMul)
open private isInvertible_of_path from
  Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowLines

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {G : SquarePaths H →L[ℝ] SquarePaths H} {N : H →L[ℝ] H} {b : ℝ →ᵇ H →L[ℝ] H} {σ z : ℝ}

/-- A constant term is added. -/
theorem greenOperator_add_const (G : SquarePaths H →L[ℝ] SquarePaths H) (b : ℝ →ᵇ H →L[ℝ] H)
    (β : H →L[ℝ] H) (f : SquarePaths H) : greenOperator G (b + .const ℝ β) f =
      greenOperator G b f + β.compLpL 2 volume (G f) := by
  have h1 : greenOperator G (b + .const ℝ β) f =
    f + fibreMul volume 2 (b + .const ℝ β) (G f) := rfl
  have h2 : greenOperator G b f = f + fibreMul volume 2 b (G f) := rfl
  rw [h1, h2, map_add, add_assoc]
  refine congrArg (fun g => f + (fibreMul volume 2 b (G f) + g)) (Lp.ext ?_)
  filter_upwards [coeFn_fibreMul (.const ℝ β) (G f), β.coeFn_compLpL (p := 2) (G f)] with t h3 h4
  exact h3.trans h4.symm

/-- The operator `G` followed by the isometry `N` of the values is skew-adjoint: the operator `D`
with the inverse `G` has `⟪D u, N u⟫ = 0`. -/
structure IsSkewBy (G : SquarePaths H →L[ℝ] SquarePaths H) (N : H →L[ℝ] H) : Prop where
  norm_map (x : H) : ‖N x‖ = ‖x‖
  inner_eq_zero (f : SquarePaths H) : ⟪f, N.compLpL 2 volume (G f)⟫ = 0

namespace IsSkewBy

/-- The energy of a term is the energy of the operator. -/
theorem inner_greenOperator (h : IsSkewBy G N) (hb : ∀ t x, ⟪b t x, N x⟫ = z * ‖x‖ ^ 2)
    (f : SquarePaths H) :
    ⟪greenOperator G b f, N.compLpL 2 volume (G f)⟫ = z * ‖G f‖ ^ 2 := by
  have h1 : greenOperator G b f = f + fibreMul volume 2 b (G f) := rfl
  rw [h1, inner_add_left, h.inner_eq_zero, zero_add, ← real_inner_self_eq_norm_sq, L2.inner_def,
    L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul b (G f), N.coeFn_compLpL (p := 2) (G f)] with t h2 h3
  rw [h2, h3, hb, real_inner_self_eq_norm_sq]

/-- A multiple of the isometry has energy. -/
theorem inner_add_smul (h : IsSkewBy G N) {β : H →L[ℝ] H} (hβ : ∀ x, ⟪β x, N x⟫ = 0) (z : ℝ)
    (x : H) : ⟪(β + z • N) x, N x⟫ = z * ‖x‖ ^ 2 := by
  have h1 : (β + z • N) x = β x + z • N x := rfl
  rw [h1, inner_add_left, hβ, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
    h.norm_map]

theorem norm_compLpL (h : IsSkewBy G N) (f : SquarePaths H) : ‖N.compLpL 2 volume f‖ = ‖f‖ := by
  have h1 : ∀ᵐ t, ‖N.compLpL 2 volume f t‖ = ‖f t‖ := by
    filter_upwards [N.coeFn_compLpL (p := 2) f] with t h1
    exact (congrArg norm h1).trans (h.norm_map _)
  exact (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => Eq.le)).antisymm
    (Lp.norm_le_norm_of_ae_le (h1.mono fun _ => Eq.ge))

/-- Operators with energy are bounded below. -/
theorem norm_le (h : IsSkewBy G N) (hz : z ≠ 0) (hb : ∀ t x, ⟪b t x, N x⟫ = z * ‖x‖ ^ 2)
    (u : unitInterval) (f : SquarePaths H) :
    ‖f‖ ≤ (1 + ‖b‖ / |z|) * ‖greenOperator G ((u : ℝ) • b) f‖ := by
  have h1 : u * (|z| * ‖G f‖) ≤ ‖greenOperator G ((u : ℝ) • b) f‖ := by
    rcases eq_or_ne (G f) 0 with h0 | h0
    · rw [h0, norm_zero, mul_zero, mul_zero]
      exact norm_nonneg _
    have h2 := h.inner_greenOperator (b := (u : ℝ) • b) (z := u * z) (fun t x => by
      rw [mul_assoc, ← hb t]
      exact real_inner_smul_left _ _ _) f
    have h3 := h2 ▸ abs_real_inner_le_norm _ _
    rw [h.norm_compLpL, abs_mul, abs_mul, abs_of_nonneg u.2.1,
      abs_of_nonneg (sq_nonneg ‖G f‖)] at h3
    refine le_of_mul_le_mul_right ?_ (norm_pos_iff.2 h0)
    linarith
  have h2 : f = greenOperator G ((u : ℝ) • b) f - fibreMul volume 2 ((u : ℝ) • b) (G f) :=
    (add_sub_cancel_right _ _).symm
  have h3 : ‖fibreMul volume 2 ((u : ℝ) • b) (G f)‖ ≤ u * ‖b‖ * ‖G f‖ := by
    refine norm_fibreMul_le (fun t => ?_) (G f)
    refine (norm_smul (u : ℝ) (b t)).trans_le ?_
    rw [Real.norm_of_nonneg u.2.1]
    exact mul_le_mul_of_nonneg_left (b.norm_coe_le_norm t) u.2.1
  have h4 := (congrArg norm h2).trans_le (norm_sub_le _ _)
  have h5 : 0 < |z| := abs_pos.2 hz
  have h6 : u * ‖b‖ * ‖G f‖ = ‖b‖ / |z| * (u * (|z| * ‖G f‖)) := by field_simp
  have h7 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ‖b‖ / |z|)
  linarith

/-- **Operators with energy** are invertible. -/
theorem isInvertible [CompleteSpace H] (h : IsSkewBy G N) (hz : z ≠ 0)
    (hb : ∀ t x, ⟪b t x, N x⟫ = z * ‖x‖ ^ 2) : (greenOperator G b).IsInvertible := by
  have h1 := isInvertible_of_path (K := fun u => greenOperator G ((u : ℝ) • b))
    (continuous_const.add (((fibreMul volume 2).continuous.comp (by fun_prop)).clm_comp
      continuous_const)) (η := (1 + ‖b‖ / |z|)⁻¹) (by positivity) (fun u f => ?_) ?_
  · simpa using h1
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact h.norm_le hz hb u f
  · rw [greenOperator]
    simpa using isInvertible_id (SquarePaths H)

end IsSkewBy

/-- The operators whose terms have the energy one and the limits `β₀` and `β₁`. -/
private def unitOperators (σ : ℝ) (G : SquarePaths H →L[ℝ] SquarePaths H) (N β₀ β₁ : H →L[ℝ] H) :
    Set (SquarePaths H →L[ℝ] SquarePaths H) :=
  {K | ∃ b : ℝ →ᵇ H →L[ℝ] H, Tendsto (fun t => b (σ * t)) atBot (𝓝 β₀) ∧
    Tendsto (fun t => b (σ * t)) atTop (𝓝 β₁) ∧ (∀ t x, ⟪b t x, N x⟫ = 1 * ‖x‖ ^ 2) ∧
      K = greenOperator G b}

variable {β₀ β₁ : H →L[ℝ] H}

private theorem convex_unitOperators : Convex ℝ (unitOperators σ G N β₀ β₁) := by
  rintro _ ⟨b, h1, h2, h3, rfl⟩ _ ⟨b', h1', h2', h3', rfl⟩ u v hu hv huv
  have h4 (β : H →L[ℝ] H) : u • β + v • β = β := by rw [← add_smul, huv, one_smul]
  refine ⟨u • b + v • b', ?_, ?_, fun t x => ?_, ?_⟩
  · have h5 := (h1.const_smul u).add (h1'.const_smul v)
    rwa [h4] at h5
  · have h5 := (h2.const_smul u).add (h2'.const_smul v)
    rwa [h4] at h5
  · have h5 : ⟪(u • b + v • b') t x, N x⟫ = u * ⟪b t x, N x⟫ + v * ⟪b' t x, N x⟫ :=
      (inner_add_left _ _ _).trans (congrArg₂ (· + ·) (real_inner_smul_left _ _ _)
        (real_inner_smul_left _ _ _))
    rw [h5, h3, h3', ← add_mul, huv, one_mul]
  · refine ContinuousLinearMap.ext fun f => ?_
    obtain rfl : v = 1 - u := by linarith
    have h5 : greenOperator G (u • b + (1 - u) • b') f =
        f + fibreMul volume 2 (u • b + (1 - u) • b') (G f) := rfl
    rw [h5, map_add, map_smul, map_smul]
    change u • (f + fibreMul volume 2 b (G f)) + (1 - u) • (f + fibreMul volume 2 b' (G f)) =
      f + (u • fibreMul volume 2 b (G f) + (1 - u) • fibreMul volume 2 b' (G f))
    module

private theorem nonempty_unitOperators (hσ : σ * σ = 1) (h₀ : ∀ x, ⟪β₀ x, N x⟫ = 1 * ‖x‖ ^ 2)
    (h₁ : ∀ x, ⟪β₁ x, N x⟫ = 1 * ‖x‖ ^ 2) : (unitOperators σ G N β₀ β₁).Nonempty := by
  have h2 (t : ℝ) : t = σ * (σ * t) := by rw [← mul_assoc, hσ, one_mul]
  refine ⟨_, stopped σ 0 β₁ (.const ℝ β₀), tendsto_stopped_of_atBot (tendsto_id.congr h2)
    tendsto_const_nhds, tendsto_stopped_of_atTop (tendsto_id.congr h2), fun t x => ?_, rfl⟩
  have h3 : stopped σ 0 β₁ (.const ℝ β₀) t x =
    β₁ x + max 0 (min 1 (0 + 1 - σ * t)) • (β₀ x - β₁ x) := rfl
  rw [h3, inner_add_left, real_inner_smul_left, inner_sub_left, h₀, h₁, sub_self, mul_zero,
    add_zero]

variable [CompleteSpace H] {𝓛 : Type*} {β : 𝓛 → H →L[ℝ] H}

/-- **Coherent signs of operators with energy.** -/
private theorem IsSkewBy.exists_isSignedLine_one (h : IsSkewBy G N) (hG : IsGreen G)
    (hσ : σ * σ = 1) (hβ : ∀ s x, ⟪β s x, N x⟫ = 1 * ‖x‖ ^ 2) :
    ∃ τ, IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
      (fun s t => greenOperators σ G (β s) (β t)) τ ∧
        ∀ {s t K}, K ∈ unitOperators σ G N (β s) (β t) → τ s t (withoutBorder K) = 1 := by
  have hi (s) : (greenOperator G (.const ℝ (β s))).IsInvertible :=
    h.isInvertible one_ne_zero fun _ => hβ s
  refine exists_isSignedLine_of_convex (fun r s t => .of_forall fun a =>
    hG.isGlueing hσ a (hi r) (hi s) (hi t)) (fun s t K hK => ?_) (fun s t => convex_unitOperators)
      (fun s t => nonempty_unitOperators hσ (hβ s) (hβ t)) (fun {s t K} hK => ?_) fun r s t =>
        .of_forall fun a K hK K' hK' ε hε => ?_
  · obtain ⟨b, h1, h2, -, rfl⟩ := hK
    exact ⟨b, h1, h2, rfl⟩
  · obtain ⟨b, -, -, h1, rfl⟩ := hK
    exact h.isInvertible one_ne_zero h1
  · obtain ⟨b, h1, h2, h3, rfl⟩ := hK
    obtain ⟨b', h1', h2', h3', rfl⟩ := hK'
    filter_upwards [hG.isSplitting_followed hσ a h2 h1' ε hε] with j hj
    have h4 := tendsto_followed_terms hσ (-(σ * (2 * j - 2 * a))) h1 h2 h1' h2'
    refine ⟨_, ⟨_, h4.1, h4.2, fun t x => ?_, rfl⟩, hj⟩
    have h5 : followed (β s) (-(σ * (2 * j - 2 * a))) b b' t x =
      b t x + (b' (t + -(σ * (2 * j - 2 * a))) x - β s x) := rfl
    rw [h5, inner_add_left, inner_sub_left, h3, h3', hβ, sub_self, add_zero]

omit [CompleteSpace H] in
/-- Solutions with a multiple of the isometry have no energy. -/
private theorem IsSkewBy.eq_zero (h : IsSkewBy G N) (hb : ∀ t x, ⟪b t x, N x⟫ = 0) {p : ℕ}
    {ψ : Fin p → SquarePaths H} {f : SquarePaths H} {y : Fin p → ℝ} {c : ℝ} (hz : z ≠ 0)
    (hc : 0 ≤ z * c)
    (h1 : greenOperator G b f + ∑ i, y i • ψ i + z • N.compLpL 2 volume (G f) = 0)
    (h2 : ∀ i, ⟪ψ i, N.compLpL 2 volume (G f)⟫ = c * y i) : G f = 0 := by
  have h3 := congrArg (⟪·, N.compLpL 2 volume (G f)⟫) h1
  have h4 := h.inner_greenOperator (z := 0) (fun t x => (hb t x).trans (zero_mul _).symm) f
  have h5 : ⟪∑ i, y i • ψ i, N.compLpL 2 volume (G f)⟫ = c * ∑ i, y i ^ 2 := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, h2]
    ring
  rw [inner_add_left, inner_add_left, inner_zero_left, h4, h5, real_inner_smul_left,
    real_inner_self_eq_norm_sq, h.norm_compLpL] at h3
  have h6 : 0 ≤ z * c * ∑ i, y i ^ 2 := mul_nonneg hc (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h7 : z ^ 2 * ‖G f‖ ^ 2 = 0 := le_antisymm (by linear_combination h6 + z * h3) (by positivity)
  simpa [hz] using h7

/-- **Multiples of the isometry are added** to an invertible operator with further unknowns and
equations. -/
private theorem IsSkewBy.exists_path (h : IsSkewBy G N) (hb : ∀ t x, ⟪b t x, N x⟫ = 0) {p : ℕ}
    {ψ : Fin p → SquarePaths H}
    {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ)}
    (hS : ∀ x, (S x).1 = greenOperator G b x.1 + ∑ i, x.2 i • ψ i)
    (hS' : ∀ x i, (S x).2 i = -⟪ψ i, N.compLpL 2 volume (G x.1)⟫) (hSi : S.IsInvertible) :
    ∃ T : ℝ → SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ), Continuous T ∧
      T 0 = S ∧ (∀ z, corner (T z) = greenOperator G (b + .const ℝ (z • N))) ∧
        (∀ z, (T z).IsInvertible) ∧ ∀ x c, 0 ≤ c → (T 1 x).1 = 0 →
          (∀ i, (T 1 x).2 i = -(c * x.2 i)) → x.2 = 0 := by
  let D : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin p → ℝ) :=
    .inl ℝ _ _ ∘L N.compLpL 2 volume ∘L G ∘L .fst ℝ _ _
  have hT (z : ℝ) (x) : (S + z • D) x = ((S x).1 + z • N.compLpL 2 volume (G x.1), (S x).2) :=
    Prod.ext rfl ((congrArg ((S x).2 + ·) (smul_zero z)).trans (add_zero _))
  have h1 (z : ℝ) : corner (S + z • D) = greenOperator G (b + .const ℝ (z • N)) := by
    refine ContinuousLinearMap.ext fun f => ?_
    rw [corner_apply, hT, hS, greenOperator_add_const, ContinuousLinearMap.smul_compLpL]
    simp
  have h2 {z c : ℝ} {x} (hz : z ≠ 0) (hc : 0 ≤ z * c) (hx : ((S + z • D) x).1 = 0)
      (hx' : ∀ i, ((S + z • D) x).2 i = -(c * x.2 i)) : x = 0 := by
    rw [hT] at hx hx'
    have h3 : G x.1 = 0 := h.eq_zero hb hz hc (by rwa [← hS]) fun i => by
      have h4 := hx' i
      rw [hS'] at h4
      linarith
    refine hSi.injective ((Prod.ext ?_ (funext fun i => ?_)).trans (map_zero S).symm)
    · rwa [h3, map_zero, smul_zero, add_zero] at hx
    · rw [hS', h3, map_zero, inner_zero_right, neg_zero]
      rfl
  refine ⟨fun z => S + z • D, by fun_prop, by simp, h1, fun z => ?_, fun x c hc h3 h4 => ?_⟩
  · rcases eq_or_ne z 0 with rfl | hz
    · simpa using hSi
    · refine isInvertible_of_corner ?_ fun x hx => h2 (c := 0) hz (mul_zero z).ge
        (congrArg Prod.fst hx) fun i => ?_
      · rw [h1]
        exact h.isInvertible hz fun t => h.inner_add_smul (hb t) z
      · rw [hx]
        simp
  · exact congrArg Prod.snd (h2 one_ne_zero (by rwa [one_mul]) h3 h4)

/-- **Signs of skew-adjoint operators over a line.** -/
theorem IsSkewBy.exists_isSignedLine (h : IsSkewBy G N) (hG : IsGreen G) (hσ : σ * σ = 1)
    (hβ : ∀ s x, ⟪β s x, N x⟫ = 0) (hi : ∀ s, (greenOperator G (.const ℝ (β s))).IsInvertible) :
    (∀ s t, HasParity (greenOperators σ G (β s) (β t)) 0) ∧
      ∃ τ, IsSignedLine atTop (fun a : Ioi (0 : ℝ) => timePieces hσ a)
        (fun s t => greenOperators σ G (β s) (β t)) τ ∧
        ∀ {s t b}, Tendsto (fun t => b (σ * t)) atBot (𝓝 (β s)) →
          Tendsto (fun t => b (σ * t)) atTop (𝓝 (β t)) → (∀ t x, ⟪b t x, N x⟫ = 0) →
          ∀ {p q : ℕ} (hpq : p = q) {ψ : Fin p → SquarePaths H}
            {S : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)},
            (∀ x, (S x).1 = greenOperator G b x.1 + ∑ i, x.2 i • ψ i) →
            (∀ x i, (S x).2 (Fin.cast hpq i) = -⟪ψ i, N.compLpL 2 volume (G x.1)⟫) →
              S.IsInvertible → τ s t S = 1 := by
  have hi' (z : ℝ) (s) : (greenOperator G (.const ℝ (β s + z • N))).IsInvertible := by
    rcases eq_or_ne z 0 with rfl | hz
    · rw [zero_smul, add_zero]
      exact hi s
    · exact h.isInvertible hz fun _ => h.inner_add_smul (hβ s) z
  have hc (s) : Continuous fun z : ℝ => β s + z • N := by fun_prop
  choose D hD using fun s t => hG.exists_isMoving hσ (hc s) (hc t) (fun z => hi' z s)
    fun z => hi' z t
  obtain ⟨τ₁, hτ₁, h1⟩ := h.exists_isSignedLine_one hG hσ fun s => h.inner_add_smul (hβ s) 1
  obtain ⟨τ, hτ, h2⟩ := hτ₁.exists_orientsMoving (z₀ := (1 : ℝ))
    (𝒟 := fun z s t => greenOperators σ G (β s + z • N) (β t + z • N))
    (fun z r s t => .of_forall fun a => hG.isGlueing hσ a (hi' z r) (hi' z s) (hi' z t))
    ⟨2, .of_forall fun a => .of_forall fun r => isBoundedBy_timePieces hσ a r⟩ hD
  refine ⟨fun s t => ?_, fun s t => τ s t 0, ?_,
    fun {s t b} h3 h4 hb {p q} hpq {ψ S} hS hS' hSi => ?_⟩
  · have h3 : HasParity (greenOperators σ G (β s + (1 : ℝ) • N) (β t + (1 : ℝ) • N)) 0 := by
      obtain ⟨e, he⟩ := (hτ₁.isOperatorClass s t).exists_hasParity
      obtain ⟨_, b, h3, h4, h5, rfl⟩ := nonempty_unitOperators (G := G) hσ
        (h.inner_add_smul (hβ s) 1) (h.inner_add_smul (hβ t) 1)
      rwa [← he (S := withoutBorder (greenOperator G b)) ⟨b, h3, h4, rfl⟩
        (isInvertible_withoutBorder (h.isInvertible one_ne_zero h5))] at he
    simpa using (hD s t).hasParity (z₀ := (1 : ℝ)) h3 0
  · simpa using h2 0
  subst hpq
  obtain ⟨T, hT, rfl, hTc, hTi, h5⟩ := h.exists_path hb hS hS' hSi
  have h6 (z : ℝ) : corner (T z) ∈ greenOperators σ G (β s + z • N) (β t + z • N) :=
    ⟨b + BoundedContinuousFunction.const ℝ (z • N), h3.add_const _, h4.add_const _, hTc z⟩
  have h7 (t x) := h.inner_add_smul (hb t) 1 x
  have h8 := (hτ₁.orients s t).eq_withoutBorder rfl (h6 1) (hTi 1) (fun x hx => ?_) h5
  · rw [(hτ s t).1.eq_of_continuous hT h6 hTi 0 1, (hτ s t).2 _ (h6 1) (hTi 1), one_mul, ← h8, hTc]
    exact h1 ⟨b + BoundedContinuousFunction.const ℝ ((1 : ℝ) • N), h3.add_const _, h4.add_const _,
      h7, rfl⟩
  · rw [hTc] at hx
    exact (h.isInvertible one_ne_zero h7).injective (hx.trans (map_zero _).symm)

end FurtherProofs.InstantonKnot
