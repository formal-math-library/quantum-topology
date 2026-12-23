/-
Signs of skew-adjoint operators over a line which move.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.LinearSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.PairedSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.SkewSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CarriedMoving.Glueing

/-!
# Skew-adjoint operators which move

An operator over a line which is skew-adjoint after an isometry of the values has a distinguished
sign.  Let the Green operators, the isometries and the limits move.  The spaces of the values may
move as well, with their inner products, as long as they are isomorphic to one space.  Then the
distinguished signs do not jump.

## Main results

* `FurtherProofs.InstantonKnot.IsSkewSign.eq_of_continuous`: **distinguished signs do not jump.**
* `FurtherProofs.InstantonKnot.IsSkewSign.eq`: they are unique.
-/

open Filter MeasureTheory Set Topology
open FloerAnalysis (fibreMul)
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Single

variable {S K : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] {σ : ℝ} {G : PathOperator S}
  {N β₀ β₁ : S →L[ℝ] S} {ω : BorderFunction (SquarePaths S) (SquarePaths S)}

/-- A distinguished sign, seen from signs in an isomorphic space which move. -/
private theorem IsSkewSign.eq_mul (hω : IsSkewSign σ G N β₀ β₁ ω) (hN : IsSkewBy G N)
    (A : S ≃L[ℝ] K) {D : ℝ → PathOperator K}
    {Ξ : ℝ → BorderFunction (SquarePaths K) (SquarePaths K)}
    (hΞ : OrientsMoving D (fun z => greenHull σ (operatorEquiv A G)
      (A.arrowCongr A (β₀ + z • N)) (A.arrowCongr A (β₁ + z • N))) Ξ)
    {b : ℝ →ᵇ S →L[ℝ] S} (hb₀ : Tendsto (fun t => b (σ * t)) atBot (𝓝 (β₀ + N)))
    (hb₁ : Tendsto (fun t => b (σ * t)) atTop (𝓝 (β₁ + N)))
    (hb : ∀ t x, ⟪b t x, N x⟫ = ‖x‖ ^ 2) {b' : ℝ →ᵇ K →L[ℝ] K}
    (hb' : ∀ t, b' t = A.arrowCongr A (b t)) {p q : ℕ}
    {T : SquarePaths S × (Fin p → ℝ) →L[ℝ] SquarePaths S × (Fin q → ℝ)}
    (hT : corner T ∈ greenHull σ G β₀ β₁) (hTi : T.IsInvertible) :
    ω T = Ξ 1 (withoutBorder (greenOperator (operatorEquiv A G) b')) *
      Ξ 0 (carried (pathEquiv A) (pathEquiv A) T) := by
  obtain ⟨D', ς, hς, h1, h2⟩ := hω
  obtain ⟨s, hs, h3⟩ : ∃ s : ℤ, s * s = 1 ∧ ∀ z, IsMultiple s
      (greenHull σ G (β₀ + z • N) (β₁ + z • N)) (ς z)
        ((Ξ z).carried (pathEquiv A).symm (pathEquiv A).symm) := by
    have h3 (z : ℝ) (T : PathOperator S) (hT : T ∈ greenHull σ G (β₀ + z • N) (β₁ + z • N)) :
        (pathEquiv A).toContinuousLinearMap ∘L T ∘L (pathEquiv A).symm.toContinuousLinearMap ∈
          greenHull σ (operatorEquiv A G) (A.arrowCongr A (β₀ + z • N))
            (A.arrowCongr A (β₁ + z • N)) := by
      rw [← carriedClass_greenHull]
      exact comp_comp_mem_carriedClass hT
    exact hς.exists_isMultiple_carried (e := fun z => z) (b := fun _ => pathEquiv A) hΞ h3
      fun z₀ z₁ => ⟨fun t => z₀ + t * (z₁ - z₀), by fun_prop, by fun_prop, continuous_const,
        by simp, by simp⟩
  have hi := isInvertible_withoutBorder (hN.isInvertible (b := b) (z := 1) one_ne_zero
    fun t x => by rw [hb, one_mul])
  have h4 : corner (withoutBorder (greenOperator G b)) ∈
      greenHull σ G (β₀ + (1 : ℝ) • N) (β₁ + (1 : ℝ) • N) := by
    rw [one_smul]
    exact subset_hull (greenOperators σ G (β₀ + N) (β₁ + N)) ⟨b, hb₀, hb₁, rfl⟩
  have h5 := h3 1 _ h4 hi
  have h6 : carried (pathEquiv A) (pathEquiv A) (withoutBorder (greenOperator G b)) =
      withoutBorder (greenOperator (operatorEquiv A G) b') := by
    rw [← operatorEquiv_greenOperator A hb']
    rfl
  have h7 : corner T ∈ greenHull σ G (β₀ + (0 : ℝ) • N) (β₁ + (0 : ℝ) • N) := by
    simpa only [zero_smul, add_zero] using hT
  have h8 := h3 0 T h7 hTi
  rw [h2 b hb₀ hb₁ hb, mul_one] at h5
  rw [h1 T hT hTi, one_mul, ← h6]
  change Ξ 1 (carried (pathEquiv A) (pathEquiv A) (withoutBorder (greenOperator G b))) = s at h5
  change Ξ 0 (carried (pathEquiv A) (pathEquiv A) T) = s * ς 0 T at h8
  rw [h5, h8, ← mul_assoc, hs, one_mul]

end Single

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] {S : unitInterval → Type*}
  [∀ v, NormedAddCommGroup (S v)] [∀ v, InnerProductSpace ℝ (S v)] {A : ∀ v, S v ≃L[ℝ] K} {σ : ℝ}
  {G : ∀ v, PathOperator (S v)} {N β₀ β₁ : ∀ v, S v →L[ℝ] S v}

/-- Terms with energy which move. -/
private theorem exists_moving_terms (hσ : σ * σ = 1) (hN : ∀ v, IsSkewBy (G v) (N v))
    (hNc : Continuous fun v => (A v).arrowCongr (A v) (N v))
    (h₀ : Continuous fun v => (A v).arrowCongr (A v) (β₀ v))
    (h₁ : Continuous fun v => (A v).arrowCongr (A v) (β₁ v))
    (hβ₀ : ∀ v x, ⟪β₀ v x, N v x⟫ = 0) (hβ₁ : ∀ v x, ⟪β₁ v x, N v x⟫ = 0) :
    ∃ (b : ∀ v, ℝ →ᵇ S v →L[ℝ] S v) (b' : unitInterval → ℝ →ᵇ K →L[ℝ] K), Continuous b' ∧ ∀ v,
      Tendsto (fun t => b v (σ * t)) atBot (𝓝 (β₀ v + N v)) ∧
      Tendsto (fun t => b v (σ * t)) atTop (𝓝 (β₁ v + N v)) ∧
      (∀ t x, ⟪b v t x, N v x⟫ = ‖x‖ ^ 2) ∧ ∀ t, b' v t = (A v).arrowCongr (A v) (b v t) := by
  have h1 (t : ℝ) : t = σ * (σ * t) := by rw [← mul_assoc, hσ, one_mul]
  obtain ⟨χ, hχ₀, hχ₁⟩ : ∃ χ : ℝ →ᵇ ℝ, Tendsto (fun t => χ (σ * t)) atBot (𝓝 1) ∧
      Tendsto (fun t => χ (σ * t)) atTop (𝓝 0) := ⟨stopped σ 0 0 (.const ℝ 1),
    tendsto_stopped_of_atBot (tendsto_id.congr h1) tendsto_const_nhds,
    tendsto_stopped_of_atTop (tendsto_id.congr h1)⟩
  have hc : Continuous (BoundedContinuousFunction.const ℝ : (K →L[ℝ] K) → ℝ →ᵇ K →L[ℝ] K) :=
    (LipschitzWith.mk_one fun _ _ => (BoundedContinuousFunction.dist_le dist_nonneg).2 fun _ =>
      le_rfl).continuous
  let b (v) : ℝ →ᵇ S v →L[ℝ] S v := χ • .const ℝ (β₀ v + N v) + (1 - χ) • .const ℝ (β₁ v + N v)
  let a (β : ∀ v, S v →L[ℝ] S v) (v) : K →L[ℝ] K := (A v).arrowCongr (A v) (β v + N v)
  let b' (v) : ℝ →ᵇ K →L[ℝ] K := χ • .const ℝ (a β₀ v) + (1 - χ) • .const ℝ (a β₁ v)
  have ha {β : ∀ v, S v →L[ℝ] S v} (hβ : Continuous fun v => (A v).arrowCongr (A v) (β v)) :
      Continuous (a β) := (hβ.add hNc).congr fun v => (map_add _ _ _).symm
  refine ⟨b, b', ((continuous_const_smul χ).comp (hc.comp (ha h₀))).add
    ((continuous_const_smul (1 - χ)).comp (hc.comp (ha h₁))), fun v => ⟨?_, ?_, fun t x => ?_,
      fun t => ?_⟩⟩
  · have h1 := (hχ₀.smul_const (β₀ v + N v)).add ((hχ₀.const_sub 1).smul_const (β₁ v + N v))
    rwa [one_smul, sub_self, zero_smul, add_zero] at h1
  · have h1 := (hχ₁.smul_const (β₀ v + N v)).add ((hχ₁.const_sub 1).smul_const (β₁ v + N v))
    rwa [zero_smul, zero_add, sub_zero, one_smul] at h1
  · have h1 : b v t x = χ t • (β₀ v x + N v x) + (1 - χ t) • (β₁ v x + N v x) := rfl
    rw [h1, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_add_left,
      inner_add_left, hβ₀, hβ₁, real_inner_self_eq_norm_sq, (hN v).norm_map]
    ring
  · have h1 : b v t = χ t • (β₀ v + N v) + (1 - χ t) • (β₁ v + N v) := rfl
    have h2 : b' v t = χ t • a β₀ v + (1 - χ t) • a β₁ v := rfl
    rw [h1, h2, map_add, map_smul, map_smul]

variable [CompleteSpace K] [∀ v, CompleteSpace (S v)]

/-- **Distinguished signs do not jump** along a path of Green operators, isometries and limits.  The
values are in spaces which are isomorphic to one space. -/
theorem IsSkewSign.eq_of_continuous (A : ∀ v, S v ≃L[ℝ] K) (hσ : σ * σ = 1)
    {ω : ∀ v, BorderFunction (SquarePaths (S v)) (SquarePaths (S v))}
    (hω : ∀ v, IsSkewSign σ (G v) (N v) (β₀ v) (β₁ v) (ω v)) (hN : ∀ v, IsSkewBy (G v) (N v))
    (hG : ∀ v, IsGreen (G v)) (hGc : Continuous fun v => operatorEquiv (A v) (G v))
    (hNc : Continuous fun v => (A v).arrowCongr (A v) (N v))
    (h₀ : Continuous fun v => (A v).arrowCongr (A v) (β₀ v))
    (h₁ : Continuous fun v => (A v).arrowCongr (A v) (β₁ v))
    (hβ₀ : ∀ v x, ⟪β₀ v x, N v x⟫ = 0) (hβ₁ : ∀ v x, ⟪β₁ v x, N v x⟫ = 0)
    (hi₀ : ∀ v, (greenOperator (G v) (.const ℝ (β₀ v))).IsInvertible)
    (hi₁ : ∀ v, (greenOperator (G v) (.const ℝ (β₁ v))).IsInvertible) {p q : ℕ}
    {T : ∀ v, SquarePaths (S v) × (Fin p → ℝ) →L[ℝ] SquarePaths (S v) × (Fin q → ℝ)}
    (hT : Continuous fun v => carried (pathEquiv (A v)) (pathEquiv (A v)) (T v))
    (hT' : ∀ v, corner (T v) ∈ greenHull σ (G v) (β₀ v) (β₁ v)) (hTi : ∀ v, (T v).IsInvertible) :
    ω 0 (T 0) = ω 1 (T 1) := by
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hi {v} {β : S v →L[ℝ] S v} (hβ : ∀ x, ⟪β x, N v x⟫ = 0)
      (hi : (greenOperator (G v) (.const ℝ β)).IsInvertible) (z : ℝ) :
      (greenOperator (G v) (.const ℝ (β + z • N v))).IsInvertible := by
    rcases eq_or_ne z 0 with rfl | hz
    · rwa [zero_smul, add_zero]
    · exact (hN v).isInvertible hz fun _ => (hN v).inner_add_smul hβ z
  have hc {β : ∀ v, S v →L[ℝ] S v} (hβ : Continuous fun v => (A v).arrowCongr (A v) (β v)) :
      Continuous fun y : unitInterval × ℝ =>
        (A y.1).arrowCongr (A y.1) (β y.1 + y.2 • N y.1) := by
    simp only [map_add, map_smul]
    exact (hβ.comp continuous_fst).add (continuous_snd.smul (hNc.comp continuous_fst))
  obtain ⟨D, hD⟩ := exists_isMoving_greenHull (Z := unitInterval × ℝ)
    (R := fun y => operatorEquiv (A y.1) (G y.1)) hσ (hGc.comp continuous_fst)
    (fun y => (hG y.1).congr (A y.1)) (hc h₀) (hc h₁)
    (fun y => isInvertible_greenOperator_congr (A y.1) (hi (hβ₀ y.1) (hi₀ y.1) y.2))
    fun y => isInvertible_greenOperator_congr (A y.1) (hi (hβ₁ y.1) (hi₁ y.1) y.2)
  obtain ⟨m, n, X, hX, iX⟩ := (hD.isOperatorClass (0, 0)).exists_isInvertible
  obtain ⟨τ, hτ, -⟩ := (hD.isOperatorClass (0, 0)).exists_orients hX iX (one_mul 1)
  obtain ⟨Ξ, hΞ, -⟩ := hD.exists_orientsMoving hτ
  obtain ⟨b, b', hb', hb⟩ := exists_moving_terms hσ hN hNc h₀ h₁ hβ₀ hβ₁
  have h2 (v) := (hω v).eq_mul (hN v) (A v) (hΞ.comap (f := fun z => (v, z)) (by fun_prop))
    (hb v).1 (hb v).2.1 (hb v).2.2.1 (hb v).2.2.2 (hT' v) (hTi v)
  have h3 (v) : corner (withoutBorder (greenOperator (operatorEquiv (A v) (G v)) (b' v))) ∈
      greenHull σ (operatorEquiv (A v) (G v)) ((A v).arrowCongr (A v) (β₀ v + (1 : ℝ) • N v))
        ((A v).arrowCongr (A v) (β₁ v + (1 : ℝ) • N v)) := by
    rw [one_smul, ← carriedClass_greenHull, ← operatorEquiv_greenOperator (A v) (hb v).2.2.2]
    exact comp_comp_mem_carriedClass (subset_hull (greenOperators σ (G v) (β₀ v + N v) (β₁ v + N v))
      ⟨b v, (hb v).1, (hb v).2.1, rfl⟩)
  have h4 (v) :
      (withoutBorder (greenOperator (operatorEquiv (A v) (G v)) (b' v))).IsInvertible := by
    obtain ⟨e, he⟩ := (hN v).isInvertible (b := b v) (z := 1) one_ne_zero fun t x => by
      rw [(hb v).2.2.1, one_mul]
    rw [← operatorEquiv_greenOperator (A v) (hb v).2.2.2, ← he]
    exact isInvertible_withoutBorder
      ⟨((pathEquiv (A v)).symm.trans e).trans (pathEquiv (A v)), rfl⟩
  have h5 (v) : corner (carried (pathEquiv (A v)) (pathEquiv (A v)) (T v)) ∈
      greenHull σ (operatorEquiv (A v) (G v)) ((A v).arrowCongr (A v) (β₀ v + (0 : ℝ) • N v))
        ((A v).arrowCongr (A v) (β₁ v + (0 : ℝ) • N v)) := by
    rw [zero_smul, add_zero, add_zero, corner_carried, ← carriedClass_greenHull]
    exact comp_comp_mem_carriedClass (hT' v)
  have h6 := (hΞ.comap (f := fun v => (v, 1)) (by fun_prop)).eq_of_continuous
    (Continuous.prod_mapL ℝ (continuous_const.add
      (((fibreMul volume 2).continuous.comp hb').clm_comp hGc)) continuous_const) h3 h4 0 1
  have h7 := (hΞ.comap (f := fun v => (v, 0)) (by fun_prop)).eq_of_continuous hT h5
    (fun v => isInvertible_carried (hTi v)) 0 1
  rw [h2, h2]
  exact congrArg₂ (· * ·) h6 h7

/-- **Distinguished signs are unique.** -/
theorem IsSkewSign.eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {G : PathOperator H} {N β₀ β₁ : H →L[ℝ] H}
    {ω ω' : BorderFunction (SquarePaths H) (SquarePaths H)} (h : IsSkewSign σ G N β₀ β₁ ω)
    (h' : IsSkewSign σ G N β₀ β₁ ω') (hσ : σ * σ = 1) (hN : IsSkewBy G N) (hG : IsGreen G)
    (hβ₀ : ∀ x, ⟪β₀ x, N x⟫ = 0) (hβ₁ : ∀ x, ⟪β₁ x, N x⟫ = 0)
    (hi₀ : (greenOperator G (.const ℝ β₀)).IsInvertible)
    (hi₁ : (greenOperator G (.const ℝ β₁)).IsInvertible) {p q : ℕ}
    {T : SquarePaths H × (Fin p → ℝ) →L[ℝ] SquarePaths H × (Fin q → ℝ)}
    (hT : corner T ∈ greenHull σ G β₀ β₁) (hTi : T.IsInvertible) : ω T = ω' T := by
  classical
  have h1 := IsSkewSign.eq_of_continuous (fun _ => .refl ℝ H) hσ
    (ω := fun v => if v = 0 then ω else ω') (fun v => by split_ifs <;> assumption) (fun _ => hN)
    (fun _ => hG) continuous_const continuous_const continuous_const continuous_const (fun _ => hβ₀)
    (fun _ => hβ₁) (fun _ => hi₀) (fun _ => hi₁) (T := fun _ => T) continuous_const (fun _ => hT)
    fun _ => hTi
  simpa using h1

end FurtherProofs.InstantonKnot
