/-
Couplings which are static at early and at late times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.CoupledOperators

/-!
# Couplings which are static at early and at late times

Lemmas only.  An operator between the paths in two Hilbert spaces couples operators over a line.  At
early and at late times it is near to operators that act on the values.  We replace it by them
there, and then the coupled operators have static limits.

## Main result

* `FurtherProofs.InstantonKnot.exists_static_ends`: **couplings with static ends.**
-/

open ContinuousLinearMap Filter MeasureTheory Set Topology
open FloerAnalysis (fibreMul coeFn_fibreMul)
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one neckLeft_eq_zero)
open scoped BoundedContinuousFunction
open private adjoint_cutPath from Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Adjoint

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

universe u

variable {H₁ H₂ : Type u} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
  {N N' P₀ P₁ : SquarePaths H₁ →L[ℝ] SquarePaths H₂} {n₀ n₁ : H₁ →L[ℝ] H₂}
  {n : ℝ →ᵇ H₁ →L[ℝ] H₂} {σ s : ℝ} {θ : ℝ →ᵇ ℝ}

private theorem adjoint_cutPath_zero [CompleteSpace H₁] (θ : ℝ →ᵇ ℝ) :
    adjoint (cutPath θ 0 : PathOperator H₁) = cutPath θ 0 :=
  adjoint_cutPath (fun t => by rw [add_zero]) neg_zero.symm

/-- Maps which are `n₀` at early times and `n₁` at late times. -/
private theorem exists_endTerm (σ : ℝ) (n₀ n₁ : H₁ →L[ℝ] H₂) : ∃ n : ℝ →ᵇ H₁ →L[ℝ] H₂,
    ∀ t, n t = neckPath σ 0 t • n₀ + neckPath (-σ) 0 t • n₁ := by
  have h1 (s : ℝ) (t : ℝ) (n : H₁ →L[ℝ] H₂) : ‖neckPath s 0 t • n‖ ≤ ‖n‖ :=
    (norm_smul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg n) (abs_neckPath_le s 0 t))
  exact ⟨.ofNormedAddCommGroup (fun t => neckPath σ 0 t • n₀ + neckPath (-σ) 0 t • n₁) (by fun_prop)
    (‖n₀‖ + ‖n₁‖) fun t => norm_add_le_of_le (h1 _ t n₀) (h1 _ t n₁), fun _ => rfl⟩

/-- At early times the first function is one and the second one is zero, and conversely at late
times. -/
private theorem neckPath_eq (hσ : σ * σ = 1) (hs : 0 ≤ s) {t : ℝ}
    (ht : t ∉ Icc (-(s + 1)) (s + 1)) :
    (∀ r ∈ Icc 0 s, neckPath σ r t = 1 ∧ neckPath (-σ) r t = 0) ∨
      ∀ r ∈ Icc 0 s, neckPath σ r t = 0 ∧ neckPath (-σ) r t = 1 := by
  have h1 : s + 1 < |σ * t| := by
    have h2 : |σ| = 1 := by
      rcases mul_self_eq_one_iff.1 hσ with h | h <;> simp [h]
    rw [abs_mul, h2, one_mul]
    exact not_le.1 fun h3 => ht (abs_le.1 h3)
  rcases lt_abs.1 h1 with h2 | h2
  · exact .inr fun r hr => ⟨neckLeft_eq_zero (by linarith [hr.1]),
      neckLeft_eq_one (by linarith [hr.2])⟩
  · exact .inl fun r hr => ⟨neckLeft_eq_one (by linarith [hr.2]),
      neckLeft_eq_zero (by linarith [hr.1])⟩

private theorem tendsto_endTerm (hσ : σ * σ = 1)
    (hn : ∀ t, n t = neckPath σ 0 t • n₀ + neckPath (-σ) 0 t • n₁) :
    Tendsto (fun t => n (σ * t)) atBot (𝓝 n₀) ∧ Tendsto (fun t => n (σ * t)) atTop (𝓝 n₁) := by
  have h1 (t : ℝ) : σ * (σ * t) = t := by rw [← mul_assoc, hσ, one_mul]
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_⟩
  · filter_upwards [eventually_le_atBot (-1)] with t ht
    rw [hn, neckPath_apply, neckPath_apply, neckLeft_eq_one (by linarith [h1 t]),
      neckLeft_eq_zero (by linarith [h1 t]), one_smul, zero_smul, add_zero]
  · filter_upwards [eventually_ge_atTop 1] with t ht
    rw [hn, neckPath_apply, neckPath_apply, neckLeft_eq_zero (by linarith [h1 t]),
      neckLeft_eq_one (by linarith [h1 t]), one_smul, zero_smul, zero_add]

/-- A path that is cut off at middle times is zero there. -/
private theorem coeFn_sub_cutPath {S : Set ℝ} (hθ : ∀ t ∈ S, θ t = 1) (x : SquarePaths H₁) :
    ∀ᵐ t, (x - cutPath θ 0 x : SquarePaths H₁) t = 0 ∨ t ∉ S := by
  filter_upwards [Lp.coeFn_sub x (cutPath θ 0 x), coeFn_cutPath θ 0 x] with t h1 h2
  by_cases ht : t ∈ S
  · rw [h1, Pi.sub_apply, h2, hθ t ht, one_smul, add_zero, sub_self]
    exact .inl rfl
  · exact .inr ht

/-- An operator that is replaced at early and at late times, before it. -/
private theorem replaced_before (hσ : σ * σ = 1)
    (hn : ∀ t, n t = neckPath σ 0 t • n₀ + neckPath (-σ) 0 t • n₁)
    (hP₀ : ∀ f, P₀ f =ᵐ[volume] fun t => n₀ (f t)) (hP₁ : ∀ f, P₁ f =ᵐ[volume] fun t => n₁ (f t))
    (hs : 0 ≤ s) (hθ : ∀ t ∈ Icc (-(s + 1)) (s + 1), θ t = 1) (x : SquarePaths H₁) :
    (N + (P₀ - N) ∘L cutPath (neckPath σ s) 0 + (P₁ - N) ∘L cutPath (neckPath (-σ) s) 0 -
      fibreMul volume 2 n) (x - cutPath θ 0 x) = 0 := by
  have hs0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hss : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  generalize hy : x - cutPath θ 0 x = y
  have h1 := hy ▸ coeFn_sub_cutPath hθ x
  have h2 : cutPath (neckPath σ s) 0 y + cutPath (neckPath (-σ) s) 0 y = y := by
    refine Lp.ext ?_
    filter_upwards [h1, Lp.coeFn_add (cutPath (neckPath σ s) 0 y) (cutPath (neckPath (-σ) s) 0 y),
      coeFn_cutPath (neckPath σ s) 0 y, coeFn_cutPath (neckPath (-σ) s) 0 y] with t h2 h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5, add_zero]
    rcases h2 with h2 | h2
    · rw [h2, smul_zero, smul_zero, add_zero]
    · rcases neckPath_eq hσ hs h2 with h6 | h6 <;> simp [h6 s hss]
  have h3 : P₀ (cutPath (neckPath σ s) 0 y) + P₁ (cutPath (neckPath (-σ) s) 0 y) =
      fibreMul volume 2 n y := by
    refine Lp.ext ?_
    filter_upwards [h1, Lp.coeFn_add (P₀ (cutPath (neckPath σ s) 0 y))
        (P₁ (cutPath (neckPath (-σ) s) 0 y)), hP₀ (cutPath (neckPath σ s) 0 y),
      hP₁ (cutPath (neckPath (-σ) s) 0 y), coeFn_cutPath (neckPath σ s) 0 y,
      coeFn_cutPath (neckPath (-σ) s) 0 y, coeFn_fibreMul n y] with t h2 h3 h4 h5 h6 h7 h8
    rw [h3, Pi.add_apply, h4, h5, h6, h7, h8, hn, add_zero]
    rcases h2 with h2 | h2
    · simp [h2]
    · rcases neckPath_eq hσ hs h2 with h9 | h9 <;> simp [h9 s hss, h9 0 hs0]
  change N y + (P₀ (cutPath (neckPath σ s) 0 y) - N (cutPath (neckPath σ s) 0 y)) +
    (P₁ (cutPath (neckPath (-σ) s) 0 y) - N (cutPath (neckPath (-σ) s) 0 y)) -
      fibreMul volume 2 n y = 0
  rw [← h3]
  nth_rewrite 1 [← h2]
  rw [map_add]
  abel

private theorem norm_replaced_sub_le {θ₀ θ₁ : ℝ →ᵇ ℝ} {x : SquarePaths H₁} {δ : ℝ}
    (h₀ : ‖P₀ (cutPath θ₀ 0 x) - N (cutPath θ₀ 0 x)‖ ≤ δ)
    (h₁ : ‖P₁ (cutPath θ₁ 0 x) - N (cutPath θ₁ 0 x)‖ ≤ δ) :
    ‖(N + (P₀ - N) ∘L cutPath θ₀ 0 + (P₁ - N) ∘L cutPath θ₁ 0) x - N x‖ ≤ 2 * δ := by
  rw [add_apply, add_apply, add_assoc, add_sub_cancel_left, two_mul]
  exact norm_add_le_of_le h₀ h₁

/-- An operator that is replaced at early and at late times is not larger than all three. -/
private theorem norm_replaced_le {a b : ℝ} (x : SquarePaths H₁) :
    ‖(N + cutPath (neckPath a s) 0 ∘L (P₀ - N) + cutPath (neckPath b s) 0 ∘L (P₁ - N)) x‖ ≤
      ‖N x‖ + ‖P₀ x‖ + ‖P₁ x‖ := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ →ᵇ ℝ, θ + (neckPath a s + neckPath b s) = 1 := ⟨_, sub_add_cancel _ _⟩
  have h1 (t : ℝ) : |θ t| ≤ 1 := by
    have h2 : θ t + (neckPath a s t + neckPath b s t) = 1 := DFunLike.congr_fun hθ t
    have h3 := abs_le.1 (abs_neckPath_le a s t)
    have h4 := abs_le.1 (abs_neckPath_le b s t)
    have h5 : 0 ≤ neckPath a s t := neckLeft_nonneg _
    have h6 : 0 ≤ neckPath b s t := neckLeft_nonneg _
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : (N + cutPath (neckPath a s) 0 ∘L (P₀ - N) + cutPath (neckPath b s) 0 ∘L (P₁ - N)) x =
      cutPath θ 0 (N x) + cutPath (neckPath a s) 0 (P₀ x) + cutPath (neckPath b s) 0 (P₁ x) := by
    change N x + cutPath (neckPath a s) 0 (P₀ x - N x) + cutPath (neckPath b s) 0 (P₁ x - N x) = _
    have h3 := cutPath_one (N x)
    rw [← hθ, cutPath_add_apply, cutPath_add_apply] at h3
    rw [map_sub, map_sub]
    nth_rewrite 1 [← h3]
    abel
  rw [h2]
  exact norm_add₃_le.trans (add_le_add_three (norm_cutPath_le h1 _)
    (norm_cutPath_le (abs_neckPath_le a s) _) (norm_cutPath_le (abs_neckPath_le b s) _))

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- An operator that is replaced at early and at late times, after it. -/
private theorem replaced_after (hσ : σ * σ = 1)
    (hn : ∀ t, n t = neckPath σ 0 t • n₀ + neckPath (-σ) 0 t • n₁)
    (hP₀ : ∀ f, P₀ f =ᵐ[volume] fun t => n₀ (f t)) (hP₁ : ∀ f, P₁ f =ᵐ[volume] fun t => n₁ (f t))
    (hs : 0 ≤ s) (hθ : ∀ t ∈ Icc (-(s + 1)) (s + 1), θ t = 1) (v : SquarePaths H₂) :
    adjoint (N + cutPath (neckPath σ s) 0 ∘L (P₀ - N) + cutPath (neckPath (-σ) s) 0 ∘L (P₁ - N) -
      fibreMul volume 2 n) (v - cutPath θ 0 v) = 0 := by
  have hs0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs⟩
  have hss : s ∈ Icc 0 s := ⟨hs, le_rfl⟩
  refine ext_inner_right ℝ fun w => ?_
  rw [adjoint_inner_left, inner_zero_left, L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have h1 : (N + cutPath (neckPath σ s) 0 ∘L (P₀ - N) + cutPath (neckPath (-σ) s) 0 ∘L (P₁ - N) -
    fibreMul volume 2 n) w = N w + cutPath (neckPath σ s) 0 (P₀ w - N w) +
      cutPath (neckPath (-σ) s) 0 (P₁ w - N w) - fibreMul volume 2 n w := rfl
  rw [h1]
  filter_upwards [coeFn_sub_cutPath hθ v, Lp.coeFn_sub (N w + cutPath (neckPath σ s) 0
      (P₀ w - N w) + cutPath (neckPath (-σ) s) 0 (P₁ w - N w)) (fibreMul volume 2 n w),
    Lp.coeFn_add (N w + cutPath (neckPath σ s) 0 (P₀ w - N w))
      (cutPath (neckPath (-σ) s) 0 (P₁ w - N w)),
    Lp.coeFn_add (N w) (cutPath (neckPath σ s) 0 (P₀ w - N w)),
    coeFn_cutPath (neckPath σ s) 0 (P₀ w - N w), coeFn_cutPath (neckPath (-σ) s) 0 (P₁ w - N w),
    coeFn_fibreMul n w, Lp.coeFn_sub (P₀ w) (N w), Lp.coeFn_sub (P₁ w) (N w), hP₀ w, hP₁ w]
    with t e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rcases e0 with e0 | e0
  · rw [e0]
    exact inner_zero_left _
  · rw [e1, Pi.sub_apply, e2, Pi.add_apply, e3, Pi.add_apply, e4, e5, e6, hn, add_zero, e7, e8,
      Pi.sub_apply, Pi.sub_apply, e9, e10]
    rcases neckPath_eq hσ hs e0 with h9 | h9 <;> simp [h9 s hss, h9 0 hs0]

private theorem norm_adjoint_replaced_sub_le {θ₀ θ₁ : ℝ →ᵇ ℝ} {v : SquarePaths H₂} {δ : ℝ}
    (h₀ : ‖adjoint P₀ (cutPath θ₀ 0 v) - adjoint N (cutPath θ₀ 0 v)‖ ≤ δ)
    (h₁ : ‖adjoint P₁ (cutPath θ₁ 0 v) - adjoint N (cutPath θ₁ 0 v)‖ ≤ δ) :
    ‖adjoint (N + cutPath θ₀ 0 ∘L (P₀ - N) + cutPath θ₁ 0 ∘L (P₁ - N)) v - adjoint N v‖ ≤
      2 * δ := by
  rw [map_add, map_add, adjoint_comp, adjoint_comp, adjoint_cutPath_zero, adjoint_cutPath_zero,
    map_sub, map_sub, add_apply, add_apply, add_assoc, add_sub_cancel_left, two_mul]
  exact norm_add_le_of_le h₀ h₁

/-- **Couplings with static ends.** At early and at late times the operators `N` and `N'` are near
to static ones, on the pairs in `𝒜` and in `𝒱`. Then they are near to operators that are static
there, and the operators coupled by these have static limits. -/
theorem exists_static_ends {R₁ : PathOperator H₁} {R₂ : PathOperator H₂} {b₁ : ℝ →ᵇ H₁ →L[ℝ] H₁}
    {b₂ : ℝ →ᵇ H₂ →L[ℝ] H₂} {β₁ β₁' : H₁ →L[ℝ] H₁} {β₂ β₂' : H₂ →L[ℝ] H₂} (hσ : σ * σ = 1)
    (h₁ : IsGreen R₁) (h₂ : IsGreen R₂) (h₁₀ : Tendsto (fun t => b₁ (σ * t)) atBot (𝓝 β₁))
    (h₁₁ : Tendsto (fun t => b₁ (σ * t)) atTop (𝓝 β₁'))
    (h₂₀ : Tendsto (fun t => b₂ (σ * t)) atBot (𝓝 β₂))
    (h₂₁ : Tendsto (fun t => b₂ (σ * t)) atTop (𝓝 β₂')) (n₀ n₀' n₁ n₁' : H₁ →L[ℝ] H₂)
    {𝒜 : Set (SquarePaths H₁ × SquarePaths H₁)} {𝒱 : Set (SquarePaths H₂ × SquarePaths H₂)} {ε : ℝ}
    (hN : ∀ᶠ s in atTop, ∀ x y, (x, y) ∈ 𝒜 →
      ‖n₀.compLpL 2 volume (cutPath (neckPath σ s) 0 x) - N (cutPath (neckPath σ s) 0 x)‖ ≤
        ε * (‖x‖ + ‖y‖) ∧
      ‖n₁.compLpL 2 volume (cutPath (neckPath (-σ) s) 0 x) - N (cutPath (neckPath (-σ) s) 0 x)‖ ≤
        ε * (‖x‖ + ‖y‖))
    (hN' : ∀ᶠ s in atTop, ∀ v ℓ, (v, ℓ) ∈ 𝒱 →
      ‖adjoint (n₀'.compLpL 2 volume) (cutPath (neckPath σ s) 0 v) -
        adjoint N' (cutPath (neckPath σ s) 0 v)‖ ≤ ε * (‖v‖ + ‖ℓ‖) ∧
      ‖adjoint (n₁'.compLpL 2 volume) (cutPath (neckPath (-σ) s) 0 v) -
        adjoint N' (cutPath (neckPath (-σ) s) 0 v)‖ ≤ ε * (‖v‖ + ‖ℓ‖)) :
    ∃ M M' : SquarePaths H₁ →L[ℝ] SquarePaths H₂,
      (∀ x y, (x, y) ∈ 𝒜 → ‖M x - N x‖ ≤ 2 * (ε * (‖x‖ + ‖y‖))) ∧
      (∀ v ℓ, (v, ℓ) ∈ 𝒱 → ‖adjoint M' v - adjoint N' v‖ ≤ 2 * (ε * (‖v‖ + ‖ℓ‖))) ∧
      (∀ x, ‖M' x‖ ≤ ‖N' x‖ + ‖n₀'.compLpL 2 volume x‖ + ‖n₁'.compLpL 2 volume x‖) ∧
      ∀ κ, coupledOperator R₁ R₂ M M' b₁ b₂ κ ∈ greenHull σ (greenSum R₁ (adjoint R₂))
        (termSum β₁ (adjoint β₂) + κ • coupling n₀ n₀')
        (termSum β₁' (adjoint β₂') + κ • coupling n₁ n₁') := by
  obtain ⟨s, ⟨h3, h4⟩, hs⟩ := ((hN.and hN').and (eventually_ge_atTop 0)).exists
  obtain ⟨n, hn⟩ := exists_endTerm σ n₀ n₁
  obtain ⟨n', hn'⟩ := exists_endTerm σ n₀' n₁'
  refine ⟨N + (n₀.compLpL 2 volume - N) ∘L cutPath (neckPath σ s) 0 +
      (n₁.compLpL 2 volume - N) ∘L cutPath (neckPath (-σ) s) 0,
    N' + cutPath (neckPath σ s) 0 ∘L (n₀'.compLpL 2 volume - N') +
      cutPath (neckPath (-σ) s) 0 ∘L (n₁'.compLpL 2 volume - N'),
    fun x y hx => norm_replaced_sub_le (h3 x y hx).1 (h3 x y hx).2,
    fun v ℓ hv => norm_adjoint_replaced_sub_le (h4 v ℓ hv).1 (h4 v ℓ hv).2, norm_replaced_le,
    fun κ => coupledOperator_mem_greenHull h₁ h₂ h₁₀ h₁₁ h₂₀ h₂₁ (tendsto_endTerm hσ hn).1
      (tendsto_endTerm hσ hn).2 (tendsto_endTerm hσ hn').1 (tendsto_endTerm hσ hn').2
      (fun ε hε => ⟨s + 1, fun θ _ _ hθ f => ?_⟩) fun ε hε => ⟨s + 1, fun θ _ _ hθ g => ?_⟩⟩
  · rw [replaced_before hσ hn n₀.coeFn_compLpL n₁.coeFn_compLpL hs hθ, norm_zero]
    positivity
  · rw [← map_sub, replaced_after hσ hn' n₀'.coeFn_compLpL n₁'.coeFn_compLpL hs hθ, norm_zero]
    positivity

end FurtherProofs.InstantonKnot
