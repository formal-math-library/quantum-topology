/-
Cutting a knot in sum position along a sphere that lies on the left of the plane `x = 0`.
-/
import Canon.Lemmas.Knot.SumPrinciple.SplitsAlong

/-!
# Spheres on the left of the plane of a sum position

Let `(k₁, k₂, k)` be knots in sum position, so that `k` follows `k₁` on the left of the plane
`x = 0` and `k₂` on its right, and let `S` be a set with the sum principle that lies in the open
half-space `x < 0`.  Suppose `S` cuts `k` at two parameters `a < b` whose arc `[a, b]` lies on the
left, with a framed chart that maps into the left half-space.  Then the sphere also cuts `k₁`,
into the same first piece `κ₁` and a second piece `M`, so `k₁ = κ₁ # M`; and the second piece
`κ₂` of `k` is literally in sum position with `M` and `k₂`, so `κ₂ = M # k₂`.

## Main statements

* `Knot.exists_isConnectedSum_of_isSumPosition_left`: a sphere on the left.
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {S : Set (EuclideanSpace ℝ (Fin 3))}
  {k₁ k₂ k j' κ₁ κ₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {τ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} {a b : ℝ}

/-- A crossing reparametrisation sends the parameters with nonpositive cosine to parameters at
which a `2π`-periodic property of the interval `[a, b]` holds. -/
theorem IsCrossingReparam.forall_of_cos_nonpos (hφ : IsCrossingReparam φ a b) {p : ℝ → Prop}
    (hper : Function.Periodic p (2 * Real.pi)) (hab : ∀ t ∈ Set.Icc a b, p t) {t : ℝ}
    (ht : Real.cos t ≤ 0) : p (φ t) := by
  obtain ⟨n, hn⟩ := hφ.exists_mem_Icc_of_cos_nonpos ht
  have h := hab _ hn
  rwa [hper.sub_int_mul_eq n] at h

/-- **A sphere on the left of a sum position.**  Let `(k₁, k₂, k)` be in sum position and let
`S` be a set with the sum principle in the open half-space `x < 0`.  Let `S` cut `k` at the
parameters `a` and `b`, through the change of parameter `φ` and the framed chart `τ` with values
in `x < 0`, into the closures `κ₁` of the arc `[a, b]` and `κ₂` of the arc `[b, a + 2π]`, and let
the arc `[a, b]` lie at parameters with `cos t < 0`.  Then some knot `M` has `k₁ = κ₁ # M` and
`κ₂ = M # k₂`. -/
theorem exists_isConnectedSum_of_isSumPosition_left (hS : HasFramedSumPrinciple S)
    (hsum : IsSumPosition (k₁ 0) (k₂ 0) (k 0)) (hφ : IsCrossingReparam φ a b)
    (hj' : ∀ t, j' 0 t = k 0 (φ t)) (hτ : IsFramedChart S (j' 0) τ)
    (h₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then j' 0 t else τ (unknotCurve t))
    (h₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then τ (unknotCurve t) else j' 0 t)
    (hSneg : ∀ p ∈ S, p 0 < 0) (hτneg : ∀ x, τ x 0 < 0)
    (hab : ∀ t ∈ Set.Icc a b, Real.cos t < 0) :
    ∃ M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsConnectedSum κ₁ M k₁ ∧
      IsConnectedSum M k₂ κ₂ := by
  obtain ⟨⟨c₁, hc₁, hcap₁, hneg₁⟩, hk₂cap, hkk₂, hkk₁⟩ := hsum
  obtain ⟨ψ, hψ, hψd, hψper, hφψ, hψφ⟩ := hφ.exists_inverse
  obtain ⟨hτc, hτi, hτd, hτS, ⟨η, hη, hjτ⟩, hjS⟩ := hτ
  have hcosper : ∀ c : ℝ, Function.Periodic (fun t => Real.cos t ≤ c) (2 * Real.pi) :=
    fun c t => by simp only [Real.cos_add_two_pi]
  -- the arc `[a, b]` stays at a definite distance from the plane
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hφ.lt.le)
    Real.continuous_cos.continuousOn
  have hc₀ : Real.cos x₀ < 0 := hab x₀ hx₀
  have hA : ∀ t, Real.cos t ≤ 0 → Real.cos (φ t) ≤ Real.cos x₀ := fun t ht =>
    hφ.forall_of_cos_nonpos (hcosper _) (fun s hs => isMaxOn_iff.1 hmax s hs) ht
  have hB : ∀ t, Real.cos (ψ t) ≤ 0 → Real.cos t ≤ Real.cos x₀ := fun t ht => by
    have := hA (ψ t) ht
    rwa [hφψ] at this
  -- the knot `k₁` in the parameter of the chart
  set j₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    k₁.reparam (fun _ => φ) (fun _ => hφ.contDiff) (fun _ => hφ.deriv_pos)
      (fun _ => hφ.add_two_pi) with hj₁
  have hj₁app : ∀ t, j₁ 0 t = k₁ 0 (φ t) := fun t => rfl
  have hk₁S : ∀ s, k₁ 0 s ∈ S → Real.cos s < 0 := fun s hs => by
    by_contra hc
    have h0 := hSneg _ hs
    rw [hcap₁ s (lt_of_lt_of_le hc₁ (not_lt.1 hc))] at h0
    exact hc (by simpa using h0)
  have hj₁j' : ∀ t, Real.cos (φ t) ≤ 0 → j₁ 0 t = j' 0 t := fun t ht => by
    rw [hj₁app, hj', hkk₁ _ ht]
  have hgerm : ∃ η' > 0, ∀ t, |Real.cos t| < η' → j₁ 0 t = τ (unknotCurve t) := by
    obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_forall_abs_cos_lt (p := fun t => Real.cos (φ t) < 0)
      (fun t => by simp only [hφ.add_two_pi, Real.cos_add_two_pi]) (fun t ht =>
        (Real.continuous_cos.comp hφ.contDiff.continuous).continuousAt.eventually_lt_const
          (lt_of_le_of_lt (hA t ht.le) hc₀))
    exact ⟨min η η₁, lt_min hη hη₁, fun t ht => by
      rw [hj₁j' t (hη₁' t (lt_of_lt_of_le ht (min_le_right _ _))).le,
        hjτ t (lt_of_lt_of_le ht (min_le_left _ _))]⟩
  have hfr : IsFramedChart S (j₁ 0) τ := ⟨hτc, hτi, hτd, hτS, hgerm, fun t ht => by
    have hc := hk₁S _ ht
    exact hjS t (by rw [← hj₁j' t hc.le]; exact ht)⟩
  obtain ⟨κ₁', M, h₁', hM⟩ := hS.1 j₁ τ hfr
  have hκeq : κ₁' = κ₁ := Link.ext fun i t => by
    rw [Fin.fin_one_eq_zero i, h₁', h₁]
    split_ifs with hc
    · exact hj₁j' t ((hA t hc).trans hc₀.le)
    · rfl
  subst hκeq
  refine ⟨M, SplitsAlong.isConnectedSum hS
    ⟨φ, j₁, κ₁', M, τ, hφ, hj₁app, hfr, h₁', hM, .refl _, .refl _⟩, ?_⟩
  -- the second pieces, back in the parameter of the sum position
  set m : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    M.reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψd) (fun _ => hψper) with hm
  set y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    κ₂.reparam (fun _ => ψ) (fun _ => hψ) (fun _ => hψd) (fun _ => hψper) with hy
  have hmapp : ∀ t, m 0 t = if Real.cos (ψ t) ≤ 0 then τ (unknotCurve (ψ t)) else k₁ 0 t :=
    fun t => by
      show M 0 (ψ t) = _
      rw [hM, hj₁app, hφψ]
  have hyapp : ∀ t, y 0 t = if Real.cos (ψ t) ≤ 0 then τ (unknotCurve (ψ t)) else k 0 t :=
    fun t => by
      show κ₂ 0 (ψ t) = _
      rw [h₂, hj', hφψ]
  refine ⟨m, k₂, y, (Link.isotopic_reparam M _ _ _ _).symm, .refl _,
    (Link.isotopic_reparam κ₂ _ _ _ _).symm,
    ⟨max c₁ (Real.cos x₀), max_lt hc₁ hc₀, fun t ht => ?_, fun t ht => ?_⟩, hk₂cap,
    fun t ht => ?_, fun t ht => ?_⟩
  · have hc : ¬ Real.cos (ψ t) ≤ 0 := fun hc =>
      absurd (hB t hc) (not_le.2 (lt_of_le_of_lt (le_max_right _ _) ht))
    rw [hmapp, if_neg hc]
    exact hcap₁ t (lt_of_le_of_lt (le_max_left _ _) ht)
  · rw [hmapp]
    split_ifs
    · exact hτneg _
    · exact hneg₁ t ht
  · have hc : ¬ Real.cos (ψ t) ≤ 0 := fun hc => absurd (hB t hc) (not_le.2 (hc₀.trans_le ht))
    rw [hyapp, if_neg hc]
    exact hkk₂ t ht
  · rw [hyapp, hmapp]
    split_ifs
    · rfl
    · exact hkk₁ t ht

end Knot
