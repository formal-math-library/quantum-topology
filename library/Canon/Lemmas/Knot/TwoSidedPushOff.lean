/-
Two-sided push-offs of closed curves of surfaces in Euclidean 3-space.
-/
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Knot.SurfaceTangentCone
import Canon.Lemmas.Analysis.GaussLinking.Covering
import Canon.Knot.LinkingNumber

/-!
# Two-sided push-offs

For a closed curve `b` of a surface in `ℝ³` and a unit normal field `ν` along it, the two curves
`t ↦ b (2t) ± ε • ν (2t)` cover the push-off of `b` to both sides of the surface twice.

* `Knot.normalAlong_eq_or_eq_neg`: two unit normal fields along a curve are equal or opposite.
* `Knot.curveLinkingNumber_comp_two_mul`: going twice along a curve doubles its linking numbers.
* `Knot.eventually_twoSided_linking_eq`: on a surface with a global unit normal field the
  linking number of a curve with the two-sided push-off of another is the symmetrised linking
  number with the push-off to one side.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Two continuous fields of unit vectors along a curve of a surface, both orthogonal to the
tangent cones of the surface, are equal or opposite. -/
theorem normalAlong_eq_or_eq_neg (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {b ν ν' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ t, b t ∈ F) (hc : Continuous ν) (hc' : Continuous ν')
    (h : ∀ t, ‖ν t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (b t), inner ℝ (ν t) w = 0)
    (h' : ∀ t, ‖ν' t‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (b t), inner ℝ (ν' t) w = 0) :
    (∀ t, ν' t = ν t) ∨ ∀ t, ν' t = -ν t := by
  have key : ∀ t, ν' t = ν t ∨ ν' t = -ν t := fun t => by
    refine eq_or_eq_neg_of_tangentConeAt (C := C) (hb t) ?_ (h t).1 (h' t).1 (h t).2 (h' t).2
    by_cases hp : b t ∈ C
    · exact Or.inr (hedge _ hp)
    · exact Or.inl (hint _ ⟨hb t, hp⟩)
  set s : ℝ → ℝ := fun t => inner ℝ (ν t) (ν' t) with hs
  have hsc : Continuous s := hc.inner hc'
  have hsv : ∀ t, (ν' t = ν t ∧ s t = 1) ∨ (ν' t = -ν t ∧ s t = -1) := fun t => by
    rcases key t with e | e
    · exact Or.inl ⟨e, by simp [hs, e, (h t).1]⟩
    · exact Or.inr ⟨e, by simp [hs, e, inner_neg_right, (h t).1]⟩
  by_contra hne
  rw [not_or] at hne
  obtain ⟨h1, h2⟩ := hne
  simp only [not_forall] at h1 h2
  obtain ⟨t₁, ht₁⟩ := h1
  obtain ⟨t₂, ht₂⟩ := h2
  have e₁ : s t₁ = -1 := ((hsv t₁).resolve_left fun e => ht₁ e.1).2
  have e₂ : s t₂ = 1 := ((hsv t₂).resolve_right fun e => ht₂ e.1).2
  obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ hsc
    (show (0 : ℝ) ∈ Set.Icc (s t₁) (s t₂) by rw [e₁, e₂]; norm_num)
  rcases hsv t with e | e <;> linarith [e.2, ht]

/-- Going twice along the second of two disjoint closed curves doubles the linking number. -/
theorem curveLinkingNumber_comp_two_mul {a β : ℝ → EuclideanSpace ℝ (Fin 3)}
    (ha : ContDiff ℝ 1 a) (hβ : ContDiff ℝ 1 β) (hpa : Function.Periodic a (2 * Real.pi))
    (hpβ : Function.Periodic β (2 * Real.pi)) (hne : ∀ s t, a s ≠ β t) :
    curveLinkingNumber a (fun t => β (2 * t)) = 2 * curveLinkingNumber a β := by
  obtain ⟨k, hk⟩ := exists_int_linkingIntegral ha hβ hpa hpβ hne
  have h2 : linkingIntegral a (fun t => β (2 * t)) = 2 * linkingIntegral a β := by
    have := GaussLinking.gaussLinking_comp_int_mul_right (T := 2 * Real.pi)
      (c₁ := fun s => coords3 (a s)) (c₂ := fun t => coords3 (β t))
      (coords3.contDiff.comp ha) (coords3.contDiff.comp hβ) (fun t => congrArg coords3 (hpβ t))
      (fun s t h => hne s t (coords3_injective h)) 2
    simpa [linkingIntegral] using this
  unfold curveLinkingNumber
  rw [h2, hk, ← mul_assoc, mul_comm (2 : ℝ) (4 * Real.pi), mul_assoc,
    mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_left₀ _ (by positivity),
    show (2 : ℝ) * (k : ℝ) = ((2 * k : ℤ) : ℝ) by push_cast; ring, round_intCast, round_intCast]

/-- On a compact surface with a unit normal field `ν`, for closed curves `a`, `b` and small
`ε > 0`, the two curves that run twice along `b` at distance `ε` on the two sides of the surface
have linking numbers with `a` that add up to twice `lk (a, b⁺) + lk (b, a⁺)`. -/
theorem eventually_twoSided_linking_eq (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {a b : ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hpa : Function.Periodic a (2 * Real.pi)) (hpb : Function.Periodic b (2 * Real.pi))
    (haF : ∀ t, a t ∈ F) (hbF : ∀ t, b t ∈ F) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      curveLinkingNumber a (fun t => b (2 * t) + ε • ν (b (2 * t))) +
          curveLinkingNumber a (fun t => b (2 * t) - ε • ν (b (2 * t))) =
        2 * (curveLinkingNumber a (fun t => b t + ε • ν (b t)) +
          curveLinkingNumber b (fun t => a t + ε • ν (a t))) := by
  obtain ⟨ε₀, hε₀, hcol⟩ := exists_pos_forall_sub_smul_ne_add_smul hF hint hedge
    hν.continuous.continuousOn hunit ho
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  have hne := hcol ε hε.1 hε.2
  have hoff : ∀ p ∈ F, ∀ q ∈ F, p ≠ q + ε • ν q := fun p hp q hq h => by
    have := hne 0 ⟨le_rfl, zero_le_one⟩ p hp q hq
    simp [← h] at this
  have hoff' : ∀ p ∈ F, ∀ q ∈ F, q - ε • ν q ≠ p := fun p hp q hq h => by
    have := hne 1 ⟨zero_le_one, le_rfl⟩ q hq p hp
    simp [h] at this
  have h1 : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ c → ContDiff ℝ 1 c :=
    fun hc => hc.of_le (by simp)
  have hp1 : Function.Periodic (fun t => b t + ε • ν (b t)) (2 * Real.pi) :=
    fun t => by simp only [hpb t]
  have hp2 : Function.Periodic (fun t => b t - ε • ν (b t)) (2 * Real.pi) :=
    fun t => by simp only [hpb t]
  have hswap : linkingIntegral a (fun t => b t - ε • ν (b t)) =
      linkingIntegral b (fun t => a t + ε • ν (a t)) := by
    rw [linkingIntegral_add_smul_eq_sub_smul hν hne hb ha hpb hpa hbF haF]
    exact linkingIntegral_symm (h1 ha) (h1 (hb.sub ((hν.comp hb).const_smul ε)))
      fun s t h => hoff' _ (haF s) _ (hbF t) h.symm
  rw [curveLinkingNumber_comp_two_mul (β := fun t => b t + ε • ν (b t)) (h1 ha)
      (h1 (hb.add ((hν.comp hb).const_smul ε))) hpa hp1 (fun s t => hoff _ (haF s) _ (hbF t)),
    curveLinkingNumber_comp_two_mul (β := fun t => b t - ε • ν (b t)) (h1 ha)
      (h1 (hb.sub ((hν.comp hb).const_smul ε))) hpa hp2
      (fun s t h => hoff' _ (haF s) _ (hbF t) h.symm)]
  have : curveLinkingNumber a (fun t => b t - ε • ν (b t)) =
      curveLinkingNumber b (fun t => a t + ε • ν (a t)) := by
    unfold curveLinkingNumber
    rw [hswap]
  rw [this]
  ring

end Knot
