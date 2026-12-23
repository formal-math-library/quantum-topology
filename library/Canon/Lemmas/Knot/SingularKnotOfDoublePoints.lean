/-
Singular links in a normed space are the immersions of circles whose multiple points are
transversal double points.
-/
import Canon.Lemmas.Knot.SingularLinkOfDoublePoints

/-!
# Singular links and transversal double points

A singular knot is usually introduced without any count of its double points: it is a smooth map
of the circle with nowhere vanishing derivative all of whose multiple points are transversal
double points.  `Knot.MarkedSingularLink` records the number `k` of the double points and the two
preimages of each.  This file shows that the two descriptions agree: smooth periodic curves in a
real normed space with nowhere vanishing derivative carry the structure of a singular link, for
some number `k` of double points, exactly when every point that is the image of two different
points of the circles is a transversal double point.

## Main results

* `Knot.MarkedSingularLink.exists_of_forall_doublePoint`: curves whose multiple points are
  transversal double points form a singular link.
* `Knot.MarkedSingularLink.exists_iff_forall_doublePoint`: the equivalence, for `n` circles.
* `Knot.MarkedSingularLink.exists_iff_forall_doublePoint_knot`: the same for one circle, with the
  points of the circle given by real parameters modulo `2π`.
* `Knot.MarkedSingularLink.forall_sameParam_iff_eq_zero`: a singular link is injective on the
  circles exactly when it has no double point.
* `Knot.MarkedSingularLink.exists_succ_iff_forall_doublePoint_knot`: the curves that are singular
  knots with at least one double point are those that, moreover, are not injective on the
  circle.
-/

open scoped Manifold ContDiff

namespace Knot

namespace MarkedSingularLink

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Smooth curves of period `2π` in a real normed space with nowhere vanishing derivative, such
that any two different points of the circles with the same image have linearly independent
derivatives there and are the only points with that image, form a singular link with some
number of double points. -/
theorem exists_of_forall_doublePoint (γ : Fin n → ℝ → F) (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hper : ∀ i, Function.Periodic (γ i) (2 * Real.pi)) (hd : ∀ i t, deriv (γ i) t ≠ 0)
    (hdp : ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 → ¬ SameParam p q →
      LinearIndependent ℝ ![deriv (γ p.1) p.2, deriv (γ q.1) q.2] ∧
        ∀ r : Fin n × ℝ, γ r.1 r.2 = γ p.1 p.2 → SameParam r p ∨ SameParam r q) :
    ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F n k), ∀ i t, K i t = γ i t := by
  obtain ⟨k, K, rfl⟩ := (SingularLink.exists_iff_forall_doublePoint (I := 𝓘(ℝ, F)) γ).2
    ⟨fun i => (hγ i).contMDiff, hper, fun i t h => hd i t
      ((velocity_eq_deriv _ _).symm.trans ((velocity_eq_zero_iff _ _).2 h)),
      fun _ _ => BoundarylessManifold.isInteriorPoint, by simpa only [velocity_eq_deriv] using hdp⟩
  exact ⟨k, ⟨K, K.exists_marking.choose, K.exists_marking.choose_spec⟩, fun _ _ => rfl⟩

/-- **Singular links are the immersions of circles with only transversal double points.**  For
curves `γ i : ℝ → F` in a real normed space, there is a singular link with some number of double
points whose components are the `γ i` exactly when the `γ i` are smooth, of period `2π`, with
nowhere vanishing derivative, and every two different points of the circles with the same image
have linearly independent derivatives and are the only points of the circles with that image. -/
theorem exists_iff_forall_doublePoint (γ : Fin n → ℝ → F) :
    (∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F n k), ∀ i t, K i t = γ i t) ↔
      (∀ i, ContDiff ℝ ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) (2 * Real.pi)) ∧
        (∀ i t, deriv (γ i) t ≠ 0) ∧
        ∀ p q : Fin n × ℝ, γ p.1 p.2 = γ q.1 q.2 → ¬ SameParam p q →
          LinearIndependent ℝ ![deriv (γ p.1) p.2, deriv (γ q.1) q.2] ∧
            ∀ r : Fin n × ℝ, γ r.1 r.2 = γ p.1 p.2 → SameParam r p ∨ SameParam r q := by
  constructor
  · rintro ⟨k, K, hK⟩
    have e1 : K.toFun = γ := funext fun i => funext fun t => hK i t
    subst e1
    refine ⟨K.contDiff, K.periodic, K.deriv_ne_zero, fun p q h hne => ⟨?_, fun r hr => ?_⟩⟩
    · have h1 := K.linearIndependent_velocity_of_eq h hne
      rwa [velocity_eq_deriv, velocity_eq_deriv] at h1
    · rcases K.sameParam_or_of_eq hr (hr.trans h) with h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr h1
      · exact absurd h1 hne
  · rintro ⟨h1, h2, h3, h4⟩
    exact exists_of_forall_doublePoint γ h1 h2 h3 h4

/-- **Singular knots.**  A curve `γ : ℝ → F` in a real normed space is the component of a
singular link with one component and some number of double points exactly when it is smooth,
of period `2π`, with nowhere vanishing derivative, and whenever `γ s = γ t` for parameters `s`,
`t` that do not differ by a multiple of `2π`, the derivatives of `γ` at `s` and `t` are
linearly independent and every parameter with the same image differs from `s` or from `t` by a
multiple of `2π`: every point with more than one preimage on the circle is a transversal
double point. -/
theorem exists_iff_forall_doublePoint_knot (γ : ℝ → F) :
    (∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F 1 k), ∀ t, K 0 t = γ t) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
        ∀ s t : ℝ, γ s = γ t → (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
          LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
            ∀ r : ℝ, γ r = γ s →
              (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  have key := exists_iff_forall_doublePoint (F := F) (fun _ : Fin 1 => γ)
  constructor
  · rintro ⟨k, K, hK⟩
    obtain ⟨h1, h2, h3, h4⟩ := key.1 ⟨k, K, fun i t => by rw [Subsingleton.elim i 0]; exact hK t⟩
    refine ⟨h1 0, h2 0, h3 0, fun s t h hne => ?_⟩
    obtain ⟨h5, h6⟩ := h4 (0, s) (0, t) h fun hst => hne hst.2
    refine ⟨h5, fun r hr => ?_⟩
    rcases h6 (0, r) hr with h7 | h7
    · exact Or.inl h7.2
    · exact Or.inr h7.2
  · rintro ⟨h1, h2, h3, h4⟩
    have h8 : ∀ p q : Fin 1 × ℝ, γ p.2 = γ q.2 → ¬ SameParam p q →
        LinearIndependent ℝ ![deriv γ p.2, deriv γ q.2] ∧
          ∀ r : Fin 1 × ℝ, γ r.2 = γ p.2 → SameParam r p ∨ SameParam r q := by
      intro p q h hne
      obtain ⟨h5, h6⟩ := h4 p.2 q.2 h fun hst => hne ⟨Subsingleton.elim _ _, hst⟩
      refine ⟨h5, fun r hr => ?_⟩
      rcases h6 r.2 hr with h7 | h7
      · exact Or.inl ⟨Subsingleton.elim _ _, h7⟩
      · exact Or.inr ⟨Subsingleton.elim _ _, h7⟩
    obtain ⟨k, K, hK⟩ := key.2 ⟨fun _ => h1, fun _ => h2, fun _ => h3, h8⟩
    exact ⟨k, K, fun t => hK 0 t⟩

/-- A singular link is injective on the circles exactly when it has no double point. -/
theorem forall_sameParam_iff_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {k : ℕ} (K : MarkedSingularLink I M n k) :
    (∀ p q : Fin n × ℝ, K p.1 p.2 = K q.1 q.2 → SameParam p q) ↔ k = 0 := by
  constructor
  · intro h
    by_contra hk
    have j : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
    exact K.not_sameParam_branch j (h _ _ (K.apply_branch j))
  · rintro rfl p q h
    exact (K.eq_iff_of_zero p q).1 h

/-- **Singular knots that are not knots.**  A curve `γ : ℝ → F` in a real normed space is the
component of a singular link with one component and at least one double point exactly when it
is smooth, of period `2π`, with nowhere vanishing derivative, it is not injective on the circle
(two parameters that do not differ by a multiple of `2π` have the same image), and every point
with more than one preimage on the circle is a transversal double point. -/
theorem exists_succ_iff_forall_doublePoint_knot (γ : ℝ → F) :
    (∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, F) F 1 (k + 1)), ∀ t, K 0 t = γ t) ↔
      ContDiff ℝ ∞ γ ∧ Function.Periodic γ (2 * Real.pi) ∧ (∀ t, deriv γ t ≠ 0) ∧
        (∃ s t : ℝ, γ s = γ t ∧ ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧
        ∀ s t : ℝ, γ s = γ t → (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
          LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
            ∀ r : ℝ, γ r = γ s →
              (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  constructor
  · rintro ⟨k, K, hK⟩
    obtain ⟨h1, h2, h3, h4⟩ := (exists_iff_forall_doublePoint_knot γ).1 ⟨k + 1, K, hK⟩
    refine ⟨h1, h2, h3, ⟨(K.branch 0 true).2, (K.branch 0 false).2, ?_, fun hm => ?_⟩, h4⟩
    · have h5 := K.apply_branch 0
      rw [Subsingleton.elim (K.branch 0 true).1 0, Subsingleton.elim (K.branch 0 false).1 0,
        hK, hK] at h5
      exact h5
    · exact K.not_sameParam_branch 0 ⟨Subsingleton.elim _ _, hm⟩
  · rintro ⟨h1, h2, h3, ⟨s, t, hst, hne⟩, h4⟩
    obtain ⟨k, K, hK⟩ := (exists_iff_forall_doublePoint_knot γ).2 ⟨h1, h2, h3, h4⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exfalso
      have h5 := (forall_sameParam_iff_eq_zero K).2 hk (0, s) (0, t) (by rw [hK, hK]; exact hst)
      exact hne h5.2
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      exact ⟨k', K, hK⟩

end MarkedSingularLink

end Knot
