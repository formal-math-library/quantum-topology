/-
Stabilisation lowers the Thurston–Bennequin number by one.
-/
import Canon.Knot.Legendrian
import Canon.Lemmas.FurtherTheory.Legendrian.Stabilisation
import Canon.Lemmas.Legendrian.FrontLinking

/-!
# The Thurston–Bennequin number of a stabilised link

Every component of a generic front has an arc clear of crossings and cusps, and the link
stabilised there has a generic front with the same crossings and two more cusps.
-/

namespace FurtherTheory.Legendrian

open scoped Manifold ContDiff
open Real Set Diagram

noncomputable section

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Every component of a generic front has a point with `x' ≠ 0` through which the front passes
only once. -/
theorem exists_clear_point (h : L.HasGenericFront) (i : Fin n) :
    ∃ t₀, deriv (L i) t₀ 0 ≠ 0 ∧
      ∀ j t, L j t 0 = L i t₀ 0 → L j t 2 = L i t₀ 2 → SameParam j i t t₀ := by
  have hc := Knot.Link.finite_frontCrossings h.1 h
  have hk := Knot.Link.finite_frontCusps h
  have hbad : ((Prod.snd '' {p : Fin n × ℝ | p.2 ∈ Ico 0 (2 * π) ∧ deriv (L p.1) p.2 0 = 0}) ∪
      ((fun q => q.1.2) '' L.frontCrossings) ∪ ((fun q => q.2.2) '' L.frontCrossings)).Finite :=
    ((hk.image _).union (hc.image _)).union (hc.image _)
  obtain ⟨t₀, ht₀, hgood⟩ :=
    ((Ico_infinite two_pi_pos).sdiff hbad).nonempty
  refine ⟨t₀, fun e => hgood (Or.inl (Or.inl ⟨(i, t₀), ⟨ht₀, e⟩, rfl⟩)), fun j t h0 h2 => ?_⟩
  by_contra hne
  have hy := Knot.Link.apply_one_ne_of_frontDouble h0 h2 hne
  obtain ⟨k, hk'⟩ : ∃ k : ℤ, toIcoMod two_pi_pos 0 t = t - k * (2 * π) :=
    ⟨toIcoDiv two_pi_pos 0 t, by rw [toIcoMod, zsmul_eq_mul]⟩
  have hmem : toIcoMod two_pi_pos 0 t ∈ Ico 0 (2 * π) := by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 t
  have hval : L j (toIcoMod two_pi_pos 0 t) = L j t := by rw [hk', (periodic_apply L j t k).1]
  rcases lt_or_gt_of_ne hy with hlt | hlt
  · refine hgood (Or.inr ⟨((j, toIcoMod two_pi_pos 0 t), (i, t₀)), ⟨hmem, ht₀, ?_⟩, rfl⟩)
    simp only [hval]
    exact ⟨h0, h2, hlt⟩
  · refine hgood (Or.inl (Or.inr ⟨((i, t₀), (j, toIcoMod two_pi_pos 0 t)), ⟨ht₀, hmem, ?_⟩, rfl⟩))
    simp only [hval]
    exact ⟨h0.symm, h2.symm, hlt⟩

variable {i : Fin n} {t₀ r d : ℝ}

/-- The front of the stabilised link is generic if the front of the link is. -/
theorem hasGenericFront_stabilised (hs : IsSite L i t₀ r d) (h : L.HasGenericFront) :
    (stabilised hs).HasGenericFront :=
  ⟨legendrian_stabilised hs h.1, turns_simple_stabilised hs h.2.1,
    double_regular_stabilised hs h.2.2.1, no_triple_stabilised hs h.2.2.2⟩

/-- The crossings of the stabilised front are those of the front, with the same signs. -/
theorem frontWrithe_stabilised (hs : IsSite L i t₀ r d) :
    (stabilised hs).frontWrithe = L.frontWrithe := by
  rw [Knot.Link.frontWrithe, Knot.Link.frontWrithe,
    show (stabilised hs).frontCrossings = L.frontCrossings from crossings_stabilised hs]
  refine finsum_mem_congr rfl fun q hq => ?_
  obtain ⟨-, -, h0, h2, h1⟩ := hq
  have hne : ¬ SameParam q.1.1 q.2.1 q.1.2 q.2.2 := by
    rintro ⟨e, k, hk⟩
    rw [e, ← (periodic_apply L q.2.1 q.1.2 k).1,
      show q.1.2 - k * (2 * π) = q.2.2 by linarith] at h1
    exact lt_irrefl _ h1
  have na : ¬ OnArc i t₀ r q.1.1 q.1.2 := fun e => hne (sameParam_of_front hs h0 h2 e)
  have nb : ¬ OnArc i t₀ r q.2.1 q.2.2 := fun e => hne <| by
    obtain ⟨e', k, hk⟩ := sameParam_of_front hs h0.symm h2.symm e
    exact ⟨e'.symm, -k, by push_cast; linarith⟩
  rw [(stabilised_of_not_onArc hs na).2, (stabilised_of_not_onArc hs nb).2]

/-- The stabilised front has two more cusps. -/
theorem frontCuspCount_stabilised (hs : IsSite L i t₀ r d) (h : L.HasGenericFront) :
    (stabilised hs).frontCuspCount = L.frontCuspCount + 2 :=
  ncard_turns_stabilised hs (Knot.Link.finite_frontCusps h)

/-- Stabilisation lowers the number of a link with generic front by one. -/
theorem number_stabilised (hs : IsSite L i t₀ r d) (h : L.HasGenericFront) {z : ℤ}
    (hz : L.IsFrontNumber z) : (stabilised hs).IsThurstonBennequinNumber (z - 1) := by
  have hL := legendrian_stabilised hs h.1
  refine ⟨hL, stabilised hs, ⟨1, fun _ => stabilised hs,
    fun j => (((stabilised hs).contDiff j).contMDiff).comp contMDiff_snd, rfl, rfl, fun _ => hL⟩,
    hasGenericFront_stabilised hs h, ?_⟩
  rw [Knot.Link.IsFrontNumber] at hz ⊢
  rw [frontWrithe_stabilised hs, frontCuspCount_stabilised hs h]
  push_cast
  linarith

end

end FurtherTheory.Legendrian
