import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Critical
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Isotopy
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Regularity
import Canon.Lemmas.FurtherProofs.SeidelSmith.MirrorLagrangian

/-!
# The Lagrangians of matchings

Every crossingless matching has a Lagrangian.  It is a compact exact Lagrangian submanifold of the
fibre over the endpoints of the arcs, a product of two-spheres, and unique up to Hamiltonian
isotopy.  A smooth motion of the arcs with fixed endpoints does not change its isotopy class.

## Main results

* `FurtherTheory.SymplecticKhovanov.exists_isMatchingLagrangian`
* `FurtherTheory.SymplecticKhovanov.isSpherePower_of_isMatching`
* `FurtherTheory.SymplecticKhovanov.isCompactExactLagrangian_of_isMatching`
* `FurtherTheory.SymplecticKhovanov.areHamiltonianIsotopic_of_isMatching`
* `FurtherTheory.SymplecticKhovanov.IsMatchingFamily.areHamiltonianIsotopic`
-/

open Set Function EmbeddedKahler SymplecticKhovanov SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

namespace FurtherTheory.SymplecticKhovanov

/-- Diffeomorphic images of products of spheres are such products. -/
theorem isSpherePower_image {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {n : ℕ} {A : Set E} (h : IsSpherePower n A)
    {Φ : E → E'} {Ψ : E' → E} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨΦ : ∀ y ∈ A, Ψ (Φ y) = y) : IsSpherePower n (Φ '' A) := by
  obtain ⟨f, g, hf, hg, hb, hi⟩ := h
  have hΦA : BijOn Φ A (Φ '' A) := (LeftInvOn.injOn hΨΦ).bijOn_image
  refine ⟨Φ ∘ f, g ∘ Ψ, hΦ.comp hf, hg.comp hΨ, hΦA.comp hb, fun x hx => ?_, ?_⟩
  · rw [comp_apply, comp_apply, hΨΦ _ (hb.mapsTo hx), hi.1 hx]
  · rintro _ ⟨y, hy, rfl⟩
    rw [comp_apply, comp_apply, hΨΦ y hy, hi.2 hy]

variable {n : ℕ} {δ : Fin n → ℝ → ℂ} {L L' : Set (Slice n)}

/-- Only crossingless matchings have Lagrangians. -/
theorem isCrossinglessMatching_of_isMatching (hL : IsMatchingLagrangian n δ L) :
    IsCrossinglessMatching δ := by
  cases n with
  | zero => exact ⟨fun k => k.elim0, fun k => k.elim0⟩
  | succ n => exact hL.1

/-- The Lagrangian made with naive transport is a product of spheres. -/
theorem isSpherePower_matchingCycle (h : IsCrossinglessMatching δ) :
    IsSpherePower n (matchingCycle n δ) := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, ⟨fun _ _ => trivial,
      fun _ _ _ _ _ => Subsingleton.elim _ _, fun y _ => ⟨0, fun i => i.elim0, ?_⟩⟩, ?_, ?_⟩
    exacts [Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _,
      fun _ _ => Subsingleton.elim _ _]
  | succ n ih =>
    obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
    obtain ⟨f, hf, hf'⟩ := hε.succ.exists_isExactPath
    have hA := areExactIsotopic_extendByZero δ ⟨f, hf, hf' 1 (right_mem_Icc.2 zero_le_one)⟩
    obtain ⟨g, hg, -⟩ := hε.exists_isExactPath_carried hA.right
    obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath h
    obtain ⟨Φ, Ψ, hΦ, hΨ, hΨΦ, hc⟩ := exists_carried_eq_image hG hβ (fun s _ => hO s)
      (hA.right_subset.trans (congrFun hlev 0).ge)
    refine hε.isCollisionFamily.isSpherePower hg.start ?_
    rw [← hlev, hc]
    exact isSpherePower_image (isSpherePower_image (ih (isCrossinglessMatching_succ h))
      (contDiff_extendByZero n) (contDiff_truncation n) fun y _ => truncation_extendByZero y)
      hΦ hΨ fun y _ => hΨΦ y

/-- **Ordered matchings have Lagrangians.** -/
theorem exists_isMatchingLagrangian (h : IsCrossinglessMatching δ) :
    ∃ L, IsMatchingLagrangian n δ L := by
  induction n with
  | zero => exact ⟨univ, rfl⟩
  | succ n ih =>
    obtain ⟨L', hL'⟩ := ih (isCrossinglessMatching_succ h)
    have hA := areExactIsotopic_extendByZero δ (areExactIsotopic_of_isMatching hL')
    obtain ⟨W, _, _, _, G, O, hG, hβ, hO, hlev⟩ := exists_isTameFamily_lociPath h
    obtain ⟨c, σ, U, -, hU, hc, -⟩ := hG.exists_transport hβ (fun s _ => hO s) hA.right.isCompact
      (hA.right_subset.trans (congrFun hlev 0).ge)
    rw [hlev] at hU
    have hK := areExactIsotopic_carried h hA hU hc
    have hV := areExactIsotopic_vanishingSet_collision h hK
    rw [image_image] at hK hV
    -- the collision, with the vanishing cycle at its start
    have hn := Nat.le_add_left 1 n
    have hT := isTameFamily_fibreEquation hn
    obtain ⟨ε, hε⟩ := exists_isMatchingFamily h
    have hβ' : ContDiff ℝ ∞ (collision δ) := hε.contDiff_collision.comp (contDiff_prodMk_right 0)
    have hO' : ∀ s ∈ Ico (0 : ℝ) 1, Injective (collision δ s) := fun s hs =>
      injective_collision h hs
    obtain ⟨c', σ', U', -, hU', hc', -⟩ := hT.exists_transport
      (β := fun r => collision δ (0 * (1 - r))) (hβ'.comp (by fun_prop))
      (fun r _ => hO' _ (by simp)) hV.right.isCompact
      (hV.right_subset.trans (by rw [level_fibreEquation hn, zero_mul, collision_zero]))
    have hR := hT.isRelativeVanishingCycle hβ' zero_lt_one hO' hK.right.isCompact fun k hk =>
      ⟨(level_fibreEquation hn _).ge (mem_fibre_collision_one h (hK.right_subset hk)),
        not_surjective_slope_collision (hK.right_subset hk)⟩
    simp only [level_fibreEquation hn] at hU' hR
    exact ⟨_, h, L', c, σ, U, 0, _, c', σ', U', hL', hU,
      fun y hy => norm_extendByZero y ▸ hc _ (mem_image_of_mem _ hy), le_rfl, hR, hU', hc', rfl⟩

/-- **The Lagrangians of matchings are products of spheres.** -/
theorem isSpherePower_of_isMatching (hL : IsMatchingLagrangian n δ L) : IsSpherePower n L := by
  obtain ⟨f, hf, rfl⟩ := areExactIsotopic_of_isMatching hL
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨ρ, hρ, hρf⟩ := hf.exists_leftInverse h1
  exact isSpherePower_image (isSpherePower_matchingCycle (isCrossinglessMatching_of_isMatching hL))
    (hf.contDiff.comp (contDiff_prodMk_right 1)) hρ hρf

/-- The fibres over the endpoints are regular. -/
theorem isRegularFibre_endpoints (hn : 1 ≤ n) (h : IsCrossinglessMatching δ) :
    IsRegularFibre (fun y => fibreEquation n (endpoints δ, y)) (fibre n (endpoints δ)) := by
  rw [← level_fibreEquation hn]
  exact (isTameFamily_fibreEquation hn).isRegularFibre (injective_endpoints h)

/-- **The Lagrangians of matchings are compact exact Lagrangians.** -/
theorem isCompactExactLagrangian_of_isMatching (hn : 1 ≤ n) (hL : IsMatchingLagrangian n δ L) :
    IsCompactExactLagrangian (fibre n (endpoints δ)) L :=
  have h := isCrossinglessMatching_of_isMatching hL
  (areExactIsotopic_of_isMatching hL).isCompactExactLagrangian
    (isRegularFibre_endpoints hn h).isSymplecticSubmanifold fun _ hy =>
      finrank_tangent_fibre hn (injective_endpoints h) hy

/-- **The Lagrangians of matchings are unique up to isotopy.** -/
theorem areHamiltonianIsotopic_of_isMatching (hn : 1 ≤ n) (hL : IsMatchingLagrangian n δ L)
    (hL' : IsMatchingLagrangian n δ L') :
    AreHamiltonianIsotopic (fibre n (endpoints δ)) L L' := by
  have hY := isRegularFibre_endpoints hn (isCrossinglessMatching_of_isMatching hL)
  exact (((areExactIsotopic_of_isMatching hL).symm hY).trans hY
    (areExactIsotopic_of_isMatching hL')).areHamiltonianIsotopic hY

namespace IsMatchingFamily

variable {ε : ℝ} {δ : ℝ → Fin n → ℝ → ℂ} (h : IsMatchingFamily ε δ)
include h

/-- **Isotopic arcs have isotopic Lagrangians**: those at the ends of a smooth family of
crossingless matchings with fixed endpoints are isotopic. -/
theorem areHamiltonianIsotopic (hn : 1 ≤ n)
    (hδ : ∀ r ∈ Icc (0 : ℝ) 1, endpoints (δ r) = endpoints (δ 0))
    (hL : IsMatchingLagrangian n (δ 0) L) (hL' : IsMatchingLagrangian n (δ 1) L') :
    AreHamiltonianIsotopic (fibre n (endpoints (δ 0))) L L' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hY := isRegularFibre_endpoints hn (isCrossinglessMatching_of_isMatching hL)
  obtain ⟨f, hf, hf'⟩ := h.exists_isExactPath
  have hL'' := areExactIsotopic_of_isMatching hL'
  rw [hδ 1 h1] at hL''
  exact (((areExactIsotopic_of_isMatching hL).symm hY).trans hY
    (AreExactIsotopic.trans hY ⟨f, hf.congr fun r hr => congrArg _ (hδ r hr), hf' 1 h1⟩
      hL'')).areHamiltonianIsotopic hY

end IsMatchingFamily

end FurtherTheory.SymplecticKhovanov
