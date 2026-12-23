/-
Lemmas only: surfaces of the two twisted closures give a straight pair of sheets.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.SheetTurns
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.StraightSheet
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.GeneralPosition

/-!
# A straight pair of sheets from two twisted closures

Surfaces of the closure with `N` full twists and the axis, and of the closure with `-N` full
twists and the axis run backwards, are carried to one exterior in the solid torus.  The tubes of
the strands are turned so that both are straight there, with the same degree `N n + 1` in the
height; a small turn makes them cross.

## Main results

* `FloerLinks.GrigsbyNi.exists_straightPair`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
  Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

variable {n : ℕ}

/-- **The straight pair of sheets of two twisted closures.** -/
theorem exists_straightPair (E : StrandFamily n) (N : ℕ) {a b : ℕ}
    (hpos : ∀ L : Link (𝓡 3) SphereThree (numCycles E.next + 1), IsTwistedClosure E N false L →
      ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) a)
    (hneg : ∀ L : Link (𝓡 3) SphereThree (numCycles E.next + 1), IsTwistedClosure E (-N) true L →
      ∃ (T : Tube L) (P : Piece SphereThree) (φ : SphereThree → ℂ),
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          Detection.IsLinkExterior L T.circleTube P φ ∧ EulerBound (sheet P.height φ) b) :
    ∃ (U : TopologicalSpace.Opens SphereThree) (X : LiftedExterior U n) (φ ψ : U → ℂ),
      X.next = E.next ∧ (∀ i s, X.tube i (s, 0) = E.curve 0 i s) ∧
      X.IsStraightPair φ ψ (N * n + 1) 1 ∧
      EulerBound (sheet X.side φ) a ∧ EulerBound (sheet X.side ψ) b := by
  classical
  obtain ⟨ρ, τ, A, s, hA, hs, L₀, T₀, P, hτ, hAρ, hR, hL₀, hT₀, hT₀s, hPside, hPh, hPfar⟩ :=
    exists_baseTubes E
  obtain ⟨φ, c, hφs, hφn, hφj, hφw, hφr, hφm⟩ :=
    exists_coverSheet hτ hA hs hAρ hL₀ T₀ hT₀ hT₀s N false hpos
  obtain ⟨ψ, c', hψs, hψn, hψj, hψw, hψr, hψm⟩ :=
    exists_coverSheet hτ hA hs hAρ hL₀ T₀ hT₀ hT₀s (-N) true hneg
  simp only [cond_false, cond_true, zpow_one] at hφj hψj hφw hψw
  set k := N * n + 1
  have hφw' : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → φ (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (((k : ℤ) : ℝ) * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (n : ℤ) :=
    fun z t h => (hφw z t h).trans (by simp [k])
  have hψw' : ∀ (z : ℂ) (t : ℝ), √(1 + 4 * s) < 2 * A * ‖z‖ → ψ (torusProj 0 (z, t)) =
      (Circle.exp (2 * π * (((k : ℤ) : ℝ) * t)) : ℂ) * (z / (‖z‖ : ℂ)) ^ (-(n : ℤ)) :=
    fun z t h => (hψw z t h).trans (by simp [k])
  have hturn := add_turns_eq hτ hA hs hL₀ T₀ hT₀ hT₀s hφs.continuousOn hψs.continuousOn hφn hψn
    hφj hψj hφw' hψw'
  -- the exterior, with tubes turned so that both maps are straight
  set d : Fin (numCycles E.next) → ℤ :=
    fun j => (k : ℤ) * Function.minimalPeriod E.next (cycleMin E.next j) - c j
  obtain ⟨tube, htube⟩ := exists_isStrandTube hτ d
  obtain ⟨X, rfl, hXn, hXR, hXs, hXp⟩ :=
    exists_liftedExterior hτ hA hs hAρ hR hL₀ T₀ hT₀ hT₀s hPside hPh hPfar htube
  obtain ⟨h₁, hS₁, hm₁⟩ := straight_of_linear hτ hA hs hAρ T₀ hT₀ hT₀s hPside hPh hPfar X htube
    hXR hXs hXp hφs hφn (ε := 1) (k := k) one_ne_zero (Nat.succ_ne_zero _)
    (fun j θ w h h' => by rw [zpow_one]; exact hφj j θ w h h')
    (fun z t h => by rw [one_mul]; exact hφw' z t h) (fun j => by simp only [d]; ring) hφr hφm
  obtain ⟨h₂, hS₂, hm₂⟩ := straight_of_linear hτ hA hs hAρ T₀ hT₀ hT₀s hPside hPh hPfar X htube
    hXR hXs hXp hψs hψn (ε := -1) (k := k) (by norm_num) (Nat.succ_ne_zero _) hψj
    (fun z t h => by rw [neg_one_mul]; exact hψw' z t h)
    (fun j => by simp only [d]; linarith [hturn j]) hψr hψm
  have : LocallyCompactSpace L₀.complement := (L₀.complement).isOpen.locallyCompactSpace
  have : SigmaCompactSpace L₀.complement :=
    sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨w, -, hcross, ⟨e⟩⟩ := hS₁.exists_isCrossing hS₂ one_pos
  refine ⟨L₀.complement, X, fun x => φ (x : SphereThree),
    turn (fun x => ψ (x : SphereThree)) fun _ => w, hXn, fun i r => htube.core hτ i r,
    ⟨Nat.succ_pos _, .inl rfl, hcross, h₁, ?_⟩, hm₁, hm₂.of_homeomorph hS₂.isCompact_sheet e⟩
  obtain ⟨⟨δ, hδ, ht⟩, δ', hδ', α, hw⟩ := h₂
  refine ⟨⟨δ, hδ, fun i => ?_⟩, δ', hδ', α + w, fun z t hz => ?_⟩
  · obtain ⟨β, hβ⟩ := ht i
    refine ⟨β + w, fun r v hv => ?_⟩
    rw [turn_apply_const, hβ r v hv, ← add_assoc, mul_add (2 * π) _ w, Circle.exp_add,
      Circle.coe_mul]
    ring
  · rw [turn_apply_const, hw z t hz, ← add_assoc, mul_add (2 * π) _ w, Circle.exp_add,
      Circle.coe_mul]
    ring

end FloerLinks.GrigsbyNi

end
