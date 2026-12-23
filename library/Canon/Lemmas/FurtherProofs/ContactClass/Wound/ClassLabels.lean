/-
Generators of the wound family in one Spin^c class.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabelPointSum
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Labels

/-!
# Labels of the classes of the wound family

Two generators of the lower circles and the wound family that are joined by a class of Whitney discs
have one label.  So over a generator of the cores there are at most two generators of a given class:
that on the falling and that on the returning longitude after as many full turns as the label asks.

## Main results

* `FurtherProofs.ContactClass.pointSum_eq_of_whitneyClass`: joined generators have one label.
* `FurtherProofs.ContactClass.exists_turns_of_whitneyClass`: the generators of one class.
-/

open Set Function HeegaardFloer Manifold3
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {Hb : Fin d → ℝ → ℝ} {M : Fin d → ℝ × ℝ → ℝ} {n : ℕ} {Hw : Fin d → ℝ → ℝ}

/-- **Joined generators have one label.** -/
theorem pointSum_eq_of_whitneyClass (hHw : F.IsWoundLifts n M Hw)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)))
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)))
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x y) :
    pointSum (F.wound (bumpShift n)) Hw y = pointSum (F.wound (bumpShift n)) Hw x := by
  have hw := F.isCurveFamily_wound (isShift_bumpShift n)
  have hn : ∀ j θ, Hw j (θ + 2 * π) = Hw j θ + (0 : ℤ) * (2 * π) := fun j θ => by
    simp [hHw.periodic j θ]
  have hcut : (fun j => cutLift (Hw j) 0 0) = Hw := funext₂ fun j θ => by simp [cutLift]
  obtain ⟨k, hk, hk'⟩ := exists_pointSum_eq_surgeryLabel (N := 0) (n := fun _ => 0) hw
    F.map_lower hHw.isLift hn (fun _ => by simp) (fun _ => 0) hx
  obtain ⟨l, hl, hl'⟩ := exists_pointSum_eq_surgeryLabel (N := 0) (n := fun _ => 0) hw
    F.map_lower hHw.isLift hn (fun _ => by simp) (fun _ => 0) hy
  have h := surgeryLabel_eq_of_whitneyClass (N := 0) F.isCurveFamily_lower hw F.map_lower
    hHw.isLift hn (fun _ => by simp) φ
  rw [hk', hl'] at h
  rw [hcut] at hk hl
  rw [hk, hl, show l = k by exact_mod_cast h]

/-- **The generators of one class**: over a generator `σ` of the cores they have as many full turns
as the label asks, and the others lie off the band of the meridian. -/
theorem exists_turns_of_whitneyClass (hM : F.IsBandLifts Hb M) (hHw : F.IsWoundLifts n M Hw)
    {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)))
    (hy : y ∈ torus (range ∘ F.lower) ∩ torus (range ∘ F.wound (bumpShift n)))
    (φ : WhitneyClass (torus (range ∘ F.lower)) (torus (range ∘ F.wound (bumpShift n))) x y)
    {l : ℤ} (hl : pointSum (F.wound (bumpShift n)) Hw x = l * (2 * π)) :
    ∃ τ, SymmetricProductSpace.mk (fun j => F.wound (bumpShift n) j (τ j)) = y ∧
      (IsCrossingTuple (range ∘ F.lower) F.longFamily τ ∨
        ∃ σ k, IsCrossingTuple (range ∘ F.lower) F.core σ ∧ k < n ∧
          k = baseTurns F.s₀ F.μ Hb σ - l ∧ (τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k)) := by
  have hmk := mk_torusParam hy.2
  refine ⟨torusParam (F.wound (bumpShift n)) y, hmk, ?_⟩
  rcases F.isCrossingTuple_wound_iff.1 (mk_mem_torus_iff.1 (hmk.symm ▸ hy.1)) with
    ⟨σ, k, hσ, hk, h⟩ | h
  · refine Or.inr ⟨σ, k, hσ, hk, ?_, h⟩
    obtain ⟨t, ht, hkt, hτ⟩ : ∃ t : ℝ, |t| < 1 ∧ bumpTurns n t = F.turnsAt (σ F.μ) k ∧
        torusParam (F.wound (bumpShift n)) y = update σ F.μ (Circle.exp t) := by
      obtain ⟨p, hp⟩ := hσ
      rcases h with h | h
      · obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
        exact ⟨_, abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, h1.2.trans_le (by norm_num)⟩, h2, h⟩
      · obtain ⟨h1, h2⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
        exact ⟨_, abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, h1.2.trans_le (by norm_num)⟩, h2, h⟩
    have h1 := hHw.pointSum_eq hM hσ ht hkt
    rw [← hτ, hmk, pointSum_eq_of_whitneyClass hHw hx hy φ, hl] at h1
    have h2 : l = baseTurns F.s₀ F.μ Hb σ - k := by
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' h1
    omega
  · exact Or.inl h

end FurtherProofs.ContactClass

end
