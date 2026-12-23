import Canon.Braid.PlaneBraid
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Homotopy

/-!
# Tracks run one after the other are stacked braids

Tracks of the points `1, …, n` of the plane that bring every point back are the strands of a
geometric pure braid.  Running two such tracks one after the other stacks the braids.

## Main definitions

* `Published3.Links.TrackStack.ofTracks`: the geometric braid of tracks.

## Main results

* `Published3.Links.TrackStack.ofTracks_concat`: tracks that change over at the time `1 / 2`.
* `Published3.Links.TrackStack.homotopic_ofTracks_concat`: tracks that change over at any time.
-/

open Set Braid
open Canon.PlaneMotion (IsTracks)

noncomputable section

namespace Published3.Links.TrackStack

variable {n : ℕ} {C : Set ℂ} {γ δ : ℂ → ℝ → ℂ}

/-- Tracks of the points `1, …, n` are strands. -/
theorem isStrandFamily (h : IsTracks C (braidEnds n) γ) :
    IsStrandFamily fun (k : Fin n) (t : unitInterval) => γ ((k : ℕ) + 1) t where
  continuous k := (h.contDiff _ ⟨k, rfl⟩).continuous.comp continuous_subtype_val
  injective t k l hkl := Fin.ext (Nat.cast_injective (R := ℂ)
    (add_right_cancel (h.injective _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ t hkl)))
  range_zero := congrArg range (funext fun k => h.ends _ ⟨k, rfl⟩ _ (by simp))
  range_one := congrArg range (funext fun k => h.ends _ ⟨k, rfl⟩ _ (by simp))

/-- The geometric braid whose strands are tracks of the points `1, …, n`. -/
def ofTracks (h : IsTracks C (braidEnds n) γ) : PlaneBraid n := .ofStrands (isStrandFamily h)

/-- **Stacking.** Tracks run one after the other, with the change at the time `1 / 2`, trace the
two braids stacked. -/
theorem ofTracks_concat (hγ : IsTracks C (braidEnds n) γ) (hδ : IsTracks C (braidEnds n) δ)
    (ha : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ofTracks (hγ.concat hδ ha) = (ofTracks hγ).stack (ofTracks hδ) := by
  refine PlaneBraid.ext (Set.ext fun ⟨z, t⟩ => ?_)
  show (∃ k : Fin n, Canon.PlaneMotion.concat (1 / 2) γ δ ((k : ℕ) + 1) t = z) ↔
    if (t : ℝ) ≤ 1 / 2 then ∃ k : Fin n, γ ((k : ℕ) + 1) (PlaneBraid.firstHalf t) = z
      else ∃ k : Fin n, δ ((k : ℕ) + 1) (PlaneBraid.secondHalf t) = z
  split_ifs with ht
  · refine exists_congr fun k => ?_
    rw [hδ.concat_of_le ha ⟨k, rfl⟩ ht, PlaneBraid.firstHalf,
      projIcc_of_mem _ (⟨by linarith [t.2.1], by linarith⟩ : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1)]
    rw [show (t : ℝ) / (1 / 2) = 2 * t by ring]
  · refine exists_congr fun k => ?_
    rw [hγ.concat_of_ge ha ⟨k, rfl⟩ (not_le.1 ht).le, PlaneBraid.secondHalf, projIcc_of_mem _
      (⟨by linarith, by linarith [t.2.2]⟩ : 2 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1)]
    rw [show ((t : ℝ) - 1 / 2) / (1 - 1 / 2) = 2 * t - 1 by ring]

/-- Homotopic tracks trace homotopic braids. -/
theorem homotopic_ofTracks (h : Canon.PlaneMotion.Homotopic C (braidEnds n) γ δ) :
    (ofTracks h.left).Homotopic (ofTracks h.right) := by
  have step : ∀ {γ δ : ℂ → ℝ → ℂ} (h : Canon.PlaneMotion.IsHomotopyStep C (braidEnds n) γ δ),
      (ofTracks h.left).Homotopic (ofTracks h.right) := by
    rintro γ δ ⟨Γ, hsm, hΓ, h₀, h₁⟩
    refine ⟨fun k p => Γ p.1 ((k : ℕ) + 1) p.2, fun k => ?_, fun s => isStrandFamily (hΓ s), ?_, ?_⟩
    · exact (hsm _ ⟨k, rfl⟩).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))
    · exact congrArg strandGraph (funext fun k => funext fun t => congrFun (h₀ _ ⟨k, rfl⟩) t)
    · exact congrArg strandGraph (funext fun k => funext fun t => congrFun (h₁ _ ⟨k, rfl⟩) t)
  induction h with
  | single h => exact step h
  | tail h h' ih => exact ih.trans (step h')

/-- **Stacking.** Tracks run one after the other, with the change at any time, trace a braid that
can be deformed into the two braids stacked. -/
theorem homotopic_ofTracks_concat (hγ : IsTracks C (braidEnds n) γ)
    (hδ : IsTracks C (braidEnds n) δ) {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    (ofTracks (hγ.concat hδ ha)).Homotopic ((ofTracks hγ).stack (ofTracks hδ)) := by
  have hb : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  rw [← ofTracks_concat hγ hδ hb]
  exact homotopic_ofTracks (hγ.homotopic_concat_concat hδ ha hb)

end Published3.Links.TrackStack
