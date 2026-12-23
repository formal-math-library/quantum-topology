/-
Winding functions whose values at the critical points are the flows between them.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.SliceClock
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Winding.Function

/-!
# Winding functions which give the flow

The values of a winding function at one critical point of each class may be prescribed.  So there is
one which grows from each critical point to another by the flow between them.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_isWinding_eq_add_flow`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **The flow as a difference of values.** -/
theorem IsRegular.exists_isWinding_eq_add_flow (hD : D.IsRegular) :
    ∃ f, D.IsWinding f ∧ ∀ {x y : MonopoleFloer.Field D.Slice},
      D.IsGenerator x → D.IsGenerator y → f y = f x + D.flow x y := by
  have := hD.finite_criticalClass
  have := Fintype.ofFinite D.CriticalClass
  classical
  obtain ⟨f, hf⟩ := D.exists_isWinding
  rcases isEmpty_or_nonempty D.CriticalClass with h0 | ⟨⟨s₀⟩⟩
  · exact ⟨f, hf, fun hx _ => isEmptyElim hx.exists_isRepresentedBy.choose⟩
  choose y hys using fun s : D.CriticalClass => s.exists_isRepresentedBy
  have hy (s : D.CriticalClass) := (hys s).isMonopole
  choose c hc hcs using fun s : D.CriticalClass => exists_isClock s
  let F (v : D.CriticalClass → ℝ) : ℝ := ∑ s, (D.flow (y s₀) (y s) - f (y s)) * (1 - v s)
  have hF : ContDiff ℝ 2 F := by fun_prop
  have h1 {x : MonopoleFloer.Field D.Slice} (hx : D.IsGenerator x) :
      (f + fun x => F fun s => c s x) x = D.flow (y s₀) x := by
    obtain ⟨s, hs⟩ := hx.exists_isRepresentedBy
    obtain ⟨g, hg, rfl⟩ := (hys s).iff.1 hs
    have h2 (s') : c s' (gaugeField D.isLocalFrameOn D.field g (y s)) =
        if s' = s then 0 else 1 := by
      obtain ⟨δ, hδ, h2⟩ := hcs s'
      have h3 : D.IsNear δ (gaugeField D.isLocalFrameOn D.field g (y s)) s :=
        ⟨_, hs, fun _ => 1, ⟨contMDiff_const, fun _ => norm_one⟩, by
          rw [gaugeField_one, sub_self, fieldNorm_zero_field D.isLocalFrameOn]
          exact hδ.le⟩
      split_ifs with h
      · exact (h2 _ hx.smooth).1 (h ▸ h3)
      · exact (h2 _ hx.smooth).2 s (Ne.symm h) h3
    have h3 : F (fun s' => c s' (gaugeField D.isLocalFrameOn D.field g (y s))) =
        D.flow (y s₀) (y s) - f (y s) := by
      simp only [F, h2]
      rw [Finset.sum_eq_single s (fun s' _ h => by simp [h]) fun h => (h (Finset.mem_univ s)).elim]
      simp
    rw [Pi.add_apply, h3, hf.apply_gaugeField (hy s).smooth hg,
      ← D.flow_add (hy s₀).smooth (hy s).smooth hx.smooth]
    push_cast
    ring
  refine ⟨_, hf.add (.comp hc hF), fun {x x'} hx hx' => ?_⟩
  rw [h1 hx, h1 hx', ← D.flow_add (hy s₀).smooth hx.smooth hx'.smooth, Int.cast_add]

end FurtherProofs.MonopoleKnot.SliceDatum
