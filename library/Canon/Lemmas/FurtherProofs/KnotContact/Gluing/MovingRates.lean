/-
One rate of convergence along converging knots, points and structures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.MovingData
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ControlledRates

/-!
# Rates along converging data

When knots, points and structures converge, so that chords have a nondegenerate limit, the curves
tend to the cylinders over these chords with one exponent.

## Main result

* `KnotContact.Gluing.exists_eventually_isRate`
-/

open Filter Set Topology Metric

noncomputable section

namespace KnotContact.Gluing

open Compactness

variable {K : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p : ℕ → Space} {p₀ : Space} {R' : ℝ}
  {J : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}

/-- The cones over converging knots and points are Lagrangian. -/
theorem eventually_isLagrangianCone (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : ∀ s, K₀ 0 s ≠ p₀) :
    ∀ᶠ n in atTop, IsLagrangianCone (conormalCone (K n) ∪ fibreCone (p n)) := by
  obtain ⟨r, hr, h⟩ := hK.exists_lt_norm_sub hp₀
  filter_upwards [h, hp.eventually (ball_mem_nhds p₀ hr)] with n h hpr
  refine isLagrangianCone_union fun s hs => (h s).not_gt ?_
  rwa [hs, ← dist_eq_norm]

/-- **One exponent along converging data.** -/
theorem exists_eventually_isRate (hK : KnotTendsto K K₀) (hp : Tendsto p atTop (𝓝 p₀))
    (hp₀ : ∀ s, K₀ 0 s ≠ p₀) (hJ : ∀ n, IsCylindrical (J n)) (hJ₀ : IsCylindrical J₀)
    (hlim : StructureTendsto R' J J₀) {c₀ : LinkChord K₀ p₀} (hc₀ : c₀.IsNondegenerate)
    {c : ∀ n, LinkChord (K n) (p n)} (hstart : Tendsto (fun n => (c n).start) atTop (𝓝 c₀.start))
    (hlength : Tendsto (fun n => (c n).length) atTop (𝓝 c₀.length)) (R : ℝ) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ T ∈ cylindricalTargets (J n),
      IsRate T (conormalCone (K n) ∪ fibreCone (p n)) R
        (fun z => (c n).cylinder false (halfLog z)) δ := by
  have hL := eventually_isLagrangianCone hK hp hp₀
  obtain ⟨C, ε, -, hε, hcε⟩ := exists_eventually_isControlled hL
    (Chord.isNondegenerate_of_linkChord (c := Chord.ofLinkChord c₀) hp₀ rfl rfl hc₀)
    (c := fun n => Chord.ofLinkChord (c n)) hstart hlength
    (coneTendsto_union hK hp hp₀ (Chord.ofLinkChord c₀).start_mem
      (fun n => (Chord.ofLinkChord (c n)).start_mem) hstart)
    (coneTendsto_union hK hp hp₀ (Chord.ofLinkChord c₀).finish_mem
      (fun n => (Chord.ofLinkChord (c n)).finish_mem) (Chord.tendsto_finish hstart hlength))
  obtain ⟨a, ha, hJa⟩ := exists_eventually_isContactBound hJ hJ₀ hlim R
  obtain ⟨δ, hδ, h⟩ := exists_isRate_of_isControlled (C := C) (R := R) hε ha
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hL, hcε, hJa] with n hL hc hJa T hT
  exact h (J n) _ (hJ n) hJa hL (Chord.ofLinkChord (c n), false) hc T hT

end KnotContact.Gluing

end
