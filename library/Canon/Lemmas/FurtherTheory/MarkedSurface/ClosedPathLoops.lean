/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.BoundaryPush
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture

/-!
# The loops along closed paths of triangles

A closed path of triangles is run through by a loop. If all marked points lie on the boundary, as
in a surface without punctures, the loops that are homotopic to one along a closed path are exactly
those that do not contract in the surface.

## Main results

* `FurtherTheory.exists_followsLoop`: the loop along a closed path.
* `FurtherTheory.not_nullhomotopic_iff_exists_followsLoop`,
  `FurtherTheory.isClosed_iff_exists_followsLoop`: the loops along closed paths.
-/

open Set MarkedSurface
open scoped Manifold

noncomputable section

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}
  {R : Realisation o T}

/-- **A loop along a closed path of triangles.** -/
theorem exists_followsLoop {d : ℕ} {c : CrossingPath R.triangulation.side d} (hc : c.IsClosed) :
    ∃ ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}), c.FollowsLoop ζ := by
  obtain ⟨γ, t, h, hp, h01, hh, hpos, hoff⟩ := c.exists_passesThrough_closed hc.1 hc.2.1
  have hfr : ∀ s : ℝ, Int.fract s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  let ζ : Circle → {x : S // x ∉ (↑M : Set S)} := fun z =>
    ⟨γ (Int.fract (Complex.arg (z : ℂ) / (2 * Real.pi))), hoff _ (hfr _)⟩
  have hval : ∀ s : ℝ, (ζ (Circle.exp (2 * Real.pi * s))).1 = γ (Int.fract s) := fun s => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * s)))
    refine congrArg γ ?_
    rw [hk, show (2 * Real.pi * s + k * (2 * Real.pi)) / (2 * Real.pi) = s + k by field_simp,
      Int.fract_add_intCast]
  have heq : EqOn (fun s => (ζ (Circle.exp (2 * Real.pi * s))).1) γ (Icc 0 1) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact (hval 1).trans (by rw [Int.fract_one, h01])
    · exact (hval s).trans (by rw [Int.fract_eq_self.2 ⟨hs.1, hlt⟩])
  have hζ : Continuous ζ := by
    refine Continuous.subtype_mk ?_ _
    have hq : Topology.IsQuotientMap fun s : ℝ => Circle.exp (2 * Real.pi * s) :=
      Circle.isAddQuotientCoveringMap_exp.toIsQuotientMap.comp
        (Homeomorph.mulLeft₀ _ Real.two_pi_pos.ne').isQuotientMap
    rw [hq.continuous_iff]
    exact (hp.1.comp_fract'' h01).congr fun s => (hval s).symm
  obtain ⟨hγ, ht, ht0, htl, hhc, hin, hside⟩ := hp
  refine ⟨⟨ζ, hζ⟩, CrossingPath.followsLoop_of_passesThrough (h := h) hc
    ⟨hγ.congr heq, ht, ht0, htl, hhc, fun j s hs => ?_, hside⟩ hh hpos⟩
  obtain ⟨hx, hp, e⟩ := hin j s hs
  exact ⟨hx, hp, e.trans (heq ⟨ht0.symm.le.trans ((ht.monotone (Fin.zero_le _)).trans hs.1.le),
    (hs.2.le.trans (ht.monotone (Fin.le_last _))).trans htl.le⟩).symm⟩

variable [ConnectedSpace S]

/-- **The loops along closed paths** are, up to homotopy, those that do not contract in a surface
without punctures. -/
theorem not_nullhomotopic_iff_exists_followsLoop (R : Realisation o T)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})) :
    ¬ (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ ζ).Nullhomotopic ↔
      ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d)
        (η : C(Circle, {x : S // x ∉ (↑M : Set S)})), ζ.Homotopic η ∧ c.FollowsLoop η := by
  refine ⟨fun h => R.exists_followsLoop_of_not_nullhomotopic fun h' => h (h'.comp_right _), ?_⟩
  rintro ⟨d, c, η, hη, hc⟩ h
  obtain ⟨x, hx⟩ := nullhomotopic_of_boundary hbd h
  exact hc.not_nullhomotopic ⟨x, hη.symm.trans hx⟩

/-- **The closed paths are those of the loops that do not contract**, in a surface without
punctures. -/
theorem isClosed_iff_exists_followsLoop (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {d : ℕ}
    (c : CrossingPath R.triangulation.side d) :
    c.IsClosed ↔ ∃ ζ : C(Circle, {x : S // x ∉ (↑M : Set S)}),
      ¬ (ContinuousMap.comp ⟨Subtype.val, continuous_subtype_val⟩ ζ).Nullhomotopic ∧
        c.FollowsLoop ζ := by
  refine ⟨fun hc => ?_, fun ⟨_, _, h⟩ => h.1⟩
  obtain ⟨ζ, hζ⟩ := exists_followsLoop hc
  exact ⟨ζ, (not_nullhomotopic_iff_exists_followsLoop R hbd ζ).2 ⟨d, c, ζ, .refl ζ, hζ⟩, hζ⟩

/-- **A closed path that always turns the same way runs round a puncture.** -/
theorem exists_isPuncture_of_turns {d : ℕ} {c : CrossingPath R.triangulation.side d}
    (hc : c.IsClosed) {e : Fin 3} (he : ∀ j j' : Fin d,
      (j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0) → c.exit j' = c.entry j + e) :
    ∃ m, IsPuncture (𝓡∂ 2) M m := by
  obtain ⟨ζ, hζ⟩ := exists_followsLoop hc
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, -, hπ, hL, -, -⟩ := R.exists_lift_arcsAt
  obtain ⟨g, cl, ⟨K, hK, hKp, hKg⟩, hcl, hlink, hg⟩ :=
    hζ.exists_isLoopDeck (ContinuousMap.Homotopic.refl ζ) hπ hL
  have := L.isFareyAction
  have := L.isQuotientCoveringMap.toContinuousConstSMul
  have hg1 : g ≠ 1 := by
    rintro rfl
    exact hζ.not_nullhomotopic (Circle.nullhomotopic_of_lift
      L.isQuotientCoveringMap.isCoveringMap.continuous
      (fun a e => L.isQuotientCoveringMap.map_smul a) (g := (1 : G)) (fun e => one_smul G e) hK
      (by simpa using hKg 0) ζ fun t _ => hKp t)
  have hd := hc.1
  -- the corner around which the path turns
  have h0 : e ≠ 0 := by
    rintro rfl
    refine hc.2.2 ⟨d - 1, by omega⟩ ⟨0, hd⟩ (show d - 1 + 1 = d by omega) rfl ?_
    rw [he ⟨d - 1, by omega⟩ ⟨0, hd⟩ (Or.inr ⟨show d - 1 + 1 = d by omega, rfl⟩), add_zero]
  have key : ∃ u : Fin 3, ∀ (i : ℕ) (hi : i < d) (j : Fin d),
      i + 1 = j ∨ (i + 1 = d ∧ (j : ℕ) = 0) →
        cl (i + 1) (c.exit j + u) = cl i (c.exit ⟨i, hi⟩ + u) := by
    rcases (show ∀ e : Fin 3, e ≠ 0 → e = 1 ∨ e = 2 by decide) e h0 with rfl | rfl
    · refine ⟨0, fun i hi j hj => ?_⟩
      rw [he ⟨i, hi⟩ j hj, add_zero, add_zero, (hlink i hi).2]
    · refine ⟨1, fun i hi j hj => ?_⟩
      rw [he ⟨i, hi⟩ j hj, add_assoc, show (2 : Fin 3) + 1 = 0 from rfl, add_zero, (hlink i hi).1]
  obtain ⟨u, key⟩ := key
  have hfix : ∀ (i : ℕ) (hi : i < d), cl i (c.exit ⟨i, hi⟩ + u) = cl 0 (c.exit ⟨0, hd⟩ + u) := by
    intro i
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (key i (by omega) ⟨i + 1, hi⟩ (Or.inl rfl)).trans (ih (by omega))
  refine ⟨_, (isPuncture_cuspPoint_iff L (cl 0 (c.exit ⟨0, hd⟩ + u))).2 ⟨g, hg1, ?_⟩⟩
  have h := key (d - 1) (by omega) ⟨0, hd⟩ (Or.inr ⟨by omega, rfl⟩)
  rwa [hfix, show d - 1 + 1 = d by omega, hg] at h

end FurtherTheory

end
