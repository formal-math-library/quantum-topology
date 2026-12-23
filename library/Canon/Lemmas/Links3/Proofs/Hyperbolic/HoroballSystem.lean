import Canon.Hyperbolic.CompactCore
import Canon.Lemmas.Hyperbolic.ClosedHoroballs
import Canon.Lemmas.Hyperbolic.SiteCells.CuspSites
import Canon.Lemmas.Hyperbolic.SiteCells.Horoballs

/-!
# The horoballs at the ideal points of a symmetric system of sites

The null vectors of the cusps of a complete hyperbolic structure form a symmetric system of sites,
and `Hyperbolic.SiteCells.Sites.Action.ballSystem` puts a ball at each of them.  In the coordinates
of the cusps these balls are the translates of the open horoballs of one height, and the horoballs
of every greater height are an official horoball system.

## Main results

* `Published3.Links.HoroballSystem.mem_ball_iff`: the balls are horoballs.
* `Published3.Links.HoroballSystem.ball_eq_iUnion`: they are filled by official horoball systems.
-/

open Hyperbolic Hyperbolic.CompleteStructure Hyperbolic.SiteCells Matrix.SpecialLinearGroup
open scoped MatrixGroups

namespace Published3.Links.HoroballSystem

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  (hΓ : S.Γ ≤ orientationPreserving) {k : ℕ} {B : S.CuspBasis k} {g : Fin k → SL(2, ℂ)}
  {a b : Fin k → ℂ} (hk : 0 < k) (h : S.IsCuspCoordinates B.meridian B.longitude g a b)

/-- The ball at the translate by `γ` of the cusp `i`, as a set of points of the upper half-space. -/
def ball (γ : S.Γ) (i : Fin k) : Set UpperHalfSpace :=
  {p | (⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩ :
      (cuspSiteAction (hΓ := hΓ) hk h).Point) ∈
    (cuspSiteAction (hΓ := hΓ) hk h).ballSystem.ball
      ⟨Orbit.of γ i, quad_site_cuspSites h hk (Orbit.of γ i)⟩}

/-- The balls are the translates of the open horoballs of one height. -/
theorem mem_ball_iff (γ : S.Γ) (i : Fin k) (q : UpperHalfSpace) :
    (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q) ∈ ball hΓ hk h γ i ↔
      (cuspSiteAction (hΓ := hΓ) hk h).height⁻¹ < q.t := by
  change polar (S.linearAction hΓ γ (horoballVector (g i))) (ofPoint _) < _ ↔ _
  rw [S.polar_linearAction_ofPoint hΓ γ, polar_horoballVector, one_div,
    inv_lt_comm₀ q.t_pos (Sites.Action.height_pos _)]

/-- The horoballs of one greater height are an official horoball system. -/
theorem isHoroballSystem {c : ℝ} (hc : 0 < c)
    (hlt : (cuspSiteAction (hΓ := hΓ) hk h).height⁻¹ < c) :
    B.IsHoroballSystem fun i => g i * dilationMatrix c hc := by
  obtain ⟨K, hK, hcov⟩ := h.exists_cover
  refine ⟨fun i => ⟨a i / c, b i / c, linearIndependent_pair_div (h.linearIndependent i) hc.ne',
    apply_mul_dilationMatrix_smul (h.shift_meridian i) _ _,
    apply_mul_dilationMatrix_smul (h.shift_longitude i) _ _⟩, fun i j γ hγ => ?_,
    S.exists_isCompact_forall_exists_mem_mul_dilationMatrix h.linearIndependent h.shift_meridian
      h.shift_longitude hK hcov (fun _ => c) fun _ => hc⟩
  rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, hpq⟩
  have hmem : ∀ {r : UpperHalfSpace}, 1 ≤ r.t →
      (cuspSiteAction (hΓ := hΓ) hk h).height⁻¹ < (dilationMatrix c hc • r).t := fun {r} hr => by
    rw [dilationMatrix_smul_t]
    exact hlt.trans_le (le_mul_of_one_le_right hc.le hr)
  have h₁ := (mem_ball_iff hΓ hk h ⟨γ, hγ⟩ i _).2 (hmem hp)
  have h₂ := (mem_ball_iff hΓ hk h 1 j _).2 (hmem hq)
  have e : g j • dilationMatrix c hc • q = γ (g i • dilationMatrix c hc • p) := by
    simpa only [mul_smul] using hpq
  change g j • dilationMatrix c hc • q ∈ ball hΓ hk h 1 j at h₂
  rw [e] at h₂
  have hv : S.linearAction hΓ ⟨γ, hγ⟩ (horoballVector (g i)) = horoballVector (g j) := by
    have := congrArg (fun v => v.1.vec) ((cuspSiteAction hk h).ballSystem.eq_of_mem h₁ h₂)
    exact this.trans (DFunLike.congr_fun (map_one (S.linearAction hΓ)) (horoballVector (g j)))
  let r : UpperHalfSpace := g i • UpperHalfSpace.mk 0 2 two_pos
  have hr : r ∈ horoball (g i) := ⟨_, show (1 : ℝ) < 2 from one_lt_two, rfl⟩
  refine h.eq_of_nonempty i j γ hγ ⟨γ r, ⟨r, hr, rfl⟩, ?_⟩
  rw [← polar_horoballVector_lt_iff, ← hv]
  exact (S.polar_linearAction_ofPoint hΓ ⟨γ, hγ⟩ _ r).trans_lt
    ((polar_horoballVector_lt_iff (g i) r).2 hr)

/-- **The horoballs.**  The horoballs of one height at the cusps are an official horoball system for
every height above the inverse of that of the ball system.  The ball at a translate of a cusp is the
union of the translates of these horoballs. -/
theorem ball_eq_iUnion :
    (∀ c (hc : 0 < c), (cuspSiteAction (hΓ := hΓ) hk h).height⁻¹ < c →
      B.IsHoroballSystem fun i => g i * dilationMatrix c hc) ∧
    ∀ (γ : S.Γ) (i : Fin k), {p | (⟨ofPoint p, ofPoint_mem_future p, quad_ofPoint p⟩ :
        (cuspSiteAction (hΓ := hΓ) hk h).Point) ∈ (cuspSiteAction (hΓ := hΓ) hk h).ballSystem.ball
          ⟨Orbit.of γ i, quad_site_cuspSites h hk (Orbit.of γ i)⟩} =
      ⋃ (c : ℝ) (hc : 0 < c) (_ : (cuspSiteAction (hΓ := hΓ) hk h).height⁻¹ < c),
        (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) '' horoball (g i * dilationMatrix c hc) := by
  refine ⟨fun c hc => isHoroballSystem hΓ hk h hc, fun γ i => Set.ext fun p => ?_⟩
  obtain ⟨q, rfl⟩ : ∃ q, (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g i • q) = p :=
    ⟨(g i)⁻¹ • (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).symm p, by simp⟩
  refine (mem_ball_iff hΓ hk h γ i q).trans ?_
  simp only [Set.mem_iUnion, horoball_mul_dilationMatrix]
  constructor
  · intro hq
    obtain ⟨c, hc, hcq⟩ := exists_between hq
    exact ⟨c, (inv_pos.2 (Sites.Action.height_pos _)).trans hc, hc, _, ⟨q, hcq, rfl⟩, rfl⟩
  · rintro ⟨c, hc, hlt, _, ⟨q', hq', rfl⟩, e⟩
    have : q' = q := smul_left_cancel (g i) ((γ : UpperHalfSpace ≃ᵢ UpperHalfSpace).injective e)
    exact hlt.trans (this ▸ hq')

end Published3.Links.HoroballSystem
