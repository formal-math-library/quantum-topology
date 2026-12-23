/-
The level surfaces of ribbon graphs over a surface, in the proofs and officially.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Canon.Published2.SurfaceLevel

/-!
# Level surfaces of a ribbon graph over a surface

A regular level of a ribbon graph over a surface, as the proofs use it, is a regular level of its
figure in the sense of `Published2.SurfaceLevel.IsRegularLevel`.  At a straight level the proofs
take a certain boundary, `RibbonGraphB.SurfaceDiagram.levelBoundary`.  The surface meets the ribbon
graph in that boundary in the sense of `Published2.SurfaceLevel.IsLevelBoundary`, and in no other
one, up to positive multiples of the framing vectors.

## Main results

* `Published2.Links.SurfaceLevel.isRegularLevel_iff`
* `Published2.Links.SurfaceLevel.isLevelBoundary_levelBoundary`
* `Published2.Links.SurfaceLevel.isLevelBoundary_iff`
-/

open CategoryTheory Set TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe v u

namespace Published2.Links.SurfaceLevel

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {S : SurfaceDiagram U A B} {t : ℝ}

/-- **Regular levels agree**: a height is a regular level of a ribbon graph over a surface exactly
when it is an official regular level of the figure of the ribbon graph. -/
theorem isRegularLevel_iff :
    S.IsRegularLevel t ↔ Published2.SurfaceLevel.IsRegularLevel S.figure t := by
  constructor
  · refine fun h => ⟨?_, ?_⟩
    · rintro _ ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ ht
      have hv := h.speed_ne r s hs ht
      rw [← S.spaceDeriv_snd_snd] at hv
      refine mul_ne_zero (mul_ne_zero ha.ne' ?_) hv
      unfold outward
      split <;> norm_num
    · rintro _ ⟨c, rfl⟩ q
      exact h.avoid c q q.2
  · refine fun h => ⟨fun c q hq => h.2 _ ⟨c, rfl⟩ ⟨q, hq⟩, fun r s hs ht h0 => ?_⟩
    refine h.1 _ ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩ ht ?_
    show _ * (spaceDeriv (S.strand r) s 1).2.2 = 0
    rw [S.spaceDeriv_snd_snd, h0, mul_zero]

/-- The vertical component of a velocity in the direction of a ribbon is positive, read in the
direction `ε`, exactly when `ε` is the sign of the crossing. -/
private theorem outward_mul_pos_iff {ε d : Bool} {a v : ℝ} (ha : 0 < a) (hv : v ≠ 0) :
    0 < outward ε * (a * outward d * v) ↔ ε = if 0 < v then d else !d := by
  rcases lt_or_gt_of_ne hv with h | h
  · have h1 := mul_neg_of_pos_of_neg ha h
    cases ε <;> cases d <;> simp [outward, h.le, h1, h1.le, not_lt.2]
  · have h1 := mul_pos ha h
    cases ε <;> cases d <;> simp [outward, h, h1, h1.le, not_lt.2]

/-- **The surface meets the graph in the boundary of the proofs**: at a straight level the boundary
`RibbonGraphB.SurfaceDiagram.levelBoundary` is an official boundary of the ribbon graph. -/
theorem isLevelBoundary_levelBoundary (h : S.IsStraightLevel t) :
    Published2.SurfaceLevel.IsLevelBoundary S.figure t (S.levelBoundary h) := by
  refine ⟨isRegularLevel_iff.1 h.toIsRegularLevel, fun p ξ Y ε => ?_⟩
  constructor
  · rintro ⟨τ, n, ⟨r, s, hs, a, ha, b, hb, c, e⟩, hτ, b', hb', c', e'⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, rfl, rfl, rfl⟩ := e
    have ht : (S.strand r s).2 = t := (congrArg Prod.snd e1).symm
    rw [h.spaceDeriv_eq r hs ht] at e' hτ
    refine ⟨(b' * b)⁻¹, inv_pos.2 (mul_pos hb' hb), r, s, hs, ht, ?_⟩
    have hε := (outward_mul_pos_iff ha (h.speed_ne r s hs ht)).1 hτ
    have hξ : ξ = (b' * b) • ((S.framing r s).1, (S.framing r s).2.1) := by
      refine Prod.ext ((congrArg Prod.fst e').trans ?_)
        ((congrArg (fun x => x.2.1) e').trans ?_) <;> simp [mul_assoc]
    subst hξ
    rw [inv_smul_smul₀ (mul_pos hb' hb).ne', hε]
    obtain rfl : p = (S.strand r s).1 := congrArg Prod.fst e1
    rfl
  · rintro ⟨c, hc, r, s, hs, ht, e⟩
    have hv := h.speed_ne r s hs ht
    obtain rfl : p = (S.strand r s).1 := congrArg (fun x => x.1.proj) e
    obtain rfl : Y = S.colouring.ribbon r := congrArg (fun x => x.2.1) e
    have hε : ε = if 0 < S.speed r s then S.graph.dir r else !S.graph.dir r :=
      congrArg (fun x => x.2.2) e
    have hξ : c • ξ = ((S.framing r s).1, (S.framing r s).2.1) :=
      eq_of_heq (Bundle.TotalSpace.mk.inj (congrArg Prod.fst e)).2
    rw [← inv_smul_smul₀ hc.ne' ξ, hξ]
    refine ⟨(1 * outward (S.graph.dir r)) • spaceDeriv (S.strand r) s 1, _,
      ⟨r, s, hs, 1, one_pos, 1, one_pos, -((S.framing r s).2.2 / S.speed r s), by rw [← ht]⟩, ?_,
      c⁻¹, inv_pos.2 hc, 0, ?_⟩
    · rw [h.spaceDeriv_eq r hs ht]
      exact (outward_mul_pos_iff one_pos hv).2 hε
    · rw [h.spaceDeriv_eq r hs ht]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hv]

/-- **Boundaries agree**: at a straight level the surface meets the ribbon graph exactly in the
boundaries that have the points of `RibbonGraphB.SurfaceDiagram.levelBoundary`, with the same
colours and directions and with framing vectors that differ by positive factors. -/
theorem isLevelBoundary_iff (h : S.IsStraightLevel t) {X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} :
    Published2.SurfaceLevel.IsLevelBoundary S.figure t X ↔
      ∀ (p : M) (ξ : ℝ × ℝ) (Y : C) (ε : Bool),
        (∃ c > (0 : ℝ), (⟨p, c • ξ⟩, Y, ε) ∈ X.pts) ↔
          ∃ c > (0 : ℝ), (⟨p, c • ξ⟩, Y, ε) ∈ (S.levelBoundary h).pts := by
  have key := isLevelBoundary_levelBoundary h
  exact ⟨fun hX p ξ Y ε => (hX.2 p ξ Y ε).symm.trans (key.2 p ξ Y ε),
    fun hX => ⟨key.1, fun p ξ Y ε => (key.2 p ξ Y ε).trans (hX p ξ Y ε).symm⟩⟩

end Published2.Links.SurfaceLevel
