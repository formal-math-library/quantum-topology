/-
A smooth circle in the pants of a slide that goes around both holes.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscTheorem
import Canon.Lemmas.FloerAnalysis.HS.PlaneModel
import Canon.Lemmas.Jordan.Mesh
import Canon.Lemmas.Manifold.ImmersionCriterion
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Circles around the holes of a pair of pants

A pair of pants of a surface is read in the plane as a round disc with two round holes.  A smooth
circle in it which does not separate the holes, and does not bound in the pants either, goes around
both of them: its inside in the plane contains the holes.

## Main results

* `FurtherProofs.BorderedSlides.exists_isSmoothEmbedding_of_isDisc`: a circle in the image of a
  disc is read in the plane.
* `FurtherProofs.BorderedSlides.exists_planarCircle`: the circle goes around both holes.
-/

open Set Function Metric
open FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FurtherProofs.BorderedSlides

/-- The round form is negative in an open disc. -/
private theorem roundForm_neg_iff {a b : ℝ} (h : a < b) {z : ℂ} :
    HS.roundForm a b z < 0 ↔ z ∈ ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  rw [HS.roundForm_eq_norm, sub_neg, mem_ball_iff_norm]
  exact sq_lt_sq₀ (norm_nonneg _) (by linarith)

/-- The round form is not positive in a closed disc. -/
private theorem roundForm_nonpos_iff {a b : ℝ} (h : a < b) {z : ℂ} :
    HS.roundForm a b z ≤ 0 ↔ z ∈ closedBall (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) := by
  rw [HS.roundForm_eq_norm, sub_nonpos, mem_closedBall_iff_norm]
  exact sq_le_sq₀ (norm_nonneg _) (by linarith)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X] {f : ℂ → X}
  {O : Set ℂ} {g : Circle → X}

/-- A smooth circle in the image of a disc of a surface is read in the plane. -/
theorem exists_isSmoothEmbedding_of_isDisc (hf : BP.IsDisc f O)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ g) (hgO : range g ⊆ f '' O) :
    ∃ γ : Circle → ℂ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧
      ∀ u, γ u ∈ O ∧ f (γ u) = g u := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hmem : ∀ u, invFunOn f O (g u) ∈ O := fun u => invFunOn_mem (hgO (mem_range_self u))
  have heq : ∀ u, f (invFunOn f O (g u)) = g u := fun u => invFunOn_eq (hgO (mem_range_self u))
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u => invFunOn f O (g u) := fun u => by
    have h := (Manifold.isLocalDiffeomorphAt_invFunOn hf.isOpen hf.injOn (hmem u)
      (hf.isLocalDiffeomorphAt (hmem u))).contMDiffAt
    rw [heq] at h
    exact h.comp u (hg.contMDiff u)
  refine ⟨fun u => invFunOn f O (g u), Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hs
    (fun u v h => hg.isEmbedding.injective ?_) fun u => ?_, fun u => ⟨hmem u, heq u⟩⟩
  · rw [← heq u, ← heq v]
    exact congrArg f h
  · have h := hg.isImmersion.injective_mfderiv (by simp) u
    rw [show g = f ∘ fun u => invFunOn f O (g u) from funext fun u => (heq u).symm,
      mfderiv_comp u (hf.mdifferentiableAt (hmem u)) (hs.mdifferentiableAt (by simp))] at h
    exact Injective.of_comp h

variable [T2Space X] {p : HS.PantsShape}

/-- **A circle around both holes.**  A smooth circle lies in the pants `p`, off the rim.  A
connected set `L` in the disc misses it and meets both holes, and a connected set `Y` that misses
it contains the rest of the open pants and a point outside the pants.  Then the circle is read in
the plane as one whose inside contains both holes. -/
theorem exists_planarCircle (hf : BP.IsDisc f O) (hpO : p.pants ⊆ O)
    (hg : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ g)
    (hgp : range g ⊆ f '' (p.pants \ HS.roundCircle p.outLeft p.outRight)) {L : Set X}
    (hL : IsPreconnected L) (hLg : Disjoint L (range g))
    (hLf : L ⊆ f '' {z ∈ O | HS.roundForm p.outLeft p.outRight z < 0})
    (hL₁ : (L ∩ f '' {z ∈ O | HS.roundForm p.oldLeft p.oldRight z < 0}).Nonempty)
    (hL₂ : (L ∩ f '' {z ∈ O | HS.roundForm p.keptLeft p.keptRight z < 0}).Nonempty) {Y : Set X}
    (hY : IsPreconnected Y) (hYg : Disjoint Y (range g))
    (hpY : f '' {z ∈ p.pants | HS.roundForm p.outLeft p.outRight z < 0 ∧
      0 < HS.roundForm p.oldLeft p.oldRight z ∧ 0 < HS.roundForm p.keptLeft p.keptRight z} \
        range g ⊆ Y) (hYp : ¬ Y ⊆ f '' p.pants) :
    ∃ γ : Circle → ℂ, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ ∧ f '' range γ = range g ∧
      range γ ⊆ {z | HS.roundForm p.outLeft p.outRight z < 0} ∧
      {z | HS.roundForm p.outLeft p.outRight z ≤ 0} \ Jordan.inside (range γ) ⊆ p.pants := by
  obtain ⟨γ, hγ, hγg⟩ := exists_isSmoothEmbedding_of_isDisc hf hg
    (hgp.trans (image_mono (sdiff_subset.trans hpO)))
  have hγc : Continuous γ := hγ.contMDiff.continuous
  have hJ : IsCompact (range γ) := isCompact_range hγc
  have hfJ : f '' range γ = range g := by
    rw [← range_comp]
    exact congrArg range (funext fun u => (hγg u).2)
  -- the circle in the plane lies in the pants, off the rim
  have hγp : ∀ u, γ u ∈ p.pants ∧ HS.roundForm p.outLeft p.outRight (γ u) < 0 := fun u => by
    obtain ⟨w, hw, e⟩ := hgp (mem_range_self u)
    obtain rfl : w = γ u := hf.injOn (hpO hw.1) (hγg u).1 (e.trans (hγg u).2.symm)
    exact ⟨hw.1, hw.1.1.lt_of_ne hw.2⟩
  have hJO : range γ ⊆ O := range_subset_iff.2 fun u => (hγg u).1
  have hmemJ : ∀ z ∈ O, f z ∈ range g → z ∈ range γ := fun z hz h => by
    rw [← hfJ] at h
    obtain ⟨w, hw, e⟩ := h
    exact hf.injOn (hJO hw) hz e ▸ hw
  have hin := Jordan.isOpen_inside hJ.isClosed
  have hout := Jordan.isOpen_outside hJ.isClosed
  have hio := Jordan.disjoint_inside_outside (range γ)
  -- each hole is on one side
  have hhole : ∀ {a b : ℝ}, a < b → (∀ u, 0 ≤ HS.roundForm a b (γ u)) →
      {z | HS.roundForm a b z < 0} ⊆ Jordan.inside (range γ) ∨
        {z | HS.roundForm a b z < 0} ⊆ Jordan.outside (range γ) := fun {a b} hab h => by
    have hb : {z | HS.roundForm a b z < 0} = ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) :=
      Set.ext fun z => roundForm_neg_iff hab
    refine IsPreconnected.subset_or_subset hin hout hio ?_
      (hb ▸ (convex_ball _ _).isPreconnected)
    rw [Jordan.inside_union_outside]
    rintro z hz ⟨u, rfl⟩
    exact (h u).not_gt hz
  -- the connected set puts them on the same side
  have hsame : ∀ {a b c d : ℝ}, (L ∩ f '' {z ∈ O | HS.roundForm a b z < 0}).Nonempty →
      (L ∩ f '' {z ∈ O | HS.roundForm c d z < 0}).Nonempty →
      {z | HS.roundForm a b z < 0} ⊆ Jordan.inside (range γ) →
        ¬ {z | HS.roundForm c d z < 0} ⊆ Jordan.outside (range γ) := by
    rintro a b c d ⟨_, hx, z, hz, rfl⟩ ⟨_, hy, w, hw, rfl⟩ h₁ h₂
    obtain ⟨_, -, ⟨v, hv, rfl⟩, v', hv', e⟩ := hL (f '' (O ∩ Jordan.inside (range γ)))
      (f '' (O ∩ Jordan.outside (range γ)))
      (hf.isOpen_image (hf.isOpen.inter hin) inter_subset_left)
      (hf.isOpen_image (hf.isOpen.inter hout) inter_subset_left)
      (fun x hx => by
        obtain ⟨z, hz, rfl⟩ := hLf hx
        have hzJ : z ∉ range γ := fun h => disjoint_left.1 hLg hx (hfJ ▸ mem_image_of_mem f h)
        exact (Jordan.mem_inside_or_mem_outside hzJ).imp (fun h => ⟨z, ⟨hz.1, h⟩, rfl⟩)
          fun h => ⟨z, ⟨hz.1, h⟩, rfl⟩)
      ⟨f z, hx, z, ⟨hz.1, h₁ hz.2⟩, rfl⟩ ⟨f w, hy, w, ⟨hw.1, h₂ hw.2⟩, rfl⟩
    obtain rfl := hf.injOn hv'.1 hv.1 e
    exact disjoint_left.1 hio hv.2 hv'.2
  refine ⟨γ, hγ, hfJ, range_subset_iff.2 fun u => (hγp u).2, ?_⟩
  rcases hhole p.old_lt fun u => (hγp u).1.2.1 with h₁ | h₁ <;>
    rcases hhole p.kept_lt fun u => (hγp u).1.2.2 with h₂ | h₂
  · exact fun z hz => ⟨hz.1, not_lt.1 fun h => hz.2 (h₁ h), not_lt.1 fun h => hz.2 (h₂ h)⟩
  · exact absurd h₂ (hsame hL₁ hL₂ h₁)
  · exact absurd h₁ (hsame hL₂ hL₁ h₂)
  -- otherwise the inside of the circle lies in the open pants
  exfalso
  have hR : p.outLeft < p.outRight := p.outLeft_lt.trans (p.old_lt.trans (p.oldRight_lt.trans
    (p.kept_lt.trans p.keptRight_lt)))
  have hpos : ∀ {a b : ℝ}, a < b → {z | HS.roundForm a b z < 0} ⊆ Jordan.outside (range γ) →
      ∀ z ∈ Jordan.inside (range γ), 0 < HS.roundForm a b z := fun {a b} hab h z hz => by
    have hb : {z | HS.roundForm a b z < 0} = ball (((a + b) / 2 : ℝ) : ℂ) ((b - a) / 2) :=
      Set.ext fun z => roundForm_neg_iff hab
    have hd := (hio.mono_right h).closure_right hin
    rw [hb, closure_ball _ (by linarith)] at hd
    exact not_le.1 fun h' => disjoint_left.1 hd hz ((roundForm_nonpos_iff hab).1 h')
  have hneg : ∀ z ∈ Jordan.inside (range γ), HS.roundForm p.outLeft p.outRight z < 0 := by
    have h := interior_maximal (Jordan.inside_subset_closedBall (range_subset_iff.2 fun u =>
      (roundForm_nonpos_iff hR).1 (hγp u).2.le)) hin
    rw [interior_closedBall _ (by linarith)] at h
    exact fun z hz => (roundForm_neg_iff hR).2 (h hz)
  have hIp : Jordan.inside (range γ) ⊆ {z ∈ p.pants | HS.roundForm p.outLeft p.outRight z < 0 ∧
      0 < HS.roundForm p.oldLeft p.oldRight z ∧ 0 < HS.roundForm p.keptLeft p.keptRight z} :=
    fun z hz => ⟨⟨(hneg z hz).le, (hpos p.old_lt h₁ z hz).le, (hpos p.kept_lt h₂ z hz).le⟩,
      hneg z hz, hpos p.old_lt h₁ z hz, hpos p.kept_lt h₂ z hz⟩
  have hIO : Jordan.inside (range γ) ⊆ O := fun z hz => hpO (hIp hz).1
  have hcl : closure (Jordan.inside (range γ)) ⊆ Jordan.inside (range γ) ∪ range γ := by
    rw [closure_eq_self_union_frontier]
    exact union_subset_union_right _ (Jordan.frontier_inside_subset hJ.isClosed)
  have hclO : closure (Jordan.inside (range γ)) ⊆ O := hcl.trans (union_subset hIO hJO)
  have hK : IsClosed (f '' closure (Jordan.inside (range γ))) :=
    ((Jordan.isBounded_inside hJ).isCompact_closure.image_of_continuousOn
      (hf.contMDiffOn.continuousOn.mono hclO)).isClosed
  have hIY : f '' Jordan.inside (range γ) ⊆ Y := by
    rintro _ ⟨z, hz, rfl⟩
    exact hpY ⟨mem_image_of_mem f (hIp hz), fun h =>
      disjoint_left.1 (Jordan.disjoint_inside (K := range γ)) hz (hmemJ z (hIO hz) h)⟩
  -- and the image of the inside is open and closed in the second connected set
  have hcov : Y ⊆ f '' Jordan.inside (range γ) ∪ (f '' closure (Jordan.inside (range γ)))ᶜ :=
    fun y hy => or_iff_not_imp_right.2 fun h => by
      obtain ⟨z, hz, rfl⟩ := not_not.1 h
      exact (hcl hz).elim (mem_image_of_mem f) fun hz =>
        absurd (hfJ ▸ mem_image_of_mem f hz) (disjoint_left.1 hYg hy)
  rcases IsPreconnected.subset_or_subset (hf.isOpen_image hin hIO) hK.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono subset_closure)) hcov hY with h | h
  · exact hYp (h.trans (image_mono fun z hz => (hIp hz).1))
  · obtain ⟨z, hz⟩ := (Jordan.isConnected_inside_range hγc hγ.isEmbedding.injective).nonempty
    exact h (hIY (mem_image_of_mem f hz)) (mem_image_of_mem f (subset_closure hz))

end FurtherProofs.BorderedSlides
