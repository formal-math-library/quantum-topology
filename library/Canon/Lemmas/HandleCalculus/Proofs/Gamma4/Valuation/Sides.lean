/-
Inside and outside of balls in space, and the two sides of a cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Valuation.Defs
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Sides of cuts

A ball is determined by its boundary, and a connected set off its boundary is inside or outside
it. When a circle cuts a ball into two balls closed off by caps, the neck lies in one of them at
most; a ball that holds the neck holds the other ball.

## Main definitions and results

* `HandleCalculus.Gamma4.IsBall.eq_of_frontier_eq`
* `HandleCalculus.Gamma4.Cut.Divides`: the two capped balls of a cut, without a chosen pocket.
* `HandleCalculus.Gamma4.Cut.flip`: the same cut seen from the other side.
* `HandleCalculus.Gamma4.Cut.Divides.flip`, `HandleCalculus.Gamma4.Cut.Divides.not_mem_or`,
  `HandleCalculus.Gamma4.Cut.Divides.subset_interior`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

open Canon.Alexander (sqNorm roundSphere roundBall roundExterior cylinder capAbove capBelow
  capProfile cutBox)

/-! ## Balls -/

/-- The closed unit ball is compact. -/
theorem isCompact_unitBall : IsCompact unitBall :=
  Canon.Alexander.isCompact_setOf_sqNorm_le

/-- The interior of the closed unit ball is the open one. -/
theorem interior_unitBall : interior unitBall = roundBall := by
  refine Subset.antisymm (fun p hp => ?_)
    (interior_maximal (fun p (hp : sqNorm p < 1) => (le_of_lt hp : sqNorm p ≤ 1))
      Canon.Alexander.isOpen_roundBall)
  have hle : sqNorm p ≤ 1 := interior_subset (s := unitBall) hp
  refine hle.lt_of_ne fun he => ?_
  have hc : Tendsto (fun t : ℝ => t • p) (𝓝 1) (𝓝 p) := by
    have hs : Continuous fun t : ℝ => t • p := by fun_prop
    simpa using hs.tendsto (1 : ℝ)
  obtain ⟨t, ht, hmem⟩ :=
    ((hc.mono_left nhdsWithin_le_nhds).eventually_mem (isOpen_interior.mem_nhds hp)).and
      (self_mem_nhdsWithin (s := Ioi (1 : ℝ))) |>.exists.imp fun t h => And.intro h.2 h.1
  have h1 : sqNorm (t • p) ≤ 1 := interior_subset (s := unitBall) hmem
  have h2 : sqNorm (t • p) = t ^ 2 * sqNorm p := by
    simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      mul_pow, sq_abs]
    ring
  rw [h2, he, mul_one] at h1
  nlinarith [(ht : 1 < t)]

/-- The closed unit ball is connected. -/
theorem isPreconnected_unitBall : IsPreconnected unitBall := by
  have h : StarConvex ℝ (0 : ℂ × ℝ) unitBall := fun p (hp : sqNorm p ≤ 1) a b _ hb hab => by
    have hb1 : b ≤ 1 := by linarith
    show sqNorm (a • (0 : ℂ × ℝ) + b • p) ≤ 1
    have hn : 0 ≤ sqNorm p := add_nonneg (sq_nonneg _) (sq_nonneg _)
    have he : sqNorm (b • p) = b ^ 2 * sqNorm p := by
      simp only [sqNorm, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
        mul_pow, sq_abs]
      ring
    rw [smul_zero, zero_add, he]
    nlinarith [mul_le_one₀ hb1 hb hb1]
  have h0 : (0 : ℂ × ℝ) ∈ unitBall := by simp [unitBall, sqNorm]
  exact (h.isPathConnected h0).isConnected.isPreconnected

/-- The boundary of the closed unit ball is the round sphere. -/
theorem frontier_unitBall : frontier unitBall = roundSphere := by
  rw [isCompact_unitBall.isClosed.frontier_eq, interior_unitBall]
  ext p
  exact ⟨fun ⟨(h1 : sqNorm p ≤ 1), (h2 : ¬ sqNorm p < 1)⟩ => h1.antisymm (not_lt.1 h2),
    fun (h : sqNorm p = 1) => ⟨(h.le : sqNorm p ≤ 1), (h.not_lt : ¬ sqNorm p < 1)⟩⟩

/-- The boundary of a marked ball. -/
theorem frontier_image (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    frontier (φ '' unitBall) = φ '' roundSphere := by
  rw [← frontier_unitBall]
  exact (φ.toHomeomorph.image_frontier _).symm

/-- The interior of a marked ball. -/
theorem interior_image (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    interior (φ '' unitBall) = φ '' roundBall := by
  rw [← interior_unitBall]
  exact (φ.toHomeomorph.image_interior _).symm

/-- The complement of a marked ball. -/
theorem compl_image (φ : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) :
    (φ '' unitBall)ᶜ = φ '' roundExterior := by
  rw [← image_compl_eq (f := ⇑φ) φ.toEquiv.bijective]
  congr 1
  ext p
  simp [unitBall, roundExterior]

namespace IsBall

variable {B B' : Set (ℂ × ℝ)}

/-- A ball is compact. -/
theorem isCompact (h : IsBall B) : IsCompact B := by
  obtain ⟨φ, -, rfl⟩ := h
  exact isCompact_unitBall.image φ.continuous

/-- The boundary of a ball belongs to it. -/
theorem frontier_subset (h : IsBall B) : frontier B ⊆ B :=
  h.isCompact.isClosed.frontier_subset

/-- The boundary of a ball is connected. -/
theorem isConnected_frontier (h : IsBall B) : IsConnected (frontier B) := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [frontier_image]
  exact Canon.Alexander.isConnected_roundSphere.image _ φ.continuous.continuousOn

/-- The boundary of a ball is compact. -/
theorem isCompact_frontier (h : IsBall B) : IsCompact (frontier B) :=
  h.isCompact.of_isClosed_subset isClosed_frontier h.frontier_subset

/-- A connected set off the boundary of a ball is inside or outside it. -/
theorem subset_interior_or_compl (h : IsBall B) {Y : Set (ℂ × ℝ)} (hY : IsPreconnected Y)
    (hd : Disjoint Y (frontier B)) : Y ⊆ interior B ∨ Y ⊆ Bᶜ := by
  obtain ⟨φ, -, rfl⟩ := h
  rw [frontier_image] at hd
  rw [interior_image, compl_image]
  exact Canon.Alexander.subset_inside_or_outside hY hd

/-- A ball whose boundary is inside another ball is inside it. -/
theorem subset_interior (h : IsBall B) (h' : IsBall B') (hsub : frontier B' ⊆ interior B) :
    B' ⊆ interior B := by
  obtain ⟨φ, -, rfl⟩ := h
  obtain ⟨ψ, -, rfl⟩ := h'
  rw [frontier_image, interior_image] at hsub
  rw [interior_image]
  rintro _ ⟨p, (hp : sqNorm p ≤ 1), rfl⟩
  rcases hp.lt_or_eq with hlt | heq
  · exact Canon.Alexander.inside_subset_of_subset hsub (mem_image_of_mem ψ hlt)
  · exact hsub (mem_image_of_mem ψ heq)

/-- A ball is determined by its boundary. -/
theorem eq_of_frontier_eq (h : IsBall B) (h' : IsBall B') (he : frontier B = frontier B') :
    B = B' := by
  obtain ⟨φ, -, rfl⟩ := h
  obtain ⟨ψ, -, rfl⟩ := h'
  rw [← compl_inj_iff, compl_image, compl_image]
  exact Canon.Alexander.image_exterior_eq (by rw [← frontier_image, he, frontier_image])

/-- No ball is inside itself. -/
theorem not_subset_interior (h : IsBall B) : ¬ B ⊆ interior B := fun hsub => by
  obtain ⟨p, hp⟩ := h.isConnected_frontier.nonempty
  exact hp.2 (hsub (h.frontier_subset hp))

end IsBall

/-! ## The two sides of a cut -/

namespace Cut

/-- The two balls into which a cut divides a ball, closed off by caps. -/
def Divides (c : Cut) (B B₁ B₂ : Set (ℂ × ℝ)) : Prop :=
  IsBall B ∧ IsBall B₁ ∧ IsBall B₂ ∧
    ∃ κ > 0, ∃ P Q : Set (ℂ × ℝ), IsCompact P ∧ IsCompact Q ∧ Disjoint P Q ∧
      P ∩ cutBox κ = cylinder (Icc 2 5) ∧ Q ∩ cutBox κ = cylinder (Icc (-5) (-2)) ∧
      c.map ⁻¹' frontier B = P ∪ cylinder (Icc (-2) 2) ∪ Q ∧
      c.map ⁻¹' frontier B₁ = Q ∪ capAbove (-2) ∧
      c.map ⁻¹' frontier B₂ = P ∪ capBelow 2

/-- A cut splits a ball when it divides it and the neck is outside the pocket. -/
theorem splits_iff {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)} :
    c.Splits B B₁ B₂ ↔ c.Divides B B₁ B₂ ∧ c.map 0 ∉ B₁ :=
  ⟨fun ⟨h, h1, h2, hn, hr⟩ => ⟨⟨h, h1, h2, hr⟩, hn⟩,
    fun ⟨⟨h, h1, h2, hr⟩, hn⟩ => ⟨h, h1, h2, hn, hr⟩⟩

/-- Complex conjugation as a diffeomorphism of the plane. -/
def conjPlane : ℂ ≃ₘ[ℝ] ℂ :=
  Complex.conjCLE.toDiffeomorph

/-- The same cut seen from the other side. -/
def flip (c : Cut) : Cut where
  chart := conjPlane.trans c.chart
  height := c.height
  scale := -c.scale
  scale_ne_zero := neg_ne_zero.2 c.scale_ne_zero
  positive x := by
    have hd : fderiv ℝ (conjPlane.trans c.chart) x =
        (fderiv ℝ c.chart (conjPlane x)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      rw [Diffeomorph.coe_trans, fderiv_comp x
        (c.chart.contDiff.differentiable (by simp) _) (conjPlane.contDiff.differentiable (by simp)
            _)]
      congr 1
      exact Complex.conjCLE.fderiv
    have hc : LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 := Complex.det_conjAe
    rw [hd, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hc]
    linarith [c.positive (conjPlane x)]

/-- The point transformation between a cut and its flip. -/
def flipPoint (p : ℂ × ℝ) : ℂ × ℝ := (conjPlane p.1, -p.2)

/-- The chart of a flipped cut. -/
theorem map_flip (c : Cut) (p : ℂ × ℝ) : c.flip.map p = c.map (flipPoint p) := by
  simp [flip, flipPoint]

/-- Flipping twice. -/
theorem flipPoint_flipPoint (p : ℂ × ℝ) : flipPoint (flipPoint p) = p := by
  simp [flipPoint, conjPlane]

/-- The flipped neck is the neck. -/
theorem map_flip_zero (c : Cut) : c.flip.map 0 = c.map 0 := by
  rw [map_flip]; simp [flipPoint, conjPlane]

/-- Preimages under the flipped chart. -/
theorem preimage_flip (c : Cut) (s : Set (ℂ × ℝ)) :
    c.flip.map ⁻¹' s = flipPoint '' (c.map ⁻¹' s) := by
  rw [image_eq_preimage_of_inverse flipPoint_flipPoint flipPoint_flipPoint]
  ext p
  simp only [mem_preimage, map_flip]

/-- The flip turns cylinders over. -/
theorem image_flipPoint_cylinder (I : Set ℝ) :
    flipPoint '' cylinder I = cylinder (Neg.neg ⁻¹' I) := by
  rw [image_eq_preimage_of_inverse flipPoint_flipPoint flipPoint_flipPoint]
  ext p
  simp [cylinder, flipPoint, conjPlane]

/-- The flip exchanges the caps. -/
theorem image_flipPoint_capAbove (b : ℝ) : flipPoint '' capAbove b = capBelow (-b) := by
  rw [image_eq_preimage_of_inverse flipPoint_flipPoint flipPoint_flipPoint]
  ext p
  have h : -p.2 - b = -b - p.2 := by ring
  simp [capAbove, capBelow, flipPoint, conjPlane, h, le_neg]

/-- The flip exchanges the caps. -/
theorem image_flipPoint_capBelow (a : ℝ) : flipPoint '' capBelow a = capAbove (-a) := by
  rw [← neg_neg a, ← image_flipPoint_capAbove, image_image]
  simp [flipPoint_flipPoint]

/-- The flip keeps the box. -/
theorem image_flipPoint_cutBox (κ : ℝ) : flipPoint '' cutBox κ = cutBox κ := by
  rw [image_eq_preimage_of_inverse flipPoint_flipPoint flipPoint_flipPoint]
  ext p
  simp [cutBox, flipPoint, conjPlane, and_comm, neg_le]

namespace Divides

variable {c : Cut} {B B₁ B₂ : Set (ℂ × ℝ)}

/-- The flipped cut divides the other way round. -/
theorem flip (h : c.Divides B B₁ B₂) : c.flip.Divides B B₂ B₁ := by
  obtain ⟨hB, h1, h2, κ, hκ, P, Q, hP, hQ, hPQ, hPb, hQb, e, e1, e2⟩ := h
  have hinj : Injective flipPoint := LeftInverse.injective flipPoint_flipPoint
  have hf : Continuous flipPoint :=
    (conjPlane.continuous.comp continuous_fst).prodMk continuous_snd.neg
  refine ⟨hB, h2, h1, κ, hκ, flipPoint '' Q, flipPoint '' P, hQ.image hf, hP.image hf,
    (disjoint_image_iff hinj).2 hPQ.symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← image_flipPoint_cutBox κ, ← image_inter hinj, hQb, image_flipPoint_cylinder]
    congr 1; ext z; simp
  · rw [← image_flipPoint_cutBox κ, ← image_inter hinj, hPb, image_flipPoint_cylinder]
    congr 1; ext z; simp
  · rw [preimage_flip, e, image_union, image_union, image_flipPoint_cylinder,
      show Neg.neg ⁻¹' Icc (-2 : ℝ) 2 = Icc (-2) 2 by ext z; simp [and_comm, neg_le]]
    rw [union_comm _ (flipPoint '' Q), union_comm (flipPoint '' P), ← union_assoc]
  · rw [preimage_flip, e2, image_union, image_flipPoint_capBelow]
  · rw [preimage_flip, e1, image_union, image_flipPoint_capAbove, neg_neg]

/-- The segment of the axis between the caps misses the pocket's boundary and the boundary of the
other ball joins it at height one. -/
theorem axis (h : c.Divides B B₁ B₂) :
    (∀ s ∈ Icc (0 : ℝ) 1, c.map (0, s) ∉ frontier B₁) ∧ c.map (0, 1) ∈ frontier B₂ ∧
      Disjoint (frontier B₁) (frontier B₂) := by
  obtain ⟨-, -, -, κ, hκ, P, Q, -, -, hPQ, hPb, hQb, -, e1, e2⟩ := h
  have hbox : ∀ {p : ℂ × ℝ}, ‖p.1‖ ≤ 1 → -5 ≤ p.2 → p.2 ≤ 5 → p ∈ cutBox κ :=
    fun {p} h1 h2 h3 => Canon.Alexander.mem_cutBox hκ.le h1 h2 h3
  refine ⟨fun s hs hm => ?_, ?_, ?_⟩
  · have hm' : ((0 : ℂ), s) ∈ Q ∪ capAbove (-2) := e1 ▸ hm
    rcases hm' with hm' | hm'
    · have hc : ((0 : ℂ), s) ∈ cylinder (Icc (-5) (-2)) :=
        hQb ▸ ⟨hm', hbox (by simp) (by linarith [hs.1]) (by linarith [hs.2])⟩
      simpa using hc.1
    · linarith [(Canon.Alexander.mem_capAbove_bounds hm').1.2, hs.1]
  · show ((0 : ℂ), (1 : ℝ)) ∈ c.map ⁻¹' frontier B₂
    rw [e2]
    exact Or.inr Canon.Alexander.axis_one_mem_capBelow
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨p, rfl⟩ := c.map.surjective y
    have h1 : p ∈ Q ∪ capAbove (-2) := e1 ▸ hy
    have h2 : p ∈ P ∪ capBelow 2 := e2 ▸ hy'
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact disjoint_left.1 hPQ h2 h1
    · obtain ⟨hz, hn⟩ := Canon.Alexander.mem_capBelow_bounds h2
      have hc : p ∈ cylinder (Icc (-5) (-2)) :=
        hQb ▸ ⟨h1, hbox hn (by linarith [hz.1]) (by linarith [hz.2])⟩
      linarith [hc.2.2, hz.1]
    · obtain ⟨hz, hn⟩ := Canon.Alexander.mem_capAbove_bounds h1
      have hc : p ∈ cylinder (Icc 2 5) :=
        hPb ▸ ⟨h2, hbox hn (by linarith [hz.1]) (by linarith [hz.2])⟩
      linarith [hc.2.1, hz.2]
    · linarith [(Canon.Alexander.mem_capAbove_bounds h1).1.2,
        (Canon.Alexander.mem_capBelow_bounds h2).1.1]

/-- The boundary of the other ball is on the side of the neck. -/
theorem frontier_subset (h : c.Divides B B₁ B₂) :
    (c.map 0 ∈ B₁ → frontier B₂ ⊆ interior B₁) ∧ (c.map 0 ∉ B₁ → frontier B₂ ⊆ B₁ᶜ) := by
  obtain ⟨hax, htop, hd⟩ := h.axis
  have hp : IsPreconnected (c.map '' ({(0 : ℂ)} ×ˢ Icc (0 : ℝ) 1) ∪ frontier B₂) := by
    refine IsPreconnected.union (c.map (0, 1)) ⟨(0, 1), by simp, rfl⟩ htop ?_
      h.2.2.1.isConnected_frontier.isPreconnected
    exact ((convex_singleton (0 : ℂ)).prod (convex_Icc 0 1)).isPreconnected.image _
      c.map.continuous.continuousOn
  have hd' : Disjoint (c.map '' ({(0 : ℂ)} ×ˢ Icc (0 : ℝ) 1) ∪ frontier B₂) (frontier B₁) := by
    refine disjoint_union_left.2 ⟨disjoint_left.2 ?_, hd.symm⟩
    rintro _ ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
    rw [mem_singleton_iff] at hx
    subst hx
    exact hax s hs
  have h0 : c.map 0 ∈ c.map '' ({(0 : ℂ)} ×ˢ Icc (0 : ℝ) 1) :=
    ⟨0, ⟨rfl, le_rfl, zero_le_one⟩, rfl⟩
  rcases h.2.1.subset_interior_or_compl hp hd' with hs | hs
  · exact ⟨fun _ => subset_union_right.trans hs,
      fun hn => absurd (interior_subset (hs (Or.inl h0))) hn⟩
  · exact ⟨fun hm => absurd hm (hs (Or.inl h0)), fun _ => subset_union_right.trans hs⟩

/-- A ball holding the neck holds the other ball. -/
theorem subset_interior (h : c.Divides B B₁ B₂) (h0 : c.map 0 ∈ B₁) : B₂ ⊆ interior B₁ :=
  h.2.1.subset_interior h.2.2.1 (h.frontier_subset.1 h0)

/-- The neck lies in one of the two balls at most. -/
theorem not_mem_or (h : c.Divides B B₁ B₂) : c.map 0 ∉ B₁ ∨ c.map 0 ∉ B₂ := by
  refine or_iff_not_imp_left.2 fun h1 h2 => h.2.1.not_subset_interior ?_
  have h21 := h.subset_interior (not_not.1 h1)
  have h12 := h.flip.subset_interior (by rwa [map_flip_zero])
  exact h12.trans (interior_subset.trans h21)

/-- One of the two orientations of a dividing cut splits. -/
theorem splits_or (h : c.Divides B B₁ B₂) :
    c.Splits B B₁ B₂ ∨ c.flip.Splits B B₂ B₁ :=
  h.not_mem_or.imp (fun h0 => splits_iff.2 ⟨h, h0⟩)
    fun h0 => splits_iff.2 ⟨h.flip, by rwa [map_flip_zero]⟩

end Divides

end Cut

end HandleCalculus.Gamma4

end
