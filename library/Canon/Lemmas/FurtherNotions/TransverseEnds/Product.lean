/-
Relative framed links which are products in a collar are transverse to the boundary.
-/
import Canon.Lemmas.Skein.Relative.CollaredEnds
import Canon.Lemmas.Skein.Relative.EndNormal.Family
import Canon.Lemmas.Skein.Relative.TransverseToBoundary

/-!
# Products in a collar are transverse to the boundary

A union of directed bands which is, near the boundary, the product of the framed points with the
height in a collar can be parametrised so that its rectangles leave the boundary at a constant
speed.  So its rectangles are transverse to the boundary, and it is a relative framed link.

## Main results

* `FurtherNotions.TransverseEnds.isTransverseToBoundary_of_productEnds`: rectangles which run through
  the collar at a constant speed.
* `FurtherNotions.TransverseEnds.isDirectedRelLink_of_isProductBelow`: products in a collar.
-/

open Set Function Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {c : EuclideanHalfSpace 1 × N → W}

/-- The height in a collar is a differentiable function near every point of the collar. -/
theorem mdifferentiableAt_extend_halfLineCoord (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hci : Injective c) (q : EuclideanHalfSpace 1 × N) :
    MDifferentiableAt I 𝓘(ℝ, ℝ) (extend c (fun q => halfLineCoord q.1) 0) (c q) := by
  have hl := hc q
  refine MDifferentiableAt.congr_of_eventuallyEq
    (f := fun x => halfLineCoord (hl.localInverse x).1) ?_ ?_
  · exact ((contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_fst.comp _ (hl.localInverse_mdifferentiableAt (by simp)))
  · filter_upwards [hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source] with x hx
    conv_lhs => rw [← hl.localInverse_right_inv hx]
    exact hci.extend_apply _ _ _

/-- Rectangles which near each of their ends are products in a collar of the boundary, run through
at a constant speed, are transverse to the boundary. -/
theorem isTransverseToBoundary_of_productEnds
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c) (hci : Injective c)
    (hcb : ∀ q, c q ∈ I.boundary W ↔ halfLineCoord q.1 = 0) {m : ℕ} {a : Fin m → ℝ × ℝ → W}
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) bandRect) {κ δ : ℝ} (hκ : 0 < κ) (hδ : 0 < δ)
    (h : ∀ j e, ∃ γ : ℝ → N, ∀ s ∈ Icc (0 : ℝ) δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      endGerm (a j) e (s, t) = productEnd c γ κ (s, t)) :
    IsTransverseToBoundary I univ a := by
  obtain ⟨f, hf⟩ : ∃ f, f = extend c (fun q => halfLineCoord q.1) (0 : W → ℝ) := ⟨_, rfl⟩
  have hfc : ∀ q, f (c q) = halfLineCoord q.1 := fun q => hf ▸ hci.extend_apply _ _ q
  refine .of_hasDerivWithinAt ha fun j s hs t ht => ?_
  -- near the end the height of a point of the rectangle is `κ` times its depth
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → N, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1,
      (1 - 2 * s) * (u - s) ≤ δ →
        a j (u, t) = c (halfLineMk (κ * ((1 - 2 * s) * (u - s))), γ t) := by
    rcases hs with rfl | rfl
    · obtain ⟨γ, hγ⟩ := h j false
      refine ⟨fun t => γ (-t), fun u hu t ht hd => ?_⟩
      have := hγ u ⟨hu.1, by linarith⟩ (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [endGerm_false, neg_neg] at this
      simpa [productEnd] using this
    · obtain ⟨γ, hγ⟩ := h j true
      refine ⟨γ, fun u hu t ht hd => ?_⟩
      have := hγ (1 - u) ⟨by linarith [hu.2], by linarith⟩ t ht
      rw [endGerm_true, sub_sub_cancel] at this
      rw [this, productEnd]
      ring_nf
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by rcases hs with rfl | rfl <;> simp
  have hpos : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ (1 - 2 * s) * (u - s) := fun u hu => by
    rcases hs with rfl | rfl
    · linarith [hu.1]
    · linarith [hu.2]
  have hfa : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (1 - 2 * s) * (u - s) ≤ δ →
      f (a j (u, t)) = κ * ((1 - 2 * s) * (u - s)) := fun u hu t ht hd => by
    rw [hγ u hu t ht hd, hfc, halfLineCoord_mk_of_nonneg (mul_nonneg hκ.le (hpos u hu))]
  have hfs : ∀ t ∈ Icc (-1 : ℝ) 1, f (a j (s, t)) = 0 := fun t ht => by
    rw [hfa s hs01 t ht (by simpa using hδ.le), sub_self, mul_zero, mul_zero]
  have hend := hγ s hs01 t ht (by simpa using hδ.le)
  refine ⟨f, κ * (1 - 2 * s), ?_, ?_, fun t' ht' => (hfs t' ht').trans (hfs t ht).symm, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> linarith
  · rw [hend, hf]
    exact mdifferentiableAt_extend_halfLineCoord hc hci _
  · have hd : HasDerivWithinAt (fun u => κ * ((1 - 2 * s) * (u - s))) (κ * (1 - 2 * s))
        (Icc 0 1) s := by
      simpa using ((((hasDerivAt_id' s).sub_const s).const_mul (1 - 2 * s)).const_mul
        κ).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    refine hd.congr_of_eventuallyEq ?_ (hfa s hs01 t ht (by simpa using hδ.le))
    have hlim : Filter.Tendsto (fun u : ℝ => (1 - 2 * s) * (u - s)) (𝓝[Icc 0 1] s) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (eventually_le_nhds hδ), self_mem_nhdsWithin] with u hu hu'
    exact hfa u hu' t ht hu
  · rw [hfs t ht, hend]
    filter_upwards [hc.isOpen_range.mem_nhds (mem_range_self _)] with x hx hfx hxb
    obtain ⟨q, rfl⟩ := hx
    rw [regionBoundary_univ_eq_boundary, hcb] at hxb
    rw [hfc, hxb] at hfx
    exact hfx.false

variable [IsManifold I ∞ W] [T2Space W] [T2Space N]

/-- **Products in a collar are transverse.**  Let the framed points be intervals of the boundary,
seen at height zero in a collar.  A union of bands which end in them, respecting their directions,
and which is the product of the intervals with the height in a thinner collar, is a relative framed
link that respects the directions of the framed points. -/
theorem isDirectedRelLink_of_isProductBelow (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ c)
    (hc' : IsCollarMap I J c) {l : ℕ} {η : Fin l → ℝ → N}
    (hη : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ) J ∞ (η i) (Icc (-1) 1))
    (hηd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) J (η i) (Icc (-1) 1) t ≠ 0)
    (hηi : ∀ i i', ∀ t ∈ Icc (-1 : ℝ) 1, ∀ t' ∈ Icc (-1 : ℝ) 1,
      η i t = η i' t' → i = i' ∧ t = t') {L : Set W}
    (hL : Directed.IsRelLink I univ (fun i t => c (halfLineMk 0, η i t)) L)
    {ε : ℝ} (hε : 0 < ε) (hP : IsProductBelow c η L ε) :
    IsDirectedRelLink I univ (fun i t => c (halfLineMk 0, η i t)) L := by
  obtain ⟨n, m, b, a, h, rfl⟩ := hL
  obtain ⟨a', δ, hδ, -, h', hset, -, hend⟩ := h.exists_productEnds hc' hη hηd hηi hε hP one_pos
  rw [← hset]
  refine h'.isDirectedRelLink (isTransverseToBoundary_of_productEnds hc hc'.injective
    hc'.mem_boundary_iff h'.2.2.1 one_pos hδ fun j e => ?_)
  obtain ⟨i, hi⟩ := h.exists_endGerm_zero_eq j e
  exact ⟨η i, hend j e i hi⟩

end FurtherNotions.TransverseEnds
