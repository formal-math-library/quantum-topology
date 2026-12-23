/-
The boundaries of a side before and after a bend, in a reading of steps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPairs
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.FlatDisc

/-!
# The boundaries of a side before and after a bend

In the ball of a bend the boundary of the side is a flat disc before the bend, and off the ball the
boundaries agree. So in a reading of steps they are surfaces before and after a bend.

## Main results

* `FurtherProofs.FloerNaturality.mem_frontier_iff_of_isBendIn`: the boundaries off the ball.
* `FurtherProofs.FloerNaturality.SideReading.isBendPair`: the surfaces of a reading.
-/

noncomputable section

open CategoryTheory Set Filter Function Metric Topology Canon FloerAnalysis BirthModel Bridge.Stable
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality

open BasedSurface

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {X : BasedThreeManifold} {V W : BasedSide X} {ψ : OpenPartialHomeomorph X.carrier E3}

/-- Off the ball of the bend the boundaries agree. -/
theorem mem_frontier_iff_of_isBendIn (hψ : IsBendIn ψ V.carrier W.carrier) {x : X.carrier}
    (hx : x ∉ ψ.symm '' closedBall 0 46) : x ∈ frontier W.carrier ↔ x ∈ frontier V.carrier := by
  have hC : IsClosed (ψ.symm '' closedBall 0 46) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono
      ((closedBall_subset_closedBall (by norm_num)).trans hψ.closedBall_subset))).isClosed
  have h : ∀ᶠ y in 𝓝 x, y ∈ W.carrier ↔ y ∈ V.carrier :=
    (hC.isOpen_compl.eventually_mem hx).mono fun y hy =>
      mem_iff_of_notMem_core hψ.mem_iff hψ.mem_iff_of_notMem fun hys =>
        le_of_not_gt fun hlt => hy ⟨ψ y, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hys⟩
  simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently]
  exact and_congr (frequently_congr h) (frequently_congr (h.mono fun _ => not_congr))

variable {C : Type u} [Category.{v} C] {S : SideFunctor X C} {T : BendTheory C}

/-- **The boundaries of a side before and after a bend** are surfaces before and after a bend. -/
theorem SideReading.isBendPair (R : SideReading S T) (hψ : IsBendIn ψ V.carrier W.carrier)
    {K : Cut (R.surface W)} {h : Diffeo (R.surface V) K.base}
    (hc : BoundsIn (R.incl W) K.curve (closure W.carrier ∩ ψ.symm '' closedBall 0 128))
    (hh : ∀ x y, R.incl V x = R.incl W y → R.incl V x ∉ ψ.symm '' closedBall 0 128 →
      h x = K.cap.toFun y) {r r' : ℝ} (hr : 128 ≤ r) (hrr' : r < r')
    (hr' : closedBall 0 r' ⊆ ψ.target) :
    IsBendPair (R.incl V) (R.incl W) K h (ψ.symm '' closedBall 0 r) (ψ.symm '' ball 0 r') := by
  have hi := (R.isSmoothEmbedding V).isEmbedding
  have ht : ∀ {p : E3}, ‖p‖ < r' → p ∈ ψ.target := fun hp => hr' (mem_closedBall_zero_iff.2 hp.le)
  have hfr : ∀ {p : E3}, ‖p‖ < r' →
      (ψ.symm p ∈ range (R.incl V) ↔ flat 1 (-1) p = 0) := fun hp => by
    rw [R.range_incl, mem_frontier_iff_flat hψ.mem_maximalAtlas (fun y hy => (hψ.mem_iff y hy).1)
      (ψ.map_target (ht hp)), ψ.right_inv (ht hp)]
  have hB : ∀ {s : ℝ}, s ≤ r → ψ.symm '' closedBall 0 s ⊆ ψ.symm '' closedBall 0 r := fun hs =>
    image_mono (closedBall_subset_closedBall hs)
  refine
    { isClosed := ((isCompact_closedBall 0 r).image_of_continuousOn (ψ.continuousOn_symm.mono
        ((closedBall_subset_closedBall hrr'.le).trans hr'))).isClosed
      isOpen := ψ.isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans hr')
      subset := image_mono (closedBall_subset_ball hrr')
      killed := fun {G} _ α hα => ?_
      isPreconnected := ?_
      curve_mem := fun t => ?_
      exists_old := fun x hx => ?_
      exists_new := fun b hb => ?_ }
  · -- the flat disc
    choose g hg using fun p : {p : E3 | flat 1 (-1) p ∈ ({0} : Set ℝ) ∧ ‖p‖ < r'} =>
      (hfr p.2.2).2 p.2.1
    have he : IsEmbedding (R.incl V ∘ g) := by
      rw [show R.incl V ∘ g = ψ.symm ∘ Subtype.val from funext hg]
      exact ψ.symm.isOpenEmbedding_restrict.isEmbedding.comp
        (IsEmbedding.inclusion fun p hp => ht hp.2)
    have hgc : Continuous g := hi.continuous_iff.2 he.continuous
    obtain ⟨ν, hν⟩ := exists_follows_flat hα ((convex_singleton (0 : ℝ)).starConvex rfl) hgc
    refine (killed_range (.of_comp hgc hi.continuous he) hν).mono ?_
    rintro x ⟨p, hp, hpx⟩
    have hp' := mem_ball_zero_iff.1 hp
    exact ⟨⟨p, (hfr hp').1 ⟨x, hpx.symm⟩, hp'⟩, hi.injective ((hg _).trans hpx)⟩
  · -- the ring
    rw [← hi.isInducing.isPreconnected_image, image_preimage_eq_inter_range]
    convert (isPreconnected_flat_ring (R := r') (by linarith : 0 ≤ r)).image ψ.symm
      (ψ.continuousOn_symm.mono fun p hp => ht hp.2.2) using 1
    refine Subset.antisymm ?_ (image_subset_iff.2 fun p hp => ⟨⟨mem_image_of_mem _
      (mem_ball_zero_iff.2 hp.2.2), ?_⟩, (hfr hp.2.2).2 hp.1⟩)
    · rintro _ ⟨⟨⟨p, hp, rfl⟩, hpB⟩, hpV⟩
      have hp' := mem_ball_zero_iff.1 hp
      exact ⟨p, ⟨(hfr hp').1 hpV, not_le.1 fun h => hpB
        (mem_image_of_mem _ (mem_closedBall_zero_iff.2 h)), hp'⟩, rfl⟩
    · rintro ⟨q, hq, hqp⟩
      have hq' := mem_closedBall_zero_iff.1 hq
      have := ψ.symm.injOn (ht (hq'.trans_lt hrr')) (ht hp.2.2) hqp
      linarith [hp.2.1, this ▸ hq']
  · obtain ⟨D, -, hDm, hD⟩ := hc
    rw [← hD]
    exact hB hr (hDm (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)).2
  · obtain ⟨b, hb⟩ := (R.range_incl V).ge ((mem_frontier_iff_of_isBendIn hψ fun h =>
      hx (hB (by linarith) h)).1 ((R.range_incl W).le (mem_range_self x)))
    exact ⟨b, hb, hh b x hb fun h => hx (hb ▸ hB hr h)⟩
  · obtain ⟨x, hx⟩ := (R.range_incl W).ge ((mem_frontier_iff_of_isBendIn hψ fun h =>
      hb (hB (by linarith) h)).2 ((R.range_incl V).le (mem_range_self b)))
    exact ⟨x, hx, hh b x hx.symm fun h => hb (hB hr h)⟩

end FurtherProofs.FloerNaturality

end
