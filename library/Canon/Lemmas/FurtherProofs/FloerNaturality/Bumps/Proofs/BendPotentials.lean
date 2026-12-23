/-
Potentials of local cocycles that live in the ball of a bend.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SurgeryLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.BendPairs

/-!
# Potentials in the ball of a bend

A bend changes the boundary of a side in a ball only, where it adds a handle to a disc.  A local
cocycle of the new surface that is trivial off the ball and on the circle of the handle gives one of
the old surface, which has a potential on the disc.  So off the circle the cocycle has a potential
that is `1` off the ball.

## Main result

* `FurtherProofs.FloerNaturality.IsBendPair.exists_potential`
-/

noncomputable section

open Set Filter Function Canon FloerAnalysis IsLocalCocycle
open scoped Topology

namespace FurtherProofs.FloerNaturality.IsBendPair

open BasedSurface SimpleClosedCurve.CutAndCap

variable {F F' : BasedSurface} {M : Type*} [TopologicalSpace M] {G : Type} [Group G]
  {i : C(F, M)} {i' : C(F', M)} {K : Cut F'} {h : Diffeo F K.base} {B B' : Set M}

open Classical in
/-- **Potentials off the circle.**  A local cocycle of the new surface that is trivial off the ball
and on the circle has a potential off the circle which is `1` off the ball. -/
theorem exists_potential (H : IsBendPair i i' K h B B') {α : F' → F' → G} (hα : IsLocalCocycle α)
    (h1 : ∀ x, i' x ∉ B → ∀ᶠ y in 𝓝 x, α x y = 1) (hk : Killed α K.curve.range) :
    ∃ u : F' → G, (∀ x, i' x ∉ B → u x = 1) ∧
      ∀ x ∉ K.curve.range, ∀ᶠ y in 𝓝 x, α x y = u x * (u y)⁻¹ := by
  have hC : IsOpen K.curve.rangeᶜ := K.curve.isCompact_range.isClosed.isOpen_compl
  -- the cocycle of the old surface
  obtain ⟨w, hw⟩ := exists_potential_band hα (bounds_ker_holonomy hα hk) K.cap.isAnnularBand_band
    K.cap.band_core
  obtain ⟨ψ, hψ, hψα⟩ := exists_cocycle_invFun (c := K.cap) hα hw
  obtain ⟨n, hn⟩ := H.killed (isLocalCocycle_comap hψ h.toDiffeomorph.continuous)
  let τ (x : F') : F := h.symm (K.cap.toFun x)
  have hτ (x) : h (τ x) = K.cap.toFun x := h.toDiffeomorph.apply_symm_apply _
  have hτc {x} (hx : x ∉ K.curve.range) : ContinuousAt τ x :=
    h.symm.toDiffeomorph.continuous.continuousAt.comp (contMDiffAt_toFun hx).continuousAt
  have hsymm (a) : h.symm (h a) = a := h.toDiffeomorph.symm_apply_apply a
  have hmem {x} (hx : x ∉ K.curve.range) (hxB : i' x ∈ B') : i (τ x) ∈ B' := by
    by_cases hxB' : i' x ∈ B
    · exact H.subset ((H.mem_iff hx).2 hxB')
    · exact (H.apply_symm hxB').symm ▸ hxB
  have key {x} (hx : x ∉ K.curve.range) (hxB : i' x ∈ B') :
      ∀ᶠ y in 𝓝 x, α x y = w x * n (τ x) * (w y * n (τ y))⁻¹ := by
    have h2 := hn (τ x) (hmem hx hxB)
    rw [(H.isOpen.preimage i.continuous).nhdsWithin_eq (hmem hx hxB)] at h2
    filter_upwards [(hτc hx).eventually h2, hC.mem_nhds hx] with y hy hyC
    rw [hτ, hτ, hψα x hx y hyC] at hy
    rw [hy]
    group
  -- on the ring about the ball the potential is constant
  obtain ⟨c, hc⟩ : ∃ c : G, ∀ x, i' x ∈ B' \ B → w x * n (τ x) = c := by
    by_cases hne : ∃ x, i' x ∈ B' \ B
    · obtain ⟨x₀, hx₀⟩ := hne
      let f (a : F) : G := w (K.cap.invFun (h a)) * n a
      have hf {x} (hx : i' x ∉ B) : f (τ x) = w x * n (τ x) := by
        simp only [f]
        rw [hτ, K.cap.leftInvOn (H.notMem_range hx)]
      let : TopologicalSpace G := ⊥
      have : DiscreteTopology G := ⟨rfl⟩
      have hcont : ContinuousOn f (i ⁻¹' (B' \ B)) := fun a ha => by
        obtain ⟨x, hx, hax⟩ := H.exists_new a ha.2
        have hxB : i' x ∈ B' \ B := hx ▸ ha
        have hxC := H.notMem_range hxB.2
        have hac : h a ∈ K.cap.centresᶜ := hax ▸ K.cap.mapsTo_toFun hxC
        have ht : Tendsto (fun b => K.cap.invFun (h b)) (𝓝 a) (𝓝 x) := by
          have h2 : K.cap.invFun (h a) = x :=
            (congrArg K.cap.invFun hax).trans (K.cap.leftInvOn hxC)
          have h3 : Tendsto (fun b => K.cap.invFun (h b)) (𝓝 a) (𝓝 (K.cap.invFun (h a))) :=
            (contMDiffAt_invFun hac).continuousAt.comp h.toDiffeomorph.continuous.continuousAt
          exact h2 ▸ h3
        refine (continuousAt_const (y := f a)).congr ?_ |>.continuousWithinAt
        filter_upwards [ht.eventually (key hxC hxB.1), ht.eventually (h1 x hxB.2),
          h.toDiffeomorph.continuous.continuousAt.preimage_mem_nhds
            (isOpen_compl_centres.mem_nhds hac)] with b h2 h3 hb
        have h4 : τ (K.cap.invFun (h b)) = b := by
          simp only [τ]
          rw [K.cap.rightInvOn hb, hsymm]
        rw [h3, eq_comm, mul_inv_eq_one, h4, ← hf hxB.2] at h2
        have h5 : τ x = a := by rw [← hsymm a, hax]
        rw [← h5, h2]
      refine ⟨f (τ x₀), fun x hx => ?_⟩
      rw [← hf hx.2]
      have hm {x} (hx : i' x ∈ B' \ B) : τ x ∈ i ⁻¹' (B' \ B) := by
        rw [mem_preimage, H.apply_symm hx.2]
        exact hx
      exact H.isPreconnected.constant hcont (hm hx) (hm hx₀)
    · exact ⟨1, fun x hx => absurd ⟨x, hx⟩ hne⟩
  refine ⟨fun x => if i' x ∈ B then w x * n (τ x) * c⁻¹ else 1, fun x hx => if_neg hx,
    fun x hx => ?_⟩
  have hu {x} (hx : i' x ∈ B') :
      (if i' x ∈ B then w x * n (τ x) * c⁻¹ else 1) = w x * n (τ x) * c⁻¹ := by
    split_ifs with hxB
    · rfl
    · rw [hc x ⟨hx, hxB⟩, mul_inv_cancel]
  by_cases hxB : i' x ∈ B'
  · filter_upwards [key hx hxB, (H.isOpen.preimage i'.continuous).mem_nhds hxB] with y h2 hy
    rw [hu hxB, hu hy, h2]
    group
  · have hxB' : i' x ∉ B := fun h => hxB (H.subset h)
    filter_upwards [h1 x hxB', (H.isClosed.isOpen_compl.preimage i'.continuous).mem_nhds hxB']
      with y h2 hy
    rw [if_neg hxB', if_neg hy, h2, inv_one, one_mul]

end FurtherProofs.FloerNaturality.IsBendPair

end
