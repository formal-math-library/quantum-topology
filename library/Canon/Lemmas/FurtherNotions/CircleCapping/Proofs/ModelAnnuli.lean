/-
Annuli to which all others can be moved.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Alone
import Canon.Lemmas.FurtherNotions.CircleCapping.Capped
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Exists
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Lifts
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Classification
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Teichmuller

/-!
# Annuli at ends

Ends of a thick surface that are alone on their boundary circles extend to disjoint annuli, and any
two systems of such annuli differ by an isotopy relative to the collars.

## Main results

* `FurtherNotions.CircleCapping.exists_isModel`
-/

open ChainFactorization Set Function Topology Manifold OpenClosedTFT StatementNotions.OpenModuli
open StableMappingClass.EarleEells
open scoped ContDiff unitInterval

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

attribute [local instance] inhabitedExtendedSimplex

open SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {κ : Type} {Y : SurfaceFamily α β 0}
  {s : κ → Fin α.numOpen ⊕ Fin β.numOpen}

/-- A half disc that follows itself is alone on its boundary circle. -/
theorem eq_of_next_eq {R r : ℝ} {o : Manifold.Orientation (𝓡∂ 2) Y.carrier}
    {e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → Y.carrier} (hR : 8 < R)
    (he : IsEnds R o e) (h : ∀ k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → Y.ends default k z = e k z)
    {M : CappedSurface (Fin α.numOpen ⊕ Fin β.numOpen)} {j : Y.carrier → M.carrier}
    (hM : IsClosing o e r M j) (hr : 8 ≤ r) {k i : Fin α.numOpen ⊕ Fin β.numOpen}
    (hk : Y.next k = k) (hi : M.cap i (edgePoint 0) ∈
      connectedComponentIn ((𝓡∂ 2).boundary M.carrier) (M.cap k (edgePoint 0))) : i = k := by
  have h1 : ‖(edgePoint 8).1‖ = 8 := by rw [norm_edgePoint]; norm_num
  have h2 : ‖(edgePoint (-8)).1‖ = 8 := by rw [norm_edgePoint]; norm_num
  have h3 : M.arcs.succ k = k := by
    rw [CappedSurface.succ_eq_iff hM.isLocalDiffeomorph hM.injective hM.range_eq (c := 8)
      (by norm_num) (hM.apply_end k _ (by rw [h2]; norm_num) (h2.trans_le hr))
      (hM.apply_end k _ (by rw [h1]; norm_num) (h1.trans_le hr))]
    have h5 := he.edge_mem_boundary k (u := -8) (by norm_num) (by norm_num [hR])
    have h6 := he.edge_mem_boundary k (u := 8) (by norm_num) (by norm_num [hR])
    rw [mem_connectedComponentIn_iff (x := ⟨_, h5⟩) (y := ⟨_, h6⟩),
      mk_wide_edgePoint hR he h k (by norm_num) rfl, mk_wide_edgePoint hR he h k (by norm_num) rfl,
      if_neg (by norm_num), if_pos (by norm_num)]
    exact next_eq_iff.1 hk
  exact ((M.sameCycle_of_mem hi).eq_of_left h3).symm

/-- **Annuli at ends** that are alone on their boundary circles exist and are unique up to
isotopy. -/
theorem exists_isModel (hY : Y.IsThick) (hs : Injective s)
    (h : ∀ k, Y.next (s k) = s k) : ∃ g, IsModel Y s g := by
  obtain ⟨o, ho⟩ := Y.exists_isComplexOrientation default
  obtain ⟨R, e, hR, he, hYe⟩ := hY.exists_isEnds ho
  obtain ⟨r, hr, hrR⟩ := exists_between hR
  obtain ⟨M, j, hj, hji, hjo, hjr, hje⟩ := he.exists_cappedSurface (by linarith) hrR
  have hM : IsClosing o e r M j := ⟨hj, hji, hjo, hjr, hje⟩
  have : Finite κ := .of_injective s hs
  have h0 : (𝓡∂ 2).symm 0 = edgePoint 0 := Subtype.ext (by
    rw [edgePoint_val, zero_smul, HalfSpace.val_symm (by simp)])
  obtain ⟨c, hc, hch⟩ := exists_isCollars (s := s) isLocalDiffeomorph_halfDisc
    injective_halfDisc preserves_halfDisc (by norm_num)
    (fun y hy => height_halfDisc_lt (by linarith)) hr hs fun k i hi =>
      eq_of_next_eq hR he hYe hM hr.le (h k) (by rwa [h0] at hi)
  obtain ⟨hg₀, hgM⟩ := hc.isAnnuli hr hch
  obtain ⟨g, hg, hgj⟩ := hg₀.exists_lift hgM hM hr.le le_rfl le_rfl (by norm_num)
  have hgc : ∀ k, ∀ x ∈ annulus 1, j (g k x) = c k (cylinderPoint (toComplex x.1)) :=
    fun k x hx => hgj k x ⟨by linarith [hx.1], hx.2⟩
  have hK : j ⁻¹' discs M 8 = Y.collars := by
    rw [hM.preimage_discs hr.le, collars_eq fun b => Subsingleton.elim default b ▸ hYe]
  have hD := isClopen_isExceptional (M := Y.carrier)
  refine ⟨g, ⟨r, 1 / 2, o, e, hr, by norm_num, isEnds_mono he hrR.le, hYe, hg⟩, ?_,
    fun φ hφ hφg => ?_, fun h ⟨R', ρ, o', e', hR', hρ, he', hYe', hh⟩ => ?_⟩
  · have hDc : IsCompact {x : Y.carrier | IsExceptional x} :=
      (he.isCompact 8 (by norm_num) hR).of_isClosed_subset hD.1 fun x hx hx' => by
        obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hx'
        exact he.not_isExceptional i hz.1 (hz.2.trans hR) hx
    rw [fixedPart, union_right_comm, ← hK]
    exact hM.hasExtensions hc hr hch hgc Y.nonempty_freeBoundary hD hDc fun y hy =>
      ⟨⟨fun f => hy (.inl ⟨f⟩)⟩, ⟨fun f => hy (.inr ⟨f.trans annulusHomeo⟩)⟩⟩
  · obtain ⟨F, h0, h1, hF⟩ := hφ
    obtain ⟨ψ, hψ, h⟩ := exists_mem_isotopyGroup_union hD (hM.mem_isotopyGroup hc hr hch hgc
      (φ := φ) ⟨F, h0, h1, fun t x hx => hF t x (.inl (hK.le hx))⟩ hφg)
    obtain rfl : ψ = φ := Equiv.ext fun x => by
      by_cases hx : IsExceptional x
      · rw [(h x).1 hx, ← h1, hF 1 x (.inr hx)]
      · exact (h x).2 hx
    rwa [fixedPart, union_right_comm, ← hK]
  · obtain ⟨t, ht, -, hh'⟩ := hh.exists_of_isEnds (by linarith) he hR he' hR'
      fun i z hz hz' => (hYe i z hz hz').symm.trans (hYe' i z hz hz')
    rw [← hK]
    exact hM.exists_mem_isotopyGroup hr hc hch hgc hh' ht hρ

end FurtherNotions.CircleCapping
