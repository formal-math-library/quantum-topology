/-
Bordisms with handles of one index as surgeries one after the other.
-/
import Canon.Lemmas.Bordism.RegularInterval
import Canon.Lemmas.Bordism.UpsideDown
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.FloerTheory.NegativeDefinite.Frame.Proofs.Trace.AdaptedHeight
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.OneSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.AdaptedCut
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SaddlePotential
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Collared
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Join
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Surgeries

/-!
# Handles as surgeries

A bordism between connected three-manifolds all of whose handles have index one, or all index two,
is cut between its critical values into bordisms with a single handle.  These are surgeries on
framed zero-spheres, or on framed knots.

## Main results

* `FurtherProofs.InvolutiveCobordism.connectedSpace_outEnd`: the outgoing end is connected.
* `FurtherProofs.InvolutiveCobordism.isSurgerySequence_of_single`: the surgeries.
-/

open scoped Manifold ContDiff Topology
open Set FloerAnalysis FurtherProofs.RibbonDiagrams
open FurtherProofs.DInvariant

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}

/-- **The outgoing end is connected** if the incoming one is and the handles have index one and
two. -/
theorem connectedSpace_outEnd [ConnectedSpace M.carrier] (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x ∈ ({1, 2} : Set ℕ)) : ConnectedSpace N.carrier := by
  have : ConnectedSpace W.carrier := FloerTheory.NegativeDefinite.connectedSpace_of_indices W F
    fun x hx => by rcases hF x hx with h | h <;> rw [h] <;> norm_num
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (3 + 1)) W.carrier
  have : PathConnectedSpace W.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hd : ∀ w : W.upsideDown.carrier,
      Manifold.IsCriticalPoint (𝓡∂ (3 + 1)) F.upsideDown.toFun w →
      2 ≤ Manifold.morseIndexB (𝓡∂ (3 + 1)) F.upsideDown.toFun w := fun w hw => by
    have hw' := (Manifold.isCriticalPoint_const_sub_iff 1).1 hw
    have hadd := F.morseIndexB_upsideDown_add hw'
    have hle : Manifold.morseIndexB (𝓡∂ (3 + 1)) F.toFun w ≤ 2 := by
      rcases hF w hw' with h | h
      exacts [h.le.trans one_le_two, h.le]
    omega
  obtain ⟨y, -⟩ := F.upsideDown.exists_joined_inEnd hd (W.inEnd (Classical.arbitrary M.carrier))
  have : PathConnectedSpace N.carrier :=
    ⟨⟨y⟩, fun y y' => F.upsideDown.joined_of_joined_inEnd hd (y := y) (y' := y')
      (PathConnectedSpace.joined (W.outEnd y) (W.outEnd y'))⟩
  infer_instance

/-- The values at points off the ends lie strictly between zero and one. -/
theorem apply_mem_Ioo (F : BordismB.AdaptedMorseFunction W) {x : W.carrier}
    (hx : x ∉ (𝓡∂ (3 + 1)).boundary W.carrier) : F.toFun x ∈ Ioo (0 : ℝ) 1 := by
  rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hx
  exact ⟨(F.mem_Icc x).1.lt_of_ne fun e => hx (Or.inl e.symm),
    (F.mem_Icc x).2.lt_of_ne fun e => hx (Or.inr e)⟩

/-- Without handles the ends are diffeomorphic. -/
theorem diffeomorphic_of_regular (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, ¬Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x) :
    M.orientation.Diffeomorphic N.orientation := by
  obtain ⟨G, δ, hh, hcr, -⟩ := FloerTheory.NegativeDefinite.exists_collared_adapted W F
  obtain ⟨ψ, hψ, -⟩ := W.exists_equiv_ofDiffeo_of_mfderiv_ne_zero (a := 0) (b := 1) one_pos
    G.contMDiff_toFun ⟨δ, hh.pos, fun p hp => by rw [hh.inCollar p hp, zero_add]⟩
    ⟨δ, hh.pos, hh.outCollar⟩ (fun x hx => apply_mem_Ioo G hx)
    fun x hx => hF x ((hcr x).1 ⟨G.contMDiff_toFun.mdifferentiable (by simp) x, hx⟩)
  exact ⟨ψ, hψ⟩

/-- A bordism with one handle, of index one, is a surgery on a framed zero-sphere. -/
theorem isOneHandleSurgery_of_ncard [ConnectedSpace M.carrier] [ConnectedSpace N.carrier]
    (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = 1)
    (h : {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard = 1) : IsOneHandleSurgery M N := by
  obtain ⟨p, hp⟩ := ncard_eq_one.1 h
  have : ConnectedSpace W.carrier := FloerTheory.NegativeDefinite.connectedSpace_of_indices W F
    fun x hx => (hF x hx).trans_ne one_ne_zero
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ (3 + 1)) W.carrier
  have : PathConnectedSpace W.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let X : BasedThreeManifold := { M with basepoint := Classical.arbitrary M.carrier }
  let X' : BasedThreeManifold := { N with basepoint := Classical.arbitrary N.carrier }
  let P : Piece X X' :=
    { cob := { bordism := W, arc := (PathConnectedSpace.joined _ _).somePath }, fn := F.toFun }
  exact ⟨inferInstance, Piece.HasIndices.exists_isSurgery (P := P)
    ⟨Piece.isHeight_toFun P.cob F, hF⟩ (show p ∈ {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} by
      rw [hp]; rfl) fun x hx => hp.le hx⟩

/-- **Handles of one index as surgeries.**  If a single handle of index `i` is a surgery of the
kind `r`, handles of index `i` are as many such surgeries. -/
theorem isSurgerySequence_of_single
    {r : BordismB.ClosedOrientedManifold 3 → BordismB.ClosedOrientedManifold 3 → Prop} {i : ℕ}
    (hi : i ∈ ({1, 2} : Set ℕ))
    (hr : ∀ {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N} [ConnectedSpace M.carrier]
      [ConnectedSpace N.carrier] (F : BordismB.AdaptedMorseFunction W),
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
        Manifold.morseIndexB (𝓡∂ 4) F.toFun x = i) →
      {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard = 1 → r M N)
    {k : ℕ} [ConnectedSpace M.carrier] (F : BordismB.AdaptedMorseFunction W)
    (hF : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x →
      Manifold.morseIndexB (𝓡∂ 4) F.toFun x = i)
    (hk : {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x}.ncard = k) :
    IsSurgerySequence r k M N := by
  have hfin := BordismPresentation.finite_setOf_isCriticalPoint F.contMDiff_toFun F.nondegenerate
  induction k generalizing M with
  | zero =>
    exact diffeomorphic_of_regular F fun x hx => ((ncard_eq_zero hfin).1 hk).le hx
  | succ k ih =>
    set C := {x | Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun x} with hC
    have hval : ∀ x ∈ C, F.toFun x ∈ Ioo (0 : ℝ) 1 := fun x hx => apply_mem_Ioo F
      (ModelWithCorners.disjoint_interior_boundary.notMem_of_mem_left (F.isInteriorPoint x hx))
    obtain ⟨p, hp, hmin⟩ := exists_min_image C F.toFun hfin (nonempty_of_ncard_ne_zero (by omega))
    -- a level between the lowest critical value and the others
    obtain ⟨c, hpc, hc₁, hnext⟩ :
        ∃ c, F.toFun p < c ∧ c < 1 ∧ ∀ x ∈ C \ {p}, c < F.toFun x := by
      have h : ∀ᶠ c in 𝓝[>] F.toFun p, ∀ x ∈ C \ {p}, c < F.toFun x :=
        hfin.sdiff.eventually_all.2 fun x hx => nhdsWithin_le_nhds (eventually_lt_nhds
          ((hmin x hx.1).lt_of_ne fun e => hx.2 (F.injOn hp hx.1 e).symm))
      obtain ⟨c, hc, hc₁, hpc⟩ := (h.and (((eventually_lt_nhds (hval p hp).2).filter_mono
        nhdsWithin_le_nhds).and self_mem_nhdsWithin)).exists
      exact ⟨c, hpc, hc₁, hc⟩
    obtain ⟨L, W₁, W₂, j₁, j₂, F₁, F₂, hG, hr₁, hr₂, hC₁, hI₁, hC₂, hI₂⟩ :=
      F.exists_isGluing_of_regular ((hval p hp).1.trans hpc) hc₁ fun x e hx => by
        by_cases h : x = p
        · exact hpc.ne (h ▸ e)
        · exact (hnext x ⟨hx, h⟩).ne e.symm
    have hlow : C ∩ {x | F.toFun x ∈ Ioo 0 c} = {p} :=
      Subset.antisymm (fun x hx => by_contra fun h => lt_asymm hx.2.2 (hnext x ⟨hx.1, h⟩))
        (singleton_subset_iff.2 ⟨hp, (hval p hp).1, hpc⟩)
    have hhigh : C ∩ {x | F.toFun x ∈ Ioo c 1} = C \ {p} :=
      Subset.antisymm (fun x hx => ⟨hx.1, fun e => lt_asymm hx.2.1 (e ▸ hpc)⟩)
        fun x hx => ⟨hx.1, hnext x hx, (hval x hx.1).2⟩
    have hF₁ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₁.toFun w →
        Manifold.morseIndexB (𝓡∂ 4) F₁.toFun w = i := fun w hw =>
      (hI₁ w hw).trans (hF _ (hC₁.le hw).1)
    have hF₂ : ∀ w, Manifold.IsCriticalPoint (𝓡∂ 4) F₂.toFun w →
        Manifold.morseIndexB (𝓡∂ 4) F₂.toFun w = i := fun w hw =>
      (hI₂ w hw).trans (hF _ (hC₂.le hw).1)
    have : ConnectedSpace L.carrier := connectedSpace_outEnd F₁ fun w hw => hF₁ w hw ▸ hi
    refine ⟨L, hr F₁ hF₁ ?_, ih F₂ hF₂ ?_ ?_⟩
    · rw [hC₁, ← hC, hlow, ncard_preimage_of_injective_subset_range hG.injective_left,
        ncard_singleton]
      exact singleton_subset_iff.2 (hr₁ ▸ hpc.le)
    · rw [hC₂, ← hC, hhigh, ncard_preimage_of_injective_subset_range hG.injective_right,
        ncard_sdiff_singleton_of_mem hp, hk]
      · rfl
      · exact hr₂ ▸ fun x hx => (hnext x hx).le
    · exact BordismPresentation.finite_setOf_isCriticalPoint F₂.contMDiff_toFun F₂.nondegenerate

end FurtherProofs.InvolutiveCobordism

end
