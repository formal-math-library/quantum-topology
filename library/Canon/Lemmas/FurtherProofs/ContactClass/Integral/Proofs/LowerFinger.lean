/-
Lemmas only: small guarded fingers of the lower circles join the windows of vertices.
-/
import Canon.Lemmas.FloerTheory.HFInvariance.Isotopy.Proofs.LowerMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.NearCrossings
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.CarriedMoves
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.GenericStage
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerCarriedTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.LowerFingerTriple

/-!
# Small fingers of the lower circles and windows

Let the upper circles of a vertex follow a frame, and let a guarded system beside them that avoids
the tether have a small finger.  Then moves over the integers join the windows of the frame at the
vertices before and after the finger.

## Main results

* `FurtherProofs.ContactClass.eventually_leadsTo_finger_lower`: small fingers.
-/

open Set Function Filter Topology Canon HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.MOV FloerAnalysis.Isotopy FloerTheory
open FarFloer.Signs (IsTangencyAt isCircleSystem_curve iUnion_range_comp_exp iUnion_range_core)
open FurtherProofs.FloerNaturality
open Complex (I)
open Manifold3 (circleSet)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold} {s : X.SpinClass}
  {n : FloerVertex X Flavour.hat s} {hg : 0 < n.diagram.genus} {κ : Type*} [Finite κ]
  {Z : Set n.diagram.Surface} {Ψ : κ → OpenPartialHomeomorph n.diagram.Surface ℂ}
  {b : Fin (n.diagram.genus + 1 - 1) → Circle → n.diagram.Surface}

/-- **Small guarded fingers of the lower circles** lead from the one wave to the other. -/
theorem eventually_leadsTo_finger_lower (hΨ : IsFrame Z Ψ) (hw : n.diagram.basepoint ∈ Z)
    (hb : IsSystem (range (n.stage hg).diagram.w) b) (hbF : Follows Z Ψ I (circleSet b))
    {F : Fin (n.diagram.genus + 1 - 1) → ℝ × ℝ → n.diagram.Surface} {r : ℝ}
    {i : Fin (n.diagram.genus + 1 - 1)} {u : ℝ} {q : ℝ → ℝ} {ρ : ℝ} {Q : Set n.diagram.Surface}
    (hQ : Q.Finite) (hguard : IsGuard X.orientation Flavour.hat s (n.stage hg) (bandCurve F 0) b Q)
    (hF : IsBandFamily (tether Z Ψ I ∪ Q) F)
    (ht : IsTangencyAt F (fun _ u => r * Real.sin u) (fun i => b i ∘ Circle.exp) i u q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), LeadsTo (n.stage hg) (JoinsSquares (A := n.stage hg) (s := s) Ψ)
      (bandCurve F (-(c * r), 0)) b (bandCurve F (c * r, 0)) b := by
  have := SmoothEmbedding.isManifold_real n.diagram.Surface
  have hside := (n.isOver_stage hg).isSide
  have hcl : IsClosed (circleSet b) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hb.isSmoothEmbedding i).contMDiff.continuous).isClosed
  have hoff : ∀ v : ℝ × ℝ, |v.1| + |v.2| < 1 →
      Disjoint (tether Z Ψ I ∪ Q) (circleSet (bandCurve F v)) := fun v hv => by
    refine disjoint_left.2 fun p hp h => ?_
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    rw [hF.range_bandCurve] at hk
    obtain ⟨t, rfl⟩ := hk
    exact (hF.isCircleSystem_waveGraph hv).notMem k t hp
  have hguard' := isGuard_union (C := corners Ψ) hguard ((hoff 0 (by simp)).mono_left
    ((corners_subset_tether Z Ψ Complex.I_pow_four).trans subset_union_left))
    (disjoint_corners hbF Complex.I_pow_four)
  -- a generic surface near the crossings
  have hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun t : ℝ => b k (Circle.exp t) := fun k =>
    (hb.isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp
  have hfin : (circleSet b ∩ circleSet (bandCurve F 0)).Finite := by
    have h := (ht.exists_crossings hF (isCircleSystem_curve (isCurveFamily_of_isSystem hb) hsm)
      (U := fun _ => univ) fun _ => univ_mem).1
    rwa [iUnion_range_comp_exp, iUnion_range_core (b := bandCurve F 0) fun k t => by
      rw [hF.bandCurve_exp (by simp), wave]; simp] at h
  obtain ⟨S, _, _, _, _, ψ, hψ, U, hU, hPU, hsph⟩ := exists_generic_surface (n.stage hg) hside
    (fun i => (hb.isSmoothEmbedding i).contMDiff.continuous) hb.disjoint hfin
  have hF' : IsBandFamily (range (carriedStage (n.stage hg) hψ).diagram.w ∪
      ψ '' (Q ∪ corners Ψ)) fun i => ψ ∘ F i := by
    refine isBandFamily_carried ψ hF ?_
    rintro x (⟨_, h⟩ | ⟨y, hy, h⟩)
    · exact .inl (.inl (ψ.injective h ▸ hw))
    · exact ψ.injective h ▸ hy.elim .inr fun h =>
        .inl (corners_subset_tether Z Ψ Complex.I_pow_four h)
  have key := eventually_isSignedTriple_finger_lower (A := carriedStage (n.stage hg) hψ) (s := s)
    (b := fun i => ψ ∘ b i) hside ((hQ.union (finite_corners Ψ)).image ψ)
    (isGuard_carried hguard') hF' (isTangencyAt_carried ψ hF hsm ht) (0 : Fin 1)
  have near := eventually_inter_bandCurve_subset hF hcl hU hPU
  have hlim : ∀ σ : ℝ, Tendsto (fun c : ℝ => (σ * (c * r), (0 : ℝ))) (𝓝[>] 0) (𝓝 0) := fun σ => by
    refine (Continuous.tendsto' ?_ 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    fun_prop
  have hsmall : ∀ᶠ c in 𝓝[>] (0 : ℝ), |c * r| < 1 := nhdsWithin_le_nhds
    ((Continuous.tendsto' (by fun_prop : Continuous fun c : ℝ => |c * r|) 0 0
      (by simp)).eventually_lt_const one_pos)
  filter_upwards [key, (hlim 1).eventually near, (hlim (-1)).eventually near, hsmall]
    with c hc h1 h2 hcr
  rw [one_mul] at h1
  rw [neg_one_mul] at h2
  have hsphere : ∀ {v : ℝ × ℝ}, circleSet b ∩ circleSet (bandCurve F v) ⊆ U →
      IsSphereFreePair (fun i => ψ ∘ bandCurve F v i) fun i => ψ ∘ b i := fun h f f' hf hf' e h0 =>
    hsph _ (fun i j => (inter_subset_inter (subset_iUnion (fun i => range (b i)) i)
      (subset_iUnion (fun i => range (bandCurve F _ i)) j)).trans h) f f' hf hf' e h0.symm
  refine leadsTo_of_isSignedTriple_lower hΨ hw hbF
    ((hoff (-(c * r), 0) (by simpa using hcr)).mono_left subset_union_left)
    ((hoff (c * r, 0) (by simpa using hcr)).mono_left subset_union_left) hψ (hsphere h2)
    (hsphere h1) (hguard.moveLower hQ hb ?_) fun g g' => ?_
  · refine (show IsBandFamily (range (n.stage hg).diagram.w ∪ Q) F from ⟨hF.isBand,
      hF.eq_of_apply_eq, fun i p hp h => hF.notMem i p hp (h.imp_left ?_)⟩)
        |>.isSmoothCircleIsotopy_bandCurve (by simp) (by simpa using hcr)
    rintro ⟨_, h⟩
    exact .inl (h ▸ hw)
  · obtain ⟨hbc, h3, Q', hQ', hΔ⟩ := hc g g'
    obtain ⟨Δ⟩ := (lowerStageTriple g g' hbc h3).nonempty_multiAnalyticData
    exact ⟨hbc, h3, Δ, Q', hQ', hΔ Δ⟩

end FurtherProofs.ContactClass

end
