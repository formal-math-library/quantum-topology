/-
Lifts over the marked tube at infinity of a cobordism of foams.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.FurtherTheorems.DottedFoams.Dilation
import Canon.Lemmas.FurtherTheorems.DottedFoams.LiftHomotopy
import Canon.Lemmas.FurtherTheorems.DottedFoams.LinkPush

/-!
# Lifts over the marked tube

The marked tube of a cobordism of foams is at each time a ball at infinity, whose radius may vary.
Less the Hopf links and the band it is deformed into a compact set at any given time which avoids
the link there.  So the lifts of a bundle over it are determined by their restrictions to that set.

## Main results

* `FurtherTheorems.DottedFoams.exists_markedRegion`: the compact set.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace InstantonWeb GaugeAnalysis.EmptyWebFlat

noncomputable section

namespace FurtherTheorems.DottedFoams

variable {S : Set CylinderSpace} {ρ : ℝ → ℝ}

/-- The regular points of the marked tube off the band. -/
theorem markedTube_diff
    (hS : ∀ p : CylinderSpace, p.2 ∈ fromInfinity '' Metric.closedBall 0 (ρ p.1) →
      (p ∈ S ↔ p.2 ∈ sharpSet Web.empty (ρ p.1))) :
    markedTube ρ \ (S ∪ hopfBand ρ) = {p | p.2 ∈ offArc (ρ p.1)} := by
  ext p
  refine and_congr_right fun hp => not_congr (or_congr_left (hS p ?_))
  exact image_mono Metric.ball_subset_closedBall hp

/-- Dilations bring the marked balls to one size. -/
theorem continuousOn_dilate_div (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) (r : ℝ) :
    ContinuousOn (fun p : CylinderSpace => dilate (r / ρ p.1) p.2)
      (univ ×ˢ range fromInfinity) := by
  have h : Continuous fun p : CylinderSpace => (r / ρ p.1, p.2) :=
    (continuous_const.div (hρ.comp continuous_fst) fun p => (hρ0 p.1).ne').prodMk continuous_snd
  have hm : MapsTo (fun p : CylinderSpace => (r / ρ p.1, p.2)) (univ ×ˢ range fromInfinity)
      (univ ×ˢ range fromInfinity) := fun _ hp => ⟨mem_univ _, hp.2⟩
  have hc := continuousOn_dilate.comp h.continuousOn hm
  exact hc

/-- The regular points of the marked tube off the band form an open set. -/
theorem isOpen_offArc_tube (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t) :
    IsOpen {p : CylinderSpace | p.2 ∈ offArc (ρ p.1)} := by
  have h := (continuousOn_dilate_div hρ hρ0 1).isOpen_inter_preimage
    (isOpen_univ.prod (GaugeAnalysis.WebAtlas.signedPoint_false ▸
      (isOpenEmbedding_signedPoint _).isOpen_range)) (isOpen_offArc one_pos)
  convert h using 1
  ext p
  constructor
  · intro hp
    obtain ⟨y, -, hy⟩ := hp.1
    refine ⟨⟨mem_univ _, y, hy⟩, ?_⟩
    have := dilate_mem_offArc (one_div_pos.2 (hρ0 p.1)) hp
    rwa [one_div_mul_cancel (hρ0 p.1).ne'] at this
  · rintro ⟨⟨-, y, hy⟩, hp⟩
    rw [mem_preimage, ← hy, dilate_fromInfinity] at hp
    rw [mem_ofPred_eq, ← hy]
    refine (fromInfinity_smul_mem_offArc (one_div_pos.2 (hρ0 p.1))).1 ?_
    rwa [one_div_mul_cancel (hρ0 p.1).ne']

/-- **A compact set determines the lifts over the marked tube.**  Where the singular set in the
closed balls at infinity is the Hopf link, there is a compact set of regular points at the time `t`
such that lifts over the marked tube are isomorphic if they are so near that set. -/
theorem exists_markedRegion (hρ : Continuous ρ) (hρ0 : ∀ t, 0 < ρ t)
    (hS : ∀ p : CylinderSpace, p.2 ∈ fromInfinity '' Metric.closedBall 0 (ρ p.1) →
      (p ∈ S ↔ p.2 ∈ sharpSet Web.empty (ρ p.1))) (t : ℝ) :
    ∃ T : Set CylinderSpace, IsCompact T ∧ Disjoint T S ∧ (∀ p ∈ T, p.1 = t) ∧
      ∀ (A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod (𝓡 3)) CylinderSpace S) (P : BifoldBundle A)
        (L L' : SpinLift P (markedTube ρ \ (S ∪ hopfBand ρ))) (X : Set _),
        T ⊆ X → L.IsCompatible L' (X ∩ (markedTube ρ \ (S ∪ hopfBand ρ))) (fun _ _ => 1) →
          L.IsCompatible L' (markedTube ρ \ (S ∪ hopfBand ρ)) fun _ _ => 1 := by
  obtain ⟨F, T, hT, hTb, hTl, h0, h1⟩ := exists_push (hρ0 t)
  refine ⟨{t} ×ˢ T, isCompact_singleton.prod hT, disjoint_left.2 fun p hp h => ?_,
    fun p hp => hp.1, fun A P L L' X hX hc => ?_⟩
  · obtain ⟨ht, hp⟩ := hp
    rw [mem_singleton_iff] at ht
    exact disjoint_left.1 hTl hp (ht ▸ (hS p (ht ▸ hTb hp)).1 h)
  · have e := markedTube_diff hS
    let O : Opens CylinderSpace := ⟨markedTube ρ \ (S ∪ hopfBand ρ), e ▸ isOpen_offArc_tube hρ hρ0⟩
    have hO : Disjoint (O : Set CylinderSpace) S := disjoint_left.2 fun p hp h => hp.2 (Or.inl h)
    have hm : ∀ p : O, p.1.2 ∈ offArc (ρ p.1.1) := fun p => e.subset p.2
    have hr : ∀ {r : ℝ} {p : ThreeSphere}, p ∈ offArc r → p ∈ range fromInfinity := fun hp =>
      image_subset_range _ _ hp.1
    -- the tube is brought to the size at the time `t`, pushed there and brought back
    have hP : ∀ p : O, dilate (ρ t / ρ p.1.1) p.1.2 ∈ offArc (ρ t) := fun p => by
      have := dilate_mem_offArc (div_pos (hρ0 t) (hρ0 p.1.1)) (hm p)
      rwa [div_mul_cancel₀ _ (hρ0 p.1.1).ne'] at this
    let τ : unitInterval × O → ℝ := fun q => (1 - q.1) * q.2.1.1 + q.1 * t
    let Q : unitInterval × O → offArc (ρ t) := fun q => F (q.1, ⟨_, hP q.2⟩)
    have hτ : Continuous τ := by fun_prop
    have hPc : Continuous fun q : unitInterval × O => dilate (ρ t / ρ q.2.1.1) q.2.1.2 :=
      (continuousOn_dilate_div hρ hρ0 (ρ t)).comp_continuous (by fun_prop) fun q =>
        ⟨mem_univ _, hr (hm q.2)⟩
    have hQ : Continuous Q := F.continuous.comp (continuous_fst.prodMk (hPc.subtype_mk _))
    have hg : Continuous fun q => dilate (ρ (τ q) / ρ t) (Q q) :=
      continuousOn_dilate.comp_continuous (((hρ.comp hτ).div_const _).prodMk
        (continuous_subtype_val.comp hQ)) fun q => ⟨mem_univ _, hr (Q q).2⟩
    have hgm : ∀ q, ((τ q, dilate (ρ (τ q) / ρ t) (Q q)) : CylinderSpace) ∈ O := fun q =>
      e.superset <| by
        have := dilate_mem_offArc (div_pos (hρ0 (τ q)) (hρ0 t)) (Q q).2
        rwa [div_mul_cancel₀ _ (hρ0 t).ne'] at this
    refine isCompatible_of_homotopy hO ⟨_, (hτ.prodMk hg).subtype_mk hgm⟩
      (fun p => Subtype.ext (Prod.ext ?_ ?_)) (T := X) (fun p => hX ⟨?_, ?_⟩) hc
    · simp [τ]
    · obtain ⟨y, hy⟩ := hr (hm p)
      have h : (Q (0, p) : ThreeSphere) = dilate (ρ t / ρ p.1.1) p.1.2 :=
        congrArg Subtype.val (h0 _)
      have hτ0 : τ (0, p) = p.1.1 := by simp [τ]
      change dilate (ρ (τ (0, p)) / ρ t) (Q (0, p)) = p.1.2
      rw [h, hτ0, ← hy, dilate_fromInfinity, dilate_fromInfinity, smul_smul,
        div_mul_div_cancel₀ (hρ0 t).ne', div_self (hρ0 p.1.1).ne', one_smul]
    · simp [τ]
    · obtain ⟨y, hy⟩ := hr (Q (1, p)).2
      have hτ1 : τ (1, p) = t := by simp [τ]
      change dilate (ρ (τ (1, p)) / ρ t) (Q (1, p)) ∈ T
      rw [hτ1, div_self (hρ0 t).ne', ← hy, dilate_fromInfinity, one_smul, hy]
      exact h1 _

end FurtherTheorems.DottedFoams
