/-
The levels along which a tangle of the model triangle or square can be cut.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalCut
import Canon.Other.Proofs.Lemmas.Skein.StripModel.Levels

/-!
# Cut levels

On the model triangle and square the proofs cut tangles along a level of the strip coordinates.
There a level is a cut level when the derivative of the first coordinate along the curves does not
vanish over it, the framing points upwards and different points have different heights.  These are
the tangles whose framing points upwards over the level and which have bands vertically transverse
to it.

## Main definitions and results

* `Published2.Links.StatedTangle.levelCurve b a`: the points of the model at the level `a`.
* `Published2.Links.StatedTangle.isTransverseAtB_levelCurve_iff`: transversality to a level.
* `Published2.Links.StatedTangle.isCutLevel_iff`: cut levels and vertical transversality.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge
open Canon.Skein.StripModel Canon.Skein.Bigon
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {b : Bool} {a : ℝ}

/-- The points of the model triangle or square at the level `a`. -/
def levelCurve (b : Bool) (a : ℝ) : Set (surface b).punctured := {x | (coordAt b (x, 0)).1 = a}

theorem mem_levelCurve_iff {q : (surface b).punctured × ℝ} :
    q.1 ∈ levelCurve b a ↔ (coordAt b q).1 = a := Iff.rfl

theorem isClosed_levelCurve (b : Bool) (a : ℝ) : IsClosed (levelCurve b a) :=
  isClosed_eq (continuous_fst.comp ((contMDiff_coordAt b).continuous.comp
    (continuous_id.prodMk continuous_const))) continuous_const

/-- **Transversality to a level** is a movement of the level. -/
theorem isTransverseAtB_levelCurve_iff (h0 : a ≠ 0) (h1 : a ≠ 1)
    {γ : ℝ → (surface b).punctured × ℝ} {t : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ t)
    (ht : (γ t).1 ∈ levelCurve b a) :
    IsTransverseAtB (𝓡∂ 2) (levelCurve b a) (fun u => (γ u).1) t ↔
      (coordDeriv b (γ t) (curveVelocity thickeningModel γ t)).1 ≠ 0 := by
  have hd : HasDerivAt (fun u => coordAt b (γ u))
      (coordDeriv b (γ t) (curveVelocity thickeningModel γ t)) t := by
    have h := hasDerivWithinAt_coordAt (b := b) (s := univ) hγ.mdifferentiableWithinAt
    rw [mfderivWithin_univ, hasDerivWithinAt_univ] at h
    exact h
  refine ⟨?_, fun hv => ⟨univ, univ_mem, fun x => (coordAt b (x, 0)).1 - a, ?_, ?_, _, hv,
    hd.fst.sub_const a⟩⟩
  · rintro ⟨U, hU, φ, hφ, hCU, d, hd0, hder⟩ hv
    set v : Vec3 := curveVelocity thickeningModel γ t
    set p := coordAt b (γ t) with hp
    set y : Spot := coordDeriv b (γ t) v
    have hpa : p.1 = a := ht
    have hσ : ∀ s : ℝ, p + s • y ∈ stripSet b := fun s => by
      have e : (p + s • y).1 = a := by simp [hv, hpa]
      have hps := (coordAt_mem (γ t)).1
      exact ⟨show (p + s • y).1 ∈ Icc (0 : ℝ) 1 by rw [e, ← hpa]; exact hps,
        fun h => absurd (e ▸ h) h1, fun _ h => absurd (e ▸ h) h0⟩
    have hq : pointAt b p = γ t := pointAt_coordAt _
    -- the equation of the level, read in the coordinates
    have hG : DifferentiableWithinAt ℝ (fun q : Spot => φ (pointAt b q).1) (stripSet b) p := by
      have h2 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ) ∞ φ (pointAt b p).1 := by
        rw [hq]
        exact hφ.contMDiffAt hU
      have h3 : ContMDiffWithinAt 𝓘(ℝ, Spot) 𝓘(ℝ) ∞ (fun q : Spot => φ (pointAt b q).1)
          (stripSet b) p := h2.comp_contMDiffWithinAt p
        (contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt p
          (contMDiffOn_pointAt b p (coordAt_mem (γ t))))
      exact (contMDiffWithinAt_iff_contDiffWithinAt.1 h3).differentiableWithinAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => p + s • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add p
    have h2 := hG.hasFDerivWithinAt.comp_hasDerivAt_of_eq (0 : ℝ) hline
      (.of_forall fun s => hσ s) (by simp)
    have h3 := hG.hasFDerivWithinAt.comp_hasDerivAt t hd (.of_forall fun u => coordAt_mem _)
    have e3 : (fun q : Spot => φ (pointAt b q).1) ∘ (fun u => coordAt b (γ u)) =
        φ ∘ fun u => (γ u).1 := funext fun u => by simp only [comp_apply, pointAt_coordAt]
    rw [e3] at h3
    have hzero : ∀ᶠ s : ℝ in 𝓝 0, φ (pointAt b (p + s • y)).1 = 0 := by
      have hcont : Continuous fun s : ℝ => (pointAt b (p + s • y)).1 :=
        continuous_fst.comp ((contMDiffOn_pointAt b).continuousOn.comp_continuous
          (continuous_const.add (continuous_id.smul continuous_const)) hσ)
      have hU' : U ∈ 𝓝 (pointAt b (p + (0 : ℝ) • y)).1 := by
        rw [zero_smul, add_zero, hq]
        exact hU
      filter_upwards [hcont.continuousAt.preimage_mem_nhds hU'] with s hs
      have hmem : (pointAt b (p + s • y)).1 ∈ levelCurve b a := by
        rw [mem_levelCurve_iff, coordAt_pointAt (hσ s)]
        simp [hv, hpa]
      exact (hCU ▸ ⟨hmem, hs⟩ : (pointAt b (p + s • y)).1 ∈ {z ∈ U | φ z = 0}).2
    exact hd0 ((hder.unique h3).trans (h2.unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)))
  · exact ((contDiff_fst.contMDiff.comp ((contMDiff_coordAt b).comp
      (contMDiff_id.prodMk contMDiff_const))).sub contMDiff_const).contMDiffOn
  · ext x
    simp [levelCurve, sub_eq_zero]

/-- A vector points upwards in the coordinates if and only if it does in the thickened surface. -/
theorem isUpVec_frameCoord_iff (f : FramedPoint (surface b).punctured) :
    IsUpVec (frameCoord b f).2 ↔ ∃ k > (0 : ℝ), f.vector = (0, k) := by
  refine exists_congr fun k => and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := pointDeriv_coordDeriv f.proj f.2
    rw [show coordDeriv b f.proj f.2 = (0, 0, k) from h, pointDeriv_vertical (coordAt_mem _)] at h1
    exact h1.symm
  · have h1 := coordDeriv_pointDeriv (coordAt_mem f.proj) (0, 0, k)
    rw [pointAt_coordAt, pointDeriv_vertical (coordAt_mem _)] at h1
    exact (congrArg (coordDeriv b f.proj) h).trans h1

theorem isInteriorPoint_of_mem_levelCurve (h0 : a ≠ 0) (h1 : a ≠ 1) {x : (surface b).punctured}
    (hx : x ∈ levelCurve b a) : (𝓡∂ 2).IsInteriorPoint x := by
  refine (isInteriorPoint_iff (q := (x, 0))).2 ?_
  have hp := (coordAt_mem (x, 0) : coordAt b (x, 0) ∈ stripSet b).1
  have hx' : (coordAt b (x, 0)).1 = a := hx
  exact ⟨hp.1.lt_of_ne fun h => h0 (hx'.symm.trans h.symm),
    hp.2.lt_of_ne fun h => h1 (hx'.symm.trans h)⟩

variable (α : Canon.Skein.StatedTangle (surface b).punctured)

/-- **Cut levels of the proofs.**  A level off the boundary is a cut level of a tangle if and only
if the framing points upwards over it and the curves cross it transversally at different
heights. -/
theorem isCutLevel_iff_crossesAtHeights (h0 : a ≠ 0) (h1 : a ≠ 1) :
    IsCutLevel (bandOf α.toTangle) a ↔
      (∀ p ∈ α.support, p.proj.1 ∈ levelCurve b a → ∃ k > (0 : ℝ), p.vector = (0, k)) ∧
      CrossesAtHeights (levelCurve b a) α := by
  have hloop : ∀ i t, (α.loop i t).proj.1 ∈ levelCurve b a →
      (IsTransverseAtB (𝓡∂ 2) (levelCurve b a) (fun u => (α.loop i u).proj.1) t ↔
        (derivWithin (fun u => (bandOf α.toTangle (.inl i) u).1) univ t).1 ≠ 0) := fun i t ht => by
    rw [show derivWithin (fun u => (bandOf α.toTangle (.inl i) u).1) univ t = _ from
      derivWithin_bandOf_loop α.toTangle i t]
    exact isTransverseAtB_levelCurve_iff h0 h1
      (((α.closedPart.contMDiff_curve i) t).mdifferentiableAt (by simp)) ht
  have harc : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj.1 ∈ levelCurve b a →
      (IsTransverseAtB (𝓡∂ 2) (levelCurve b a) (fun u => (α.arc j u).proj.1) t ↔
        (derivWithin (fun u => (bandOf α.toTangle (.inr j) u).1) (Icc 0 1) t).1 ≠ 0) := by
    intro j t ht hj
    have hj0 : ∀ e, endTime e ≠ t := by
      rintro e rfl
      exact ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint _).1
        (α.isTangleBand.end_boundary j e) (isInteriorPoint_of_mem_levelCurve h0 h1 hj)
    have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t :=
      Icc_mem_nhds (ht.1.lt_of_ne (hj0 false)) (ht.2.lt_of_ne' (hj0 true))
    rw [show derivWithin (fun u => (bandOf α.toTangle (.inr j) u).1) (Icc 0 1) t = _ from
      derivWithin_bandOf_arc α.toTangle j ht, arcVelocity, mfderivWithin_of_mem_nhds hI]
    exact isTransverseAtB_levelCurve_iff h0 h1
      (((α.toTangle.contMDiffOn_arcCurve j).contMDiffAt hI).mdifferentiableAt (by simp)) hj
  have hpt : ∀ p, p ∈ α.support ↔ ∃ k, ∃ t ∈ dom k, frameCoord b p = bandOf α.toTangle k t := by
    refine fun p => ⟨?_, ?_⟩
    · rintro (hp | hp)
      · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
        exact ⟨.inl i, t, mem_univ t, rfl⟩
      · obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.1 hp
        exact ⟨.inr j, t, ht, rfl⟩
    · rintro ⟨i | j, t, ht, e⟩
      · exact .inl (mem_iUnion.2 ⟨i, t, (frameCoord_injective b e).symm⟩)
      · exact .inr (mem_iUnion.2 ⟨j, t, ht, (frameCoord_injective b e).symm⟩)
  constructor
  · rintro ⟨hT, hU, hH⟩
    refine ⟨fun p hp hpa => ?_, fun i t hi => (hloop i t hi).2 (hT (.inl i) t (mem_univ t) hi),
      fun j t ht hj => (harc j t ht hj).2 (hT (.inr j) t ht hj), ?_⟩
    · obtain ⟨k, t, ht, e⟩ := (hpt p).1 hp
      refine (isUpVec_frameCoord_iff p).1 (e ▸ hU k t ht (e ▸ hpa))
    · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpa hqa hpq
      obtain ⟨k, t, ht, e⟩ := (hpt p).1 hp
      obtain ⟨l, s, hs, e'⟩ := (hpt q).1 hq
      refine coordAt_injective b ?_
      have := hH k t ht l s hs (e ▸ hpa) (e' ▸ hqa) (e ▸ e' ▸ hpq)
      rw [← e, ← e'] at this
      exact this
  · rintro ⟨hU, hT⟩
    have hmem : ∀ k, ∀ t ∈ dom k, ∃ p ∈ α.support, frameCoord b p = bandOf α.toTangle k t := by
      rintro (i | j) t ht
      · exact ⟨α.loop i t, (hpt _).2 ⟨.inl i, t, ht, rfl⟩, rfl⟩
      · exact ⟨α.arc j t, (hpt _).2 ⟨.inr j, t, ht, rfl⟩, rfl⟩
    refine ⟨?_, fun k t ht hk => ?_, fun k t ht l s hs hk hl hkl => ?_⟩
    · rintro (i | j) t ht hk
      · exact (hloop i t hk).1 (hT.loop i t hk)
      · exact (harc j t ht hk).1 (hT.arc j t ht hk)
    · obtain ⟨p, hp, e⟩ := hmem k t ht
      rw [← e] at hk ⊢
      exact (isUpVec_frameCoord_iff p).2 (hU p hp hk)
    · obtain ⟨p, hp, e⟩ := hmem k t ht
      obtain ⟨q, hq, e'⟩ := hmem l s hs
      rw [← e] at hk hkl ⊢
      rw [← e'] at hl hkl ⊢
      exact congrArg (coordAt b) (hT.heights _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hk hl hkl)

/-- **Cut levels.**  A level off the boundary is a cut level of a tangle if and only if the framing
points upwards over it and there are bands along the curves of the tangle which are vertically
transverse to it. -/
theorem isCutLevel_iff (h0 : a ≠ 0) (h1 : a ≠ 1) :
    IsCutLevel (bandOf α.toTangle) a ↔
      (∀ p ∈ α.support, p.proj.1 ∈ levelCurve b a → ∃ k > (0 : ℝ), p.vector = (0, k)) ∧
      ∃ T, IsBandsOf α T ∧ T.IsVerticallyTransverse (levelCurve b a) := by
  rw [isCutLevel_iff_crossesAtHeights α h0 h1]
  exact and_congr_right fun hup => (exists_isVerticallyTransverse_iff
    (surface b).puncturedOrientation (isClosed_levelCurve b a)
    (fun _ => isInteriorPoint_of_mem_levelCurve h0 h1) hup).symm

end Published2.Links.StatedTangle
