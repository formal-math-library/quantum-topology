/-
Systems of curves are pushed to systems which enter the surface transversally.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.CurveSystem
import Canon.Lemmas.Links2.Proofs.StatedTangle.VerticalArc

/-!
# Pushing the arcs of a system of curves

The arcs of a system of curves of a surface may be tangent to the boundary at their ends.  A short
inward push near the ends, run along an arc for a time which vanishes at its two ends, makes them
transversal, and the curves stay embedded and disjoint.  One push does this for all members of a
smooth family of systems.

## Main result

* `Published2.Links.StatedTangle.exists_curvePush`: the pushed systems of curves.
-/

noncomputable section

open Set Function Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] {n m : ℕ}

/-- **A family of systems of curves is pushed to one which enters the surface transversally.**  The
arcs `z ε` start from the given ones at `ε = 0`, keep their ends, and enter transversally for
`ε > 0`; those which entered transversally at `ε = 0` do so all the time. -/
theorem exists_curvePush {x : Fin n → ℝ × ℝ → F} {y : Fin m → ℝ × ℝ → F}
    (hx : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (x i))
    (hy : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (y j) (univ ×ˢ Icc 0 1))
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsLoopArcSystem (fun i t => x i (u, t)) fun j t => y j (u, t)) :
    ∃ z : ℝ → Fin m → ℝ × ℝ → F, z 0 = y ∧
      (∀ ε j u b, z ε j (u, endTime b) = y j (u, endTime b)) ∧
      (∀ e w : ℝ → ℝ, ContDiff ℝ ∞ e → ContDiff ℝ ∞ w → ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞
        (fun p => z (e p.1) j (w p.1, p.2)) (univ ×ˢ Icc 0 1)) ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
        IsLoopArcSystem (fun i t => x i (u, t)) (fun j t => z ε j (u, t)) ∧
        ∀ j b, 0 < ε ∨ shadowVelocity (fun t => y j (u, t)) (endTime b) 0 ≠ 0 →
          shadowVelocity (fun t => z ε j (u, t)) (endTime b) 0 ≠ 0 := by
  -- the ends of the arcs at all times
  have hK : IsCompact (⋃ j : Fin m, ⋃ b : Bool, (fun u => y j (u, endTime b)) '' Icc (0 : ℝ) 1) :=
    isCompact_iUnion fun j => isCompact_iUnion fun b => isCompact_Icc.image_of_continuousOn
      ((hy j).continuousOn.comp (by fun_prop) fun u _ => ⟨mem_univ _, endTime_mem_Icc b⟩)
  obtain ⟨V, Ψ, -, hKV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) hK
  let A (u : ℝ) : Fin m → ℝ × ℝ → F × ℝ := clampArc fun j => flatStrip fun t => y j (u, t)
  have hA0 (u j t) : A u j (t, 0) = (y j (u, t), 0) := (clampArc_zero _ _ _).trans
    (Prod.ext rfl (by simp [flatStrip, verticalBand]))
  have hstrip (f : ℝ × ℝ → F) (D : Set ℝ) (hf : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ f (univ ×ˢ D))
      (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (fun q : ℝ × ℝ × ℝ => flatStrip (fun t => f (q.1, t)) (q.2.1, g q.2.2))
        (univ ×ˢ (D ×ˢ univ)) :=
    (hf.comp (by fun_prop : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)).contMDiff.contMDiffOn
      fun q hq => ⟨mem_univ _, hq.2.1⟩).prodMk (contDiff_const.add (contDiff_const.mul
        (hg.comp contDiff_snd.snd))).contMDiff.contMDiffOn
  obtain ⟨κ, hκ, hgerm⟩ := exists_pos_forall_isTangleGerm_timedPush hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint (C := fun u i => flatStrip fun t => x i (u, t)) (A := A)
    (f := fun _ t => t * (1 - t)) (fun i => contMDiffOn_univ.1 (by
      simpa using hstrip (x i) univ (hx i).contMDiffOn id contDiff_id))
    (fun j => hstrip (y j) _ (hy j) _ contDiff_bandClamp)
    (fun u hu => (isTangleParam_flatStrip (h u hu)).isTangleGerm_clampArc)
    (fun _ => contDiff_id.mul (contDiff_const.sub contDiff_id))
    (fun _ _ ht => mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by rintro _ _ (rfl | rfl) <;> simp)
  let z (ε : ℝ) (j : Fin m) (p : ℝ × ℝ) : F := Ψ (halfLineMk (pushTime (κ * ε) p.2), y j p)
  have hz (e w : ℝ → ℝ) (he : ContDiff ℝ ∞ e) (hw : ContDiff ℝ ∞ w) (j : Fin m) :
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (fun p => z (e p.1) j (w p.1, p.2)) (univ ×ˢ Icc 0 1) := by
    have hT : ContDiff ℝ ∞ fun p : ℝ × ℝ => pushTime (κ * e p.1) p.2 := by
      unfold pushTime
      fun_prop
    refine contMDiff_fst.comp_contMDiffOn (contMDiffOn_timedPush (X := ℝ × ℝ) hΨ.contMDiff
      (T := fun p q => pushTime (κ * e p.1) q.1) (q := fun p => (p.2, 0))
      (g := fun p q => (y j (w p.1, q.1), (0 : ℝ))) hT.contDiffOn
      (fun p hp => pushTime_nonneg _ hp.2) ?_)
    exact ((hy j).comp (by fun_prop : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (w p.1, p.2)).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩).prodMk contMDiffOn_const
  refine ⟨z, ?_, fun ε j u b => ?_, hz, fun ε hε u hu => ?_⟩
  · funext j p
    simp [z, hΨ.zero]
  · simp only [z]
    rw [pushTime_end _ (endTime_mem_pair b), hΨ.zero]
  have hg := hgerm (κ * ε) (by
    rw [abs_mul, abs_of_pos hκ, abs_of_nonneg hε.1]
    exact mul_le_of_le_one_right hκ.le hε.2) u hu
  set B : Fin m → ℝ × ℝ → F × ℝ := fun j =>
    timedPush Ψ (fun p => (κ * ε) ^ 2 * (p.1 * (1 - p.1))) (A u j) with hB
  have hB1 (j) (p : ℝ × ℝ) : (B j p).1 = z ε j (u, p.1) := rfl
  have hB0 (j t) : B j (t, 0) = (z ε j (u, t), 0) := Prod.ext rfl (congrArg Prod.snd (hA0 u j t) :)
  have hsm (j) : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (B j) bandRect :=
    (hg.contMDiffOn j).mono (prod_mono_right (subset_univ _))
  have hzI : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, zero_le_one⟩
  have hrow (j t) (ht : t ∈ Icc (0 : ℝ) 1) :
      shadowVelocity (fun t => z ε j (u, t)) t = (bandVel (B j) (t, 0)).1 :=
    shadowVelocity_row (hsm j) ht hzI
  refine ⟨⟨(h u hu).isCurveSystem, fun j => ?_, fun j t ht h0 => ?_, fun j t ht => ?_,
    fun i j s hs t ht e => ?_, fun j i s t ht e => ?_⟩, fun j b hb => ?_⟩
  · exact (hz (fun _ => ε) (fun _ => u) contDiff_const contDiff_const j).comp
      (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => ((0 : ℝ), t)).contMDiff.contMDiffOn
      fun t ht => ⟨mem_univ _, ht⟩
  · have hi := hg.injective_mfderivWithin j t ht
    rw [← mfderivWithin_bandRect_eq_strip] at hi
    refine not_linearIndependent_of_vertical (u := bandVel (B j) (t, 0))
      (v := bandAcross (B j) (t, 0)) ((hrow j t ht).symm.trans
        (DFunLike.congr_fun h0 (1 : ℝ))) ?_
      (linearIndependent_pair_of_injective (v := (1, 0)) (w := (0, 1)) hi (by simp))
    rw [bandAcross_of_vertical (hg.contMDiffOn j) ht fun s => rfl]
  · rw [← hg.mem_boundary_iff j t ht 0, TangleStack.mem_boundary_prod_real_iff]
    exact Iff.rfl
  · exact hg.arc_injective i j s hs t ht
      ((hB0 i s).trans ((congrArg (·, (0 : ℝ)) e).trans (hB0 j t).symm))
  · exact hg.closed_ne_arc i s j t ht ((Prod.ext e.symm (by simp [flatStrip, verticalBand])).trans
      (hB0 j t).symm)
  · have hI := endTime_mem_Icc b
    have hA := ((isTangleParam_flatStrip (h u hu)).isTangleGerm_clampArc.contMDiffOn j).mono
      (prod_mono_right (subset_univ _) : bandRect ⊆ _)
    have hend : (A u j (endTime b, 0)).1 = y j (u, endTime b) := congrArg Prod.fst (hA0 u j _)
    have hbd : (A u j (endTime b, 0)).1 ∈ (𝓡∂ 2).boundary F :=
      hend ▸ ((h u hu).mem_boundary_iff j _ hI).2 (endTime_mem_pair b)
    have hd (t : ℝ) : deriv (fun t => (κ * ε) ^ 2 * (t * (1 - t))) t =
        (κ * ε) ^ 2 * (1 - 2 * t) := by
      have h1 := (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul
        ((κ * ε) ^ 2)).deriv
      refine h1.trans ?_
      simp only [id]
      ring
    have hsq : (1 - 2 * endTime b) * ((κ * ε) ^ 2 * (1 - 2 * endTime b)) = (κ * ε) ^ 2 := by
      cases b <;> norm_num [endTime]
    rw [hrow j _ hI]
    refine bandVel_timedPush_ne_zero hΨ.contMDiff hΨ.zero hA hbd (hΨ.normalSpeed_pos _ hbd
      (hKV (hend ▸ mem_iUnion₂.2 ⟨j, b, u, hu, rfl⟩))) (g := fun t => (κ * ε) ^ 2 * (t * (1 - t)))
      (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)))
      (fun t ht => pushTime_nonneg _ ht) (pushTime_end _ (endTime_mem_pair b)) ?_ fun h0 => ?_
    · rw [hd, hsq]
      positivity
    · rw [hd, hsq, sq_eq_zero_iff] at h0
      have h1 := hb.resolve_left fun h1 => (mul_pos hκ h1).ne' h0
      rwa [← shadowVelocity_row hA hI hzI, show (fun t => (A u j (t, 0)).1) = fun t => y j (u, t)
        from funext fun t => congrArg Prod.fst (hA0 u j t)]

end Published2.Links.StatedTangle
