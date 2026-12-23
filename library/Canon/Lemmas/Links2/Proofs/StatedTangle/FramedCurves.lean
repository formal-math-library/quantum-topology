/-
The framed curves of a tangle with parameters in which they run along given curves.
-/
import Canon.Bridge.Proofs.Export.Skein.VerticalLift
import Canon.Bridge.Proofs.Skein.Marked.CurveReparam
import Canon.Lemmas.Links2.Proofs.StatedTangle.FlatStrip

/-!
# Framed curves over given curves

If a tangle with an embedded diagram lies over the points of a system of curves of the surface, its
framed curves have parameters in which they run over these curves.

## Main definitions and results

* `Published2.Links.StatedTangle.IsFramedAlong`: framed curves over given curves.
* `Published2.Links.StatedTangle.exists_isFramedAlong`: the framed curves of a tangle.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {α : Tangle F} {x : Fin n → ℝ → F} {y : Fin m → ℝ → F}

/-- The framed curves `P` and `Q` consist of the framed points of the tangle `α` and run over the
closed curves `x` and the arcs `y`, which leave the boundary transversally. -/
structure IsFramedAlong (α : Tangle F) (x : Fin n → ℝ → F) (y : Fin m → ℝ → F)
    (P : Fin n → ℝ → FramedPoint F) (Q : Fin m → ℝ → FramedPoint F) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (P i)
  periodic : ∀ i, Periodic (P i) 1
  contMDiffOn : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (Q j) (Icc 0 1)
  loop_shadow : ∀ i t, (P i t).proj.1 = x i t
  arc_shadow : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (Q j t).proj.1 = y j t
  support_eq : curvePoints P Q = α.support
  transverse : ∀ j b, shadowVelocity (y j) (endTime b) 0 ≠ 0

section Mem

variable {P : Fin n → ℝ → FramedPoint F} {Q : Fin m → ℝ → FramedPoint F}

theorem IsFramedAlong.loop_mem (h : IsFramedAlong α x y P Q) (i : Fin n) (t : ℝ) :
    P i t ∈ α.support :=
  h.support_eq ▸ .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)

theorem IsFramedAlong.arc_mem (h : IsFramedAlong α x y P Q) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Q j t ∈ α.support :=
  h.support_eq ▸ .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩)

end Mem

variable [T2Space F]

/-- **Framed curves over given curves.**  If the diagram of a tangle is embedded and has the points
of a system of curves, the framed curves of the tangle have parameters in which they run over the
given curves. -/
theorem exists_isFramedAlong (hα : α.IsEmbeddedDiagram) (hs : IsLoopArcSystem x y)
    (he : curvePoints x y = curvePoints (Export.loopShadow α) (Export.arcShadow α)) :
    ∃ P Q, IsFramedAlong α x y P Q := by
  obtain ⟨π, ρ, Φ, Ψ, hπ, hρ, hΦ, hΨ, hc, ha⟩ :=
    exists_reparam_of_curvePoints_eq hs (Export.isLoopArcSystem_shadow hα) he
  let φ (i : Fin n) (t : ℝ) : ℝ := (Φ i (t, 0)).1
  let ψ (j : Fin m) (t : ℝ) : ℝ := (Ψ j (t, 0)).1
  have h0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((t, 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨ht, by norm_num, zero_le_one⟩
  have hφ (i) : ContDiff ℝ ∞ (φ i) := ((hΦ i).contDiff.comp (by fun_prop)).fst
  have hψ (j) : ContDiffOn ℝ ∞ (ψ j) (Icc 0 1) :=
    ((hΨ j).contDiffOn.comp (by fun_prop) fun t ht => h0 ht).fst
  have hψI (j) : MapsTo (ψ j) (Icc 0 1) (Icc 0 1) := fun t ht => ((hΨ j).mapsTo (h0 ht)).1
  have hx (i t) : (α.loop (π i) (φ i t)).proj.1 = x i t := (hc i t 0 (by norm_num)).1
  have hy (j) (t) (ht : t ∈ Icc (0 : ℝ) 1) : (α.arc (ρ j) (ψ j t)).proj.1 = y j t :=
    (ha j _ (h0 ht)).1
  refine ⟨fun i t => α.loop (π i) (φ i t), fun j t => α.arc (ρ j) (ψ j t),
    fun i => (α.isTangleBand.loops.smooth (π i)).comp (hφ i).contMDiff, fun i t => ?_,
    fun j => (α.isTangleBand.smooth (ρ j)).comp (hψ j).contMDiffOn (hψI j), hx, hy,
    congrArg₂ (· ∪ ·) ((iUnion_congr fun i => ?_).trans
      (hπ.2.iUnion_comp fun i => range (α.loop i))) ((iUnion_congr fun j => ?_).trans
        (hρ.2.iUnion_comp fun j => α.arc j '' Icc 0 1)), fun j b => ?_⟩
  · obtain ⟨k, hk⟩ := (hΦ i).map_add_one
    have e : φ i (t + 1) = φ i t + k := by simpa using congrArg Prod.fst (hk t 0)
    simpa [e] using (α.isTangleBand.loops.periodic (π i)).int_mul k (φ i t)
  · refine (range_comp_subset_range (φ i) (α.loop (π i))).antisymm ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨t, s', hs', k, e⟩ := (hΦ i).exists_eq s 0 (by norm_num)
    obtain rfl : s' = 0 := ((hc i t s' hs').2.symm.trans (congrArg Prod.snd e) :)
    refine ⟨t, ?_⟩
    have e' : φ i t = s + k := congrArg Prod.fst e
    simpa [e'] using (α.isTangleBand.loops.periodic (π i)).int_mul k s
  · refine (image_comp (α.arc (ρ j)) (ψ j) _).trans
      (congrArg _ ((hψI j).image_subset.antisymm fun t ht => ?_))
    obtain ⟨⟨s, s'⟩, hp, e⟩ := (hΨ j).surjOn (h0 ht)
    obtain rfl : s' = 0 := ((ha j _ hp).2.symm.trans (congrArg Prod.snd e) :)
    exact ⟨s, hp.1, congrArg Prod.fst e⟩
  · have hI := endTime_mem b
    have hγ := contMDiff_shadow.comp_contMDiffOn (α.isTangleBand.smooth (ρ j))
    have hv : shadowVelocity (y j) (endTime b) = derivWithin (ψ j) (Icc 0 1) (endTime b) •
          shadowVelocity (fun t => (α.arc (ρ j) t).proj.1) (ψ j (endTime b)) :=
      (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1) (mfderivWithin_congr
        (fun t ht => (hy j t ht).symm) (hy j _ hI).symm)).trans (mfderivWithin_curve_reparam
          ((hγ _ (hψI j hI)).mdifferentiableWithinAt (by simp))
          ((hψ j).differentiableOn (by simp) _ hI) (hψI j) (uniqueDiffOn_Icc zero_lt_one _ hI))
    obtain ⟨b', hb'⟩ : ∃ b', endTime b' = ψ j (endTime b) := by
      rcases ((hΨ j).end_iff _ (h0 hI)).2 (by cases b <;> simp [endTime]) with e | e
      exacts [⟨false, e.symm⟩, ⟨true, e.symm⟩]
    have e := arcVelocity_prodMk_fst (endTime_mem b')
      ((hγ _ (endTime_mem b')).mdifferentiableWithinAt (by simp))
      ((contMDiff_height.comp_contMDiffOn (α.isTangleBand.smooth (ρ j)) _
        (endTime_mem b')).mdifferentiableWithinAt (by simp))
    have hd : derivWithin (ψ j) (Icc 0 1) (endTime b) ≠ 0 := fun h0 =>
      hs.mfderivWithin_ne_zero j _ hI (ContinuousLinearMap.ext_ring (hv.trans (by
        rw [h0, zero_smul]
        rfl)))
    rw [hv, ← hb']
    exact mul_ne_zero hd (e ▸ α.isTangleBand.transverse (ρ j) b')

end Published2.Links.StatedTangle
