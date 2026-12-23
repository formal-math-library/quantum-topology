/-
Isotopic bands have isotopic framed curves.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Links2.Proofs.StatedTangle.Framing
import Canon.Lemmas.Links2.Proofs.StatedTangle.JoinedBands
import Canon.Lemmas.Links2.Proofs.StatedTangle.Push
import Canon.Lemmas.Links2.Proofs.StatedTangle.Relation

/-!
# From isotopic bands to isotopic framed curves

When the bands of two isotopic tangles run along the framed curves of two stated tangles, the stated
tangles are isotopic.

## Main results

* `Published2.Links.StatedTangle.exists_isIsotopic_core`: a stated tangle is isotopic to the framed
  core lines of bands along it.
* `Published2.Links.StatedTangle.IsBandsOf.isIsotopic`: isotopic bands have isotopic curves.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {n m n' m' : ℕ}

/-! ### Clamped and turned bands -/

/-- A clamped band has the core line of the band. -/
theorem arcCurve_clampArc (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) (t : ℝ) :
    arcCurve (clampArc a j) t = arcCurve (a j) t := by
  refine Canon.Skein.framedPoint_ext (clampArc_zero a j t) ?_
  exact DFunLike.congr_fun (mfderivWithin_clampArc a j t) ((0 : ℝ), (1 : ℝ))

/-- The framed core line of a turned closed band. -/
theorem loopCurve_turnLoops {c' : Fin n' → ℝ × ℝ → F × ℝ}
    (h : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (c' i)) (π : Fin n → Fin n')
    (ε : Fin n → Bool) (i : Fin n) (t : ℝ) :
    loopCurve (turnLoops c' π ε i) t = loopCurve (c' (π i)) (if ε i then -t else t) := by
  refine Canon.Skein.framedPoint_ext rfl ?_
  have h1 := (turnPeriodic_spec (ε i)).1.differentiable (by simp) t
  refine (mfderiv_comp_fst_apply (f := c' (π i)) (r := turnPeriodic (ε i))
    ((h (π i)).mdifferentiable (by simp) _) h1 (0, 1)).trans ?_
  rw [mul_zero]
  rfl

/-- The differential of a turned band with ends at a point of its core line. -/
theorem mfderivWithin_turnArcs {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a' j) bandRect) (τ : Fin m → Fin m')
    (η : Fin m → Bool) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (turnArcs a' τ η j) bandRect (t, 0) v : Vec3) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a' (τ j)) bandRect (turnUnit (η j) t, 0)
        (deriv (turnUnit (η j)) t * v.1, v.2) := by
  obtain ⟨h1, h2, h3⟩ := turnUnit_spec (η j)
  have hmem : ((turnUnit (η j) t, id 0) : ℝ × ℝ) ∈ bandRect :=
    ⟨h3 ▸ mem_image_of_mem _ ht, by norm_num, zero_le_one⟩
  refine (mfderivWithin_comp_prodMap_apply (f := a' (τ j)) (k := turnUnit (η j)) (χ := id) ht
    ((h (τ j) _ hmem).mdifferentiableWithinAt (by simp)) (h1.differentiable (by simp) t)
    differentiableAt_id (fun p hp => ⟨h3 ▸ mem_image_of_mem _ hp.1, hp.2⟩) v).trans ?_
  simp

/-- The framed core line of a turned band with ends. -/
theorem arcCurve_turnArcs {a' : Fin m' → ℝ × ℝ → F × ℝ}
    (h : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a' j) bandRect) (τ : Fin m → Fin m')
    (η : Fin m → Bool) (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arcCurve (turnArcs a' τ η j) t = arcCurve (a' (τ j)) (if η j then 1 - t else t) := by
  refine Canon.Skein.framedPoint_ext rfl ((mfderivWithin_turnArcs h τ η j ht (0, 1)).trans ?_)
  rw [mul_zero]
  rfl

/-- Turned bands enter the surface transversally when the bands do. -/
theorem EntersAcross.turnArcs {a' : Fin m' → ℝ × ℝ → F × ℝ} (ha : EntersAcross a')
    (h : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a' j) bandRect) (τ : Fin m → Fin m')
    (η : Fin m → Bool) : EntersAcross (turnArcs a' τ η) := by
  intro j b
  have h2 := (turnUnit_spec (η j)).2.1 (endTime b)
  have e := mfderivWithin_turnArcs h τ η j (endTime_mem_Icc b) (1, 0)
  have hb : turnUnit (η j) (endTime b) = endTime (η j ^^ b) := by
    cases η j <;> cases b <;> simp [turnUnit, endTime]
  rw [mul_one, hb, show ((deriv (turnUnit (η j)) (endTime b), (0 : ℝ)) : ℝ × ℝ) =
    deriv (turnUnit (η j)) (endTime b) • ((1 : ℝ), (0 : ℝ)) by simp] at e
  have e' : bandVel (StatedTangle.turnArcs a' τ η j) (endTime b, 0) =
      deriv (turnUnit (η j)) (endTime b) • bandVel (a' (τ j)) (endTime (η j ^^ b), 0) :=
    e.trans (map_smul _ _ _)
  rw [e']
  exact mul_ne_zero h2 (ha (τ j) (η j ^^ b))

/-! ### A stated tangle and the core lines of bands along it -/

variable [IsManifold (𝓡∂ 2) ∞ F]

/-- **A stated tangle is isotopic to the framed core lines of bands along it**, and the bands enter
the surface transversally. -/
theorem exists_isIsotopic_core {α : Canon.Skein.StatedTangle F}
    {c : Fin α.numLoops → ℝ × ℝ → F × ℝ} {a : Fin α.numArcs → ℝ × ℝ → F × ℝ}
    (h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hl : ∀ i t, Follows (α.loop i t) (c i (t, 0)) (loopVel (c i) (t, 0)) (loopAcross (c i) (t, 0)))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      Follows (α.arc j t) (a j (t, 0)) (bandVel (a j) (t, 0)) (bandAcross (a j) (t, 0))) :
    EntersAcross (clampArc a) ∧
      ∃ hb : IsTangleBand (fun i => loopCurve (c i)) fun j => arcCurve (clampArc a j),
        α.IsIsotopic ⟨⟨α.numLoops, α.numArcs, _, _, hb⟩, α.state⟩ := by
  have hg := h.isTangleGerm_clampArc
  have hα := α.isTangleBand
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arcCurve (clampArc a j) u).proj) t =
      bandVel (a j) (t, 0) := fun j t ht =>
    (arcVelocity_core (contMDiffOn_bandRect hg j) ht).trans
      (DFunLike.congr_fun (mfderivWithin_clampArc a j t) ((1 : ℝ), (0 : ℝ)))
  have hproj : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α.arc j t).proj = (arcCurve (clampArc a j) t).proj :=
    fun j t ht => (ha j t ht).1.trans (clampArc_zero a j t).symm
  have hent : EntersAcross (clampArc a) := fun j b => by
    have hb := endTime_mem_Icc b
    have e : arcVelocity (fun u => (α.arc j u).proj) (endTime b) =
        bandVel (clampArc a j) (endTime b, 0) := by
      rw [← arcVelocity_core (contMDiffOn_bandRect hg j) hb, arcVelocity, arcVelocity,
        mfderivWithin_congr (hproj j) (hproj j _ hb)]
      rfl
    exact e ▸ hα.transverse j b
  have ht := isTallTangle_core hg hent
  refine ⟨hent, ⟨ht.isMarkedCurves.loops, ht.isMarkedCurves.smooth, ht.isMarkedCurves.injective,
    ht.isMarkedCurves.disjoint, fun i t => ?_, fun j t ht => ?_, ht.isMarkedCurves.loop_interior,
    ht.isMarkedCurves.arc_interior, ht.isMarkedCurves.end_boundary, ht.isMarkedCurves.transverse,
    ht.isMarkedCurves.independent, ht.isMarkedCurves.vertical, ht.heights_ne⟩,
    isIsotopic_of_framing α _ (fun i t => (hl i t).1) hproj (fun i t => ?_) fun j t ht => ?_⟩
  · have := hα.loop_height i t
    rwa [FramedPoint.height, (hl i t).1] at this
  · have := hα.arc_height j t ht
    rwa [FramedPoint.height, hproj j t ht] at this
  · rw [show loopVelocity (fun u => (loopCurve (c i) u).proj) t = loopVel (c i) (t, 0) from
      curveVelocity_core (h.1.1.1 i) t]
    exact (hl i t).2
  · rw [hvel j t ht, arcCurve_clampArc]
    exact (ha j t ht).2

/-- **Isotopic bands have isotopic framed curves.** -/
theorem IsBandsOf.isIsotopic [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {α β : Canon.Skein.StatedTangle F} {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsBandsOf α T)
    (h' : IsBandsOf β T') (hi : StatedTangle.IsotopicB T T') : α.IsIsotopic β := by
  obtain ⟨c, a, hp, hT, hl, ha⟩ := h
  obtain ⟨c', a', hp', hT', hl', ha'⟩ := h'
  obtain ⟨he, hb, i₁⟩ := exists_isIsotopic_core hp hl ha
  obtain ⟨he', hb', i₂⟩ := exists_isIsotopic_core hp' hl' ha'
  have ht := isTallTangle_of_isTangleBand hb
  have ht' := isTallTangle_of_isTangleBand hb'
  obtain ⟨π, τ, ε, η, C, A, hG, rfl, hA0, hC1, hA1, hσ⟩ := exists_family_of_isotopicB
    finrank_euclideanSpace_fin (Manifold.Orientation.ofOther o) hp hp' hT hT' hi
  have hsm := contMDiffOn_bandRect hp'.isTangleGerm_clampArc
  have he1 : EntersAcross (A 1) := hA1 ▸ he'.turnArcs hsm τ η
  have ht1 := isTallTangle_core (hG.isTangleGerm (right_mem_Icc.2 zero_le_one)) he1
  have he0 : EntersAcross (A 0) := hA0 ▸ he
  have ht0 := isTallTangle_core (hG.isTangleGerm (left_mem_Icc.2 zero_le_one)) he0
  have hl1 : ∀ i t, loopCurve (C 1 i) t = loopCurve (c' (π i)) (if ε i then -t else t) :=
    fun i t => by
      rw [hC1]
      exact loopCurve_turnLoops hp'.1.1.1 π ε i t
  have ha1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      arcCurve (A 1 j) t = arcCurve (clampArc a' (τ j)) (if η j then 1 - t else t) :=
    fun j t ht => by
      rw [hA1]
      exact arcCurve_turnArcs hsm τ η j ht
  have i₃ : (lower ht1 fun j b => α.state (j, b)).IsIsotopic
      (lower ht' fun j b => β.state (j, b)) :=
    isIsotopic_of_turn _ _ π ε τ η (fun i t => congrArg squashPoint (hl1 i t))
      (fun j t ht => congrArg squashPoint (ha1 j t ht)) hσ
  have i₄ := isIsotopic_core_of_ends hG he0 he1 (fun j b => α.state (j, b)) ht0 ht1
  have e0 : lower ht0 (fun j b => α.state (j, b)) = lower ht fun j b => α.state (j, b) := by
    congr 1
    funext j t
    rw [hA0]
  rw [e0] at i₄
  exact i₁.trans _ _ _ ((isIsotopic_lower _).trans _ _ _ (i₄.trans _ _ _ (i₃.trans _ _ _
    ((isIsotopic_lower _).symm _ _ |>.trans _ _ _ (i₂.symm _ _)))))

end Published2.Links.StatedTangle
