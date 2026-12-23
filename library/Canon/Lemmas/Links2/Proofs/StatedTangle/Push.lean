/-
Arcs that are tangent to the boundary at their ends are pushed to transversal ones.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.TimedPush

/-!
# Pushing the arcs of a tangle inwards

The arcs of a boundary tangle may be tangent to the boundary of the surface at their ends; the
framed curves of a stated tangle may not.  An inward push of the surface near the ends, run along an
arc for a time that vanishes at its two ends, makes the ends transversal and keeps small families of
germs of tangles.  So a family of germs which is transversal only at its first and at its last time
still gives an isotopy: push the first member, follow the pushed family, and undo the push.

## Main results

* `Published2.Links.StatedTangle.exists_push`: the pushed families.
* `Published2.Links.StatedTangle.exists_entersAcross`: every germ of a tangle moves to one whose
  arcs enter the surface transversally.
* `Published2.Links.StatedTangle.isIsotopic_core_of_ends`: a family that is transversal at its two
  end times is an isotopy of the framed core lines.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ} {X : Set F}

/-- **Small pushes keep families of germs of tangles.**  Let the maps `Ψ (t, ·)` of the surface
keep interior points in the interior, with `Ψ (0, ·)` the identity.  Then all members of a family of
germs of tangles stay germs of tangles when their arcs are pushed by `Ψ` for a short time. -/
theorem exists_pos_forall_isTangleGerm_pushBand [T2Space F] {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    (hint : ∀ t x, (𝓡∂ 2).IsInteriorPoint x → (𝓡∂ 2).IsInteriorPoint (Ψ (t, x)))
    {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGermFamily (𝓡∂ 2) X C A) :
    ∃ κ > 0, ∀ ε : ℝ, |ε| ≤ κ → ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleGerm (𝓡∂ 2) X (C u) fun j => pushBand Ψ ε (A u j) :=
  exists_pos_forall_isTangleGerm_timedPush hΨ h0 hint h.contMDiff h.contMDiffOn
    (fun _ => h.isTangleGerm) (f := fun _ t => t * (1 - t))
    (fun _ => contDiff_id.mul (contDiff_const.sub contDiff_id))
    (fun _ _ ht => mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by rintro _ _ (rfl | rfl) <;> simp)

/-- Pushed arcs enter the surface transversally, and unmoved arcs do if they did. -/
theorem entersAcross_pushBand {Ψ : EuclideanHalfSpace 1 × F → F}
    (hΨ : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ Ψ) (h0 : ∀ x, Ψ (halfLineMk 0, x) = x)
    {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hspeed : ∀ j b, 0 < normalSpeed 2 Ψ (a j (endTime b, 0)).1) {ε : ℝ}
    (hε : ε ≠ 0 ∨ EntersAcross a) : EntersAcross fun j => pushBand Ψ ε (a j) := by
  rcases eq_or_ne ε 0 with rfl | hε0
  · simpa only [pushBand_zero h0] using hε.resolve_left fun h => h rfl
  · have hd : ∀ t, deriv (pushTime ε) t = ε ^ 2 * (1 - 2 * t) := fun t => by
      have h1 := (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul (ε ^ 2)).deriv
      refine h1.trans ?_
      simp only [id]
      ring
    have hc : ContDiff ℝ ∞ (pushTime ε) := by
      unfold pushTime
      fun_prop
    refine entersAcross_timedPush hΨ h0 h hspeed (f := fun _ => pushTime ε) (fun _ => hc)
      (fun _ _ ht => pushTime_nonneg _ ht) (fun _ _ ht => pushTime_end _ ht) fun _ t ht => ?_
    have hε2 : 0 < ε ^ 2 := by positivity
    rw [hd]
    rcases ht with rfl | rfl <;> norm_num [hε2]

/-- **A family of germs of tangles is pushed to one whose arcs enter the surface transversally.**
The germs `B ε u` start from the given ones at `ε = 0`, form families of germs along every smooth
path `(e, w)` in the square of the `(ε, u)`, and enter transversally for `ε > 0`; those that entered
transversally at `ε = 0` do so all the time. -/
theorem exists_push [T2Space F] {C : ℝ → Fin n → ℝ × ℝ → F × ℝ} {A : ℝ → Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A) :
    ∃ B : ℝ → ℝ → Fin m → ℝ × ℝ → F × ℝ, B 0 = A ∧
      (∀ e w : ℝ → ℝ, ContDiff ℝ ∞ e → ContDiff ℝ ∞ w → MapsTo e (Icc 0 1) (Icc 0 1) →
        MapsTo w (Icc 0 1) (Icc 0 1) → IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F)
          (fun v => C (w v)) fun v => B (e v) (w v)) ∧
      ∀ ε ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, 0 < ε ∨ EntersAcross (A u) →
        EntersAcross (B ε u) := by
  -- the ends of the arcs at all times
  have hK : IsCompact (⋃ j : Fin m, ⋃ b : Bool,
      (fun u => (A u j (endTime b, 0)).1) '' Icc (0 : ℝ) 1) := by
    refine isCompact_iUnion fun j => isCompact_iUnion fun b =>
      isCompact_Icc.image_of_continuousOn ?_
    exact continuous_fst.comp_continuousOn ((h.contMDiffOn j).continuousOn.comp
      (f := fun u : ℝ => (u, endTime b, (0 : ℝ))) (by fun_prop)
      fun u _ => ⟨mem_univ _, endTime_mem_Icc b, mem_univ _⟩)
  obtain ⟨V, Ψ, -, hKV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2) hK
  obtain ⟨κ, hκ, hgerm⟩ := exists_pos_forall_isTangleGerm_pushBand hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint h
  refine ⟨fun ε u j => pushBand Ψ (κ * ε) (A u j), ?_, fun e w he hw hemaps hwmaps =>
    ⟨fun i => ?_, fun j => ?_, fun v hv => hgerm _ ?_ _ (hwmaps hv)⟩, fun ε hε u hu hor => ?_⟩
  · funext u j
    show pushBand Ψ (κ * 0) (A u j) = A u j
    rw [mul_zero, pushBand_zero hΨ.zero]
  · exact (h.contMDiff i).comp ((hw.comp contDiff_fst).prodMk contDiff_snd).contMDiff
  · have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (fun x : ℝ × ℝ × ℝ => A (w x.1) j x.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (h.contMDiffOn j).comp ((hw.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffOn
        fun x hx => ⟨mem_univ _, hx.2⟩
    have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => pushTime (κ * e x.1) x.2.1 := by
      unfold pushTime
      fun_prop
    exact contMDiffOn_timedPush hΨ.contMDiff (T := fun x p => pushTime (κ * e x.1) p.1)
      hT.contDiffOn (fun x hx => pushTime_nonneg _ hx.2.1) hA
  · rw [abs_mul, abs_of_pos hκ, abs_of_nonneg (hemaps hv).1]
    exact mul_le_of_le_one_right hκ.le (hemaps hv).2
  · refine entersAcross_pushBand hΨ.contMDiff hΨ.zero (h.isTangleGerm hu) (fun j b => ?_)
      (hor.imp (fun hε0 => (mul_pos hκ hε0).ne') id)
    refine hΨ.normalSpeed_pos _ ((h.isTangleGerm hu).end_vertical j _ (endTime_mem_pair b) 0).2
      (hKV (mem_iUnion₂.2 ⟨j, b, u, hu, rfl⟩))

/-- **Every germ of a tangle moves to one whose arcs enter the surface transversally.** -/
theorem exists_entersAcross [T2Space F] {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (h : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a) :
    ∃ A : ℝ → Fin m → ℝ × ℝ → F × ℝ, A 0 = a ∧
      IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ => c) A ∧ EntersAcross (A 1) := by
  have hf : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ : ℝ => c) fun _ => a :=
    ⟨fun i => (h.closed.1 i).comp contDiff_snd.contMDiff, fun j => (h.contMDiffOn j).comp
      contDiff_snd.contMDiff.contMDiffOn fun _ hx => hx.2, fun _ _ => h⟩
  obtain ⟨B, hB0, hB, hB1⟩ := exists_push hf
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  exact ⟨fun v => B v 0, congrFun hB0 0, hB id (fun _ => 0) contDiff_id contDiff_const
    (mapsTo_id _) fun _ _ => h01, hB1 1 (right_mem_Icc.2 zero_le_one) 0 h01 (.inl one_pos)⟩

/-- **Families of germs that are transversal at the two end times are isotopies of the framed core
lines**, although the arcs may touch the boundary at their ends in between. -/
theorem isIsotopic_core_of_ends [T2Space F] {C : ℝ → Fin n → ℝ × ℝ → F × ℝ}
    {A : ℝ → Fin m → ℝ × ℝ → F × ℝ} (h : IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A)
    (ht0 : EntersAcross (A 0)) (ht1 : EntersAcross (A 1)) (σ : Fin m → Bool → ℤˣ)
    (h0 : IsTallTangle (fun i => loopCurve (C 0 i)) fun j => arcCurve (A 0 j))
    (h1 : IsTallTangle (fun i => loopCurve (C 1 i)) fun j => arcCurve (A 1 j)) :
    (lower h0 σ).IsIsotopic (lower h1 σ) := by
  obtain ⟨B, hB0, hB, hB1⟩ := exists_push h
  subst hB0
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hgerm : ∀ ε ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (C u) (B ε u) := fun ε hε u hu =>
    (hB (fun _ => ε) (fun _ => u) contDiff_const contDiff_const (fun _ _ => hε)
      fun _ _ => hu).isTangleGerm h01
  have htall : ∀ u ∈ Icc (0 : ℝ) 1,
      IsTallTangle (fun i => loopCurve (C u i)) fun j => arcCurve (B 1 u j) := fun u hu =>
    isTallTangle_core (hgerm 1 h11 u hu) (hB1 1 h11 u hu (.inl one_pos))
  -- the push at a fixed time
  have hleg : ∀ u ∈ Icc (0 : ℝ) 1, EntersAcross (B 0 u) →
      ∀ hu : IsTallTangle (fun i => loopCurve (C u i)) fun j => arcCurve (B 0 u j),
        ∀ hu' : IsTallTangle (fun i => loopCurve (C u i)) fun j => arcCurve (B 1 u j),
          (lower hu σ).IsIsotopic (lower hu' σ) := fun u hu ht hu' hu'' =>
    isIsotopic_core_of_family (hB id (fun _ => u) contDiff_id contDiff_const (mapsTo_id _)
      fun _ _ => hu) (fun v hv => hB1 v hv u hu (.inr ht)) σ hu' hu''
  exact ((hleg 0 h01 ht0 h0 (htall 0 h01)).trans _ _ _
    (isIsotopic_core_of_family (hB (fun _ => 1) id contDiff_const contDiff_id (fun _ _ => h11)
      (mapsTo_id _)) (fun u hu => hB1 1 h11 u hu (.inl one_pos)) σ (htall 0 h01)
      (htall 1 h11))).trans _ _ _ (hleg 1 h11 ht1 h1 (htall 1 h11)).symm

end Published2.Links.StatedTangle
