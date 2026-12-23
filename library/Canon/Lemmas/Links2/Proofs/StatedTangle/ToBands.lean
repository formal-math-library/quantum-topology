/-
Isotopic framed curves have isotopic bands.
-/
import Canon.Bridge.Proofs.Skein.Marked.StatedStep
import Canon.Lemmas.Links2.Proofs.StatedTangle.Existence
import Canon.Lemmas.Links2.Proofs.StatedTangle.Strips
import Canon.Lemmas.Skein.Wall.Spectator

/-!
# From isotopic framed curves to isotopic bands

Bands run along every stated tangle, and when bands run along the framed curves of two isotopic
stated tangles, the bands are isotopic.

## Main results

* `Published2.Links.StatedTangle.framingHomotopic_of_side`: bands with the same core lines are
  joined by bands with these core lines when they lie on the same side of a field of planes.
* `Published2.Links.StatedTangle.IsBandsOf.isotopicB`: isotopic curves have isotopic bands.
* `Published2.Links.StatedTangle.exists_isBandsOf_off`,
  `Published2.Links.StatedTangle.exists_isBandsOf`: bands run along every stated tangle.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n m : ℕ}

/-- Two vectors on the same side of a plane which contains `u` do not point away from each other
along the line of `u`. -/
theorem pos_of_vol (o : ManifoldOrientation (𝓡∂ 2) F) {x : F} {u v v' w : Vec3}
    (h : 0 < vol o x u w v) (h' : 0 < vol o x u w v') {r s : ℝ} (e : v' = r • u + s • v) :
    0 < s := by
  have hu : vol o x u w u = 0 := by
    simp [vol, det3, SmoothDisc.cross]
    right
    ring
  rw [e, vol_add_right, vol_smul_right, vol_smul_right, hu, mul_zero, zero_add] at h'
  exact pos_of_mul_pos_left h' h.le

/-- **Bands with the same core lines are joined by bands with these core lines** when their
directions lie on the same side of a field of planes along the core lines. -/
theorem framingHomotopic_of_side (o : ManifoldOrientation (𝓡∂ 2) F)
    {c c' : Fin n → ℝ × ℝ → F × ℝ} {a a' : Fin m → ℝ × ℝ → F × ℝ}
    (hg : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a)
    (hg' : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a')
    (hc : ∀ i t, c i (t, 0) = c' i (t, 0))
    (ha : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, a j (t, 0) = a' j (t, 0))
    (hcw : ∀ i t, ∃ w : Vec3,
      0 < vol o (c i (t, 0)).1 (loopVel (c i) (t, 0)) w (loopAcross (c i) (t, 0)) ∧
      0 < vol o (c i (t, 0)).1 (loopVel (c i) (t, 0)) w (loopAcross (c' i) (t, 0)))
    (haw : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∃ w : Vec3,
      0 < vol o (a j (t, 0)).1 (bandVel (a j) (t, 0)) w (bandAcross (a j) (t, 0)) ∧
      0 < vol o (a j (t, 0)).1 (bandVel (a j) (t, 0)) w (bandAcross (a' j) (t, 0))) :
    FramingHomotopic (𝓡∂ 2) ((𝓡∂ 2).boundary F) c c' a a' := by
  refine framingHomotopic_of_not_opposite hg hg' ?_ (fun i t x y e => ?_) fun j t ht x y e => ?_
  · rintro (i | j) t ht
    · exact hc i t
    · exact ha j t ht
  · obtain ⟨w, h, h'⟩ := hcw i t
    exact pos_of_vol o h h' e
  · obtain ⟨w, h, h'⟩ := haw j t ht
    rw [← mfderivWithin_bandRect_eq_strip, ← mfderivWithin_bandRect_eq_strip] at e
    exact pos_of_vol o h h' e

/-- **Isotopic framed curves have isotopic bands.** -/
theorem IsBandsOf.isotopicB [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    {α β : Canon.Skein.StatedTangle F} {T T' : StatedSurfaceTangle (𝓡∂ 2) F} (h : IsBandsOf α T)
    (h' : IsBandsOf β T') (hi : α.IsIsotopic β) : StatedTangle.IsotopicB T T' := by
  obtain ⟨c, a, hp, hT, hl, ha⟩ := h
  obtain ⟨c', a', hp', hT', hl', ha'⟩ := h'
  obtain ⟨he, hb, i₁⟩ := exists_isIsotopic_core hp hl ha
  obtain ⟨he', hb', i₂⟩ := exists_isIsotopic_core hp' hl' ha'
  obtain ⟨τ, η, ⟨π, ε, Φ, Ψ, hΦ, hΨ, hband, h0, h0', h1, h1'⟩, hσ⟩ :=
    isotopyStep_of_isIsotopic ((i₁.symm _ _).trans _ _ _ (hi.trans _ _ _ i₂))
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ho : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨C, A, hG, hC, hA, hCw, hAw⟩ := exists_isTangleGermFamily_strips o hΦ hΨ
    (fun u => (isTallTangle_of_isTangleBand (hband u)).isMarkedCurves)
    fun u => (hband u).heights_ne
  have hg := hp.isTangleGerm_clampArc
  have hg' := hp'.isTangleGerm_clampArc
  have hsm := contMDiffOn_bandRect hg'
  have ht : IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) (turnLoops c' π ε)
      (turnArcs (clampArc a') τ η) :=
    hg'.reparam π τ (fun i => turnPeriodic_spec (ε i)) fun j => turnUnit_spec (η j)
  have e1 : ∀ i t, Φ i (1, t) = loopCurve (turnLoops c' π ε i) t := fun i t =>
    (h1 i t).trans (loopCurve_turnLoops hp'.1.1.1 π ε i t).symm
  have e1' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, Ψ j (1, t) = arcCurve (turnArcs (clampArc a') τ η j) t :=
    fun j t ht => (h1' j t ht).trans (arcCurve_turnArcs hsm τ η j ht).symm
  obtain ⟨C₁, A₁, hG₁, hC₁0, hA₁0, hC₁1, hA₁1, -⟩ := framingHomotopic_of_side o
    (hG.isTangleGerm hz) hg
    (fun i t => (hC 0 i t).trans (congrArg Bundle.TotalSpace.proj (h0 i t)))
    (fun j t ht => (hA 0 j t ht).trans (congrArg Bundle.TotalSpace.proj (h0' j t ht)))
    (fun i t => by
      have := hCw 0 hz i t
      rwa [h0 i t] at this)
    fun j t ht => by
      have := hAw 0 hz j t ht
      rwa [h0' j t ht] at this
  obtain ⟨C₃, A₃, hG₃, hC₃0, hA₃0, hC₃1, hA₃1, -⟩ := framingHomotopic_of_side o
    (hG.isTangleGerm ho) ht
    (fun i t => (hC 1 i t).trans (congrArg Bundle.TotalSpace.proj (e1 i t)))
    (fun j t ht => (hA 1 j t ht).trans (congrArg Bundle.TotalSpace.proj (e1' j t ht)))
    (fun i t => by
      have := hCw 1 ho i t
      rwa [e1 i t] at this)
    fun j t ht => by
      have := hAw 1 ho j t ht
      rwa [e1' j t ht] at this
  obtain ⟨C', A', hG', hC'0, hA'0, hC'1, hA'1⟩ := exists_isTangleGermFamily_join hG₁ hG hG₃
    hC₁0 hA₁0 hC₃0.symm hA₃0.symm
  exact isotopicB_of_family hp hp' hT hT' hG' (hC'0.trans hC₁1) (hA'0.trans hA₁1)
    (hC'1.trans hC₃1) (hA'1.trans hA₃1) hσ

/-- **Bands run along every stated tangle**, and they miss a closed set which the curves miss. -/
theorem exists_isBandsOf_off [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (α : Canon.Skein.StatedTangle F) {K : Set (F × ℝ)} (hK : IsClosed K) (h : Disjoint α.image K) :
    ∃ T, IsBandsOf α T ∧ Disjoint T.1.1 K := by
  have hα := α.isTangleBand
  obtain ⟨C, A, hG, hC, hA, hCw, hAw⟩ := exists_isTangleGermFamily_strips o
    (Φ := fun i p => α.loop i p.2) (Ψ := fun j p => α.arc j p.2)
    (fun i => (hα.loops.smooth i).comp contDiff_snd.contMDiff)
    (fun j => (hα.smooth j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)
    (fun _ => (isTallTangle_of_isTangleBand hα).isMarkedCurves) fun _ => hα.heights_ne
  obtain ⟨w₁, hw₁, hp⟩ := hG.exists_pos_forall_isTangleParam_thinBand
  obtain ⟨w₂, hw₂, hoff⟩ := hG.exists_pos_forall_disjoint_thinBand hK fun u _ k t ht => by
    refine disjoint_left.1 h ?_
    rcases k with i | j
    · exact ⟨α.loop i t, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), (hC u i t).symm⟩
    · exact ⟨α.arc j t, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩), (hA u j t ht).symm⟩
  have hz : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hw := lt_min hw₁ hw₂
  refine ⟨_, isBandsOf_thinBand (hG.isTangleGerm hz)
    (fun i t => ⟨(hC 0 i t).symm, fun x y e => ?_⟩)
    (fun j t ht => ⟨(hA 0 j t ht).symm, fun x y e => ?_⟩) hw (hp 0 hz _ hw (min_le_left _ _)),
    hoff 0 hz _ hw (min_le_right _ _)⟩
  · obtain ⟨z, h, h'⟩ := hCw 0 hz i t
    exact pos_of_vol o h h' e
  · obtain ⟨z, h, h'⟩ := hAw 0 hz j t ht
    exact pos_of_vol o h h' e

/-- **Bands run along every stated tangle.** -/
theorem exists_isBandsOf [T2Space F] (o : ManifoldOrientation (𝓡∂ 2) F)
    (α : Canon.Skein.StatedTangle F) : ∃ T, IsBandsOf α T :=
  let ⟨T, h, _⟩ := exists_isBandsOf_off o α isClosed_empty (disjoint_empty _)
  ⟨T, h⟩

end Published2.Links.StatedTangle
