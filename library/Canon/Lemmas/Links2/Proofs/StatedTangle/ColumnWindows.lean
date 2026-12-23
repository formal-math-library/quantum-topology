/-
A crossing in a column of a stated tangle, run through at constant speed, and its smoothings.
-/
import Canon.Bridge.Proofs.Skein.Marked.ColumnPictures
import Canon.Bridge.Proofs.Skein.Marked.SmoothingMove
import Canon.Bridge.Proofs.Skein.Marked.StraightCurves
import Canon.Lemmas.Links2.Proofs.StatedTangle.Spectator

/-!
# Stated tangles with a crossing or a smoothing in a column

A stated tangle which is the model of a crossing in a column is isotopic to one with the same framed
points whose curves run along the two strands of the crossing at constant speed.  A stated tangle
which is a smoothing in a column is isotopic to one with another profile of the smoothing there.

## Main results

* `Published2.Links.StatedTangle.exists_isWindows`: the crossing.
* `Published2.Links.StatedTangle.exists_agreesInColumn_profile`: the smoothings.
-/

noncomputable section

open Set Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff

namespace Published2.Links.StatedTangle

/-- The cores of the standard crossing go to the crossing of the column. -/
theorem cubeMap_crossStrip_mem (w : Fin 2) (X : ℝ) :
    cubeMap (1 / 4) (crossStrip w (X, 0)) ∈ crossingModel := by
  rcases Fin.exists_fin_two.1 ⟨w, rfl⟩ with rfl | rfl
  · rw [crossStrip_zero, cubeMap_over]
    exact .inl ⟨by simp, by simp⟩
  · rw [crossStrip_one, cubeMap_under]
    exact .inr ⟨by simp, by simp⟩

/-- The points over the crossing of the column are the cores of the standard crossing. -/
theorem exists_eq_crossStrip {p : EuclideanSpace ℝ (Fin 3)}
    (h : cubeMap (1 / 4) p ∈ crossingModel) : ∃ w X, p = crossStrip w (X, 0) := by
  have inj := (bijective_cubeMap (k := 1 / 4) (by norm_num)).1
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · refine ⟨0, 4 * cubeMap (1 / 4) p 0, inj ?_⟩
    rw [crossStrip_zero, cubeMap_over]
    ext i
    fin_cases i
    · simp
    · simpa using a
    · simpa using b
  · refine ⟨1, 4 * cubeMap (1 / 4) p 1, inj ?_⟩
    rw [crossStrip_one, cubeMap_under]
    ext i
    fin_cases i
    · simpa using a
    · simp
    · simpa using b

/-- The strands of the crossing lie in a closed cube. -/
theorem cubeMap_crossStrip_mem_displacementBox (u : Fin 2) {X : ℝ} (hX : |X| ≤ 3) :
    cubeMap (1 / 4) (crossStrip u (X, 0)) ∈ OtherBridge.displacementBox := by
  have h : |1 / 4 * X| ≤ 7 / 8 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    linarith
  have h' : |bend ((1 / 4 * X) ^ 2)| ≤ 7 / 8 := by
    rw [abs_of_nonneg (bend_nonneg _)]
    linarith [bend_le ((1 / 4 * X) ^ 2)]
  have h0 : |(0 : ℝ)| ≤ 7 / 8 := by norm_num
  intro i
  rcases Fin.exists_fin_two.1 ⟨u, rfl⟩ with rfl | rfl
  · rw [crossStrip_zero, cubeMap_over]
    fin_cases i
    exacts [h, h0, h']
  · rw [crossStrip_one, cubeMap_under]
    fin_cases i
    exacts [h0, h, h0]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- **A new parametrisation.** Framed curves which run through the curves of a stated tangle are the
curves of a stated tangle with the same framed points and the same signed ends. -/
theorem exists_statedTangle_of_range (α : Canon.Skein.StatedTangle F)
    {loop : Fin α.numLoops → ℝ → FramedPoint F} {arc : Fin α.numArcs → ℝ → FramedPoint F}
    (h : IsMarkedCurves univ loop arc) (hl : ∀ i, range (loop i) = range (α.loop i))
    (ha : ∀ j, arc j '' Icc 0 1 = α.arc j '' Icc 0 1) :
    ∃ (hb : IsTangleBand loop arc) (σ : Fin α.numArcs × Bool → ℤˣ),
      (⟨⟨_, _, loop, arc, hb⟩, σ⟩ : Canon.Skein.StatedTangle F).support = α.support ∧
      (⟨⟨_, _, loop, arc, hb⟩, σ⟩ : Canon.Skein.StatedTangle F).statedEnds = α.statedEnds := by
  have hα := isTallTangle_of_isTangleBand α.isTangleBand
  -- an end is an end
  have hend : ∀ j b, ∃ b', arc j (endTime b) = α.arc j (endTime b') := by
    intro j b
    obtain ⟨t, ht, e⟩ : arc j (endTime b) ∈ α.arc j '' Icc 0 1 :=
      ha j ▸ mem_image_of_mem _ (endTime_mem b)
    have hn : t ∉ Ioo (0 : ℝ) 1 := fun h' =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 (α.isTangleBand.arc_interior j t h')
        (e ▸ h.end_boundary j b)
    rcases ht.1.eq_or_lt with rfl | h0
    · exact ⟨false, e.symm⟩
    · obtain rfl : t = 1 := by_contra fun h1 => hn ⟨h0, ht.2.lt_of_ne h1⟩
      exact ⟨true, e.symm⟩
  choose f hf using hend
  have hinj : ∀ j, Injective (f j) := fun j b b' e => by
    have e' := h.injective j j _ (endTime_mem b) _ (endTime_mem b')
      (congrArg Bundle.TotalSpace.proj ((hf j b).trans (e ▸ (hf j b').symm)))
    exact endTime_injective e'.2
  have hb : IsTangleBand loop arc := by
    refine IsTallTangle.isTangleBand ⟨h, fun p q hpq => ?_⟩ (fun i t => ?_) fun j t ht => ?_
    · rw [hf p.1 p.2, hf q.1 q.2]
      refine hα.heights_ne (p.1, f p.1 p.2) (q.1, f q.1 q.2) fun e => hpq ?_
      obtain ⟨j, b⟩ := p
      obtain ⟨j', b'⟩ := q
      obtain rfl : j = j' := congrArg Prod.fst e
      exact Prod.ext rfl (hinj j (congrArg Prod.snd e))
    · obtain ⟨t', e⟩ : loop i t ∈ range (α.loop i) := hl i ▸ mem_range_self t
      exact e ▸ α.isTangleBand.loop_height i t'
    · obtain ⟨t', ht', e⟩ : arc j t ∈ α.arc j '' Icc 0 1 := ha j ▸ mem_image_of_mem _ ht
      exact e ▸ α.isTangleBand.arc_height j t' ht'
  refine ⟨hb, fun p => α.state (p.1, f p.1 p.2), ?_, ?_⟩
  · exact congrArg₂ (· ∪ ·) (iUnion_congr hl) (iUnion_congr ha)
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨j, b⟩, rfl⟩
      exact ⟨(j, f j b), Prod.ext (congrArg Bundle.TotalSpace.proj (hf j b).symm) rfl⟩
    · rintro _ ⟨⟨j, b⟩, rfl⟩
      obtain ⟨b, rfl⟩ := Finite.surjective_of_injective (hinj j) b
      exact ⟨(j, b), Prod.ext (congrArg Bundle.TotalSpace.proj (hf j b)) rfl⟩

/-- The points of the curves of a tangle are the points of its framed points. -/
theorem exists_proj_eq_curvePoint (β : Canon.Skein.StatedTangle F)
    {k : Fin β.numLoops ⊕ Fin β.numArcs} {t : ℝ} (ht : t ∈ coreDom k) :
    ∃ p ∈ β.support, p.proj = curvePoint β.loop β.arc k t := by
  cases k with
  | inl i => exact ⟨_, .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩), rfl⟩
  | inr j => exact ⟨_, .inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ ht⟩), rfl⟩

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ} {K : Set (FramedPoint F)}
  {E : Set ((F × ℝ) × ℤˣ)} {α : Canon.Skein.StatedTangle F} [T2Space F]

/-- **A crossing in a column run through at constant speed.** -/
theorem exists_isWindows (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K)
    (hα : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E crossingModel ∅ α) :
    ∃ β : Canon.Skein.StatedTangle F, α.IsIsotopic β ∧
      AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E crossingModel ∅ β ∧
      ∃ ι τ v, IsWindows (column (ψ ∘ Canon.Skein.planePoint) c r ∘ cubeMap (1 / 4))
        (curvePoint β.loop β.arc) ι τ v := by
  obtain ⟨hr, h0, h1, hd⟩ := id hK
  have hk : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  obtain ⟨hemb, hbij⟩ := isOpenEmbedding_columnChart (c := c) hψ hr.ne'
  have hs := contMDiff_columnChart hψ c r
  have hc := isPositiveEmbedding_cubeMap hk
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r with hχ
  have hα' := (isTallTangle_of_isTangleBand α.isTangleBand).isMarkedCurves
  have hlines : ∀ k, ∀ t ∈ coreDom k, ∀ p : EuclideanSpace ℝ (Fin 3), (∀ i, |p i| < 4) →
      curvePoint α.loop α.arc k t = (χ ∘ cubeMap (1 / 4)) p → ∃ w X, p = crossStrip w (X, 0) := by
    intro k t ht p hp e
    obtain ⟨z, hz, ez⟩ := exists_proj_eq_curvePoint α ht
    refine exists_eq_crossStrip ?_
    rcases hα.1.subset hz with hzK | ⟨q, hq, rfl⟩
    · exact absurd ⟨_, abs_cubeMap_quarter_lt hp, (ez.trans e).symm⟩
        (disjoint_left.1 hd ⟨z, hzK, rfl⟩)
    · exact column_injective hψ hr.ne' (ez.trans e) ▸ hq.1
  have hmid : ∀ w, ∃ k, ∃ t ∈ coreDom k,
      curvePoint α.loop α.arc k t = (χ ∘ cubeMap (1 / 4)) (crossStrip w (0, 0)) := by
    intro w
    have hz : columnPoint ψ c r (cubeMap (1 / 4) (crossStrip w (0, 0))) ∈ α.support :=
      hα.1.symm.subset (.inr ⟨_, ⟨cubeMap_crossStrip_mem w 0, abs_cubeMap_quarter_lt
        (abs_crossStrip_lt (by norm_num) (by norm_num) (by simp))⟩, rfl⟩)
    rcases hz with h | h <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · obtain ⟨t, e⟩ := hi
      exact ⟨Sum.inl i, t, mem_univ _, congrArg Bundle.TotalSpace.proj e⟩
    · obtain ⟨t, ht, e⟩ := hi
      exact ⟨Sum.inr i, t, ht, congrArg Bundle.TotalSpace.proj e⟩
  obtain ⟨loop, arc, hT, -, hl, ha, ι, τ, v, hW⟩ :=
    exists_straight_curves (φ := χ ∘ cubeMap (1 / 4)) ⟨_, _, α.loop, α.arc, hα'⟩
      (hemb.comp hc.1) (hs.comp hc.2.1)
      (fun p => by
        rw [mfderiv_comp p (hs.mdifferentiableAt (by simp)) (hc.2.1.mdifferentiableAt (by simp))]
        exact (hbij _).comp (hc.bijective_mfderiv p))
      (fun p => hψ.isInteriorPoint _) hlines hmid
  obtain ⟨hb, σ, h1, h2⟩ := exists_statedTangle_of_range α hT hl ha
  exact ⟨⟨⟨_, _, loop, arc, hb⟩, σ⟩,
    Canon.Skein.StatedTangle.isIsotopic_of_statedEnds_eq h1.symm h2.symm,
    ⟨h1.trans hα.1, h2.trans hα.2⟩, ι, τ, v, hW⟩

/-- **Profiles of a smoothing in a column.**  A stated tangle which is one profile of a smoothing in
a column is isotopic to a stated tangle which is another one there and has the same other points. -/
theorem exists_agreesInColumn_profile (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    {P Q : ℝ → ℝ} {f g : ℝ × ℝ → ℝ} (hP : IsProfile P f) (hQ : IsProfile Q g)
    (hα : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E (profileModel κ P f) ∅ α) :
    ∃ β : Canon.Skein.StatedTangle F, α.IsIsotopic β ∧
      AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E (profileModel κ Q g) ∅ β := by
  have hm := hP.isMove_flow hQ hκ hψ hK hα
  have hβ : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E (profileModel κ Q g) ∅
      (hm 1).tangle := ⟨(hm 1).support_tangle.trans (hP.image_flow_support hQ hκ hψ hK hα),
    (hm 1).statedEnds_tangle.trans hα.2⟩
  exact ⟨_, isIsotopic_of_profiles hψ hK hκ hP hQ hα hβ, hβ⟩

end Published2.Links.StatedTangle
