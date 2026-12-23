/-
The charts of the capped diagram meet the curves in the axes and turn alike.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Topology.Joined
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Pairing.X.Proofs.CodeData

/-!
# The charts of the capped diagram

The charts carried from the picture and from the reflected code send the curves of the capped
diagram to the axes as a bordered code asks, the loops leave the extra point along the ends `0`
and `1`, and all of them are joined across the seam.

## Main results

* `FloerTheory.BorderedUniqueness.cappedCharts_axes`: the curves in the charts.
* `FloerTheory.BorderedUniqueness.cappedCharts_rays`: the starts of the loops.
* `FloerTheory.BorderedUniqueness.areCoherentlyOriented_cappedCharts`: one orientation.
-/

open scoped Manifold ContDiff Real
open Set Metric Topology Function BorderedFloer BorderedFloer.CodeGluing BorderedFloer.Gluing
  BorderedFloer.PointedMatchedCircle BorderedFloer.CurvePairing HeegaardFloer
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open FloerTheory.DiagonalPiece (oldPoint circleIndex pathIndex loopOfSide)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : AnalyticBorderedDiagram torusCircle} {γ : Fin 2 → Circle → H.Surface} {m : ℕ} {p₀ : Fin m}
  {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4} {low₀ : Fin m → Fin H.alphaCount ⊕ Fin 2}
  {up₀ : Fin m → Fin (H.alphaCount + 1)} {P₀ : Finset (Fin m × ZMod 4)} {pt₀ : Fin m → H.Surface}
  {c : Fin m → OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {w₀ : H.Surface}
  {e : H.Surface → M} {Hα Hβ : Set M} {turn : ℝ → ℝ}
  {Κ : torusCircle.Surface × ℝ → M} {push : M → M}
  {a : Fin (H.alphaCount + 1) → Circle → M} {b : Fin (H.alphaCount + 1 + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {cT : OpenPartialHomeomorph ((𝓡∂ 3).boundary M) ℂ}
  {cH : OpenPartialHomeomorph (univ : Set H.Surface) ℂ} {N : Circle × ℝ → M}
  {cc : Fin (m + 8) → OpenPartialHomeomorph
    (sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) ℂ}
  (hK : IsCapping φ o e Hα Hβ turn Κ push a b l (c p₀) cT cH N)
  (hcc : IsCappedCharts φ e push p₀ c cT cH N cc)

theorem mirror_re (z : ℂ) : (mirror z).re = z.im := by
  simp [mirror]

theorem mirror_im (z : ℂ) : (mirror z).im = z.re := by
  simp [mirror]

include hK

/-- **The curves at a pushed point of the picture.** -/
theorem IsCapping.mem_picture {x : ℝ × ℝ} (hx : ¬IsTranslate x 0) :
    (∀ i, push (φ (pushOut x)) ∉ range (a i)) ∧
    (∀ s, push (φ (pushOut x)) ∈ range (l s) ↔ x ∈ curveLine (s.castAdd 2)) ∧
    (push (φ (pushOut x)) ∈ ⋃ j, range (b j) ↔ ∃ s : Fin 2, x ∈ curveLine (s.natAdd 2)) := by
  obtain ⟨h1, h2⟩ := hK.curves.notMem_circles hK.bordered hK.piece hK.isPush (pushOut x)
  have h3 := fun s => hK.curves.mem_left hK.bordered hK.piece hK.isPush s hx
  refine ⟨h1, fun s => (h3 s).1, ?_⟩
  rw [mem_iUnion]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i | s, rfl⟩ := circleIndex.surjective j
    · exact absurd hj (h2 i)
    · exact ⟨s, (h3 s).2.1 hj⟩
  · rintro ⟨s, hs⟩
    exact ⟨_, (h3 s).2.2 hs⟩

/-- **The curves at a pushed point of the diagram.** -/
theorem IsCapping.mem_diagram (hγ : ∀ s, range (γ s) = range (H.arc s)) {x : H.Surface}
    (hx : x ≠ H.puncture) :
    (∀ s, push (e x) ∉ range (l s)) ∧
    (push (e x) ∈ ⋃ i, range (a i) ↔
      x ∈ ⋃ j : Fin (H.alphaCount + 1), range (H.beta (j.cast (add_comm _ _)))) ∧
    (push (e x) ∈ ⋃ j, range (b j) ↔ x ∈ (⋃ i, range (H.alpha i)) ∪ ⋃ s, range (γ s)) := by
  obtain ⟨h1, h2, h3⟩ := hK.curves.mem_right hK.bordered hK.piece hK.isPush hx
  refine ⟨h2, by simp [h1], ?_⟩
  simp only [mem_iUnion, mem_union, hγ]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨i, rfl⟩ := circleIndex.surjective j
    rcases i with i | s
    · exact Or.inl ⟨i, (h3 (Sum.inl i)).1 hj⟩
    · exact Or.inr ⟨s, (h3 (Sum.inr s)).1 hj⟩
  · rintro (⟨i, hi⟩ | ⟨s, hs⟩)
    · exact ⟨_, (h3 (Sum.inl i)).2 hi⟩
    · exact ⟨_, (h3 (Sum.inr s)).2 hs⟩

include hcc

/-- A chart at a crossing of the picture. -/
theorem IsCappedCharts.piece_apply {P : PicturePoint} (hP : P ≠ Sum.inr 1) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      ((ε : ℂ) * w ∈ ball (0 : ℂ) 1 ∧ ¬IsTranslate (chartMap P ((ε : ℂ) * w)) 0) ∧
      (((cc (piecePoint p₀ P)).symm w :
          sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) =
        push (φ (pushOut (chartMap P ((ε : ℂ) * w)))) := by
  obtain ⟨f, ε, -, hfe, hf⟩ := hcc.piece P hP
  refine ⟨ε, hf.1, fun w hw => ?_⟩
  have hεw : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    simpa using add_mul_mem_ball hf.1.1 (a := 0) (by simpa using hf.1.2) hw
  obtain ⟨h1, h2⟩ := hf.2 w hw
  rw [hfe _ hεw] at h1 h2
  refine ⟨⟨hεw, fun h => h1.2 ?_⟩, h2.trans (pictureSide_apply hK.bordered _)⟩
  rw [mem_singleton_iff, hK.centre_left]
  exact (apply_eq_iff_isTranslate hK.bordered _ _).2 h

/-- A chart at an old crossing. -/
theorem IsCappedCharts.old_apply {p : Fin m} (hp : p ≠ p₀) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ w ∈ ball (0 : ℂ) 1,
      (mirror ((ε : ℂ) * w) ∈ ball (0 : ℂ) 1 ∧
        (((c p).symm (mirror ((ε : ℂ) * w)) : (univ : Set H.Surface)) : H.Surface) ≠ H.puncture) ∧
      (((cc (oldPoint p)).symm w :
          sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) =
        push (e (((c p).symm (mirror ((ε : ℂ) * w)) : (univ : Set H.Surface)) : H.Surface)) := by
  obtain ⟨d, ε, -, hde, hd⟩ := hcc.old p hp
  refine ⟨ε, hd.1, fun w hw => ?_⟩
  have hεw : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := by
    simpa using add_mul_mem_ball hd.1.1 (a := 0) (by simpa using hd.1.2) hw
  obtain ⟨h1, h2⟩ := hd.2 w hw
  rw [hde _ hεw] at h1 h2
  exact ⟨⟨by rwa [mem_ball_zero_iff, norm_mirror, ← mem_ball_zero_iff],
    fun h => h1.2 (by rw [mem_singleton_iff, hK.centre_right]; exact h)⟩, h2⟩

/-- **The curves in the charts.** -/
theorem cappedCharts_axes (hγ : ∀ s, range (γ s) = range (H.arc s))
    (h₀ : IsBorderedCodeAt univ H.alpha (fun j => H.beta (j.cast (add_comm _ _))) γ p₀ edge₀ low₀
      up₀ P₀ pt₀ c w₀) :
    let A : Set M := (⋃ i, range (a i)) ∪ ⋃ s, range (l s)
    let B : Set M := ⋃ j, range (b j)
    ∀ z, ∀ w ∈ ball (0 : ℂ) 1,
      let y : M := ((cc z).symm w :
        sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N)
      (y ∈ (if z = oldPoint p₀ then range (l 0) else A) ↔ w.im = 0) ∧
      (y ∈ (if z = oldPoint p₀ then range (l 1) else B) ↔ w.re = 0) ∧
      (z = oldPoint p₀ → y ∈ A → w.im = 0 ∨ w.re = 0) ∧ (z = oldPoint p₀ → y ∉ B) := by
  intro A B z w hw y
  rcases piecePoint_cases p₀ z with ⟨P, hP, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨ε, hε, h⟩ := hcc.piece_apply hK hP
    obtain ⟨⟨hεw, hne⟩, hy⟩ := h w hw
    have hmem := chartMap_mem_curveLine_iff (P := P) hεw
    obtain ⟨ha, hl, hb⟩ := hK.mem_picture hne
    rw [show y = _ from hy]
    have him : ((ε : ℂ) * w).im = 0 ↔ w.im = 0 := by simp [hε.1.ne']
    have hre : ((ε : ℂ) * w).re = 0 ↔ w.re = 0 := by simp [hε.1.ne']
    simp only [hmem, him, hre] at hl hb
    have key : ∀ s t : Fin 2, s.castAdd 2 ≠ t.natAdd 2 ∧ t.natAdd 2 ≠ (0 : Fin 4) ∧
        t.natAdd 2 ≠ (1 : Fin 4) := by decide
    rcases P with q | i
    · rw [piecePoint_inl, if_neg (Ne.symm (DiagonalPiece.oldPoint_ne_newPoint p₀ q)),
        if_neg (Ne.symm (DiagonalPiece.oldPoint_ne_newPoint p₀ q))]
      refine ⟨?_, ?_, fun h => absurd h.symm (DiagonalPiece.oldPoint_ne_newPoint p₀ q),
        fun h => absurd h.symm (DiagonalPiece.oldPoint_ne_newPoint p₀ q)⟩
      · simp only [A, mem_union, mem_iUnion, ha, exists_false, false_or, hl,
          show curveOf (Sum.inl q) false = (loopOfSide q.1.2).castAdd 2 from rfl,
          show curveOf (Sum.inl q) true = (loopOfSide q.1.1).natAdd 2 from rfl]
        exact ⟨fun ⟨s, h⟩ => h.elim And.right fun h => absurd h.1 (key s _).1,
          fun h => ⟨_, Or.inl ⟨rfl, h⟩⟩⟩
      · rw [hb, show curveOf (Sum.inl q) false = (loopOfSide q.1.2).castAdd 2 from rfl,
          show curveOf (Sum.inl q) true = (loopOfSide q.1.1).natAdd 2 from rfl]
        exact ⟨fun ⟨s, h⟩ => h.elim (fun h => absurd h.1 (key _ s).1.symm) And.right,
          fun h => ⟨_, Or.inr ⟨rfl, h⟩⟩⟩
    · obtain rfl : i = 0 := by
        by_contra h
        exact hP (congrArg Sum.inr (by omega))
      rw [if_pos piecePoint_inr_zero, if_pos piecePoint_inr_zero]
      refine ⟨(hl 0).trans ?_, (hl 1).trans ?_, fun _ => ?_, fun _ => ?_⟩
      · simp [curveOf]
      · simp [curveOf]
      · simp only [A, mem_union, mem_iUnion, ha, exists_false, false_or, hl]
        rintro ⟨s, ⟨-, h⟩ | ⟨-, h⟩⟩
        exacts [Or.inl h, Or.inr h]
      · rw [show B = ⋃ j, range (b j) from rfl, hb,
          show curveOf (Sum.inr 0) false = 0 from rfl, show curveOf (Sum.inr 0) true = 1 from rfl]
        exact fun ⟨s, h⟩ => h.elim (fun h => (key 0 s).2.1 h.1) fun h => (key 0 s).2.2 h.1
  · obtain ⟨ε, hε, h⟩ := hcc.old_apply hK hp
    obtain ⟨⟨hball, hne⟩, hy⟩ := h w hw
    have hz : oldPoint p ≠ oldPoint p₀ := fun h => hp (DiagonalPiece.oldPoint_injective h)
    obtain ⟨hl, ha, hb⟩ := hK.mem_diagram hγ hne
    obtain ⟨-, -, hc⟩ := h₀.2.2.1 p
    obtain ⟨h1, h2, -, -⟩ := hc _ hball
    rw [if_neg hp] at h1 h2
    rw [show y = _ from hy, if_neg hz, if_neg hz]
    refine ⟨?_, ?_, fun h => absurd h hz, fun h => absurd h hz⟩
    · rw [show A = (⋃ i, range (a i)) ∪ ⋃ s, range (l s) from rfl, mem_union, ha]
      simp only [mem_iUnion, hl, exists_false, or_false]
      rw [← mem_iUnion, h2, mirror_re]
      simp [hε.1.ne']
    · rw [show B = ⋃ j, range (b j) from rfl, hb, h1, mirror_im]
      simp [hε.1.ne']

/-- **The loops leave the extra point along the ends `0` and `1`.** -/
theorem cappedCharts_rays : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ,
    (∃ r ∈ Ioo (0 : ℝ) 1, l 0 (Circle.exp (2 * π * -t)) =
      (((cc (oldPoint p₀)).symm (r : ℂ) :
        sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M)) ∧
    ∃ r ∈ Ioo (0 : ℝ) 1, l 1 (Circle.exp (2 * π * -t)) =
      (((cc (oldPoint p₀)).symm (r * Complex.I) :
        sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) := by
  obtain ⟨ε, hε, h⟩ := hcc.piece_apply hK (P := Sum.inr 0) (by decide)
  rw [piecePoint_inr_zero] at h
  refine ⟨ε / 100000, by linarith [hε.1], fun t ht => ?_⟩
  set r := 100000 * t / ε with hr
  have hr0 : r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos (by linarith [ht.1]) hε.1, (div_lt_one hε.1).2 ?_⟩
    linarith [ht.2]
  have hεr : ε * r = 100000 * t := mul_div_cancel₀ _ hε.1.ne'
  have key : ∀ (s : Fin 2) (v : ℂ), v ∈ ball (0 : ℂ) 1 →
      chartMap (Sum.inr 0) ((ε : ℂ) * v) = shears 0 (axisPoint s (-t)) →
      l s (Circle.exp (2 * π * -t)) = (((cc (oldPoint p₀)).symm v :
        sewn cT cH (fun y => push (boundaryMap φ pushOut y)) (push ∘ e) N) : M) :=
      fun s v hv he => by
    rw [hK.curves.loop, (h v hv).2, he, pushOut_eq_self]
    exact loop_outside (κ := s.castAdd 2) (by fin_cases s <;> simp)
      ((mem_loop_iff s _).2 ⟨-t, isTranslate_refl _⟩) (round _) (round _)
  have hb : ∀ v : ℂ, ‖v‖ = r → v ∈ ball (0 : ℂ) 1 := fun v hv => by
    rw [mem_ball_zero_iff, hv]
    exact hr0.2
  refine ⟨⟨r, hr0, key 0 _ (hb _ (by simp [abs_of_pos hr0.1])) ?_⟩,
    ⟨r, hr0, key 1 _ (hb _ (by simp [abs_of_pos hr0.1])) ?_⟩⟩ <;>
    rw [chartMap_inr_zero_eq] <;> congr 1 <;> simp [axisPoint, hεr]

/-- **The charts of the capped diagram induce one orientation.** -/
theorem areCoherentlyOriented_cappedCharts (hor : AreCoherentlyOriented c) :
    AreCoherentlyOriented cc := by
  have hφ := hK.bordered
  refine hK.seam.areCoherentlyOriented fun z => ?_
  rcases piecePoint_cases p₀ z with ⟨P, hP, rfl⟩ | ⟨p, hp, rfl⟩
  · obtain ⟨f, ε, -, hfe, hf⟩ := hcc.piece P hP
    obtain ⟨F, hFc, hFi, hFe⟩ := exists_chartFamily P
    refine Or.inl ⟨f, ε, hf.1, fun w hw => ⟨(hf.2 w hw).1.2, (hf.2 w hw).2⟩,
      fun t w => φ (F t w), hφ.continuous.comp_continuousOn hFc,
      fun t ht => ⟨fun u hu v hv he => hFi t ht u hu v hv
        ((apply_eq_iff_isTranslate hφ _ _).1 he),
        fun v _ => hφ.range_eq.subset (mem_range_self _)⟩, fun w hw => ?_⟩
    show φ (F 0 w) = _ ∧ φ (F 1 w) = _
    rw [(hFe w hw).1, (hFe w hw).2, hfe w hw, hK.chart_left w hw]
    exact ⟨rfl, rfl⟩
  · obtain ⟨d, ε, -, hde, hd⟩ := hcc.old p hp
    obtain ⟨F, hFc, hFi, hFe⟩ := hor p p₀
    have hm : MapsTo mirror (ball (0 : ℂ) 1) (ball 0 1) := fun v hv => by
      rwa [mem_ball_zero_iff, norm_mirror, ← mem_ball_zero_iff]
    have h1 : DiscsJoinedIn (univ : Set H.Surface) (fun v => F 0 (mirror v))
        (fun v => F 1 (mirror v)) :=
      DiscsJoinedIn.of_family (h := fun t v => F t (mirror v))
        (hFc.comp (f := fun q : ℝ × ℂ => (q.1, mirror q.2)) (by fun_prop)
          fun q hq => ⟨hq.1, hm hq.2⟩)
        fun t ht => ⟨(hFi t ht).1.comp mirror.injective.injOn hm, fun _ _ => mem_univ _⟩
    obtain ⟨G, hGc, hGi, hGe⟩ := hK.joined
    have h2 : DiscsJoinedIn (univ : Set H.Surface) (G 0) (G 1) :=
      DiscsJoinedIn.of_family hGc fun t ht => ⟨hGi t ht, fun _ _ => mem_univ _⟩
    obtain ⟨K, hKc, hKi, hKe⟩ := ((h1.congr (fun v hv => (hFe _ (hm hv)).1)
      (fun v hv => (hFe _ (hm hv)).2)).trans (h2.congr (fun v hv => (hGe v hv).1)
        fun v hv => (hGe v hv).2)).exists_family
    refine Or.inr ⟨d, ε, hd.1, fun w hw => ⟨(hd.2 w hw).1.2, (hd.2 w hw).2⟩, K, hKc, hKi,
      fun w hw => ?_⟩
    rw [hde w hw]
    exact hKe w hw

end FloerTheory.BorderedUniqueness
