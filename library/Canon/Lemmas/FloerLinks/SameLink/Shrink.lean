/-
A drawing is joined to one with short crossings.
-/
import Canon.Lemmas.FloerLinks.SameLink.Path
import Canon.Lemmas.FloerLinks.SameLink.ShrinkPosition

/-!
# Shrinking the crossings

Every drawing is joined to a drawing by a cut diagram with short crossing segments: a subdivision
puts a corner on each plain segment next to a crossing, and a path of positions slides the corners
of the crossings into their segments.

## Main results

* `FloerLinks.SameLink.draws_of_subdivision`: subdivisions are drawn by the same placement.
* `FloerLinks.SameLink.exists_isJoined_short`: the statement.
-/

open Set AffineMap GlFoam FoamCat
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

variable {D : DrawnDiagram} {κ : ℝ} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- A subdivision is drawn by the placement of the diagram. -/
theorem draws_of_subdivision {D' : DrawnDiagram} {p : Fin D'.numEdges → Fin D.numEdges}
    {σ : Fin D.numCrossings ≃ Fin D'.numCrossings} (hs : IsSegmentSubdivision D D' p σ)
    {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L k) : Draws D' L k := by
  choose a b ha hab hb hat hbt using hs.exists_params
  refine IsCarriedInto.draws (h := k) (k := k) (p := p) (φ := fun e => lineMap (a e) (b e))
    (σ := σ) ⟨fun e => AffineMap.lineMap_continuous.continuousOn, fun e x _ y _ hxy => ?_,
      fun e x hx => ?_, fun e x _ => congrArg k ?_, fun e f hf => ?_, fun c x hx => ?_,
      fun c => (hs.over c).1, fun c => (hs.under c).1⟩ hd.1 hd
  · simp only [lineMap_apply_module', smul_eq_mul]
    linarith [mul_lt_mul_of_pos_right hxy (sub_pos.2 (hab e))]
  · have h := lineMap_mem_segment ℝ (a e) (b e) hx
    rw [segment_eq_Icc (hab e).le] at h
    exact ⟨(ha e).trans h.1, h.2.trans (hb e)⟩
  · rw [hat, hbt]
    exact ((lineMap (D.tail (p e)) (D.head (p e)) : ℝ →ᵃ[ℝ] ℝ × ℝ).apply_lineMap _ _ x).symm
  · simp only [lineMap_apply_zero, lineMap_apply_one]
    rcases hs.follows_cases hf with ⟨hp, -⟩ | ⟨hp, h₁, h₂⟩
    · exact Or.inl ⟨hp, lineMap_injective ℝ (D.tail_ne_head (p e))
        (by rw [← hbt, ← hf, hat f, hp])⟩
    · exact Or.inr ⟨hp, lineMap_injective ℝ (D.tail_ne_head (p e))
        (by rw [← hbt, h₁, lineMap_apply_one]),
        lineMap_injective ℝ (D.tail_ne_head (p f)) (by rw [← hat, h₂, lineMap_apply_zero])⟩
  · classical
    obtain ⟨e₀, he₀, ht₀⟩ := hs.exists_first c
    have h₀ : a e₀ = 0 := lineMap_injective ℝ (D.tail_ne_head (p e₀))
      (by rw [← hat, ht₀, he₀, lineMap_apply_zero])
    obtain ⟨e, he, hmax⟩ := (Finset.univ.filter fun e => p e = c ∧ a e ≤ x).exists_max_image a
      ⟨e₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, he₀, h₀ ▸ hx.1⟩⟩
    obtain ⟨-, hpe, hax⟩ := Finset.mem_filter.1 he
    have hxb : x ≤ b e := by
      by_contra! hlt
      have hne : D'.head e ≠ D.head (p e) := fun h => (hlt.trans_le hx.2).ne <|
        lineMap_injective ℝ (D.tail_ne_head (p e)) (by rw [← hbt, h, lineMap_apply_one])
      obtain ⟨f, hpf, hf⟩ := hs.exists_follows_of_ne hne
      have hfa : a f = b e := lineMap_injective ℝ (D.tail_ne_head (p e))
        (by rw [← hbt, ← hf, hat f, hpf])
      linarith [hmax f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hpf.trans hpe, hfa ▸ hlt.le⟩),
        hab e]
    have hm : x ∈ segment ℝ (a e) (b e) := by
      rw [segment_eq_Icc (hab e).le]
      exact ⟨hax, hxb⟩
    rw [segment_eq_image_lineMap] at hm
    obtain ⟨r, hr, hrx⟩ := hm
    exact ⟨e, r, hr, hpe, hrx⟩

/-- The segment along which a track lies once the crossings have their old size. -/
def trackTarget : Track D → Fin D.numEdges :=
  Sum.elim id CrossingEnd.next

namespace IsThin

variable (hκ : IsThin D κ) (hA : CrossingsApart D)
include hκ hA

omit hA in
/-- Once the crossings have their old size every track runs forwards on a segment. -/
theorem exists_target_params (i : Track D) : ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
    trackFirst D κ 1 i = point D (trackTarget i) a ∧
    trackLast D κ 1 i = point D (trackTarget i) b := by
  rcases i with e | h
  · obtain ⟨h₁, h₂, h₃⟩ := hκ.ends_mem (t := 1) (right_mem_Icc.2 zero_le_one) e
    exact ⟨_, _, h₁, h₂, h₃, rfl, rfl⟩
  · have := hκ.pos
    have := hκ.lt_half
    have h₀ := h.point_next 0
    have h₁ := h.point_next κ
    simp only [zero_smul, add_zero, sub_zero] at h₀
    obtain ⟨x, _ | _⟩ := h
    · exact ⟨1 - κ, 1, by linarith, by linarith, le_rfl,
        by simpa [trackFirst, trackTarget, outerEnd] using h₁.symm,
        by simpa [trackLast, trackTarget, innerEnd] using h₀.symm⟩
    · exact ⟨0, κ, le_rfl, by linarith, by linarith,
        by simpa [trackFirst, trackTarget, innerEnd] using h₀.symm,
        by simpa [trackLast, trackTarget, outerEnd] using h₁.symm⟩

omit hκ hA in
/-- Some track begins where a segment does. -/
theorem exists_target_first (a : Fin D.numEdges) :
    ∃ i, trackTarget i = a ∧ trackFirst D κ 1 i = D.tail a := by
  by_cases hl : lowEnd D κ 1 a = 0
  · exact ⟨.inl a, rfl, by simp [trackFirst, hl]⟩
  have hp : ¬D.IsPlain (D.succEdge.symm a) := fun h => hl (by simp [lowEnd, h])
  obtain ⟨x, hx⟩ : ∃ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
      Sum.elim D.overEdge D.underEdge x = D.succEdge.symm a := by
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hp
    obtain ⟨c, hc | hc⟩ := hp
    exacts [⟨.inl c, hc⟩, ⟨.inr c, hc⟩]
  refine ⟨.inr (x, true), ?_, ?_⟩
  · simp [trackTarget, CrossingEnd.next, CrossingEnd.edge, hx]
  · simp [trackFirst, innerEnd, CrossingEnd.corner, CrossingEnd.edge, hx,
      ← D.tail_succEdge (D.succEdge.symm a)]

omit hκ hA in
/-- Some track stops where a segment does. -/
theorem exists_target_last (a : Fin D.numEdges) :
    ∃ i, trackTarget i = a ∧ trackLast D κ 1 i = D.head a := by
  by_cases hl : highEnd D κ 1 a = 1
  · exact ⟨.inl a, rfl, by simp [trackLast, hl]⟩
  have hp : ¬D.IsPlain (D.succEdge a) := fun h => hl (by simp [highEnd, h])
  obtain ⟨x, hx⟩ : ∃ x : Fin D.numCrossings ⊕ Fin D.numCrossings,
      Sum.elim D.overEdge D.underEdge x = D.succEdge a := by
    simp only [DrawnDiagram.IsPlain, not_forall, not_and_or, not_not] at hp
    obtain ⟨c, hc | hc⟩ := hp
    exacts [⟨.inl c, hc⟩, ⟨.inr c, hc⟩]
  refine ⟨.inr (x, false), ?_, ?_⟩
  · simp [trackTarget, CrossingEnd.next, CrossingEnd.edge, hx]
  · simp [trackLast, innerEnd, CrossingEnd.corner, CrossingEnd.edge, hx, D.tail_succEdge]

/-- With the crossings at their old size the moved pieces subdivide the diagram. -/
theorem exists_isSegmentSubdivision {hT : IsPosition (cutDiagram D _ hκ.isCuts_zero)
      fun q => shrunkPoint D κ 1 (parent q) (start q)} :
    ∃ p σ, IsSegmentSubdivision D (reposition (cutDiagram D _ hκ.isCuts_zero)
      (fun q => shrunkPoint D κ 1 (parent q) (start q)) hT) p σ := by
  choose τ hτp hτs using hκ.exists_track
  choose a b ha hab hb hfa hlb using hκ.exists_target_params
  have ht : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set D' := reposition (cutDiagram D _ hκ.isCuts_zero)
      (fun q => shrunkPoint D κ 1 (parent q) (start q)) hT
  have h₁ : ∀ q, D'.tail q = trackFirst D κ 1 (τ q) := fun q =>
    (hκ.moved_track hA (hτp q) (hτs q)).1
  have h₂ : ∀ q, D'.head q = trackLast D κ 1 (τ q) := fun q =>
    (hκ.moved_track hA (hτp q) (hτs q)).2
  have hsurj : ∀ i, ∃ q, τ q = i := fun i => by
    obtain ⟨q, hp, hs⟩ := hκ.exists_piece_track i
    exact ⟨q, hκ.trackFirst_injective hA ht <|
      (h₁ q).symm.trans (hκ.moved_track hA hp hs).1⟩
  have hend : ∀ {e : Fin D.numEdges}, ¬D.IsPlain e →
      trackFirst D κ 1 (.inl e) = D.tail e ∧ trackLast D κ 1 (.inl e) = D.head e := fun he => by
    simp [trackFirst, trackLast, lowEnd, highEnd, he]
  have ho : ∀ c, τ (hκ.isCuts_zero.overPiece c) = .inl (D.overEdge c) := fun c =>
    hκ.trackFirst_injective hA ht <| (h₁ _).symm.trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_overPiece c) (hκ.crossing_piece c).1).1
  have hu : ∀ c, τ (hκ.isCuts_zero.underPiece c) = .inl (D.underEdge c) := fun c =>
    hκ.trackFirst_injective hA ht <| (h₁ _).symm.trans
      (hκ.moved_track hA (hκ.isCuts_zero.parent_underPiece c) (hκ.crossing_piece c).2).1
  refine ⟨fun q => trackTarget (τ q), Equiv.refl _, fun q => ?_, fun q => ?_, fun q => ?_,
    fun e => ?_, fun e => ?_, fun c => ?_, fun c => ?_⟩
  · rw [h₁, hfa]
    exact mem_segment_iff.2 ⟨_, ⟨ha _, (hab _).le.trans (hb _)⟩, rfl⟩
  · rw [h₂, hlb]
    exact mem_segment_iff.2 ⟨_, ⟨(ha _).trans (hab _).le, hb _⟩, rfl⟩
  · refine ⟨b (τ q) - a (τ q), sub_pos.2 (hab _), ?_⟩
    rw [h₁, h₂, hfa, hlb, point_eq, point_eq]
    module
  · obtain ⟨i, hi, hi'⟩ := exists_target_first (κ := κ) e
    obtain ⟨q, rfl⟩ := hsurj i
    exact ⟨q, hi, (h₁ q).trans hi'⟩
  · obtain ⟨i, hi, hi'⟩ := exists_target_last (κ := κ) e
    obtain ⟨q, rfl⟩ := hsurj i
    exact ⟨q, hi, (h₂ q).trans hi'⟩
  · obtain ⟨e₁, e₂⟩ := hend (fun h => (h c).1 rfl : ¬D.IsPlain (D.overEdge c))
    exact ⟨congrArg trackTarget (ho c), (h₁ _).trans ((congrArg _ (ho c)).trans e₁),
      (h₂ _).trans ((congrArg _ (ho c)).trans e₂)⟩
  · obtain ⟨e₁, e₂⟩ := hend (fun h => (h c).2 rfl : ¬D.IsPlain (D.underEdge c))
    exact ⟨congrArg trackTarget (hu c), (h₁ _).trans ((congrArg _ (hu c)).trans e₁),
      (h₂ _).trans ((congrArg _ (hu c)).trans e₂)⟩

/-- At the start the moved cuts are the cuts. -/
theorem shrunkPoint_zero :
    (fun q => shrunkPoint D κ 0 (parent q) (start q)) =
      (cutDiagram D _ hκ.isCuts_zero).tail := by
  funext q
  obtain ⟨i, hp, hs⟩ := hκ.exists_track q
  refine (hκ.moved_track hA hp hs).1.trans ?_
  show _ = point D (parent q) (start q)
  rw [hp, hs]
  rcases i with e | ⟨x, _ | _⟩
  · rfl
  · simp [trackFirst, trackEdge, trackFrom, outerEnd, CrossingEnd.corner, CrossingEnd.edge]
  · simp [trackFirst, trackEdge, trackFrom, CrossingEnd.innerEnd_eq]

end IsThin

/-- The places of the cuts change continuously. -/
theorem continuous_shrunkPoint (e : Fin D.numEdges) (x : ℝ) :
    Continuous fun t => shrunkPoint D κ t e x := by
  have hlo : ∀ f, Continuous fun t => lowEnd D κ t f := fun f => by
    unfold lowEnd
    split_ifs <;> fun_prop
  have hhi : ∀ f, Continuous fun t => highEnd D κ t f := fun f => by
    unfold highEnd
    split_ifs <;> fun_prop
  have hp : ∀ (f : Fin D.numEdges) {g : ℝ → ℝ}, Continuous g →
      Continuous fun t => point D f (g t) := fun f g hg =>
    AffineMap.lineMap_continuous.comp hg
  have hj : ∀ f, Continuous fun t => junction D κ t f := fun f => by
    unfold junction
    split_ifs
    exacts [hp _ (hlo _), hp _ (hhi _)]
  unfold shrunkPoint
  split_ifs
  exacts [hj _, hj _, hp _ (hlo _), hp _ (hhi _)]

/-- **Short crossings.**  Every drawing is joined to one by a cut diagram with short crossing
segments. -/
theorem exists_isJoined_short {N : ℕ} (hD : D.IsUncoloured)
    (hA : CrossingsApart D) {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L k) :
    ∃ (S : Fin D.numEdges → Finset ℝ) (hS : IsShort D S) (k₀ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
      (hd₀ : Draws (cutDiagram D S hS.toIsCuts) L k₀),
      Drawing.IsJoined N ⟨D, k, hD, hA, hd⟩
        (⟨cutDiagram D S hS.toIsCuts, k₀, isUncoloured_cutDiagram hD,
          crossingsApart_cutDiagram hA, hd₀⟩ : Drawing L) := by
  obtain ⟨κ, hκ⟩ := exists_isThin hA
  refine ⟨_, hκ.isShort, ?_⟩
  set E := cutDiagram D _ hκ.isCuts_zero
  have huE : E.IsUncoloured := isUncoloured_cutDiagram hD
  have haE : CrossingsApart E := crossingsApart_cutDiagram hA
  set T : ℝ → Fin E.numEdges → ℝ × ℝ :=
    fun t q => shrunkPoint D κ (1 - t) (parent q) (start q) with hT
  have hcont : Continuous T :=
    continuous_pi fun q => (continuous_shrunkPoint _ _).comp (continuous_const.sub continuous_id)
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, IsPosition E (T t) := fun t ht =>
    hκ.isPosition hA ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : ∀ (U : Fin E.numEdges → ℝ × ℝ) (hU : IsPosition E U),
      U = (fun q => shrunkPoint D κ 1 (parent q) (start q)) →
      ∃ p σ, IsSegmentSubdivision D (reposition E U hU) p σ := by
    rintro U hU rfl
    exact hκ.exists_isSegmentSubdivision hA
  have hT0 : T 0 = fun q => shrunkPoint D κ 1 (parent q) (start q) := by
    funext q
    simp [hT]
  obtain ⟨p, σ, hs⟩ := hsub _ (hpos 0 (left_mem_Icc.2 zero_le_one)) hT0
  have hd₁ := draws_of_subdivision hs hd
  obtain ⟨k₀, hd₀, -, hj⟩ := exists_isJoined_of_path (N := N) huE haE T zero_le_one
    hcont.continuousOn hpos k hd₁
  have hj₀ := (isJoined_of_subdivision (N := N) hs (hu := hD) (ha := hA) (hd := hd)
    (hu' := isUncoloured_reposition huE) (ha' := crossingsApart_reposition haE)
    (hd' := hd₁)).trans hj
  have aux : ∀ (U : Fin E.numEdges → ℝ × ℝ) (hU : IsPosition E U) (hdU : Draws (reposition E U hU)
      L k₀), U = E.tail → Drawing.IsJoined N ⟨D, k, hD, hA, hd⟩
        ⟨_, k₀, isUncoloured_reposition huE, crossingsApart_reposition haE, hdU⟩ →
      ∃ hd₂ : Draws E L k₀, Drawing.IsJoined N ⟨D, k, hD, hA, hd⟩
        (⟨E, k₀, huE, haE, hd₂⟩ : Drawing L) := by
    rintro U hU hdU rfl h
    have key : ∀ (X : DrawnDiagram) (hu : X.IsUncoloured) (ha : CrossingsApart X)
        (hx : Draws X L k₀), X = E → Drawing.IsJoined N ⟨D, k, hD, hA, hd⟩ ⟨X, k₀, hu, ha, hx⟩ →
        ∃ hd₂ : Draws E L k₀, Drawing.IsJoined N ⟨D, k, hD, hA, hd⟩
          (⟨E, k₀, huE, haE, hd₂⟩ : Drawing L) := by
      rintro X hu ha hx rfl h'
      exact ⟨hx, h'⟩
    exact key _ _ _ _ (reposition_tail E) h
  have hT1 : T 1 = E.tail := by
    refine Eq.trans (funext fun q => ?_) (hκ.shrunkPoint_zero hA)
    show shrunkPoint D κ (1 - 1) _ _ = _
    rw [sub_self]
  exact ⟨k₀, aux _ _ hd₀ hT1 hj₀⟩

end FloerLinks.SameLink
