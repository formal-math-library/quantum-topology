/-
The surface off the curves before and after the pushed twist.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Push
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Draw.Pieces

/-!
# The stretch on the surface

The stretch of the upper half of the strip, continued by the identity, maps the surface off the old
curves injectively and openly into the surface off the new ones.  What it misses is covered by the
discs of the strip and by the parts of the face of the base point.

## Main definitions

* `FloerTheory.BorderedUniqueness.FingerDrawing.stretchMap`: the map.
* `FloerTheory.BorderedUniqueness.FingerDrawing.offCurves`: the surface off a system of curves.

## Main results

* `FloerTheory.BorderedUniqueness.FingerDrawing.mapsTo_stretchMap`: it misses the new curves.
* `FloerTheory.BorderedUniqueness.FingerDrawing.offCurves_cases`: the cover.
* `FloerTheory.BorderedUniqueness.FingerDrawing.isOpen_preimage_stretchMap_image`: it is open.
-/

open Set Topology BorderedFloer BorderedFloer.GeometricTwist

noncomputable section

namespace FloerTheory.BorderedUniqueness.FingerDrawing

/-- Below the loop and above the height one the new curves are the line through the base point. -/
theorem IsKnots.mem_lowerCurves_of_outside {n R : ℕ} {θ : ℕ → ℝ} (h : IsKnots n R θ) {t y : ℝ}
    (hy : y < 0 ∨ 1 ≤ y) : (t, y) ∈ lowerCurves n R θ ↔ ∃ i : ℤ, t + i = 0 := by
  have hne : ∀ u, y ≠ bump n R θ u := fun u e => by
    obtain ⟨a, b⟩ := h.bump_mem u
    rcases hy with hy | hy <;> linarith [h.top_mem.2]
  rw [h.mem_lowerCurves_iff_bump, or_iff_right (hne _)]
  rcases hy with hy | hy
  · rw [turned_of_le (by linarith)]
  · rw [turned_of_ge (by linarith)]
    exact ⟨fun ⟨i, e⟩ => ⟨i - 1, by push_cast; linarith⟩,
      fun ⟨i, e⟩ => ⟨i + 1, by push_cast; linarith⟩⟩

variable {n R : ℕ} {θ : ℕ → ℝ}

/-- Every number not congruent to a crossing lies, up to a period, between two of them. -/
theorem IsKnots.exists_cell (h : IsKnots n R θ) {t : ℝ}
    (h0 : ∀ i : ℤ, t + i ≠ 0) (hf : ∀ y : ℝ, (t, y) ∉ fibres n θ) :
    ∃ k ≤ n, Int.fract t ∈ Ioo (θ k) (θ (k + 1)) := by
  have hne : ∀ k, 1 ≤ k → k ≤ n → Int.fract t ≠ θ k := fun k a b e => hf 0
    ⟨-⌊t⌋, k, a, b, by simp only; rw [← e, Int.fract]; push_cast; ring⟩
  have h0' : 0 < Int.fract t := (Int.fract_nonneg t).lt_of_ne' fun e =>
    h0 (-⌊t⌋) (by rw [Int.fract] at e; push_cast; linarith)
  rcases lt_trichotomy (Int.fract t) (θ n) with q | q | q
  · obtain ⟨k, hk, hk'⟩ := h.exists_interval h0' q hne
    exact ⟨k, hk.le, hk'⟩
  · rcases Nat.eq_zero_or_pos n with m | m
    · subst m
      exact absurd (q.trans h.zero) h0'.ne'
    · exact absurd q (hne n m le_rfl)
  · exact ⟨n, le_rfl, q, h.succ_last ▸ Int.fract_lt_one t⟩

variable {M : Type*} [TopologicalSpace M] {g : ℕ} {bd : Set M} {φ : ℝ × ℝ → M} {C U : Set M}
  {D : Fin g → Metric.closedBall (0 : ℂ) 1 → M} {G : Fin 2 → Circle × Icc (0 : ℝ) 1 → M} {w : ℝ}

/-- A function is continuous on the image of a compact set when its composite is there. -/
theorem continuousOn_image_of_isCompact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space M] {q : X → M} {f : M → Y} {K : Set X} (hK : IsCompact K) (hq : ContinuousOn q K)
    (hf : ContinuousOn (f ∘ q) K) : ContinuousOn f (q '' K) := by
  refine continuousOn_iff_isClosed.2 fun t ht => ?_
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff_isClosed.1 hf t ht
  refine ⟨q '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn
    (hq.mono inter_subset_right)).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    exact ⟨⟨p, hu'.subset ⟨hx, hp⟩, rfl⟩, p, hp, rfl⟩
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    exact ⟨(hu'.superset hp).1, hx⟩

/-- The surface off a system of curves. -/
def offCurves (S : Set M) (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
    (l : Fin 2 → Circle → M) : Set M :=
  S \ (((⋃ i, range (a i)) ∪ ⋃ j, range (l j)) ∪ ⋃ j, range (b j))

variable (W : AnnulusCollar bd φ C U D G w)

/-- The loops after the pushed twist. -/
def movedLoops (h : IsKnots n R θ) (l : Fin 2 → Circle → M) : Fin 2 → Circle → M :=
  fun j u => pushTwist W h (l j u)

theorem range_movedLoops (h : IsKnots n R θ) (l : Fin 2 → Circle → M) (j : Fin 2) :
    range (movedLoops W h l j) = pushTwist W h '' range (l j) :=
  range_comp _ _

open scoped Classical in
/-- The stretch of the upper half of the strip, the identity elsewhere. -/
def stretchMap (n R : ℕ) (θ : ℕ → ℝ) (x : M) : M :=
  if hx : x ∈ strip W '' (Icc 0 1 ×ˢ Icc 0 1) then strip W (stretch n R θ hx.choose) else x

variable (h : IsKnots n R θ)
include h

theorem stretchMap_strip {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    stretchMap W n R θ (strip W p) = strip W (stretch n R θ p) := by
  have hx : strip W p ∈ strip W '' (Icc 0 1 ×ˢ Icc 0 1) := ⟨p, hp, rfl⟩
  rw [stretchMap, dif_pos hx]
  obtain ⟨hq, e⟩ := hx.choose_spec
  generalize hx.choose = q at hq e ⊢
  obtain ⟨t, y⟩ := p
  obtain ⟨s, x⟩ := q
  obtain ⟨hxy, i, hi⟩ := (strip_eq_strip_iff W ⟨by linarith [hq.2.1], hq.2.2⟩
    ⟨by linarith [hp.2.1], hp.2.2⟩).1 e
  simp only at hxy hi
  subst hxy
  obtain ⟨ht, hy⟩ := hp
  obtain ⟨hs, -⟩ := hq
  simp only at ht hs hy
  have h1 : (i : ℝ) ≤ 1 := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) ≤ i := by linarith [hs.1, ht.2]
  obtain ⟨e0, e1⟩ := h.stretch_ends hy.1
  have key : strip W (stretch n R θ (0, x)) = strip W (stretch n R θ (1, x)) := by
    rw [e0, e1, ← strip_add_int W (turned (raise n R θ 0 x) - 1, raise n R θ 0 x) 1]
    simp
  have hi' : i = -1 ∨ i = 0 ∨ i = 1 := by
    norm_cast at h1 h2
    omega
  rcases hi' with rfl | rfl | rfl <;> push_cast at hi
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 1 := ⟨by linarith [hs.1, ht.2], by linarith [hs.1, ht.2]⟩
    exact key
  · rw [show s = t by linarith]
  · obtain ⟨rfl, rfl⟩ : s = 1 ∧ t = 0 := ⟨by linarith [hs.2, ht.1], by linarith [hs.2, ht.1]⟩
    exact key.symm

/-- Off the lower half of the upper strip the stretch is the identity. -/
theorem stretchMap_of_notMem {x : M} (hx : x ∉ strip W '' (univ ×ˢ Icc 0 (1 / 2))) :
    stretchMap W n R θ x = x := by
  by_cases hK : x ∈ strip W '' (Icc 0 1 ×ˢ Icc 0 1)
  · obtain ⟨⟨t, y⟩, hp, rfl⟩ := hK
    rw [stretchMap_strip W h hp, h.stretch_of_half hp.1]
    by_contra hc
    exact hx ⟨(t, y), ⟨trivial, hp.2.1, (not_le.1 hc).le⟩, rfl⟩
  · rw [stretchMap, dif_neg hK]

/-- Below the loop nothing moves. -/
theorem stretchMap_strip_of_neg {t y : ℝ} (hy : y ∈ Ico (-1 : ℝ) 0) :
    stretchMap W n R θ (strip W (t, y)) = strip W (t, y) := by
  refine stretchMap_of_notMem W h ?_
  rintro ⟨⟨s, x⟩, ⟨-, hx0, hx1⟩, e⟩
  have := ((strip_eq_strip_iff W ⟨by linarith, by linarith⟩ ⟨hy.1, by linarith [hy.2]⟩).1 e).1
  simp only at this hx0
  linarith [hy.2]

theorem continuousOn_stretchMap_upper [T2Space M] :
    ContinuousOn (stretchMap W n R θ) (strip W '' (Icc 0 1 ×ˢ Icc 0 1)) :=
  continuousOn_image_of_isCompact (isCompact_Icc.prod isCompact_Icc)
    (continuous_strip W).continuousOn
    (((continuous_strip W).comp_continuousOn h.continuousOn_stretch).congr
      fun _ hp => stretchMap_strip W h hp)

/-- The stretch is continuous off the loop. -/
theorem continuousOn_stretchMap [T2Space M] {l : Fin 2 → Circle → M}
    (hGl : ∀ j u, G j (u, 0) = l j u) :
    ContinuousOn (stretchMap W n R θ) ((C ∩ U) \ range (l 0)) := by
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 (isOpen_preimage_strip_image W
    ((isOpen_univ (X := ℝ)).prod (isOpen_Ioo (a := (0 : ℝ)) (b := 1)))
    (prod_mono subset_rfl (Ioo_subset_Ioo_left (by norm_num))))
  have hiff : ∀ x ∈ C ∩ U, x ∈ O ↔ x ∈ strip W '' (univ ×ˢ Ioo 0 1) := fun x hx => by
    have := congrArg (fun s : Set ↥(C ∩ U) => (⟨x, hx⟩ : ↥(C ∩ U)) ∈ s) hOS
    simpa using this
  have hK : IsClosed (strip W '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :=
    ((isCompact_Icc.prod isCompact_Icc).image (continuous_strip W)).isClosed
  intro x hx
  have hsub : (C ∩ U) \ range (l 0) ⊆
      strip W '' (Icc 0 1 ×ˢ Icc 0 1) ∪ (Oᶜ ∩ ((C ∩ U) \ range (l 0))) := fun y hy => by
    by_cases hyO : y ∈ O
    · rw [hiff y hy.1] at hyO
      refine .inl ?_
      rw [← strip_image_univ_prod]
      exact image_mono (prod_mono subset_rfl Ioo_subset_Icc_self) hyO
    · exact .inr ⟨hyO, hy⟩
  have hfix : ∀ y ∈ Oᶜ ∩ ((C ∩ U) \ range (l 0)), stretchMap W n R θ y = y := by
    rintro y ⟨hyO, hyS, hyl⟩
    refine stretchMap_of_notMem W h ?_
    rintro ⟨⟨t, z⟩, ⟨-, hz0, hz1⟩, rfl⟩
    simp only at hz0 hz1
    rcases hz0.lt_or_eq with q | q
    · exact hyO ((hiff _ hyS).2 ⟨(t, z), ⟨trivial, q, by linarith⟩, rfl⟩)
    · exact hyl ((strip_mem_range_loop_zero_iff W hGl ⟨by linarith, by linarith⟩).2 q.symm)
  refine ContinuousWithinAt.mono ?_ hsub
  rw [continuousWithinAt_union]
  refine ⟨?_, ?_⟩
  · by_cases hxK : x ∈ strip W '' (Icc 0 1 ×ˢ Icc 0 1)
    · exact continuousOn_stretchMap_upper W h x hxK
    · exact continuousWithinAt_of_notMem_closure (by rwa [hK.closure_eq])
  · by_cases hxO : x ∈ O
    · refine continuousWithinAt_of_notMem_closure fun hc => ?_
      exact closure_mono inter_subset_left hc |> fun hc => by
        rw [hO.isClosed_compl.closure_eq] at hc
        exact hc hxO
    · exact continuousWithinAt_id.congr hfix (hfix x ⟨hxO, hx⟩)

variable {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}

omit h in
theorem notMem_strip_range_of {x : M} (hx : x ∈ C ∩ U) (hn : x ∉ range (strip W)) :
    x ∉ range W.toFun := fun hc => hn ((mem_range_strip_iff W).2 ⟨hc, hx.2⟩)

/-- Off the strip the moved loops are the old ones. -/
theorem mem_movedLoops_iff_of_notMem {x : M} (hx : x ∈ C ∩ U) (hn : x ∉ range (strip W))
    (j : Fin 2) : x ∈ range (movedLoops W h l j) ↔ x ∈ range (l j) := by
  have hW := notMem_strip_range_of W hx hn
  constructor
  · rintro ⟨u, hu⟩
    by_cases hu' : l j u ∈ range W.toFun
    · obtain ⟨p, hp⟩ := hu'
      have hu : pushTwist W h (l j u) = x := hu
      rw [← hp, pushTwist_apply] at hu
      exact absurd ⟨_, hu⟩ hW
    · exact ⟨u, (pushTwist_of_notMem W h hu').symm.trans hu⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u, pushTwist_of_notMem W h hW⟩

/-- A point of the surface off the strip is off the new curves exactly when off the old. -/
theorem mem_offCurves_iff_of_notMem {x : M} (hx : x ∈ C ∩ U) (hn : x ∉ range (strip W)) :
    x ∈ offCurves (C ∩ U) a b (movedLoops W h l) ↔ x ∈ offCurves (C ∩ U) a b l := by
  simp only [offCurves, mem_sdiff, mem_union, mem_iUnion,
    mem_movedLoops_iff_of_notMem W h hx hn]

variable {m : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)} {pt : Fin m → M}
  {c : Fin m → OpenPartialHomeomorph ↥(C ∩ U) ℂ} {s : TwistSite p₀ edge low P n}
  (hW : IsStraight W b pt c s θ) (hGl : ∀ j u, G j (u, 0) = l j u)
  (hDa : ∀ i (x : Metric.closedBall (0 : ℂ) 1) (u : Circle), (x : ℂ) = u → D i x = a i u)

include hW hGl hDa

omit h in
/-- The old curves in the strip. -/
theorem strip_mem_offCurves_old {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    strip W p ∈ offCurves (C ∩ U) a b l ↔
      p.2 ≠ 0 ∧ (∀ i : ℤ, p.1 + i ≠ 0) ∧ p ∉ fibres n θ := by
  simp only [offCurves, mem_sdiff, strip_mem W p, true_and, mem_union]
  rw [strip_mem_upper_iff W hW]
  simp only [mem_iUnion, Fin.exists_fin_two, strip_mem_range_loop_zero_iff W hGl hp,
    strip_mem_range_loop_one_iff W hGl hp, strip_notMem_range_alpha W hDa, exists_false, false_or,
    not_or, not_exists, and_assoc, ne_eq]

/-- The new curves in the strip. -/
theorem strip_mem_offCurves_new {p : ℝ × ℝ} (hp : p.2 ∈ Icc (-1 : ℝ) 1) :
    strip W p ∈ offCurves (C ∩ U) a b (movedLoops W h l) ↔ p ∈ free n R θ := by
  obtain ⟨h0, h1⟩ := strip_mem_image_loops_iff W h hGl hp
  simp only [offCurves, mem_sdiff, strip_mem W p, true_and, mem_union]
  rw [strip_mem_upper_iff W hW]
  simp only [mem_iUnion, Fin.exists_fin_two, range_movedLoops, h0, h1,
    strip_notMem_range_alpha W hDa, exists_false, false_or, free, mem_ofPred_eq,
    ← h.mem_lowerCurves_iff_bump, not_or]

/-- A point off the old curves is in an open cell of the upper strip or is fixed outside it. -/
theorem offCurves_old_cases {x : M} (hx : x ∈ offCurves (C ∩ U) a b l) :
    (∃ k ≤ n, ∃ t ∈ Ioo (θ k) (θ (k + 1)), ∃ y ∈ Ioo (0 : ℝ) 1, strip W (t, y) = x) ∨
      x ∉ strip W '' (univ ×ˢ Ioo 0 1) ∧ stretchMap W n R θ x = x := by
  by_cases hu : x ∈ strip W '' (univ ×ˢ Ioo 0 1)
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hu
    obtain ⟨-, h0, hf⟩ := (strip_mem_offCurves_old W hW hGl hDa
      (p := (t, y)) ⟨by linarith [hy.1], hy.2.le⟩).1 hx
    obtain ⟨k, hk, hk'⟩ := h.exists_cell h0 fun _ hc => hf hc
    refine .inl ⟨k, hk, _, hk', y, hy, ?_⟩
    rw [← strip_add_int W (t, y) (-⌊t⌋)]
    simp [Int.fract, sub_eq_add_neg]
  · refine .inr ⟨hu, stretchMap_of_notMem W h ?_⟩
    rintro ⟨⟨t, y⟩, ⟨-, hy0, hy1⟩, rfl⟩
    simp only at hy0 hy1
    rcases hy0.lt_or_eq with q | q
    · exact hu ⟨(t, y), ⟨trivial, q, by linarith⟩, rfl⟩
    · exact ((strip_mem_offCurves_old W hW hGl hDa
        (p := (t, y)) ⟨by linarith, by linarith⟩).1 hx).1 q.symm

omit hW hGl hDa in
theorem stretchMap_cell {k : ℕ} (hk : k ≤ n) {t y : ℝ} (ht : t ∈ Ioo (θ k) (θ (k + 1)))
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    stretchMap W n R θ (strip W (t, y)) = strip W (stretch n R θ (t, y)) ∧
      stretch n R θ (t, y) ∈ cellImage n R θ k :=
  ⟨stretchMap_strip W h ⟨h.Ioo_subset_Icc hk ht, Ioo_subset_Icc_self hy⟩,
    (h.stretch_mem hk ht hy).1⟩

omit h hW hGl hDa in
theorem strip_cellImage_mem_upper {k : ℕ} {p : ℝ × ℝ} (hp : p ∈ cellImage n R θ k) :
    strip W p ∈ strip W '' (univ ×ˢ Ioo 0 1) :=
  ⟨p, ⟨trivial, hp.1⟩, rfl⟩

/-- The stretch misses the new curves. -/
theorem mapsTo_stretchMap :
    MapsTo (stretchMap W n R θ) (offCurves (C ∩ U) a b l)
      (offCurves (C ∩ U) a b (movedLoops W h l)) := by
  intro x hx
  rcases offCurves_old_cases W h hW hGl hDa hx with ⟨k, hk, t, ht, y, hy, rfl⟩ | ⟨hu, e⟩
  · obtain ⟨e, hc⟩ := stretchMap_cell W h hk ht hy
    rw [e, ← strip_add_int W (stretch n R θ (t, y)) 1, Int.cast_one]
    refine (strip_mem_offCurves_new W h hW hGl hDa
      (p := ((stretch n R θ (t, y)).1 + 1, (stretch n R θ (t, y)).2)) ⟨?_, hc.1.2.le⟩).2
      (h.cellImage_free hk hc)
    show (-1 : ℝ) ≤ (stretch n R θ (t, y)).2
    linarith [hc.1.1]
  · rw [e]
    by_cases hs : x ∈ range (strip W)
    · obtain ⟨⟨t, z⟩, e'⟩ := hs
      set y : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) z : ℝ) with hy_def
      have hy : y ∈ Icc (-1 : ℝ) 1 := Subtype.coe_prop _
      have e'' : strip W (t, y) = x := by
        rw [← e', strip, strip]
        simp only [hy_def]
        rw [projIcc_of_mem _ hy]
      subst e''
      obtain ⟨h0, hi, hf⟩ := (strip_mem_offCurves_old W hW hGl hDa (p := (t, y)) hy).1 hx
      refine (strip_mem_offCurves_new W h hW hGl hDa (p := (t, y)) hy).2 ⟨?_, hf⟩
      have hout : y < 0 ∨ 1 ≤ y := by
        by_contra! hc
        exact hu ⟨(t, y), ⟨trivial, lt_of_le_of_ne hc.1 (Ne.symm h0), hc.2⟩, rfl⟩
      rw [h.mem_lowerCurves_of_outside hout]
      exact fun ⟨i, q⟩ => hi i q
    · exact (mem_offCurves_iff_of_notMem W h hx.1 hs).2 hx

/-- The stretch is injective off the old curves. -/
theorem injOn_stretchMap : InjOn (stretchMap W n R θ) (offCurves (C ∩ U) a b l) := by
  intro x hx x' hx' e
  rcases offCurves_old_cases W h hW hGl hDa hx with ⟨k, hk, t, ht, y, hy, rfl⟩ | ⟨hu, hfx⟩ <;>
    rcases offCurves_old_cases W h hW hGl hDa hx' with ⟨j, hj, s, hs, z, hz, rfl⟩ | ⟨hu', hfx'⟩
  · obtain ⟨e1, c1⟩ := stretchMap_cell W h hk ht hy
    obtain ⟨e2, c2⟩ := stretchMap_cell W h hj hs hz
    rw [e1, e2, strip_eq_strip_iff W ⟨by linarith [c1.1.1], c1.1.2.le⟩
      ⟨by linarith [c2.1.1], c2.1.2.le⟩] at e
    obtain ⟨eY, i, eT⟩ := e
    set p := stretch n R θ (t, y)
    set q := stretch n R θ (s, z)
    have w1 := h.cellImage_window hk c1
    have w2 := h.cellImage_window hj c2
    have hi : i = 0 := eq_zero_of_mem_window w2 (t := q.1 + 1) (by
      rw [← eY]
      convert w1 using 2
      linarith)
    have epq : p = q := Prod.ext (by rw [hi] at eT; simpa using eT) eY
    have hjk : j = k := h.upper_unique hj hk (t := q.1 + 1) (h.cellImage_interval hj c2)
      (by rw [← epq]; exact h.cellImage_interval hk c1)
    subst hjk
    have := congrArg (unstretch n R θ j) epq
    rw [(h.stretch_mem hk ht hy).2, (h.stretch_mem hj hs hz).2] at this
    rw [this]
  · obtain ⟨e1, c1⟩ := stretchMap_cell W h hk ht hy
    rw [e1, hfx'] at e
    exact absurd (e ▸ strip_cellImage_mem_upper W c1) hu'
  · obtain ⟨e2, c2⟩ := stretchMap_cell W h hj hs hz
    rw [e2, hfx] at e
    exact absurd (e.symm ▸ strip_cellImage_mem_upper W c2) hu
  · rwa [hfx, hfx'] at e

/-- The stretch maps open sets off the old curves to open sets. -/
theorem isOpen_preimage_stretchMap_image [T2Space M] {V : Set M}
    (hV : IsOpen ((↑) ⁻¹' V : Set ↥(C ∩ U))) (hVX : V ⊆ offCurves (C ∩ U) a b l) :
    IsOpen ((↑) ⁻¹' (stretchMap W n R θ '' V) : Set ↥(C ∩ U)) := by
  have hK := isClosed_strip_image W (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 2))
  obtain ⟨O, hO, hOV⟩ := isOpen_induced_iff.1 hV
  have hOiff : ∀ x ∈ C ∩ U, x ∈ O ↔ x ∈ V := fun x hx => by
    have := congrArg (fun s : Set ↥(C ∩ U) => (⟨x, hx⟩ : ↥(C ∩ U)) ∈ s) hOV
    simpa using this
  set piece : ℕ → Set (ℝ × ℝ) := fun k =>
    cellImage n R θ k ∩ (fun p => strip W (unstretch n R θ k p)) ⁻¹' O
  have hpiece : ∀ k ≤ n, IsOpen (piece k) := fun k hk =>
    ((continuous_strip W).comp_continuousOn
      (h.continuousOn_unstretch hk)).isOpen_inter_preimage (h.isOpen_cellImage hk) hO
  have hsub : ∀ k, piece k ⊆ univ ×ˢ Ioo (-1 : ℝ) 1 := fun k p hp =>
    ⟨trivial, by linarith [hp.1.1.1], hp.1.1.2⟩
  have heq : stretchMap W n R θ '' V =
      (V \ strip W '' (univ ×ˢ Icc 0 (1 / 2))) ∪ ⋃ k ∈ Iic n, strip W '' piece k := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      by_cases hxK : x ∈ strip W '' (univ ×ˢ Icc 0 (1 / 2))
      · rcases offCurves_old_cases W h hW hGl hDa (hVX hx) with
          ⟨k, hk, t, ht, y, hy, rfl⟩ | ⟨hu, e⟩
        · obtain ⟨e, c1⟩ := stretchMap_cell W h hk ht hy
          refine .inr (mem_iUnion₂.2 ⟨k, hk, _, ⟨c1, ?_⟩, e.symm⟩)
          show strip W (unstretch n R θ k (stretch n R θ (t, y))) ∈ O
          rw [(h.stretch_mem hk ht hy).2]
          exact (hOiff _ (strip_mem W _)).2 hx
        · obtain ⟨⟨t, y⟩, ⟨-, hy0, hy1⟩, rfl⟩ := hxK
          simp only at hy0 hy1
          rcases hy0.lt_or_eq with q | q
          · exact absurd ⟨(t, y), ⟨trivial, q, by linarith⟩, rfl⟩ hu
          · exact absurd q.symm ((strip_mem_offCurves_old W hW hGl hDa
              (p := (t, y)) ⟨by linarith, by linarith⟩).1 (hVX hx)).1
      · rw [stretchMap_of_notMem W h hxK]
        exact .inl ⟨hx, hxK⟩
    · rintro x ⟨hx, hxK⟩
      exact ⟨x, hx, stretchMap_of_notMem W h hxK⟩
    · refine iUnion₂_subset fun k hk => ?_
      rintro _ ⟨p, ⟨hp, hpO⟩, rfl⟩
      obtain ⟨⟨ht, hy⟩, hs⟩ := h.unstretch_mem hk hp
      refine ⟨strip W (unstretch n R θ k p), (hOiff _ (strip_mem W _)).1 hpO, ?_⟩
      have := (stretchMap_cell W h hk (t := (unstretch n R θ k p).1) ht hy).1
      rw [Prod.mk.eta] at this
      rw [this, hs]
  rw [heq, preimage_union, preimage_iUnion₂]
  refine IsOpen.union ?_ (isOpen_biUnion fun k hk =>
    isOpen_preimage_strip_image W (hpiece k hk) (hsub k))
  exact hV.inter (hK.preimage continuous_subtype_val).isOpen_compl

/-- A point off the new curves is a stretched point, or in a disc, or in the face of the base
point. -/
theorem offCurves_cases {x : M} (hx : x ∈ offCurves (C ∩ U) a b (movedLoops W h l)) :
    x ∈ stretchMap W n R θ '' offCurves (C ∩ U) a b l ∨
      (∃ S ∈ pieces n R θ, x ∈ strip W '' S) ∨ ∃ S ∈ baseParts n R θ, x ∈ strip W '' S := by
  by_cases hs : x ∈ range (strip W)
  swap
  · refine .inl ⟨x, (mem_offCurves_iff_of_notMem W h hx.1 hs).1 hx, ?_⟩
    exact stretchMap_of_notMem W h fun ⟨p, _, e⟩ => hs ⟨p, e⟩
  obtain ⟨⟨t, z⟩, e'⟩ := hs
  set y : ℝ := (projIcc (-1 : ℝ) 1 (by norm_num) z : ℝ) with hy_def
  have hy : y ∈ Icc (-1 : ℝ) 1 := Subtype.coe_prop _
  have e'' : strip W (t, y) = x := by
    rw [← e', strip, strip]
    simp only [hy_def]
    rw [projIcc_of_mem _ hy]
  subst e''
  obtain ⟨hl, hf⟩ := (strip_mem_offCurves_new W h hW hGl hDa (p := (t, y)) hy).1 hx
  by_cases hout : y < 0 ∨ 1 ≤ y
  · rw [h.mem_lowerCurves_of_outside hout] at hl
    push Not at hl
    refine .inl ⟨_, (strip_mem_offCurves_old W hW hGl hDa (p := (t, y)) hy).2
      ⟨?_, hl, hf⟩, ?_⟩
    · show y ≠ 0
      intro q0
      rcases hout with q | q <;> linarith
    rcases hout with q | q
    · exact stretchMap_strip_of_neg W h ⟨hy.1, q⟩
    · refine stretchMap_of_notMem W h ?_
      rintro ⟨⟨s, x⟩, ⟨-, hx0, hx1⟩, e⟩
      have := ((strip_eq_strip_iff W ⟨by linarith, by linarith⟩ hy).1 e).1
      simp only at this hx1
      linarith
  push Not at hout
  rcases hout.1.lt_or_eq with hy0 | hy0
  · have hne : ∀ i : ℤ, t + i ≠ turned y := fun i e => hl ⟨i, .inr (.inl e)⟩
    obtain ⟨i, hi, -⟩ := existsUnique_window hy0 hne
    have hfree : (t + i, y) ∈ free n R θ := by
      refine (strip_mem_offCurves_new W h hW hGl hDa (p := (t + i, y)) hy).1 ?_
      rw [strip_add_int W (t, y) i]
      exact hx
    rcases h.window_cases hi hout.2 hfree with ⟨k, hk, hk'⟩ | ⟨S, hS, hS'⟩ | ⟨S, hS, hS'⟩
    · obtain ⟨⟨ht, hy'⟩, hs⟩ := h.unstretch_mem hk hk'
      refine .inl ⟨strip W (unstretch n R θ k (t + i - 1, y)), ?_, ?_⟩
      · refine (strip_mem_offCurves_old W hW hGl hDa ⟨by linarith [hy'.1], hy'.2.le⟩).2
          ⟨hy'.1.ne', fun j e => ?_, ?_⟩
        · obtain ⟨k0, -⟩ := h.mem_Icc (hk.trans (Nat.le_succ n))
          obtain ⟨-, k1⟩ := h.mem_Icc (Nat.succ_le_succ hk)
          have q1 : (-1 : ℝ) < j := by linarith [ht.2]
          have q2 : (j : ℝ) < 0 := by linarith [ht.1]
          norm_cast at q1 q2
          omega
        · exact h.notMem_fibres 0 (.inl ⟨k, hk, by simpa [unstretch] using ht⟩)
      · have := (stretchMap_cell W h hk (t := (unstretch n R θ k (t + i - 1, y)).1) ht hy').1
        rw [Prod.mk.eta] at this
        rw [this, hs, ← strip_add_int W (t + i - 1, y) 1, ← strip_add_int W (t, y) i]
        simp
    · exact .inr (.inl ⟨S, hS, _, hS', strip_add_int W (t, y) i⟩)
    · exact .inr (.inr ⟨S, hS, _, hS', strip_add_int W (t, y) i⟩)
  · -- in the gap of the loop
    obtain ⟨hw, h1, h2, h3, h4, h5, h6, h7, -⟩ := h.margins
    rw [← hy0] at hl ⊢
    rw [h.mem_lowerCurves_iff_bump, turned_of_le (by norm_num), sub_zero, not_or] at hl
    have hb : |Int.fract t - root n θ| < 2 * width n R θ := by
      by_contra! hc
      refine hl.1 ?_
      rw [bump, clip_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le), mul_zero]
    obtain ⟨q1, q2⟩ := abs_lt.1 hb
    refine .inr (.inr ⟨_, .inl rfl, (Int.fract t, 0), ⟨⟨by norm_num, ?_⟩, ?_, ?_⟩, ?_⟩)
    · show (0 : ℝ) < min (farH n R θ (θ 1)) (top n R θ)
      exact lt_min (by linarith [(h.farH_mem h.theta_one_mem).1]) (by linarith [h.top_mem.1])
    · show farT n R θ 0 < Int.fract t
      rw [farT, mul_zero, turned_of_le (by norm_num)]
      linarith
    · show Int.fract t < min (nearT n R θ 0) (1 + θ 1)
      refine lt_min ?_ (by linarith [Int.fract_lt_one t, h.apply_one_pos])
      rw [nearT, mul_zero, turned_of_le (by norm_num)]
      linarith
    · rw [← strip_add_int W (t, 0) (-⌊t⌋)]
      simp [Int.fract, sub_eq_add_neg]

/-- The stretch misses the discs. -/
theorem stretchMap_notMem_piece {x : M} (hx : x ∈ offCurves (C ∩ U) a b l) {S : Set (ℝ × ℝ)}
    (hS : S ∈ pieces n R θ) : stretchMap W n R θ x ∉ strip W '' S := by
  rintro ⟨q, hq, e⟩
  obtain ⟨hw, hq1, -⟩ := h.pieces_spec hS hq
  rcases offCurves_old_cases W h hW hGl hDa hx with ⟨k, hk, t, ht, y, hy, rfl⟩ | ⟨hu, hfx⟩
  · obtain ⟨e1, c1⟩ := stretchMap_cell W h hk ht hy
    rw [e1, strip_eq_strip_iff W ⟨by linarith [hw.1], hq1.le⟩
      ⟨by linarith [c1.1.1], c1.1.2.le⟩] at e
    obtain ⟨eY, i, eT⟩ := e
    set p := stretch n R θ (t, y)
    have w1 := h.cellImage_window hk c1
    have hi : i - 1 = 0 := eq_zero_of_mem_window w1 (by
      convert hw using 2
      · push_cast; linarith
      · exact eY.symm)
    refine h.disjoint_cellImage_pieces hk c1 hS ?_
    convert hq using 2
    · rw [eT, show i = 1 by omega]; simp
    · exact eY.symm
  · rw [hfx] at e
    exact hu ⟨q, ⟨trivial, hw.1, hq1⟩, e⟩

/-- Only points below the foot of the finger or in the cell at the tip go to the face of the base
point. -/
theorem stretchMap_mem_basePart {x : M} (hx : x ∈ offCurves (C ∩ U) a b l) {S : Set (ℝ × ℝ)}
    (hS : S ∈ baseParts n R θ) (hxS : stretchMap W n R θ x ∈ strip W '' S) :
    x ∈ strip W '' (Ioo (θ n) 1 ×ˢ Ioo (-(1 / 2)) 0) ∪
      strip W '' (Ioo (θ R) (θ (R + 1)) ×ˢ Ioo 0 1) := by
  obtain ⟨q, hq, e⟩ := hxS
  obtain ⟨hwin, hqy, -⟩ := h.baseParts_spec hS hq
  rcases offCurves_old_cases W h hW hGl hDa hx with ⟨k, hk, t, ht, y, hy, rfl⟩ | ⟨hu, hfx⟩
  · obtain ⟨e1, c1⟩ := stretchMap_cell W h hk ht hy
    rw [e1, strip_eq_strip_iff W ⟨by linarith [hqy.1], hqy.2.le⟩
      ⟨by linarith [c1.1.1], c1.1.2.le⟩] at e
    obtain ⟨eY, i, eT⟩ := e
    set p := stretch n R θ (t, y)
    have w1 := h.cellImage_window hk c1
    have hi : i - 1 = 0 := eq_zero_of_mem_window w1 (by
      convert hwin (eY ▸ c1.1.1) using 2
      · push_cast; linarith
      · exact eY.symm)
    have hk' := h.eq_of_cellImage_baseParts hk c1 hS (by
      convert hq using 2
      · rw [eT, show i = 1 by omega]; simp
      · exact eY.symm)
    subst hk'
    exact .inr ⟨(t, y), ⟨ht, hy⟩, rfl⟩
  · rw [hfx] at e
    subst e
    obtain ⟨t, y⟩ := q
    simp only at hqy
    have hy0 : y < 0 := by
      by_contra! hc
      rcases hc.lt_or_eq with q | q
      · exact hu ⟨(t, y), ⟨trivial, q, hqy.2⟩, rfl⟩
      · exact ((strip_mem_offCurves_old W hW hGl hDa
          (p := (t, y)) ⟨by linarith, hqy.2.le⟩).1 hx).1 q.symm
    refine .inl ⟨(t, y), ⟨?_, hqy.1, hy0⟩, rfl⟩
    have hFoot : (t, y) ∈ footPart n R θ := by
      have hnot : ¬ 0 < y := hy0.not_gt
      rcases hS with rfl | rfl | ⟨hR, rfl | rfl⟩ | ⟨hR, e, rfl⟩
      · exact hq
      · exact absurd (h.squarePiece_spec le_rfl hq).1.1 hnot
      · exact absurd hq.1.1 hnot
      · exact absurd ((show (0 : ℝ) < top n R θ by linarith [h.top_mem.1]).trans hq.1.1) hnot
      · exact absurd (by
          have hl := hq.2.1
          simp only at hl
          linarith [(h.farH_mem (t := t - 1) ⟨by
            linarith [hq.1.1, h.margins.2.2.2.2.2.2.1], by
            linarith [hq.1.2, h.margins.2.2.2.2.2.1, h.margins.2.2.1, h.margins.1]⟩).1]) hnot
    obtain ⟨-, -, hF, hN, ht⟩ := h.footPart_spec hFoot
    simp only at hF hN ht ⊢
    obtain ⟨-, -, -, m4⟩ := h.nearT_mem (Y := y) ⟨hqy.1.le, hqy.2.le⟩
    rw [turned_of_le (by linarith), add_zero] at m4
    exact ⟨ht.1, by linarith⟩

end FloerTheory.BorderedUniqueness.FingerDrawing

end
