/-
Convex polygonal regions of the plane and moves inside them.
-/
import Canon.Lemmas.FloerLinks.SameLink.Moves
import Mathlib.Topology.Order.IntermediateValue

/-!
# Regions

A region is given by finitely many affine functions that are to be positive.  A homeomorphism
that maps a segment crossing a region onto itself keeps the sides of the segment once it keeps a
point on each of them.  Within a region a homeomorphism is moved by motions fixing the points off
it, which are straight at every crossing away from it.

## Main definitions

* `FloerLinks.SameLink.openRegion`, `FloerLinks.SameLink.closedRegion`.
* `FloerLinks.SameLink.MovesWithin`: a move that changes nothing sent off a set.
* `FloerLinks.SameLink.acrossLine`, `FloerLinks.SameLink.alongLine`: coordinates about a
  segment.

## Main results

* `FloerLinks.SameLink.pos_of_isPreconnected`: an image keeps to one side of a line.
* `FloerLinks.SameLink.exists_movesWithin`: a motion in a region gives a move.
* `FloerLinks.SameLink.image_segment_eq`: an arc in a line is a segment.
-/

open Set Filter Topology AffineMap GlFoam FoamCat

namespace FloerLinks.SameLink

/-- The points at which all the affine functions are positive. -/
def openRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : Set (ℝ × ℝ) := {x | ∀ ℓ ∈ P, 0 < ℓ x}

/-- The points at which none of the affine functions is negative. -/
def closedRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : Set (ℝ × ℝ) := {x | ∀ ℓ ∈ P, 0 ≤ ℓ x}

variable {P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)}

/-- An open region is open. -/
theorem isOpen_openRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : IsOpen (openRegion P) := by
  simp only [openRegion, ofPred_forall]
  exact P.finite_toSet.isOpen_biInter fun ℓ _ =>
    isOpen_lt continuous_const ℓ.continuous_of_finiteDimensional

/-- A closed region is closed. -/
theorem isClosed_closedRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : IsClosed (closedRegion P) := by
  simp only [closedRegion, ofPred_forall]
  exact isClosed_biInter fun ℓ _ =>
    isClosed_le continuous_const ℓ.continuous_of_finiteDimensional

/-- An open region lies in the closed one. -/
theorem openRegion_subset_closedRegion : openRegion P ⊆ closedRegion P :=
  fun _ hx ℓ hℓ => (hx ℓ hℓ).le

/-- A closed region is convex. -/
theorem convex_closedRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : Convex ℝ (closedRegion P) := by
  simp only [closedRegion, ofPred_forall]
  exact convex_iInter₂ fun ℓ _ => (convex_Ici (0 : ℝ)).affine_preimage ℓ

/-- An open region is convex. -/
theorem convex_openRegion (P : List ((ℝ × ℝ) →ᵃ[ℝ] ℝ)) : Convex ℝ (openRegion P) := by
  simp only [openRegion, ofPred_forall]
  exact convex_iInter₂ fun ℓ _ => (convex_Ioi (0 : ℝ)).affine_preimage ℓ

/-- An open segment between points of the closed region lies in the open one, if no affine
function vanishes at both ends. -/
theorem openSegment_subset_openRegion {p q : ℝ × ℝ} (hp : p ∈ closedRegion P)
    (hq : q ∈ closedRegion P) (h : ∀ ℓ ∈ P, 0 < ℓ p ∨ 0 < ℓ q) :
    openSegment ℝ p q ⊆ openRegion P := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩ ℓ hℓ
  rw [Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
  have h1 := hp ℓ hℓ
  have h2 := hq ℓ hℓ
  rcases h ℓ hℓ with h' | h' <;> nlinarith

/-- A point of the closed region is in the closure of the open one. -/
theorem mem_closure_openRegion {o x : ℝ × ℝ} (ho : o ∈ openRegion P) (hx : x ∈ closedRegion P) :
    x ∈ closure (openRegion P) :=
  closure_mono (openSegment_subset_openRegion (openRegion_subset_closedRegion ho) hx
    fun ℓ hℓ => Or.inl (ho ℓ hℓ)) (segment_subset_closure_openSegment (right_mem_segment ℝ o x))

/-- The interior of a closed region is the open region, if that has a point. -/
theorem interior_closedRegion {o : ℝ × ℝ} (ho : o ∈ openRegion P) :
    interior (closedRegion P) = openRegion P := by
  refine Subset.antisymm (fun x hx ℓ hℓ => (interior_subset hx ℓ hℓ).lt_of_ne fun h0 => ?_)
    (interior_maximal openRegion_subset_closedRegion (isOpen_openRegion P))
  have hlim : Tendsto (fun r : ℝ => lineMap x o r) (𝓝 0) (𝓝 x) := by
    have := (lineMap_continuous (p := x) (q := o) (R := ℝ)).tendsto (0 : ℝ)
    simpa using this
  obtain ⟨r, hr, hr0 : r < 0⟩ :=
    (((hlim.eventually (mem_interior_iff_mem_nhds.1 hx)).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
  have := hr ℓ hℓ
  rw [apply_lineMap, ← h0, lineMap_apply_ring', sub_zero, add_zero] at this
  exact this.not_gt (mul_neg_of_neg_of_pos hr0 (ho ℓ hℓ))

/-- Points of a closed region outside the open one are on its frontier. -/
theorem mem_frontier_closedRegion {o x : ℝ × ℝ} (ho : o ∈ openRegion P)
    (hx : x ∈ closedRegion P) (hxo : x ∉ openRegion P) : x ∈ frontier (closedRegion P) := by
  rw [(isClosed_closedRegion P).frontier_eq, interior_closedRegion ho]
  exact ⟨hx, hxo⟩

/-- The image of a connected set that misses a line is on one side, that of the image of a point
in the closure. -/
theorem pos_of_isPreconnected {h : ℝ × ℝ → ℝ × ℝ} (hc : Continuous h) {X : Set (ℝ × ℝ)}
    (hX : IsPreconnected X) {ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ} (h0 : ∀ x ∈ X, ℓ (h x) ≠ 0) {p : ℝ × ℝ}
    (hp : p ∈ closure X) (hℓp : 0 < ℓ (h p)) : ∀ x ∈ X, 0 < ℓ (h x) := by
  intro x hx
  by_contra hneg
  have hcont : Continuous fun y => ℓ (h y) := ℓ.continuous_of_finiteDimensional.comp hc
  obtain ⟨y, hy, hyX⟩ := mem_closure_iff_nhds.1 hp _
    (hcont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hℓp))
  obtain ⟨z, hz, hz0⟩ := hX.intermediate_value hx hyX hcont.continuousOn
    (⟨le_of_not_gt hneg, le_of_lt hy⟩ : (0 : ℝ) ∈ Icc _ _)
  exact h0 z hz hz0

/-- A homeomorphism that maps a part of a region into a region and a chord of the latter onto
itself keeps a side of the chord, if it keeps a point of this side. -/
theorem pos_of_image_chord {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {O X S : Set (ℝ × ℝ)}
    {ℓ : (ℝ × ℝ) →ᵃ[ℝ] ℝ} (hX : IsPreconnected X) (hXO : MapsTo h X O)
    (hS : ∀ y ∈ O, ℓ y = 0 → y ∈ S) (hhS : h '' S = S) (hXS : Disjoint X S) {p : ℝ × ℝ}
    (hp : p ∈ closure X) (hℓp : 0 < ℓ (h p)) : ∀ x ∈ X, 0 < ℓ (h x) := by
  refine pos_of_isPreconnected h.continuous hX (fun x hx h0 => ?_) hp hℓp
  obtain ⟨y, hy, hyx⟩ := hhS.symm ▸ hS _ (hXO hx) h0
  exact hXS.notMem_of_mem_left hx (h.injective hyx ▸ hy)

/-! ### Coordinates about a segment -/

/-- A linear function, shifted to vanish at `a`. -/
def shiftedMap (f : (ℝ × ℝ) →ₗ[ℝ] ℝ) (a : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  f.toAffineMap - AffineMap.const ℝ (ℝ × ℝ) (f a)

/-- The signed distance, up to a factor, from the line through `a` and `b`. -/
def acrossLine (a b : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  shiftedMap ((b.1 - a.1) • LinearMap.snd ℝ ℝ ℝ - (b.2 - a.2) • LinearMap.fst ℝ ℝ ℝ) a

/-- The position, up to a factor, along the line through `a` and `b`, counted from `a`. -/
def alongLine (a b : ℝ × ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  shiftedMap ((b.1 - a.1) • LinearMap.fst ℝ ℝ ℝ + (b.2 - a.2) • LinearMap.snd ℝ ℝ ℝ) a

/-- The formula of the signed distance. -/
theorem acrossLine_apply (a b x : ℝ × ℝ) : acrossLine a b x = det2 (b - a) (x - a) := by
  simp [acrossLine, shiftedMap, det2]
  ring

/-- The formula of the position. -/
theorem alongLine_apply (a b x : ℝ × ℝ) :
    alongLine a b x = (b.1 - a.1) * (x.1 - a.1) + (b.2 - a.2) * (x.2 - a.2) := by
  simp [alongLine, shiftedMap]
  ring

/-- The signed distance vanishes along the line. -/
theorem acrossLine_lineMap (a b : ℝ × ℝ) (r : ℝ) : acrossLine a b (lineMap a b r) = 0 := by
  rw [acrossLine_apply, lineMap_apply_module']
  simp [det2]
  ring

/-- The position increases along the line. -/
theorem alongLine_lineMap (a b : ℝ × ℝ) (r : ℝ) :
    alongLine a b (lineMap a b r) = r * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := by
  rw [alongLine_apply, lineMap_apply_module']
  simp
  ring

/-- The square of the length of a segment is positive. -/
theorem sq_add_sq_pos {a b : ℝ × ℝ} (hab : a ≠ b) : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
  by_contra h
  have h1 : (b.1 - a.1) ^ 2 = 0 := by nlinarith [sq_nonneg (b.2 - a.2)]
  have h2 : (b.2 - a.2) ^ 2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1)]
  rw [sq_eq_zero_iff, sub_eq_zero] at h1 h2
  exact hab (Prod.ext h1.symm h2.symm)

/-- A point at which the signed distance vanishes is on the line. -/
theorem exists_eq_lineMap {a b x : ℝ × ℝ} (hab : a ≠ b) (hx : acrossLine a b x = 0) :
    ∃ r : ℝ, x = lineMap a b r := by
  have hd := (sq_add_sq_pos hab).ne'
  refine ⟨alongLine a b x / ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), ?_⟩
  rw [acrossLine_apply, det2, Prod.fst_sub, Prod.snd_sub, Prod.fst_sub, Prod.snd_sub] at hx
  rw [alongLine_apply, lineMap_apply_module']
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
    field_simp
    linear_combination (-(b.2 - a.2)) * hx
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    field_simp
    linear_combination (b.1 - a.1) * hx

/-- A continuous injective map sends a segment into a line only onto a segment. -/
theorem image_segment_eq {f : ℝ → ℝ × ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hinj : InjOn f (Icc 0 1)) {a b : ℝ × ℝ} (hab : a ≠ b)
    (hline : ∀ s ∈ Icc (0 : ℝ) 1, acrossLine a b (f s) = 0) :
    f '' Icc 0 1 = segment ℝ (f 0) (f 1) := by
  choose! r hr using fun s hs => exists_eq_lineMap hab (hline s hs)
  have hd := (sq_add_sq_pos hab).ne'
  have hr' : ∀ s ∈ Icc (0 : ℝ) 1,
      r s = alongLine a b (f s) / ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := fun s hs => by
    rw [hr s hs, alongLine_lineMap, mul_div_cancel_right₀ _ hd]
  have hrc : ContinuousOn r (Icc 0 1) :=
    ((alongLine a b).continuous_of_finiteDimensional.comp_continuousOn hf |>.div_const _).congr hr'
  have hri : InjOn r (Icc 0 1) := fun s hs s' hs' h => hinj hs hs' (by rw [hr s hs, hr s' hs', h])
  have hrimage : r '' Icc 0 1 = uIcc (r 0) (r 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, hs, rfl⟩
      rcases hrc.strictMonoOn_of_injOn_Icc' zero_le_one hri with hm | hm
      · exact Icc_subset_uIcc ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
          hm.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩
      · exact Icc_subset_uIcc' ⟨hm.antitoneOn hs (right_mem_Icc.2 zero_le_one) hs.2,
          hm.antitoneOn (left_mem_Icc.2 zero_le_one) hs hs.1⟩
    · simpa [uIcc_of_le (zero_le_one' ℝ)] using intermediate_value_uIcc (a := (0 : ℝ)) (b := 1)
        (by simpa [uIcc_of_le (zero_le_one' ℝ)] using hrc)
  have hr0 : f 0 = lineMap a b (r 0) := hr 0 (left_mem_Icc.2 zero_le_one)
  have hr1 : f 1 = lineMap a b (r 1) := hr 1 (right_mem_Icc.2 zero_le_one)
  rw [hr0, hr1, ← segment_eq_uIcc, ← image_segment] at *
  rw [← hrimage, image_image]
  exact image_congr hr

/-! ### Moves within a region -/

/-- A move that changes no point sent off `O`. -/
def MovesWithin (D : DrawnDiagram) (O : Set (ℝ × ℝ)) (h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) : Prop :=
  Moves D O h h' ∧ ∀ x, h x ∉ O → h' x = h x

/-- Moves within a set, one after the other. -/
theorem MovesWithin.trans {D : DrawnDiagram} {O : Set (ℝ × ℝ)}
    {h h' h'' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hm : MovesWithin D O h h') (hm' : MovesWithin D O h' h'') :
    MovesWithin D O h h'' :=
  ⟨hm.1.trans hm'.1, fun x hx => by
    rw [hm'.2 x (by rwa [hm.2 x hx]), hm.2 x hx]⟩

/-- A move within a set is one within a larger set. -/
theorem MovesWithin.mono {D : DrawnDiagram} {O O' : Set (ℝ × ℝ)} {h h' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hm : MovesWithin D O h h') (hO : O ⊆ O') : MovesWithin D O' h h' :=
  ⟨hm.1.mono hO, fun x hx => hm.2 x fun h' => hx (hO h')⟩

/-- Staying is a move within every set. -/
theorem MovesWithin.refl (D : DrawnDiagram) (O : Set (ℝ × ℝ)) (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) :
    MovesWithin D O h h :=
  ⟨Moves.of_eqOn fun _ _ => rfl, fun _ _ => rfl⟩

variable {D : DrawnDiagram} {c : Fin D.numCrossings} {s s' : ℝ} {u : ℝ × ℝ}

/-- The image of an over branch covers a piece of its line about the image of the crossing. -/
theorem IsOverDirection.eventually_of {h : ℝ × ℝ → ℝ × ℝ} (hc : Continuous h)
    (hh : Function.Injective h) (hu : IsOverDirection D h c s u) {p : ℝ × ℝ → Prop}
    (hp : ∀ᶠ r in 𝓝 s, p (h (point D (D.overEdge c) r))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), p (h (point D (D.overEdge c) s) + t • u) := by
  set P := h (point D (D.overEdge c) s)
  let γ : ℝ → ℝ := fun r =>
    alongLine P (P + u) (h (point D (D.overEdge c) r)) / (u.1 ^ 2 + u.2 ^ 2)
  have hne : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
    simpa using (sq_add_sq_pos (a := P) (b := P + u)
      fun h' => hu.ne_zero hh (add_eq_left.1 h'.symm)).ne'
  have hγc : Continuous γ := by
    unfold γ point
    exact ((alongLine P (P + u)).continuous_of_finiteDimensional.comp
      (hc.comp lineMap_continuous)).div_const _
  have hall : ∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) = P + γ r • u ∧ p (P + γ r • u) := by
    filter_upwards [hu, hp] with r ⟨t, ht⟩ hpr
    have : γ r = t := by
      simp only [γ, alongLine_apply, ht]
      field_simp
      simp
      ring
    rw [this]
    exact ⟨ht, ht ▸ hpr⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hall
  have hIcc : ∀ r ∈ Icc (s - δ / 2) (s + δ / 2),
      h (point D (D.overEdge c) r) = P + γ r • u ∧ p (P + γ r • u) := fun r hr =>
    hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr.1, hr.2])
  have hinj : InjOn γ (Icc (s - δ / 2) (s + δ / 2)) := fun r hr r' hr' he =>
    point_injective (D.overEdge c) (hh (by rw [(hIcc r hr).1, (hIcc r' hr').1, he]))
  have hs : γ s = 0 := by simp [γ, alongLine_apply, P]
  have hsI : s ∈ Icc (s - δ / 2) (s + δ / 2) :=
      ⟨sub_le_self _ (div_nonneg hδ.le zero_le_two), le_add_of_nonneg_right
      (div_nonneg hδ.le zero_le_two)⟩
  have hle : s - δ / 2 ≤ s + δ / 2 := by linarith
  have hlI := left_mem_Icc.2 hle
  have hrI := right_mem_Icc.2 hle
  suffices Ioo (min (γ (s - δ / 2)) (γ (s + δ / 2))) (max (γ (s - δ / 2)) (γ (s + δ / 2))) ∈
      𝓝 (0 : ℝ) by
    filter_upwards [this] with t ht
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc hγc.continuousOn (Ioo_subset_Icc_self ht)
    rw [uIcc_of_le hle] at hr
    exact (hIcc r hr).2
  refine Ioo_mem_nhds ?_ ?_ <;>
    rcases hγc.continuousOn.strictMonoOn_of_injOn_Icc' hle hinj with hm | hm
  · exact (min_le_left _ _).trans_lt (hs ▸ hm hlI hsI (sub_lt_self _ (div_pos hδ zero_lt_two)))
  · exact (min_le_right _ _).trans_lt (hs ▸ hm hsI hrI
      (lt_add_of_pos_right _ (div_pos hδ zero_lt_two)))
  · exact lt_of_lt_of_le (hs ▸ hm hsI hrI (lt_add_of_pos_right _ (div_pos hδ zero_lt_two)))
      (le_max_right _ _)
  · exact lt_of_lt_of_le (hs ▸ hm hlI hsI (sub_lt_self _ (div_pos hδ zero_lt_two)))
      (le_max_left _ _)

/-- Pushes that fix the points off a set give a move within it, if at every crossing they are
straight or the over branch is sent off the set. -/
theorem exists_movesWithin {O : Set (ℝ × ℝ)} (h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ d ∈ l, IsPush d)
    (hfix : ∀ j, ∀ x ∉ O, motion (l.take j) x = x)
    (hstraight : ∀ c s s', CrossesAt D c s s' →
      (∀ᶠ r in 𝓝 s, h (point D (D.overEdge c) r) ∉ O) ∨ ∀ u, IsOverDirection D h c s u →
        ∀ j, IsStraightAt (motion (l.take j)) (h (point D (D.overEdge c) s))
          (h (point D (D.overEdge c) s) + u) 0) :
    ∃ h', MovesWithin D O h h' ∧ ∀ x, h' x = motion l (h x) := by
  obtain ⟨e, he⟩ := exists_homeomorph_motion hl
  refine ⟨h.trans e, ⟨⟨l, hl, fun c s s' hx u hu j => ?_, hfix, fun x _ => he _⟩, fun x hx => ?_⟩,
    fun x => he _⟩
  · rcases hstraight c s s' hx with hoff | hst
    · exact isStraightAt_of_eventually_eq
        ((hu.eventually_of (p := (· ∉ O)) h.continuous h.injective hoff).mono
          fun r hr => hfix j _ hr)
    · exact hst u hu j
  · rw [Homeomorph.trans_apply, he, ← List.take_length (l := l)]
    exact hfix _ _ hx

end FloerLinks.SameLink
