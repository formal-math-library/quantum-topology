/-
The edges of a cell read on a parametrisation by the closed disc.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Classification
import Canon.Lemmas.FloerTheory.BorderedNice.Existence.CellEdges

/-!
# The edges in a parametrisation

For a parametrisation of the closed disc of a cell, holomorphic inside, the prescribed real parts
are one on the lower edges and zero on the upper ones.  They are locally constant off the corners,
and at each corner both occur arbitrarily near.

## Main definitions

* `FloerTheory.BorderedNice.Cell.IsDiscParam`: the parametrisations.
* `FloerTheory.BorderedNice.Cell.cornerSet`, `FloerTheory.BorderedNice.Cell.cornerSign`: the corners.
* `FloerTheory.BorderedNice.Cell.edgeValue`: the real parts on the circle.

## Main results

* `FloerTheory.BorderedNice.Cell.mem_corner_of_mem_both`: the two kinds of edges meet at corners.
* `FloerTheory.BorderedNice.Cell.IsDiscParam.continuousOn_edgeValue`: the values off the corners.
* `FloerTheory.BorderedNice.Cell.IsDiscParam.frequently_edgeValue`: the values at a corner.
-/

open Set Filter Metric HeegaardFloer BorderedFloer
open scoped Real Topology Manifold

noncomputable section

namespace FloerTheory.BorderedNice.Cell

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  (C : Cell H x y ρs n)

/-- A parametrisation of the closed disc of the cell by the closed unit disc, holomorphic inside. -/
structure IsDiscParam (Φ : ℂ → H.Surface) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn Φ (closedBall 0 1)
  /-- It is a bijection of the closed discs. -/
  bijOn : BijOn Φ (closedBall 0 1) (C.param '' closedBall 0 1)
  /-- It is a bijection of the open discs. -/
  bijOn_ball : BijOn Φ (ball 0 1) (C.param '' ball 0 1)
  /-- It is holomorphic inside. -/
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ (ball 0 1)

/-- The points of the circle that a parametrisation takes to the corners. -/
@[nolint unusedArguments]
def cornerSet (_C : Cell H x y ρs n) (Φ : ℂ → H.Surface) : Set ℂ :=
  {z ∈ sphere (0 : ℂ) 1 | Φ z ∈ x.1 \ y.1 ∪ y.1 \ x.1}

open Classical in
/-- The real part prescribed at a point of the circle: one on the lower edges, else zero. -/
def edgeValue (Φ : ℂ → H.Surface) (z : ℂ) : ℝ :=
  if Φ z ∈ C.alphaEdges then 1 else 0

open Classical in
/-- One at the corners at the lower end, minus one at the others. -/
@[nolint unusedArguments]
def cornerSign (_C : Cell H x y ρs n) (Φ : ℂ → H.Surface) (z : ℂ) : ℝ :=
  if Φ z ∈ x.1 \ y.1 then 1 else -1

/-- The sign is one or minus one. -/
theorem cornerSign_cases (Φ : ℂ → H.Surface) (z : ℂ) :
    C.cornerSign Φ z = 1 ∨ C.cornerSign Φ z = -1 := by
  unfold cornerSign
  split_ifs <;> simp

include C

/-- A point of an edge at an angle strictly inside its interval is no corner. -/
theorem notMem_corners_of_mem_Ioo {m : ℕ} (hm : m < 2 * C.sides) {t : ℝ}
    (ht : t ∈ Ioo (C.corner m) (C.corner (m + 1))) :
    C.param (circlePoint t) ∉ x.1 \ y.1 ∪ y.1 \ x.1 := by
  rw [← C.bot_eq, ← C.top_eq]
  have key : ∀ i < 2 * C.sides, C.param (circlePoint t) ≠ C.param (circlePoint (C.corner i)) :=
    fun i hi e => C.circlePoint_ne_corner hm hi ht
      (C.injOn (circlePoint_mem _) (circlePoint_mem _) e)
  rintro (⟨i, hi, e⟩ | ⟨i, hi, e⟩) <;> rw [mem_Iio] at hi
  · exact key (2 * i) (by omega) e.symm
  · exact key (2 * i + 1) (by omega) e.symm

/-- **The two kinds of edges meet at corners.** -/
theorem mem_corner_of_mem_both {a : H.Surface} (hα : a ∈ C.alphaEdges) (hβ : a ∈ C.betaEdges) :
    a ∈ x.1 \ y.1 ∪ y.1 \ x.1 := by
  simp only [alphaEdges, betaEdges, mem_iUnion, mem_image, mem_Iio, exists_prop] at hα hβ
  obtain ⟨i, hi, t, ht, rfl⟩ := hα
  obtain ⟨j, hj, s, hs, he⟩ := hβ
  by_contra hno
  have htI : t ∈ Ioo (C.corner (2 * i)) (C.corner (2 * i + 1)) :=
    ⟨ht.1.lt_of_ne fun e => hno (e ▸ C.corner_mem (by omega)),
      ht.2.lt_of_ne fun e => hno (e.symm ▸ C.corner_mem (by omega))⟩
  have hsI : s ∈ Ioo (C.corner (2 * j + 1)) (C.corner (2 * j + 2)) :=
    ⟨hs.1.lt_of_ne fun e => hno (he ▸ e ▸ C.corner_mem (by omega)),
      hs.2.lt_of_ne fun e => hno (he ▸ e.symm ▸ C.corner_mem (by omega))⟩
  have h0 : ∀ {m : ℕ}, m ≤ 2 * C.sides → C.corner 0 ≤ C.corner m :=
    fun hm => C.corner_mono (Nat.zero_le _) hm
  have hlast : ∀ {m : ℕ}, m ≤ 2 * C.sides → C.corner m ≤ C.corner 0 + 2 * π :=
    fun hm => (C.corner_mono hm le_rfl).trans_eq C.corner_last
  have hst : s = t := circlePoint_injOn
    (show max s t < C.corner 0 + 2 * π from
      max_lt (hsI.2.trans_le (hlast (by omega))) (htI.2.trans_le (hlast (by omega))))
    ⟨(h0 (by omega)).trans hsI.1.le, le_max_left _ _⟩
    ⟨(h0 (by omega)).trans htI.1.le, le_max_right _ _⟩
    (C.injOn (circlePoint_mem _) (circlePoint_mem _) he)
  subst hst
  rcases le_or_gt i j with h | h
  · exact (C.corner_mono (show 2 * i + 1 ≤ 2 * j + 1 by omega) (by omega)).not_gt
      (hsI.1.trans htI.2)
  · exact (C.corner_mono (show 2 * j + 2 ≤ 2 * i by omega) (by omega)).not_gt
      (htI.1.trans hsI.2)

namespace IsDiscParam

variable {C} {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
include hΦ

/-- The circle goes to the edges. -/
theorem mem_edges {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    Φ z ∈ C.alphaEdges ∪ C.betaEdges ∧ Φ z ∉ C.param '' ball 0 1 := by
  have hout : Φ z ∉ C.param '' ball 0 1 := fun h => by
    obtain ⟨y', hy', e⟩ := hΦ.bijOn_ball.surjOn h
    have he := hΦ.bijOn.injOn (ball_subset_closedBall hy') (sphere_subset_closedBall hz) e
    rw [mem_ball_zero_iff, he, mem_sphere_zero_iff_norm.1 hz] at hy'
    exact lt_irrefl _ hy'
  exact ⟨(C.mem_edges_or_mem_disc (hΦ.bijOn.mapsTo (sphere_subset_closedBall hz))).resolve_left
    hout, hout⟩

/-- A point of the edges comes from the circle. -/
theorem exists_mem_sphere {a : H.Surface} (ha : a ∈ C.alphaEdges ∪ C.betaEdges) :
    ∃ z ∈ sphere (0 : ℂ) 1, Φ z = a := by
  obtain ⟨z, hz, rfl⟩ := hΦ.bijOn.surjOn (C.edges_subset ha)
  rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h | h
  · exact absurd (hΦ.bijOn_ball.mapsTo (mem_ball_zero_iff.2 h)) (C.notMem_disc_of_mem_edges ha)
  · exact ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩

/-- The corners are finite. -/
theorem finite_cornerSet : (C.cornerSet Φ).Finite := by
  refine Set.Finite.of_finite_image (f := Φ) ?_
    (hΦ.bijOn.injOn.mono fun z hz => sphere_subset_closedBall hz.1)
  refine Finite.subset (s := x.1 \ y.1 ∪ y.1 \ x.1) ?_ (image_subset_iff.2 fun z hz => hz.2)
  rw [← C.bot_eq, ← C.top_eq]
  exact ((finite_Iio _).image _).union ((finite_Iio _).image _)

/-- **The values off the corners** are continuous. -/
theorem continuousOn_edgeValue :
    ContinuousOn (C.edgeValue Φ) (sphere 0 1 \ C.cornerSet Φ) := fun z hz => by
  have hΦc : ContinuousWithinAt Φ (sphere 0 1 \ C.cornerSet Φ) z :=
    (hΦ.continuousOn z (sphere_subset_closedBall hz.1)).mono
      (sdiff_subset.trans sphere_subset_closedBall)
  have hnot : Φ z ∉ x.1 \ y.1 ∪ y.1 \ x.1 := fun h => hz.2 ⟨hz.1, h⟩
  have hev : ∀ᶠ v in 𝓝[sphere 0 1 \ C.cornerSet Φ] z, C.edgeValue Φ v = C.edgeValue Φ z := by
    by_cases hα : Φ z ∈ C.alphaEdges
    · filter_upwards [eventually_mem_nhdsWithin,
        hΦc.eventually (C.betaEdges_spec.1.isOpen_compl.mem_nhds
          fun hβ => hnot (C.mem_corner_of_mem_both hα hβ))] with v hv hβ
      simp [edgeValue, hα, ((hΦ.mem_edges hv.1).1).resolve_right hβ]
    · filter_upwards [hΦc.eventually (C.alphaEdges_spec.1.isOpen_compl.mem_nhds hα)] with v hv
      simp only [edgeValue, if_neg hα, if_neg (show Φ v ∉ C.alphaEdges from hv)]
  exact (tendsto_const_nhds (x := C.edgeValue Φ z)).congr' (hev.mono fun v hv => hv.symm)

/-- The inverse is continuous on the edges. -/
theorem eventually_mem {p : ℂ} (hp : p ∈ closedBall (0 : ℂ) 1) {N : Set ℂ} (hN : N ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝 (Φ p), ∀ z ∈ closedBall (0 : ℂ) 1, Φ z = a → z ∈ N := by
  obtain ⟨O, hON, hO, hpO⟩ := _root_.mem_nhds_iff.1 hN
  have hcl : IsClosed (Φ '' (closedBall 0 1 \ O)) :=
    (((isCompact_closedBall (0 : ℂ) 1).diff hO).image_of_continuousOn
      (hΦ.continuousOn.mono sdiff_subset)).isClosed
  have hnot : Φ p ∉ Φ '' (closedBall 0 1 \ O) := by
    rintro ⟨z, hz, e⟩
    exact hz.2 ((hΦ.bijOn.injOn hz.1 hp e).symm ▸ hpO)
  filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with a ha z hz e
  exact hON (by_contra fun h => ha ⟨z, ⟨hz, h⟩, e⟩)

/-- Along an edge the values are one or zero, by its kind. -/
theorem frequently_edgeValue_of_endpoint {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1) {m : ℕ}
    (hm : m < 2 * C.sides) {t₀ : ℝ} (ht₀ : t₀ = C.corner m ∨ t₀ = C.corner (m + 1))
    (he : Φ p = C.param (circlePoint t₀)) :
    ∃ᶠ z in 𝓝[sphere 0 1 \ C.cornerSet Φ] p,
      C.edgeValue Φ z = if Even m then 1 else 0 := by
  refine frequently_nhdsWithin_iff.2 (frequently_nhds_iff.2 fun N hpN hN => ?_)
  have hcl : t₀ ∈ closure (Ioo (C.corner m) (C.corner (m + 1))) := by
    rw [closure_Ioo (C.corner_lt m hm).ne]
    rcases ht₀ with h | h <;> rw [h]
    exacts [left_mem_Icc.2 (C.corner_lt m hm).le, right_mem_Icc.2 (C.corner_lt m hm).le]
  have hev := (hΦ.eventually_mem (sphere_subset_closedBall hp) (hN.mem_nhds hpN))
  rw [he] at hev
  obtain ⟨t, ht, htI⟩ := mem_closure_iff_nhds.1 hcl _
    (C.continuous_edge.continuousAt.eventually hev)
  set a := C.param (circlePoint t)
  have hedge : a ∈ C.alphaEdges ∪ C.betaEdges := by
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
    · exact .inl (mem_biUnion (show i ∈ Iio C.sides from mem_Iio.2 (by omega))
        (mem_image_of_mem _ (Ioo_subset_Icc_self htI)))
    · exact .inr (mem_biUnion (show i ∈ Iio C.sides from mem_Iio.2 (by omega))
        (mem_image_of_mem _ (Ioo_subset_Icc_self htI)))
  obtain ⟨z, hz, hza⟩ := hΦ.exists_mem_sphere hedge
  have hnc : z ∉ C.cornerSet Φ := fun h =>
    C.notMem_corners_of_mem_Ioo hm htI (show a ∈ _ from hza ▸ h.2)
  refine ⟨z, ht z (sphere_subset_closedBall hz) hza, ?_, hz, hnc⟩
  unfold edgeValue
  rw [hza]
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos (even_two_mul i), if_pos]
    exact mem_biUnion (show i ∈ Iio C.sides from mem_Iio.2 (by omega))
      (mem_image_of_mem _ (Ioo_subset_Icc_self htI))
  · rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one i)), if_neg]
    intro hα
    exact C.notMem_corners_of_mem_Ioo hm htI (C.mem_corner_of_mem_both hα
      (mem_biUnion (show i ∈ Iio C.sides from mem_Iio.2 (by omega))
        (mem_image_of_mem _ (Ioo_subset_Icc_self htI))))

/-- **The values at a corner**: both occur arbitrarily near. -/
theorem frequently_edgeValue {p : ℂ} (hp : p ∈ C.cornerSet Φ) :
    (∃ᶠ z in 𝓝[sphere 0 1 \ C.cornerSet Φ] p, C.edgeValue Φ z = 0) ∧
      ∃ᶠ z in 𝓝[sphere 0 1 \ C.cornerSet Φ] p, C.edgeValue Φ z = 1 := by
  have h := hp.2
  rw [← C.bot_eq, ← C.top_eq] at h
  rcases h with ⟨i, hi, e⟩ | ⟨i, hi, e⟩ <;> rw [mem_Iio] at hi
  · -- the lower edge after it and an upper edge before it
    refine ⟨?_, by simpa using
      hΦ.frequently_edgeValue_of_endpoint hp.1 (m := 2 * i) (by omega) (.inl rfl) e.symm⟩
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have hs := C.sides_pos
      have h' : Φ p = C.param (circlePoint (C.corner (2 * (C.sides - 1) + 1 + 1))) := by
        rw [show 2 * (C.sides - 1) + 1 + 1 = 2 * C.sides by omega, C.corner_last,
          show circlePoint (C.corner 0 + 2 * π) = circlePoint (C.corner 0) from ?_]
        · exact e.symm
        · unfold circlePoint
          rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
            Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]
      simpa [Nat.even_add_one] using hΦ.frequently_edgeValue_of_endpoint hp.1
        (m := 2 * (C.sides - 1) + 1) (by omega) (.inr rfl) h'
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simpa [Nat.even_add_one] using hΦ.frequently_edgeValue_of_endpoint hp.1 (m := 2 * j + 1)
        (by omega) (.inr (show C.corner (2 * (j + 1)) = _ by rfl)) e.symm
  · refine ⟨?_, ?_⟩
    · simpa [Nat.even_add_one] using hΦ.frequently_edgeValue_of_endpoint hp.1 (m := 2 * i + 1)
        (by omega) (.inl rfl) e.symm
    · simpa using hΦ.frequently_edgeValue_of_endpoint hp.1 (m := 2 * i) (by omega) (.inr rfl) e.symm

end IsDiscParam

end FloerTheory.BorderedNice.Cell
