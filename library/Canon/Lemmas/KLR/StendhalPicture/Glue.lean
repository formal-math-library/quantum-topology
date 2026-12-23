import Canon.Lemmas.KLR.StendhalPicture.Reading
import Mathlib.Topology.Order.ProjIcc

/-!
# Gluing curves in the strip

Two families of curves from the bottom to the top of the strip are put on top of each other: the
first one in the lower third of the strip, the second one in the upper third, and straight
segments join them in the middle.
-/

universe u

open scoped Topology
open Set (projIcc)

namespace KLR

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

namespace StendhalPicture

/-- The height in the lower third of the strip. -/
noncomputable def lower (y : unitInterval) : unitInterval :=
  ⟨y / 3, by have := y.2.1; positivity, by have := y.2.2; linarith⟩

/-- The height in the upper third of the strip. -/
noncomputable def upper (y : unitInterval) : unitInterval :=
  ⟨(y + 2) / 3, by have := y.2.1; positivity, by have := y.2.2; linarith⟩

/-- The curve `f` in the lower third of the strip, the curve `g` in the upper third, and a straight
segment between them. -/
noncomputable def glue (f g : C(unitInterval, ℝ)) : C(unitInterval, ℝ) where
  toFun y := (1 - (projIcc 0 1 zero_le_one (3 * (y : ℝ) - 1) : ℝ)) *
      f (projIcc 0 1 zero_le_one (3 * (y : ℝ))) +
    (projIcc 0 1 zero_le_one (3 * (y : ℝ) - 1) : ℝ) *
      g (projIcc 0 1 zero_le_one (3 * (y : ℝ) - 2))
  continuous_toFun := by
    have h := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
    fun_prop

variable {f g f' g' : C(unitInterval, ℝ)}

theorem glue_of_le {y : unitInterval} (h : (y : ℝ) ≤ 1 / 3) :
    glue f g y = f (projIcc 0 1 zero_le_one (3 * (y : ℝ))) := by
  have e : projIcc 0 1 zero_le_one (3 * (y : ℝ) - 1) = ⟨0, le_rfl, zero_le_one⟩ :=
    Set.projIcc_of_le_left _ (by linarith)
  simp only [glue, ContinuousMap.coe_mk, e]
  ring

theorem glue_of_ge {y : unitInterval} (h : 2 / 3 ≤ (y : ℝ)) :
    glue f g y = g (projIcc 0 1 zero_le_one (3 * (y : ℝ) - 2)) := by
  have e : projIcc 0 1 zero_le_one (3 * (y : ℝ) - 1) = ⟨1, zero_le_one, le_rfl⟩ :=
    Set.projIcc_of_right_le _ (by linarith)
  simp only [glue, ContinuousMap.coe_mk, e]
  ring

theorem glue_lower (y : unitInterval) : glue f g (lower y) = f y := by
  have h1 := y.2.2
  have h : ((lower y : unitInterval) : ℝ) ≤ 1 / 3 := by
    show (y : ℝ) / 3 ≤ 1 / 3; linarith
  rw [glue_of_le h]
  congr 1
  have e : 3 * ((lower y : unitInterval) : ℝ) = y := by show 3 * ((y : ℝ) / 3) = y; ring
  rw [e]
  exact Set.projIcc_val _ y

theorem glue_upper (y : unitInterval) : glue f g (upper y) = g y := by
  have h0 := y.2.1
  have h : 2 / 3 ≤ ((upper y : unitInterval) : ℝ) := by
    show 2 / 3 ≤ ((y : ℝ) + 2) / 3; linarith
  rw [glue_of_ge h]
  congr 1
  have e : 3 * ((upper y : unitInterval) : ℝ) - 2 = y := by
    show 3 * (((y : ℝ) + 2) / 3) - 2 = y; ring
  rw [e]
  exact Set.projIcc_val _ y

/-- Between the two families the order of the strands is the one at the junction. -/
theorem glue_lt_glue {y : unitInterval} (h1 : 1 / 3 ≤ (y : ℝ)) (h2 : (y : ℝ) ≤ 2 / 3)
    (hf : f 1 < f' 1) (hg : g 0 < g' 0) : glue f g y < glue f' g' y := by
  have e1 : projIcc 0 1 zero_le_one (3 * (y : ℝ)) = 1 := Set.projIcc_of_right_le _ (by linarith)
  have e2 : projIcc 0 1 zero_le_one (3 * (y : ℝ) - 2) = 0 := Set.projIcc_of_le_left _ (by linarith)
  have e3 := (projIcc 0 1 zero_le_one (3 * (y : ℝ) - 1)).2
  simp only [glue, ContinuousMap.coe_mk, e1, e2]
  rcases e3.1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith [mul_lt_mul_of_pos_left hg h, mul_le_mul_of_nonneg_left hf.le (sub_nonneg.2 e3.2)]

/-- A height is in the lower third, in the middle or in the upper third. -/
theorem lower_or_upper (y : unitInterval) :
    (∃ z, y = lower z) ∨ (1 / 3 ≤ (y : ℝ) ∧ (y : ℝ) ≤ 2 / 3) ∨ ∃ z, y = upper z := by
  have h0 := y.2.1
  have h1 := y.2.2
  rcases le_total (y : ℝ) (1 / 3) with h | h
  · exact Or.inl ⟨⟨3 * y, by linarith, by linarith⟩,
      Subtype.ext (by show (y : ℝ) = 3 * y / 3; ring)⟩
  · rcases le_total (y : ℝ) (2 / 3) with h' | h'
    · exact Or.inr (Or.inl ⟨h, h'⟩)
    · exact Or.inr (Or.inr ⟨⟨3 * y - 2, by linarith, by linarith⟩,
        Subtype.ext (by show (y : ℝ) = (3 * y - 2 + 2) / 3; ring)⟩)

/-- A crossing is seen in a change of the heights that is increasing near it. -/
theorem Crosses.comp {y w : unitInterval} {κ : unitInterval → unitInterval} (h : Crosses f g w)
    (h0 : 0 < y) (h1 : y < 1) (hl : Filter.Tendsto κ (𝓝[<] y) (𝓝[<] w))
    (hr : Filter.Tendsto κ (𝓝[>] y) (𝓝[>] w)) (hf : ∀ᶠ z in 𝓝 y, f' z = f (κ z))
    (hg : ∀ᶠ z in 𝓝 y, g' z = g (κ z)) : Crosses f' g' y := by
  have key : ∀ {p q p' q' : C(unitInterval, ℝ)} {s : Set unitInterval} {t : Set unitInterval},
      (∀ᶠ z in 𝓝 y, p' z = p (κ z)) → (∀ᶠ z in 𝓝 y, q' z = q (κ z)) →
      Filter.Tendsto κ (𝓝[s] y) (𝓝[t] w) → (∀ᶠ z in 𝓝[t] w, p z < q z) →
      ∀ᶠ z in 𝓝[s] y, p' z < q' z := fun hp hq hs hpq => by
    filter_upwards [nhdsWithin_le_nhds hp, nhdsWithin_le_nhds hq, hs.eventually hpq] with z h1 h2 h3
    rw [h1, h2]
    exact h3
  exact ⟨h0, h1, h.2.2.imp (fun h => ⟨key hf hg hl h.1, key hg hf hr h.2⟩)
    fun h => ⟨key hg hf hl h.1, key hf hg hr h.2⟩⟩

/-- A crossing of the lower curves is a crossing in the lower third. -/
theorem Crosses.lower {y : unitInterval} (h : Crosses f f' y) :
    Crosses (glue f g) (glue f' g') (lower y) := by
  have h0 : (0 : ℝ) < y := h.1
  have h1 : (y : ℝ) < 1 := h.2.1
  have hv : ((StendhalPicture.lower y : unitInterval) : ℝ) = y / 3 := rfl
  set κ : unitInterval → unitInterval := fun z => projIcc 0 1 zero_le_one (3 * (z : ℝ)) with hκ
  have hκc : Continuous κ := continuous_projIcc.comp (by fun_prop)
  have hκy : κ (StendhalPicture.lower y) = y := by
    have e : 3 * ((StendhalPicture.lower y : unitInterval) : ℝ) = y := by rw [hv]; ring
    rw [hκ]; simp only [e]; exact Set.projIcc_val _ y
  have ht : Filter.Tendsto κ (𝓝 (StendhalPicture.lower y)) (𝓝 y) := by
    simpa only [hκy] using hκc.tendsto (StendhalPicture.lower y)
  have hnear : ∀ᶠ z : unitInterval in 𝓝 (StendhalPicture.lower y), (z : ℝ) < 1 / 3 :=
    (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by
      show (y : ℝ) / 3 < 1 / 3; linarith)
  refine h.comp (κ := κ) (show (0 : ℝ) < _ by rw [hv]; positivity)
    (show (_ : ℝ) < 1 by rw [hv]; linarith) ?_ ?_ (hnear.mono fun z hz => glue_of_le hz.le)
    (hnear.mono fun z hz => glue_of_le hz.le)
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : (z : ℝ) < y / 3 := hz
    show ((κ z : unitInterval) : ℝ) < y
    rw [hκ, Set.coe_projIcc]
    exact max_lt h0 ((min_le_right _ _).trans_lt (by linarith))
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : (y : ℝ) / 3 < z := hz
    show (y : ℝ) < ((κ z : unitInterval) : ℝ)
    rw [hκ, Set.coe_projIcc]
    exact lt_max_of_lt_right (lt_min h1 (by linarith))

/-- A crossing of the upper curves is a crossing in the upper third. -/
theorem Crosses.upper {y : unitInterval} (h : Crosses g g' y) :
    Crosses (glue f g) (glue f' g') (upper y) := by
  have h0 : (0 : ℝ) < y := h.1
  have h1 : (y : ℝ) < 1 := h.2.1
  have hv : ((StendhalPicture.upper y : unitInterval) : ℝ) = (y + 2) / 3 := rfl
  set κ : unitInterval → unitInterval := fun z => projIcc 0 1 zero_le_one (3 * (z : ℝ) - 2) with hκ
  have hκc : Continuous κ := continuous_projIcc.comp (by fun_prop)
  have hκy : κ (StendhalPicture.upper y) = y := by
    have e : 3 * ((StendhalPicture.upper y : unitInterval) : ℝ) - 2 = y := by rw [hv]; ring
    rw [hκ]; simp only [e]; exact Set.projIcc_val _ y
  have ht : Filter.Tendsto κ (𝓝 (StendhalPicture.upper y)) (𝓝 y) := by
    simpa only [hκy] using hκc.tendsto (StendhalPicture.upper y)
  have hnear : ∀ᶠ z : unitInterval in 𝓝 (StendhalPicture.upper y), 2 / 3 < (z : ℝ) :=
    (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (by
      show 2 / 3 < ((y : ℝ) + 2) / 3; linarith)
  refine h.comp (κ := κ) (show (0 : ℝ) < _ by rw [hv]; positivity)
    (show (_ : ℝ) < 1 by rw [hv]; linarith) ?_ ?_ (hnear.mono fun z hz => glue_of_ge hz.le)
    (hnear.mono fun z hz => glue_of_ge hz.le)
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : (z : ℝ) < (y + 2) / 3 := hz
    show ((κ z : unitInterval) : ℝ) < y
    rw [hκ, Set.coe_projIcc]
    exact max_lt h0 ((min_le_right _ _).trans_lt (by linarith))
  · refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (ht.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : ((y : ℝ) + 2) / 3 < z := hz
    show (y : ℝ) < ((κ z : unitInterval) : ℝ)
    rw [hκ, Set.coe_projIcc]
    exact lt_max_of_lt_right (lt_min h1 (by linarith))

/-- Curves with dots in general position: where two of them meet, they cross, no third one passes
through the point and there is no dot. -/
structure IsGeneric (curve : Strand l ν → C(unitInterval, ℝ))
    (dots : Fin (Multiset.card ν) → Finset unitInterval) : Prop where
  /-- Strands that meet cross. -/
  crosses : ∀ {s t}, s ≠ t → ∀ {y}, curve s y = curve t y → Crosses (curve s) (curve t) y
  /-- At most two strands pass through a point. -/
  eq_or_eq : ∀ {s t r y}, s ≠ t → curve s y = curve t y → curve r y = curve s y → r = s ∨ r = t
  /-- A dot lies between the bottom and the top, on no other strand. -/
  dot_free : ∀ {a y}, y ∈ dots a → 0 < y ∧ y < 1 ∧
    ∀ s, s ≠ Sum.inr a → curve s y ≠ curve (Sum.inr a) y

/-- Curves with dots as in a Stendhal diagram, whatever the names of the black strands. -/
structure IsDiagram (curve : Strand l ν → C(unitInterval, ℝ))
    (dots : Fin (Multiset.card ν) → Finset unitInterval) : Prop extends IsGeneric curve dots where
  /-- Red strands do not meet, and they are numbered from the left. -/
  red_lt : ∀ {m m' : Fin l}, m < m' → ∀ y, curve (Sum.inl m) y < curve (Sum.inl m') y

theorem isDiagram (P : StendhalPicture lam ν) : IsDiagram P.curve P.dots :=
  ⟨⟨P.crosses, P.eq_or_eq, P.dot_free⟩, P.red_lt⟩

/-- At the height `y` the two strands in `e` meet, or the only strand in `e` carries a dot. -/
def Event (curve : Strand l ν → C(unitInterval, ℝ))
    (dots : Fin (Multiset.card ν) → Finset unitInterval) (y : unitInterval)
    (e : Sym2 (Strand l ν)) : Prop :=
  (∃ s t, s ≠ t ∧ curve s y = curve t y ∧ e = s(s, t)) ∨
    ∃ a, y ∈ dots a ∧ e = s(Sum.inr a, Sum.inr a)

/-- The list `L` has the crossings and dots of the curves from the bottom to the top, with their
heights, those at the same height in any order. -/
def Lists (curve : Strand l ν → C(unitInterval, ℝ))
    (dots : Fin (Multiset.card ν) → Finset unitInterval)
    (L : List (unitInterval × Sym2 (Strand l ν))) : Prop :=
  L.Nodup ∧ L.Pairwise (fun p q => p.1 ≤ q.1) ∧ ∀ y e, Event curve dots y e ↔ (y, e) ∈ L

section Glue

variable {c c' : Strand l ν → C(unitInterval, ℝ)}
  {d d' : Fin (Multiset.card ν) → Finset unitInterval}

theorem lower_injective : Function.Injective lower := fun y z h => Subtype.ext (by
  have h' : (y : ℝ) / 3 = z / 3 := congrArg Subtype.val h
  linarith)

theorem upper_injective : Function.Injective upper := fun y z h => Subtype.ext (by
  have h' : ((y : ℝ) + 2) / 3 = (z + 2) / 3 := congrArg Subtype.val h
  linarith)

/-- The dots on the lower and on the upper curves. -/
noncomputable def glueDots (d d' : Fin (Multiset.card ν) → Finset unitInterval)
    (a : Fin (Multiset.card ν)) : Finset unitInterval :=
  (d a).image lower ∪ (d' a).image upper

theorem mem_glueDots {a : Fin (Multiset.card ν)} {y : unitInterval} :
    y ∈ glueDots d d' a ↔ (∃ z ∈ d a, lower z = y) ∨ ∃ z ∈ d' a, upper z = y := by
  rw [glueDots, Finset.mem_union, Finset.mem_image, Finset.mem_image]

namespace IsGeneric

variable (h : IsGeneric c d) (h' : IsGeneric c' d')
  (hj : ∀ s t, c s 1 < c t 1 ↔ c' s 0 < c' t 0)

include h in
theorem ne_one {s t : Strand l ν} (hst : s ≠ t) : c s 1 ≠ c t 1 :=
  fun e => lt_irrefl _ (h.crosses hst e).2.1

include h hj

/-- Glued curves meet where the lower or the upper ones meet. -/
theorem glue_eq_glue {s t : Strand l ν} (hst : s ≠ t) {y : unitInterval} :
    glue (c s) (c' s) y = glue (c t) (c' t) y ↔
      (∃ z, y = lower z ∧ c s z = c t z) ∨ ∃ z, y = upper z ∧ c' s z = c' t z := by
  constructor
  · intro e
    rcases lower_or_upper y with ⟨z, rfl⟩ | ⟨h1, h2⟩ | ⟨z, rfl⟩
    · exact Or.inl ⟨z, rfl, by rwa [glue_lower, glue_lower] at e⟩
    · exfalso
      rcases (h.ne_one hst).lt_or_gt with hlt | hlt
      · exact (glue_lt_glue h1 h2 hlt ((hj s t).1 hlt)).ne e
      · exact (glue_lt_glue h1 h2 hlt ((hj t s).1 hlt)).ne' e
    · exact Or.inr ⟨z, rfl, by rwa [glue_upper, glue_upper] at e⟩
  · rintro (⟨z, rfl, e⟩ | ⟨z, rfl, e⟩)
    · rwa [glue_lower, glue_lower]
    · rwa [glue_upper, glue_upper]

include h'

/-- Curves on top of each other are again in general position. -/
theorem glue : IsGeneric (fun s => glue (c s) (c' s)) (glueDots d d') where
  crosses {s t} hst y e := by
    rcases (h.glue_eq_glue hj hst).1 e with ⟨z, rfl, e1⟩ | ⟨z, rfl, e1⟩
    · exact (h.crosses hst e1).lower
    · exact (h'.crosses hst e1).upper
  eq_or_eq {s t r y} hst e e' := by
    by_contra! hr
    rcases (h.glue_eq_glue hj hst).1 e with ⟨z, rfl, e1⟩ | ⟨z, rfl, e1⟩
    · rw [glue_lower, glue_lower] at e'
      exact absurd (h.eq_or_eq hst e1 e') (by simpa using hr)
    · rw [glue_upper, glue_upper] at e'
      exact absurd (h'.eq_or_eq hst e1 e') (by simpa using hr)
  dot_free {a y} hy := by
    rcases mem_glueDots.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
    · obtain ⟨h0, h1, hs⟩ := h.dot_free hz
      have h0' : (0 : ℝ) < z := h0
      have h1' : (z : ℝ) < 1 := h1
      refine ⟨show (0 : ℝ) < z / 3 by positivity, show (z : ℝ) / 3 < 1 by linarith, fun s hs' => ?_⟩
      rw [glue_lower, glue_lower]; exact hs s hs'
    · obtain ⟨h0, h1, hs⟩ := h'.dot_free hz
      have h0' : (0 : ℝ) < z := h0
      have h1' : (z : ℝ) < 1 := h1
      refine ⟨show (0 : ℝ) < (z + 2) / 3 by positivity, show ((z : ℝ) + 2) / 3 < 1 by linarith,
        fun s hs' => ?_⟩
      rw [glue_upper, glue_upper]; exact hs s hs'

omit h' in
/-- The crossings and dots of glued curves. -/
theorem event_glue {y : unitInterval} {e : Sym2 (Strand l ν)} :
    Event (fun s => StendhalPicture.glue (c s) (c' s)) (glueDots d d') y e ↔
      (∃ z, y = lower z ∧ Event c d z e) ∨ ∃ z, y = upper z ∧ Event c' d' z e := by
  constructor
  · rintro (⟨s, t, hst, e, rfl⟩ | ⟨a, hy, rfl⟩)
    · rcases (h.glue_eq_glue hj hst).1 e with ⟨z, rfl, e1⟩ | ⟨z, rfl, e1⟩
      · exact Or.inl ⟨z, rfl, Or.inl ⟨s, t, hst, e1, rfl⟩⟩
      · exact Or.inr ⟨z, rfl, Or.inl ⟨s, t, hst, e1, rfl⟩⟩
    · rcases mem_glueDots.1 hy with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨z, rfl, Or.inr ⟨a, hz, rfl⟩⟩
      · exact Or.inr ⟨z, rfl, Or.inr ⟨a, hz, rfl⟩⟩
  · rintro (⟨z, rfl, ⟨s, t, hst, e, rfl⟩ | ⟨a, hz, rfl⟩⟩ |
      ⟨z, rfl, ⟨s, t, hst, e, rfl⟩ | ⟨a, hz, rfl⟩⟩)
    · exact Or.inl ⟨s, t, hst, (h.glue_eq_glue hj hst).2 (Or.inl ⟨z, rfl, e⟩), rfl⟩
    · exact Or.inr ⟨a, mem_glueDots.2 (Or.inl ⟨z, hz, rfl⟩), rfl⟩
    · exact Or.inl ⟨s, t, hst, (h.glue_eq_glue hj hst).2 (Or.inr ⟨z, rfl, e⟩), rfl⟩
    · exact Or.inr ⟨a, mem_glueDots.2 (Or.inr ⟨z, hz, rfl⟩), rfl⟩

end IsGeneric

/-- Diagrams on top of each other make a diagram. -/
theorem IsDiagram.glue (h : IsDiagram c d) (h' : IsDiagram c' d')
    (hj : ∀ s t, c s 1 < c t 1 ↔ c' s 0 < c' t 0) :
    IsDiagram (fun s => StendhalPicture.glue (c s) (c' s)) (glueDots d d') where
  toIsGeneric := h.toIsGeneric.glue h'.toIsGeneric hj
  red_lt {m m'} hm y := by
    rcases lower_or_upper y with ⟨z, rfl⟩ | ⟨h1, h2⟩ | ⟨z, rfl⟩
    · rw [glue_lower, glue_lower]; exact h.red_lt hm z
    · exact glue_lt_glue h1 h2 (h.red_lt hm 1) (h'.red_lt hm 0)
    · rw [glue_upper, glue_upper]; exact h'.red_lt hm z

end Glue

end StendhalPicture

end KLR
