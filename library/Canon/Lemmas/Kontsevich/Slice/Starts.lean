/-
The starts and the ends of the arcs of the slices of a Morse knot.
-/
import Canon.Lemmas.Kontsevich.Slice.Germ
import Canon.Lemmas.Kontsevich.Slice.Sine

/-!
# Starts and ends of the arcs of a slice

Basic facts on the slices `K^{[a,b]}` of a knot, read on the parameters: the slice is closed and
periodic, an arc of a slice of a Morse knot that is not the whole knot has a first and a last
point, and only finitely many arcs start in a turn of the knot.

* `Kontsevich.isStart_iff`: the start of an arc, in terms of the knot just before and just
  after the parameter.
* `Kontsevich.isStart_add_int_mul`, `Kontsevich.isStart_toIcoMod`: the starts are
  periodic.
* `Kontsevich.not_eventually_mem_right_and`, `Kontsevich.not_eventually_mem_left_and`: a Morse knot
  does not stay in `K^{[a,b]}` and in `K^{[b,c]}` at once.
* `Kontsevich.exists_arc_end`, `Kontsevich.exists_arc_start`: the last and the first point of the
  arc through a point of a slice.
-/

open scoped Manifold Topology

open Set Filter

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A parameter lies in the slice `K^{[a,b]}` when its height lies between `a` and `b`. -/
theorem mem_sliceSet_iff {a b u : ℝ} :
    u ∈ sliceSet K a b ↔ a ≤ K.height 0 u ∧ K.height 0 u ≤ b :=
  Iff.rfl

/-- The set of the parameters of a slice is closed. -/
theorem isClosed_sliceSet
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ) :
    IsClosed (sliceSet K a b) :=
  isClosed_Icc.preimage (continuous_height K)

/-- The set of the parameters of a slice is periodic. -/
theorem mem_sliceSet_add_int_mul (a b u : ℝ) (k : ℤ) :
    u + k * (2 * Real.pi) ∈ sliceSet K a b ↔ u ∈ sliceSet K a b := by
  rw [mem_sliceSet_iff, mem_sliceSet_iff, (K.periodic_height 0).int_mul k u]

/-- The slice `K^{[a,c]}` is the union of the slices `K^{[a,b]}` and `K^{[b,c]}`. -/
theorem sliceSet_union {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    sliceSet K a b ∪ sliceSet K b c = sliceSet K a c := by
  ext u
  simp only [mem_union, mem_sliceSet_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans hbc⟩
    · exact ⟨hab.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (K.height 0 u) b with h | h
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h, h2⟩

/-- An arc of a slice starts at `s` when `s` lies in the slice, the knot stays in the slice just
after `s`, and it does not stay in the slice just before `s`. -/
theorem isStart_iff {a b s : ℝ} :
    IsStart K a b s ↔ s ∈ sliceSet K a b ∧ (∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K a b) ∧
      ¬ ∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K a b :=
  start_iff_eventually

/-- The start of an arc of a slice, moved by a number of turns, is the start of an arc. -/
theorem SliceSpace.IsStart.add_int_mul {a b s : ℝ} (h : IsStart K a b s) (k : ℤ) :
    IsStart K a b (s + k * (2 * Real.pi)) := by
  obtain ⟨⟨ε, hε, hsub⟩, hleft⟩ := h
  refine ⟨⟨ε, hε, fun u hu => ?_⟩, fun ε hε hsub' => hleft ε hε fun u hu => ?_⟩
  · have := hsub (a := u - k * (2 * Real.pi)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [← mem_sliceSet_add_int_mul a b _ k, sub_add_cancel] at this
  · have := hsub' (a := u + k * (2 * Real.pi)) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [mem_sliceSet_add_int_mul] at this

/-- The starts of the arcs of a slice are periodic. -/
theorem isStart_add_int_mul {a b s : ℝ} (k : ℤ) :
    IsStart K a b (s + k * (2 * Real.pi)) ↔ IsStart K a b s := by
  refine ⟨fun h => ?_, fun h => h.add_int_mul k⟩
  have := h.add_int_mul (-k)
  rwa [show s + k * (2 * Real.pi) + ((-k : ℤ) : ℝ) * (2 * Real.pi) = s by push_cast; ring] at this

/-- A parameter is the start of an arc of a slice when the parameter of `[0, 2π)` of the same
point of the knot is. -/
theorem isStart_toIcoMod {a b u : ℝ} :
    IsStart K a b (toIcoMod Real.two_pi_pos 0 u) ↔ IsStart K a b u := by
  rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
  exact isStart_add_int_mul _

/-- At the start of an arc of the slice `K^{[a,b]}` the height is `a` or `b`. -/
theorem SliceSpace.IsStart.height_eq {a b u : ℝ} (h : IsStart K a b u) :
    K.height 0 u = a ∨ K.height 0 u = b := by
  obtain ⟨hu, -, hl⟩ := isStart_iff.1 h
  by_contra hne
  push Not at hne
  have h1 : a < K.height 0 u := lt_of_le_of_ne hu.1 (Ne.symm hne.1)
  have h2 : K.height 0 u < b := lt_of_le_of_ne hu.2 hne.2
  have hev : ∀ᶠ w in 𝓝 u, w ∈ sliceSet K a b :=
    ((continuous_height K).continuousAt.eventually (Ioo_mem_nhds h1 h2)).mono
      fun w hw => ⟨hw.1.le, hw.2.le⟩
  exact hl (hev.filter_mono nhdsWithin_le_nhds)

/-- Just after a parameter, a Morse knot does not stay in both slices `K^{[a,b]}` and
`K^{[b,c]}`. -/
theorem not_eventually_mem_right_and (hK : K.IsMorse) (a b c s : ℝ) :
    ¬ ((∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K a b) ∧ ∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K b c) := by
  rintro ⟨h1, h2⟩
  have hev : ∀ᶠ u in 𝓝[>] s, K.height 0 u ≠ b :=
    (eventually_height_ne hK b s).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((h1.and h2).and hev).exists
  exact hu3 (le_antisymm hu1.2 hu2.1)

/-- Just before a parameter, a Morse knot does not stay in both slices `K^{[a,b]}` and
`K^{[b,c]}`. -/
theorem not_eventually_mem_left_and (hK : K.IsMorse) (a b c s : ℝ) :
    ¬ ((∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K a b) ∧ ∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K b c) := by
  rintro ⟨h1, h2⟩
  have hev : ∀ᶠ u in 𝓝[<] s, K.height 0 u ≠ b :=
    (eventually_height_ne hK b s).filter_mono (nhdsWithin_mono _ fun x hx => ne_of_lt hx)
  obtain ⟨u, ⟨hu1, hu2⟩, hu3⟩ := ((h1.and h2).and hev).exists
  exact hu3 (le_antisymm hu1.2 hu2.1)

/-- The height of a Morse knot takes a given value at finitely many parameters of a compact
interval. -/
theorem finite_level_inter_Icc (hK : K.IsMorse) (ℓ s t : ℝ) :
    {u ∈ Icc s t | K.height 0 u = ℓ}.Finite := by
  have hclosed : IsClosed {u ∈ Icc s t | K.height 0 u = ℓ} :=
    isClosed_Icc.inter (isClosed_eq (continuous_height K) continuous_const)
  have hcompact : IsCompact {u ∈ Icc s t | K.height 0 u = ℓ} :=
    isCompact_Icc.of_isClosed_subset hclosed fun u hu => hu.1
  refine hcompact.finite (isDiscrete_iff_nhdsNE.2 fun u _ => ?_)
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [eventually_height_ne hK ℓ u] with w hw hmem
  exact hw hmem.2

/-- The arc of a slice through a point has a last point: if the slice of a Morse knot is not the
whole knot, then from a parameter `u` of the slice the knot stays in the slice up to a parameter
`e`, just after which it is outside the slice. -/
theorem exists_arc_end (hK : K.IsMorse) {a b : ℝ} (hne : sliceSet K a b ≠ univ) {u : ℝ}
    (hu : u ∈ sliceSet K a b) :
    ∃ e, u ≤ e ∧ Icc u e ⊆ sliceSet K a b ∧ ∀ᶠ w in 𝓝[>] e, w ∉ sliceSet K a b := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨k, hk⟩ := exists_int_gt ((u - p) / (2 * Real.pi))
  have hq : p + k * (2 * Real.pi) ∉ sliceSet K a b := by rwa [mem_sliceSet_add_int_mul]
  have huq : u < p + k * (2 * Real.pi) := by
    have := (div_lt_iff₀ Real.two_pi_pos).1 hk
    linarith
  set S : Set ℝ := {w | u ≤ w ∧ Icc u w ⊆ sliceSet K a b} with hS
  have huS : u ∈ S := ⟨le_rfl, fun x hx => by rwa [Icc_self, mem_singleton_iff.1 hx] at *⟩
  have hbdd : BddAbove S := by
    refine ⟨p + k * (2 * Real.pi), fun w hw => ?_⟩
    by_contra hlt
    exact hq (hw.2 ⟨huq.le, (not_le.1 hlt).le⟩)
  have hSX : S ⊆ sliceSet K a b := fun w hw => hw.2 ⟨hw.1, le_rfl⟩
  have hsub : Icc u (sSup S) ⊆ sliceSet K a b := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact closure_minimal hSX (isClosed_sliceSet K a b) (csSup_mem_closure ⟨u, huS⟩ hbdd)
    · obtain ⟨w, hw, hxw⟩ := exists_lt_of_lt_csSup ⟨u, huS⟩ hlt
      exact hw.2 ⟨hx.1, hxw.le⟩
  refine ⟨sSup S, le_csSup hbdd huS, hsub, ?_⟩
  rcases eventually_mem_sliceSet_or_right hK a b (sSup S) with h | h
  · exfalso
    obtain ⟨t, hte, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
    have hte' : sSup S < t := hte
    have hmem : (sSup S + t) / 2 ∈ S := by
      refine ⟨by linarith [le_csSup hbdd huS], fun x hx => ?_⟩
      rcases le_or_gt x (sSup S) with hxe | hxe
      · exact hsub ⟨hx.1, hxe⟩
      · exact ht ⟨hxe, by linarith [hx.2]⟩
    have := le_csSup hbdd hmem
    linarith
  · exact h

/-- The arc of a slice through a point has a first point: if the slice of a Morse knot is not the
whole knot, then the knot stays in the slice from a parameter `s`, just before which it is outside
the slice, up to a given parameter `v` of the slice. -/
theorem exists_arc_start (hK : K.IsMorse) {a b : ℝ} (hne : sliceSet K a b ≠ univ) {v : ℝ}
    (hv : v ∈ sliceSet K a b) :
    ∃ s, s ≤ v ∧ Icc s v ⊆ sliceSet K a b ∧ ∀ᶠ w in 𝓝[<] s, w ∉ sliceSet K a b := by
  obtain ⟨p, hp⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨k, hk⟩ := exists_int_lt ((v - p) / (2 * Real.pi))
  have hq : p + k * (2 * Real.pi) ∉ sliceSet K a b := by rwa [mem_sliceSet_add_int_mul]
  have hqv : p + k * (2 * Real.pi) < v := by
    have := (lt_div_iff₀ Real.two_pi_pos).1 hk
    linarith
  set S : Set ℝ := {w | w ≤ v ∧ Icc w v ⊆ sliceSet K a b} with hS
  have hvS : v ∈ S := ⟨le_rfl, fun x hx => by rwa [Icc_self, mem_singleton_iff.1 hx] at *⟩
  have hbdd : BddBelow S := by
    refine ⟨p + k * (2 * Real.pi), fun w hw => ?_⟩
    by_contra hlt
    exact hq (hw.2 ⟨(not_le.1 hlt).le, hqv.le⟩)
  have hSX : S ⊆ sliceSet K a b := fun w hw => hw.2 ⟨le_rfl, hw.1⟩
  have hsub : Icc (sInf S) v ⊆ sliceSet K a b := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hlt
    · exact closure_minimal hSX (isClosed_sliceSet K a b) (csInf_mem_closure ⟨v, hvS⟩ hbdd)
    · obtain ⟨w, hw, hxw⟩ := exists_lt_of_csInf_lt ⟨v, hvS⟩ hlt
      exact hw.2 ⟨hxw.le, hx.2⟩
  refine ⟨sInf S, csInf_le hbdd hvS, hsub, ?_⟩
  rcases eventually_mem_sliceSet_or_left hK a b (sInf S) with h | h
  · exfalso
    obtain ⟨t, hte, ht⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 h
    have hte' : t < sInf S := hte
    have hmem : (sInf S + t) / 2 ∈ S := by
      refine ⟨by linarith [csInf_le hbdd hvS], fun x hx => ?_⟩
      rcases le_or_gt (sInf S) x with hxe | hxe
      · exact hsub ⟨hxe, hx.2⟩
      · exact ht ⟨by linarith [hx.1], hxe⟩
    have := csInf_le hbdd hmem
    linarith
  · exact h

end Kontsevich
