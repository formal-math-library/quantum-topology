/-
Along a Morse knot the arcs of two neighbouring slices follow each other in turn.
-/
import Canon.Lemmas.Kontsevich.Slice.Starts

/-!
# The next arc

Let `a < b < c`. Inside the slice `K^{[a,c]}` of a Morse knot, where an arc of one of the slices
`K^{[a,b]}`, `K^{[b,c]}` ends, an arc of the other one starts, and no arc starts in between. So
the arcs of the two slices that make up an arc of `K^{[a,c]}` come in turn from the one and from
the other.

* `Kontsevich.IsStart.or_of_union`: where an arc of `K^{[a,c]}` starts, an arc of `K^{[a,b]}`
  or of `K^{[b,c]}` starts.
* `Kontsevich.IsStart.not_right`: no arcs of `K^{[a,b]}` and of `K^{[b,c]}` start at the same
  parameter.
* `Kontsevich.isStart_next`: the next arc after an arc of one slice is an arc of the other.
* `Kontsevich.mem_piece`: the arc named by `Kontsevich.piece`.
-/

open scoped Manifold Topology

open Set Filter

namespace Kontsevich

open SliceSpace (sliceSet IsStart Site kind)

variable {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}

/-- No arc of a slice starts at a parameter just before which the knot is in the slice. -/
theorem not_isStart_of_Icc_subset {a b p q w : ℝ} (hsub : Icc p q ⊆ sliceSet K a b)
    (hpw : p < w) (hwq : w ≤ q) : ¬ IsStart K a b w := fun h =>
  (isStart_iff.1 h).2.2 (mem_nhdsLT_iff_exists_Ioo_subset.2
    ⟨p, hpw, fun _ hx => hsub ⟨hx.1.le, hx.2.le.trans hwq⟩⟩)

/-- A parameter just after which the knot stays in a slice lies in the slice. -/
theorem mem_sliceSet_of_eventually_right {a b s : ℝ}
    (h : ∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K a b) : s ∈ sliceSet K a b := by
  obtain ⟨t, hts, ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  have hst : s < t := hts
  have hmem : s ∈ closure (Ioo s t) := by
    rw [closure_Ioo hst.ne]
    exact left_mem_Icc.2 hst.le
  exact closure_minimal ht (isClosed_sliceSet K a b) hmem

/-- Where an arc of the slice `K^{[a,c]}` of a Morse knot starts, an arc of `K^{[a,b]}` or an arc
of `K^{[b,c]}` starts. -/
theorem SliceSpace.IsStart.or_of_union (hK : K.IsMorse) {a b c s : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : IsStart K a c s) : IsStart K a b s ∨ IsStart K b c s := by
  obtain ⟨-, hr, hl⟩ := isStart_iff.1 h
  have hU := sliceSet_union (K := K) hab hbc
  have hl₁ : ¬ ∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K a b := fun h' =>
    hl (h'.mono fun u hu => by rw [← hU]; exact Or.inl hu)
  have hl₂ : ¬ ∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K b c := fun h' =>
    hl (h'.mono fun u hu => by rw [← hU]; exact Or.inr hu)
  rcases eventually_mem_sliceSet_or_right hK a b s with h₁ | h₁
  · exact Or.inl (isStart_iff.2 ⟨mem_sliceSet_of_eventually_right h₁, h₁, hl₁⟩)
  · have h₂ : ∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K b c := by
      filter_upwards [hr, h₁] with u hu hu'
      rw [← hU] at hu
      exact hu.resolve_left hu'
    exact Or.inr (isStart_iff.2 ⟨mem_sliceSet_of_eventually_right h₂, h₂, hl₂⟩)

/-- On a Morse knot, no arc of `K^{[b,c]}` starts where an arc of `K^{[a,b]}` starts. -/
theorem SliceSpace.IsStart.not_right (hK : K.IsMorse) {a b c u : ℝ} (h : IsStart K a b u) :
    ¬ IsStart K b c u := fun h' =>
  not_eventually_mem_right_and hK a b c u
    ⟨(isStart_iff.1 h).2.1, (isStart_iff.1 h').2.1⟩

/-- The next arc. Let two slices of a Morse knot, the first not the whole knot, have a third
slice as their union, and let the knot never stay in both, neither just after nor just before a
parameter. If an arc of the first slice starts at `u`, the knot stays in the third slice from `u`
to `u'`, an arc of one of the two slices starts at `u'`, and no arc of the second slice starts
strictly between `u` and `u'`, then the arc that starts at `u'` is an arc of the second slice. -/
theorem isStart_next (hK : K.IsMorse) {p q p' q' a c : ℝ} (hne : sliceSet K p q ≠ univ)
    (hU : sliceSet K p q ∪ sliceSet K p' q' = sliceSet K a c)
    (hR : ∀ s, ¬ ((∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K p q) ∧ ∀ᶠ u in 𝓝[>] s, u ∈ sliceSet K p' q'))
    (hL : ∀ s, ¬ ((∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K p q) ∧ ∀ᶠ u in 𝓝[<] s, u ∈ sliceSet K p' q'))
    {u u' : ℝ} (hu : IsStart K p q u) (huu' : u < u') (hsub : Icc u u' ⊆ sliceSet K a c)
    (hu' : IsStart K p q u' ∨ IsStart K p' q' u')
    (hno : ∀ w, u < w → w < u' → ¬ IsStart K p' q' w) : IsStart K p' q' u' := by
  obtain ⟨hux, hur, -⟩ := isStart_iff.1 hu
  obtain ⟨e, hue, he, heout⟩ := exists_arc_end hK hne hux
  have hue' : u < e := by
    rcases eq_or_lt_of_le hue with rfl | h
    · obtain ⟨w, hw1, hw2⟩ := (hur.and heout).exists
      exact absurd hw1 hw2
    · exact h
  have heu' : e ≤ u' := by
    by_contra hlt
    rw [not_le] at hlt
    rcases hu' with h | h
    · exact not_isStart_of_Icc_subset he huu' hlt.le h
    · exact hR u' ⟨mem_nhdsGT_iff_exists_Ioo_subset.2
        ⟨e, hlt, fun x hx => he ⟨(huu'.trans hx.1).le, hx.2.le⟩⟩, (isStart_iff.1 h).2.1⟩
  have hel : ∀ᶠ w in 𝓝[<] e, w ∈ sliceSet K p q :=
    mem_nhdsLT_iff_exists_Ioo_subset.2 ⟨u, hue', fun x hx => he ⟨hx.1.le, hx.2.le⟩⟩
  rcases eq_or_lt_of_le heu' with rfl | hlt
  · rcases hu' with h | h
    · exact absurd hel (isStart_iff.1 h).2.2
    · exact h
  · exfalso
    refine hno e hue' hlt ?_
    have her : ∀ᶠ w in 𝓝[>] e, w ∈ sliceSet K p' q' := by
      have hac : ∀ᶠ w in 𝓝[>] e, w ∈ sliceSet K a c :=
        mem_nhdsGT_iff_exists_Ioo_subset.2
          ⟨u', hlt, fun x hx => hsub ⟨(hue'.trans hx.1).le, hx.2.le⟩⟩
      filter_upwards [hac, heout] with w hw hw'
      rw [← hU] at hw
      exact hw.resolve_left hw'
    exact isStart_iff.2 ⟨mem_sliceSet_of_eventually_right her, her, fun h => hL e ⟨hel, h⟩⟩

/-- If the slice `K^{[b,c]}` reaches the height `c`, and `b < c`, the slice `K^{[a,b]}` is not
the whole knot. -/
theorem sliceSet_ne_univ_of_lt_of_le {a b c : ℝ} (hbc : b < c) (hc : ∃ s, c ≤ K.height 0 s) :
    sliceSet K a b ≠ univ := by
  obtain ⟨s, hs⟩ := hc
  intro h
  have hmem : s ∈ sliceSet K a b := h ▸ mem_univ s
  exact absurd hmem.2 (not_le.2 (hbc.trans_le hs))

/-- If the knot reaches the height `a`, and `a < b`, the slice `K^{[b,c]}` is not the whole
knot. -/
theorem sliceSet_ne_univ_of_le_of_lt {a b c : ℝ} (hab : a < b) (ha : ∃ s, K.height 0 s ≤ a) :
    sliceSet K b c ≠ univ := by
  obtain ⟨s, hs⟩ := ha
  intro h
  have hmem : s ∈ sliceSet K b c := h ▸ mem_univ s
  exact absurd hmem.1 (not_le.2 (hs.trans_lt hab))

/-- No arc starts in a slice that is the whole knot. -/
theorem not_isStart_of_eq_univ {a b s : ℝ} (h : sliceSet K a b = univ) :
    ¬ IsStart K a b s := fun hs =>
  (isStart_iff.1 hs).2.2 (Eventually.of_forall fun u => h ▸ mem_univ u)

end Kontsevich
