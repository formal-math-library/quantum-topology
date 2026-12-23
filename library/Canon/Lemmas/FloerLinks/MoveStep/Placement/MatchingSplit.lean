/-
The cells in which the pieces of crossing arcs of a disc lie.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingArcs

/-!
# The half disc of an arc, cut by a half of another arc

An end piece of a second arc cuts the cell on one side of an arc across the disc.  A further end
piece in that cell reaches the first arc on the side of its rim end if it misses the cut and on
the other side if it crosses it once.

## Main definitions and results

* `FloerLinks.MovePlacement.IsHalf`: an end piece up to its first meeting with an arc.
* `FloerLinks.MovePlacement.crossing_sides`: the two pieces at a straight crossing.
* `FloerLinks.MovePlacement.IsHalf.mem_iff_of_disjoint`: pieces that do not cross.
* `FloerLinks.MovePlacement.IsHalf.of_cross`: pieces that cross once.
-/

open Set Metric Filter Topology Jordan ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {a : ℕ} {α : Fin a → ℝ → ℂ} {P : Set ((Fin a × ℝ) × Fin a × ℝ)}
  {J J₁ J₂ L : Set ℂ} {p q : ℂ}

/-- The image of an unordered interval under a simple path is an arc. -/
theorem isArc_image_uIcc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1))
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (hne : u ≠ v) :
    IsArc (f '' uIcc u v) (f u) (f v) ∧ f '' uIcc u v \ {f u, f v} = f '' uIoo u v := by
  have hsub : uIcc u v ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hu hv
  refine ⟨?_, ?_⟩
  · have h := IsArc.of_Icc (min_lt_max.2 hne) (hf.mono hsub) (hi.mono hsub)
    rcases le_total u v with hle | hle
    · simpa only [uIcc_of_le hle, min_eq_left hle, max_eq_right hle] using h
    · simpa only [uIcc_of_ge hle, min_eq_right hle, max_eq_left hle] using h.symm
  · rw [← image_pair, ← (hi.mono hsub).image_sdiff_subset
      (show ({u, v} : Set ℝ) ⊆ uIcc u v from
        insert_subset left_mem_uIcc (singleton_subset_iff.2 right_mem_uIcc))]
    congr 1
    rcases le_total u v with hle | hle
    · rw [uIcc_of_le hle, uIoo_of_le hle, Icc_sdiff_both]
    · rw [uIcc_of_ge hle, uIoo_of_ge hle, pair_comm, Icc_sdiff_both]

/-- The changes of parameters take pieces between two parameters onto such pieces. -/
theorem image_piece_uIcc {f g : ℝ → ℂ} {F : ℂ → ℂ} {π : ℝ → ℝ}
    (hπ : ContinuousOn π (Icc 0 1)) (hm : StrictMonoOn π (Icc 0 1))
    (hF : ∀ s ∈ Icc (0 : ℝ) 1, F (f s) = g (π s)) {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    F '' (f '' uIcc u v) = g '' uIcc (π u) (π v) ∧
      F '' (f '' uIoo u v) ⊆ g '' uIoo (π u) (π v) := by
  rcases le_total u v with hle | hle
  · rw [uIcc_of_le hle, uIcc_of_le (hm.monotoneOn hu hv hle), uIoo_of_le hle,
      uIoo_of_le (hm.monotoneOn hu hv hle)]
    exact ⟨image_piece hπ hm hF hu.1 hle hv.2, image_piece_open hm hF hu.1 hle hv.2⟩
  · rw [uIcc_of_ge hle, uIcc_of_ge (hm.monotoneOn hv hu hle), uIoo_of_ge hle,
      uIoo_of_ge (hm.monotoneOn hv hu hle)]
    exact ⟨image_piece hπ hm hF hv.1 hle hu.2, image_piece_open hm hF hv.1 hle hu.2⟩

/-- The pieces of a family lie in the cell of their curve. -/
theorem IsPieceFamily.subset_cell {ι : Type*} {F : ℂ → ℂ} {W J' : Set ℂ} {s : Finset ι}
    {K : ι → Set ℂ} {f g : ι → ℂ} (h : IsPieceFamily F W J J' s K f g) {i : ι} (hi : i ∈ s) :
    K i ⊆ cell J := fun z hz => by
  by_cases hz' : z ∈ ({f i, g i} : Set ℂ)
  · rcases hz' with rfl | rfl
    exacts [Or.inr (h.ends i hi).1, Or.inr (h.ends i hi).2]
  · exact Or.inl (h.inner i hi ⟨hz, hz'⟩)

/-- **The two pieces at a crossing.**  An arc that is straight where it crosses a crosscut has the
pieces before and after the crossing in different cells. -/
theorem crossing_sides (h : IsCut J J₁ J₂ L p q) {β : ℝ → ℂ} {z v w : ℂ} {f x y : ℝ}
    (hz : β x = z) (hzJ : z ∈ inside J) (hzL : z ∈ L)
    (hline : ∀ᶠ u in 𝓝 z, u ∈ L → chordSide z (z + v) u = 0) (hvw : (w * conj v).im ≠ 0)
    (hw : ∀ᶠ u in 𝓝 (0 : ℝ), β (x + u) = β x + u • w) (hx : x ∈ uIoo f y)
    (hc : ContinuousOn β (uIoo x y)) (hin : β '' uIoo x y ⊆ inside J)
    (hoff : ∀ u ∈ uIoo x y, β u ∉ L) (h₁ : β '' uIoo f x ⊆ inside (J₁ ∪ L)) :
    β '' uIoo x y ⊆ inside (J₂ ∪ L) := by
  refine (subset_inside_or h (isPreconnected_Ioo.image β hc) hin
    (disjoint_left.2 (by rintro _ ⟨u, hu, rfl⟩; exact hoff u hu))).resolve_left ?_
  have hnear : ∀ c : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), β (x + c * u) = z + (c * u) • w := fun c => by
    have ht : Tendsto (fun u : ℝ => c * u) (𝓝[>] 0) (𝓝 0) := by
      have := ((by fun_prop : Continuous fun u : ℝ => c * u).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    filter_upwards [ht.eventually hw] with u hu
    rw [hu, hz]
  rcases lt_or_gt_of_ne (show f ≠ y by rintro rfl; simp at hx) with hfy | hfy
  · rw [uIoo_of_lt hfy] at hx
    refine sides_differ h hzJ hzL hline (w := -w) (v := v)
      (by rwa [neg_mul, Complex.neg_im, neg_ne_zero]) ?_ ?_ h₁
    · filter_upwards [hnear (-1), Ioo_mem_nhdsGT (sub_pos.2 hx.1)] with u hu hu'
      refine ⟨x + -1 * u, ?_, by rw [hu]; simp⟩
      show x + -1 * u ∈ uIoo f x
      rw [uIoo_of_lt hx.1]
      exact ⟨by linarith [hu'.2], by linarith [hu'.1]⟩
    · filter_upwards [hnear 1, Ioo_mem_nhdsGT (sub_pos.2 hx.2)] with u hu hu'
      refine ⟨x + 1 * u, ?_, by rw [hu]; simp⟩
      show x + 1 * u ∈ uIoo x y
      rw [uIoo_of_lt hx.2]
      exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
  · rw [uIoo_of_gt hfy] at hx
    refine sides_differ h hzJ hzL hline (w := w) (v := v) hvw ?_ ?_ h₁
    · filter_upwards [hnear 1, Ioo_mem_nhdsGT (sub_pos.2 hx.2)] with u hu hu'
      refine ⟨x + 1 * u, ?_, by rw [hu]; simp⟩
      show x + 1 * u ∈ uIoo f x
      rw [uIoo_of_gt hx.2]
      exact ⟨by linarith [hu'.1], by linarith [hu'.2]⟩
    · filter_upwards [hnear (-1), Ioo_mem_nhdsGT (sub_pos.2 hx.1)] with u hu hu'
      refine ⟨x + -1 * u, ?_, by rw [hu]; simp [sub_eq_add_neg]⟩
      show x + -1 * u ∈ uIoo x y
      rw [uIoo_of_gt hx.1]
      exact ⟨by linarith [hu'.2], by linarith [hu'.1]⟩

/-- A homeomorphism of the disc carries the rim arcs of one crosscut to those of another with
corresponding ends. -/
theorem isCut_rim_image {T : ℂ ≃ₜ ℂ} (hT : T '' sphere (0 : ℂ) 1 = sphere 0 1)
    (h : IsCut (sphere 0 1) J₁ J₂ L p q) {L' : Set ℂ} (hL' : IsArc L' (T p) (T q))
    (hsub : L' ⊆ inside (sphere (0 : ℂ) 1) ∪ {T p, T q}) :
    IsCut (sphere 0 1) (T '' J₁) (T '' J₂) L' (T p) (T q) :=
  ⟨h.isJordanCurve, h.left.image T.continuous.continuousOn T.injective.injOn,
    h.right.image T.continuous.continuousOn T.injective.injOn,
    by rw [← image_union, h.union_eq, hT],
    by rw [← image_inter T.injective, h.inter_eq, image_pair], hL', hsub⟩

/-- The end piece of arc `j` from `e` up to its first meeting at `x` with the simple arc `i`, at
`s`, which starts on the rim arc `J₁`. -/
structure IsHalf (α : Fin a → ℝ → ℂ) (P : Set ((Fin a × ℝ) × Fin a × ℝ)) (J₁ J₂ : Set ℂ)
    (i j : Fin a) (e x s : ℝ) : Prop where
  /-- The arcs form a system. -/
  arcs : IsUnitArcs α P
  /-- The first arc cuts the disc. -/
  cut : IsCut (sphere 0 1) J₁ J₂ (α i '' Icc 0 1) (α i 0) (α i 1)
  /-- The first arc is simple. -/
  injOn_cut : InjOn (α i) (Icc 0 1)
  /-- So is the second. -/
  injOn : InjOn (α j) (Icc 0 1)
  /-- They are different arcs. -/
  ne : j ≠ i
  /-- The piece starts at an end. -/
  isEnd : e = 0 ∨ e = 1
  /-- It stops at an inner parameter. -/
  mem : x ∈ Ioo (0 : ℝ) 1
  /-- It meets the first arc there at an inner parameter. -/
  mem_cut : s ∈ Ioo (0 : ℝ) 1
  /-- The meeting point. -/
  contact : α j x = α i s
  /-- It is the first meeting. -/
  free : ∀ y ∈ uIoo e x, α j y ∉ α i '' Icc 0 1
  /-- The side. -/
  rim : α j e ∈ J₁

namespace IsHalf

variable {i j k : Fin a} {e x s f y s' : ℝ} {Pa Pb : Set ℂ}

/-- The end parameter. -/
theorem end_mem (h : IsHalf α P J₁ J₂ i j e x s) : e ∈ Icc (0 : ℝ) 1 := by
  rcases h.isEnd with rfl | rfl <;> simp

/-- The piece is no point. -/
theorem end_ne (h : IsHalf α P J₁ J₂ i j e x s) : e ≠ x := by
  rcases h.isEnd with rfl | rfl
  exacts [h.mem.1.ne, h.mem.2.ne']

/-- The open piece lies in the first cell. -/
theorem subset_inside (h : IsHalf α P J₁ J₂ i j e x s) :
    α j '' uIoo e x ⊆ inside (J₁ ∪ α i '' Icc 0 1) :=
  h.arcs.end_piece h.cut h.ne h.isEnd (Ioo_subset_Icc_self h.mem) h.end_ne h.injOn h.free h.rim

/-- The piece as an arc, and its inner part. -/
theorem isArc (h : IsHalf α P J₁ J₂ i j e x s) :
    IsArc (α j '' uIcc e x) (α j e) (α i s) ∧
      α j '' uIcc e x \ {α j e, α i s} = α j '' uIoo e x :=
  h.contact ▸ isArc_image_uIcc (h.arcs.continuousOn j) h.injOn h.end_mem
    (Ioo_subset_Icc_self h.mem) h.end_ne

/-- The rim end is neither end of the first arc. -/
theorem rim_ne (h : IsHalf α P J₁ J₂ i j e x s) : α j e ≠ α i 0 ∧ α j e ≠ α i 1 :=
  ⟨fun he => h.ne (h.arcs.eq_of_end h.isEnd (left_mem_Icc.2 zero_le_one) he).1,
    fun he => h.ne (h.arcs.eq_of_end h.isEnd (right_mem_Icc.2 zero_le_one) he).1⟩

/-- The rim end splits its rim arc. -/
theorem exists_split (h : IsHalf α P J₁ J₂ i j e x s) :
    ∃ Pa Pb, IsArc Pa (α i 0) (α j e) ∧ IsArc Pb (α j e) (α i 1) ∧ Pa ∪ Pb = J₁ ∧
      Pa ∩ Pb = {α j e} :=
  h.cut.left.exists_split h.rim h.rim_ne.1 h.rim_ne.2

/-- The piece cuts the first cell. -/
theorem isCut_split (h : IsHalf α P J₁ J₂ i j e x s) (ha : IsArc Pa (α i 0) (α j e))
    (hb : IsArc Pb (α j e) (α i 1)) (hu : Pa ∪ Pb = J₁) (hi : Pa ∩ Pb = {α j e}) :
    IsCut (J₁ ∪ α i '' Icc 0 1) (Pa ∪ α i '' Icc 0 s) (Pb ∪ α i '' Icc s 1) (α j '' uIcc e x)
      (α j e) (α i s) := by
  have h0 : Icc (0 : ℝ) s ⊆ Icc 0 1 := Icc_subset_Icc le_rfl h.mem_cut.2.le
  have h1 : Icc s (1 : ℝ) ⊆ Icc 0 1 := Icc_subset_Icc h.mem_cut.1.le le_rfl
  refine (isCut_of_split h.cut.isJordanCurve_left h.cut.left_inter_arc ha hb hu hi
    (IsArc.of_Icc h.mem_cut.1 ((h.arcs.continuousOn i).mono h0) (h.injOn_cut.mono h0))
    (IsArc.of_Icc h.mem_cut.2 ((h.arcs.continuousOn i).mono h1) (h.injOn_cut.mono h1))
    (by rw [← image_union, Icc_union_Icc_eq_Icc h.mem_cut.1.le h.mem_cut.2.le])
    (by rw [← h.injOn_cut.image_inter h0 h1, Icc_inter_Icc_eq_singleton h.mem_cut.1.le
      h.mem_cut.2.le, image_singleton]) h.isArc.1 fun z hz => ?_).1
  by_cases hz' : z ∈ ({α j e, α i s} : Set ℂ)
  · exact Or.inr hz'
  · exact Or.inl (h.subset_inside (h.isArc.2 ▸ ⟨hz, hz'⟩))

/-- A point of the first arc is on the first side of the cut exactly if it comes before it. -/
theorem mem_split_arc_iff (h : IsHalf α P J₁ J₂ i j e x s) (hu : Pa ∪ Pb = J₁)
    (hs' : s' ∈ Ioo (0 : ℝ) 1) :
    α i s' ∈ Pa ∪ α i '' Icc 0 s ↔ s' ≤ s := by
  constructor
  · rintro (hm | ⟨u, hu', he⟩)
    · have hm' : α i s' ∈ J₁ ∩ α i '' Icc 0 1 :=
        ⟨hu ▸ Or.inl hm, mem_image_of_mem _ (Ioo_subset_Icc_self hs')⟩
      rw [h.cut.left_inter_arc] at hm'
      rcases hm' with he | he
      · exact absurd (h.injOn_cut (Ioo_subset_Icc_self hs') (left_mem_Icc.2 zero_le_one) he)
          hs'.1.ne'
      · exact absurd (h.injOn_cut (Ioo_subset_Icc_self hs') (right_mem_Icc.2 zero_le_one) he)
          hs'.2.ne
    · exact h.injOn_cut ⟨hu'.1, hu'.2.trans h.mem_cut.2.le⟩ (Ioo_subset_Icc_self hs') he ▸ hu'.2
  · exact fun hle => Or.inr (mem_image_of_mem _ ⟨hs'.1.le, hle⟩)

/-- A rim end of another arc is on the first side of the cut exactly if it lies on the first
part of the rim arc. -/
theorem mem_split_rim_iff (h : IsHalf α P J₁ J₂ i j e x s)
    (h' : IsHalf α P J₁ J₂ i k f y s') : α k f ∈ Pa ∪ α i '' Icc 0 s ↔ α k f ∈ Pa := by
  refine ⟨fun hm => hm.resolve_right ?_, Or.inl⟩
  rintro ⟨u, hu, he⟩
  exact h'.ne (h.arcs.eq_of_end h'.isEnd ⟨hu.1, hu.2.trans h.mem_cut.2.le⟩ he.symm).1

/-- A rim end of another piece is not at the split. -/
theorem rim_notMem_cut (h : IsHalf α P J₁ J₂ i j e x s) (h' : IsHalf α P J₁ J₂ i k f y s')
    (hne : (k, f) ≠ (j, e)) : α k f ∉ α j '' uIcc e x := by
  rintro ⟨u, hu, he⟩
  obtain ⟨hk, hf⟩ := h.arcs.eq_of_end h'.isEnd
    (uIcc_subset_Icc h.end_mem (Ioo_subset_Icc_self h.mem) hu) he.symm
  subst hk
  rcases h'.isEnd with rfl | rfl <;> rcases h.isEnd with rfl | rfl
  · exact hne rfl
  · rw [uIcc_of_ge h.mem.2.le] at hu
    exact h.mem.1.not_ge (hf.symm ▸ hu.1)
  · rw [uIcc_of_le h.mem.1.le] at hu
    exact h.mem.2.not_ge (hf.symm ▸ hu.2)
  · exact hne rfl

/-- A meeting point of another piece with the first arc is not on the cut. -/
theorem contact_notMem_cut (h : IsHalf α P J₁ J₂ i j e x s)
    (h' : IsHalf α P J₁ J₂ i k f y s') (hs : s' ≠ s) : α i s' ∉ α j '' uIcc e x := fun hm => by
  by_cases hin : α i s' ∈ ({α j e, α i s} : Set ℂ)
  · rcases hin with he | he
    · exact h.ne (h.arcs.eq_of_end h.isEnd (Ioo_subset_Icc_self h'.mem_cut) he.symm).1
    · exact hs (h.injOn_cut (Ioo_subset_Icc_self h'.mem_cut) (Ioo_subset_Icc_self h.mem_cut) he)
  · obtain ⟨u, hu, he⟩ := h.isArc.2.subset ⟨hm, hin⟩
    exact h.free u hu (he ▸ mem_image_of_mem _ (Ioo_subset_Icc_self h'.mem_cut))

/-- **Pieces that do not cross** reach the first arc on the side of their rim ends. -/
theorem mem_iff_of_disjoint (h : IsHalf α P J₁ J₂ i j e x s)
    (h' : IsHalf α P J₁ J₂ i k f y s') (ha : IsArc Pa (α i 0) (α j e))
    (hb : IsArc Pb (α j e) (α i 1)) (hu : Pa ∪ Pb = J₁) (hi : Pa ∩ Pb = {α j e})
    (hd : Disjoint (α k '' uIcc f y) (α j '' uIcc e x)) :
    α k f ∈ Pa ↔ s' < s := by
  have hK := h.isCut_split ha hb hu hi
  have hs : s' ≠ s := fun he => disjoint_left.1 hd (mem_image_of_mem _ right_mem_uIcc)
    (show α k y ∈ α j '' uIcc e x by
      rw [h'.contact, he, ← h.contact]; exact mem_image_of_mem _ right_mem_uIcc)
  have hsub : α k '' uIcc f y ⊆ inside (J₁ ∪ α i '' Icc 0 1) ∪ {α k f, α i s'} := fun z hz => by
    by_cases hz' : z ∈ ({α k f, α i s'} : Set ℂ)
    · exact Or.inr hz'
    · exact Or.inl (h'.subset_inside (h'.isArc.2 ▸ ⟨hz, hz'⟩))
  have hends : α k f ∈ J₁ ∪ α i '' Icc 0 1 ∧ α i s' ∈ J₁ ∪ α i '' Icc 0 1 :=
    ⟨Or.inl h'.rim, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self h'.mem_cut))⟩
  have key := h.mem_split_arc_iff hu h'.mem_cut
  rcases hK.crosscut_left_or_right h'.isArc.1 hsub hends.1 hends.2 hd with
    ⟨-, hl, hr⟩ | ⟨-, hl, hr⟩
  · exact iff_of_true ((h.mem_split_rim_iff h').1 hl) (lt_of_le_of_ne (key.1 hr) hs)
  · refine iff_of_false (fun hm => ?_) (fun hlt => ?_)
    · have := hK.inter_eq.subset ⟨(h.mem_split_rim_iff h').2 hm, hl⟩
      exact disjoint_left.1 hd (mem_image_of_mem _ left_mem_uIcc)
        (by rcases this with he | he <;> rw [he]
            exacts [mem_image_of_mem _ left_mem_uIcc, h.isArc.1.right_mem])
    · have := hK.inter_eq.subset ⟨key.2 hlt.le, hr⟩
      exact disjoint_left.1 hd h'.isArc.1.right_mem
        (by rcases this with he | he <;> rw [he]
            exacts [mem_image_of_mem _ left_mem_uIcc, h.isArc.1.right_mem])

/-- **Pieces that cross once** reach the first arc on the side away from their rim ends, and
their two parts lie in the two cells of the cut. -/
theorem of_cross (h : IsHalf α P J₁ J₂ i j e x s) (h' : IsHalf α P J₁ J₂ i k f y s')
    (ha : IsArc Pa (α i 0) (α j e)) (hb : IsArc Pb (α j e) (α i 1)) (hu : Pa ∪ Pb = J₁)
    (hi : Pa ∩ Pb = {α j e}) (hkj : k ≠ j) {u w : ℝ} {v₁ v₂ : ℂ} (hu₁ : u ∈ uIoo e x)
    (hw₁ : w ∈ uIoo f y) (heq : α j u = α k w)
    (hv₁ : ∀ᶠ t in 𝓝 (0 : ℝ), α j (u + t) = α j u + t • v₁)
    (hv₂ : ∀ᶠ t in 𝓝 (0 : ℝ), α k (w + t) = α k w + t • v₂) (hd : (v₂ * conj v₁).im ≠ 0)
    (honly : ∀ t ∈ uIcc f y, α k t ∈ α j '' uIcc e x → t = w) :
    (α k f ∈ Pa ∧ s < s' ∧
      α k '' uIoo f w ⊆ inside (Pa ∪ α i '' Icc 0 s ∪ α j '' uIcc e x) ∧
      α k '' uIoo w y ⊆ inside (Pb ∪ α i '' Icc s 1 ∪ α j '' uIcc e x)) ∨
    (α k f ∉ Pa ∧ s' < s ∧
      α k '' uIoo f w ⊆ inside (Pb ∪ α i '' Icc s 1 ∪ α j '' uIcc e x) ∧
      α k '' uIoo w y ⊆ inside (Pa ∪ α i '' Icc 0 s ∪ α j '' uIcc e x)) := by
  have hK := h.isCut_split ha hb hu hi
  have hw₀ : w ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc h'.end_mem (Ioo_subset_Icc_self h'.mem)
    (uIoo_subset_uIcc_self hw₁)
  have hs : s' ≠ s := fun he => by
    have := honly y right_mem_uIcc (by
      rw [h'.contact, he, ← h.contact]; exact mem_image_of_mem _ right_mem_uIcc)
    subst this
    rcases le_total f y with hle | hle
    · rw [uIoo_of_le hle] at hw₁; exact lt_irrefl _ hw₁.2
    · rw [uIoo_of_ge hle] at hw₁; exact lt_irrefl _ hw₁.1
  have hfw : f ≠ w := fun he => by
    subst he
    rcases le_total f y with hle | hle
    · rw [uIoo_of_le hle] at hw₁; exact lt_irrefl _ hw₁.1
    · rw [uIoo_of_ge hle] at hw₁; exact lt_irrefl _ hw₁.2
  have hwy : w ≠ y := fun he => by
    subst he
    rcases le_total f w with hle | hle
    · rw [uIoo_of_le hle] at hw₁; exact lt_irrefl _ hw₁.2
    · rw [uIoo_of_ge hle] at hw₁; exact lt_irrefl _ hw₁.1
  have hsub₁ : uIoo f w ⊆ uIoo f y := by
    intro t ht
    rcases le_total f y with hle | hle
    · rw [uIoo_of_le hle] at hw₁ ⊢
      rw [uIoo_of_lt hw₁.1] at ht
      exact ⟨ht.1, ht.2.trans hw₁.2⟩
    · rw [uIoo_of_ge hle] at hw₁ ⊢
      rw [uIoo_of_gt hw₁.2] at ht
      exact ⟨hw₁.1.trans ht.1, ht.2⟩
  have hsub₂ : uIoo w y ⊆ uIoo f y := by
    intro t ht
    rcases le_total f y with hle | hle
    · rw [uIoo_of_le hle] at hw₁ ⊢
      rw [uIoo_of_lt hw₁.2] at ht
      exact ⟨hw₁.1.trans ht.1, ht.2⟩
    · rw [uIoo_of_ge hle] at hw₁ ⊢
      rw [uIoo_of_gt hw₁.1] at ht
      exact ⟨ht.1, ht.2.trans hw₁.2⟩
  have hne₁ : ∀ t ∈ uIoo f w, t ≠ w := by
    rintro t ht rfl
    rcases le_total f t with hle | hle
    · rw [uIoo_of_le hle] at ht; exact lt_irrefl _ ht.2
    · rw [uIoo_of_ge hle] at ht; exact lt_irrefl _ ht.1
  have hne₂ : ∀ t ∈ uIoo w y, t ≠ w := by
    rintro t ht rfl
    rcases le_total t y with hle | hle
    · rw [uIoo_of_le hle] at ht; exact lt_irrefl _ ht.1
    · rw [uIoo_of_ge hle] at ht; exact lt_irrefl _ ht.2
  have hcont : ∀ {S : Set ℝ}, S ⊆ uIoo f y → ContinuousOn (α k) S := fun hS =>
    (h.arcs.continuousOn k).mono (hS.trans (uIoo_subset_uIcc_self.trans
      (uIcc_subset_Icc h'.end_mem (Ioo_subset_Icc_self h'.mem))))
  have hz : α j u ∈ inside (J₁ ∪ α i '' Icc 0 1) := h.subset_inside (mem_image_of_mem _ hu₁)
  have hline : ∀ᶠ z in 𝓝 (α j u), z ∈ α j '' uIcc e x →
      chordSide (α j u) (α j u + v₁) z = 0 := by
    filter_upwards [h.arcs.eventually_on_line h.injOn (uIcc_subset_Icc h.end_mem
      (Ioo_subset_Icc_self h.mem) (uIoo_subset_uIcc_self hu₁)) rfl hv₁] with z hz hm
    exact hz (image_mono (uIcc_subset_Icc h.end_mem (Ioo_subset_Icc_self h.mem)) hm)
  have hoff₂ : ∀ t ∈ uIoo w y, α k t ∉ α j '' uIcc e x := fun t ht hm =>
    hne₂ t ht (honly t (uIoo_subset_uIcc_self (hsub₂ ht)) hm)
  have hin₂ : α k '' uIoo w y ⊆ inside (J₁ ∪ α i '' Icc 0 1) :=
    (image_mono hsub₂).trans h'.subset_inside
  have hwmem : w ∈ uIoo f y := hw₁
  -- the piece at the rim end is in one cell, the other piece in the other
  have harc := isArc_image_uIcc (h.arcs.continuousOn k) h'.injOn h'.end_mem hw₀ hfw
  have harc₂ := isArc_image_uIcc (h.arcs.continuousOn k) h'.injOn hw₀
    (Ioo_subset_Icc_self h'.mem) hwy
  have hrim : α k f ∈ (J₁ ∪ α i '' Icc 0 1) ∪ α j '' uIcc e x := Or.inl (Or.inl h'.rim)
  have hcon : α k y ∈ (J₁ ∪ α i '' Icc 0 1) ∪ α j '' uIcc e x :=
    Or.inl (Or.inr (h'.contact ▸ mem_image_of_mem _ (Ioo_subset_Icc_self h'.mem_cut)))
  have hrimN := h.rim_notMem_cut h' (fun he => hkj (congrArg Prod.fst he))
  have hconN := h.contact_notMem_cut h' hs
  have key := h.mem_split_arc_iff hu h'.mem_cut
  have both : ∀ {z : ℂ}, z ∈ Pa ∪ α i '' Icc 0 s → z ∈ Pb ∪ α i '' Icc s 1 →
      z ∈ α j '' uIcc e x := fun {z} h₁ h₂ => by
    rcases hK.inter_eq.subset ⟨h₁, h₂⟩ with he | he <;> rw [he]
    exacts [mem_image_of_mem _ left_mem_uIcc, h.isArc.1.right_mem]
  rcases subset_inside_or hK (isPreconnected_Ioo.image _ (hcont hsub₁))
    ((image_mono hsub₁).trans h'.subset_inside)
    (disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩ hm
      exact hne₁ t ht (honly t (uIoo_subset_uIcc_self (hsub₁ ht)) hm))) with h₁ | h₁
  · have h₂ := crossing_sides hK heq.symm (heq ▸ hz) (heq ▸ mem_image_of_mem (α j)
      (uIoo_subset_uIcc_self hu₁)) hline hd hv₂ hwmem (hcont hsub₂) hin₂ hoff₂ h₁
    have hl := mem_of_subset_inside hK harc.1.symm
      (by rw [pair_comm, harc.2]; exact h₁) hrim
    have hr := mem_of_subset_inside hK.symm harc₂.1 (by rw [harc₂.2]; exact h₂) hcon
    refine Or.inl ⟨(h.mem_split_rim_iff h').1 (hl.resolve_right hrimN), ?_, h₁, h₂⟩
    refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hs.symm
    exact hconN (both (key.2 hlt.le) (h'.contact ▸ hr.resolve_right (h'.contact.symm ▸ hconN)))
  · have h₂ := crossing_sides hK.symm heq.symm (heq ▸ hz) (heq ▸ mem_image_of_mem (α j)
      (uIoo_subset_uIcc_self hu₁)) hline hd hv₂ hwmem (hcont hsub₂) hin₂ hoff₂ h₁
    have hl := mem_of_subset_inside hK.symm harc.1.symm
      (by rw [pair_comm, harc.2]; exact h₁) hrim
    have hr := mem_of_subset_inside hK harc₂.1 (by rw [harc₂.2]; exact h₂) hcon
    refine Or.inr ⟨fun hm => hrimN (both ((h.mem_split_rim_iff h').2 hm)
      (hl.resolve_right hrimN)), lt_of_le_of_ne ?_ hs, h₁, h₂⟩
    exact key.1 (h'.contact ▸ hr.resolve_right (h'.contact.symm ▸ hconN))

end IsHalf

end FloerLinks.MovePlacement

end
