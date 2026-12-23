/-
Three arcs of a disc that cross pairwise once.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MatchingSplit

/-!
# Matching three arcs that cross pairwise once

The last two of three such arcs cross on the side of the first on which their ends on the circle
come in the order opposite to that of their meetings with it.  So the order along the first arc
and the ends determine the system up to a homeomorphism.

## Main results

* `FloerLinks.MovePlacement.IsHalf.mem_uIoo_iff`: where the last two arcs cross.
* `FloerLinks.MovePlacement.exists_homeomorph_triangle`: the matching.
-/

open Set Metric Filter Topology Jordan FoamCat ComplexConjugate

noncomputable section

namespace FloerLinks.MovePlacement

variable {α β : Fin 3 → ℝ → ℂ} {J₁ J₂ : Set ℂ} {x₀ x₁ y₀ y₂ z₁ z₂ : ℝ}
  {P Q : Set ((Fin 3 × ℝ) × Fin 3 × ℝ)}

/-- The pairs of three arcs that cross pairwise once. -/
def trianglePairs (x₀ x₁ y₀ y₂ z₁ z₂ : ℝ) : Set ((Fin 3 × ℝ) × Fin 3 × ℝ) :=
  {((0, x₀), 1, x₁), ((0, y₀), 2, y₂), ((1, z₁), 2, z₂)}

/-- The three arcs are simple. -/
theorem IsUnitArcs.injOn_triangle (h : IsUnitArcs α P)
    (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂) (i : Fin 3) : InjOn (α i) (Icc 0 1) :=
  h.injOn fun p hp => by
    subst hP
    rcases hp with rfl | rfl | rfl <;> intro hi <;> subst hi <;> simp

/-- Where the first two arcs meet. -/
theorem IsUnitArcs.eq_meet₀₁ (h : IsUnitArcs α P) (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (he : α 0 u = α 1 v) :
    u = x₀ ∧ v = x₁ := by
  rcases h.meet 0 1 u hu v hv he (by simp) with hp | hp <;> simp [hP, trianglePairs] at hp
  exact hp

/-- Where the first and the last arc meet. -/
theorem IsUnitArcs.eq_meet₀₂ (h : IsUnitArcs α P) (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (he : α 0 u = α 2 v) :
    u = y₀ ∧ v = y₂ := by
  rcases h.meet 0 2 u hu v hv he (by simp) with hp | hp <;> simp [hP, trianglePairs] at hp
  exact hp

/-- Where the last two arcs meet. -/
theorem IsUnitArcs.eq_meet₁₂ (h : IsUnitArcs α P) (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂)
    {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (he : α 1 u = α 2 v) :
    u = z₁ ∧ v = z₂ := by
  rcases h.meet 1 2 u hu v hv he (by simp) with hp | hp <;> simp [hP, trianglePairs] at hp
  exact hp

/-- The parameters at the three crossings are inner ones, and distinct if the first arc meets the
others in different points. -/
theorem IsUnitArcs.triangle_mem (h : IsUnitArcs α P)
    (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂) (hxy : x₀ ≠ y₀) :
    (x₀ ∈ Ioo (0 : ℝ) 1 ∧ x₁ ∈ Ioo (0 : ℝ) 1 ∧ α 0 x₀ = α 1 x₁) ∧
    (y₀ ∈ Ioo (0 : ℝ) 1 ∧ y₂ ∈ Ioo (0 : ℝ) 1 ∧ α 0 y₀ = α 2 y₂) ∧
    (z₁ ∈ Ioo (0 : ℝ) 1 ∧ z₂ ∈ Ioo (0 : ℝ) 1 ∧ α 1 z₁ = α 2 z₂) ∧ x₁ ≠ z₁ ∧ y₂ ≠ z₂ := by
  obtain ⟨a₀, a₁, -, ea⟩ := h.mem ((0, x₀), 1, x₁) (by simp [hP, trianglePairs])
  obtain ⟨b₀, b₂, -, eb⟩ := h.mem ((0, y₀), 2, y₂) (by simp [hP, trianglePairs])
  obtain ⟨c₁, c₂, -, ec⟩ := h.mem ((1, z₁), 2, z₂) (by simp [hP, trianglePairs])
  dsimp only at a₀ a₁ ea b₀ b₂ eb c₁ c₂ ec
  refine ⟨⟨a₀, a₁, ea⟩, ⟨b₀, b₂, eb⟩, ⟨c₁, c₂, ec⟩, fun he => hxy ?_, fun he => hxy ?_⟩
  · subst he
    exact (h.eq_meet₀₂ hP (Ioo_subset_Icc_self a₀) (Ioo_subset_Icc_self c₂) (ea.trans ec)).1
  · subst he
    exact (h.eq_meet₀₁ hP (Ioo_subset_Icc_self b₀) (Ioo_subset_Icc_self c₁)
      (eb.trans ec.symm)).1.symm

namespace IsHalf

variable {a : ℕ} {α : Fin a → ℝ → ℂ} {P : Set ((Fin a × ℝ) × Fin a × ℝ)} {i j : Fin a}
  {e x s : ℝ}

/-- An arc that crosses the first one once leaves the piece into the other cell. -/
theorem opposite (h : IsHalf α P J₁ J₂ i j e x s) {v w : ℂ}
    (hv : ∀ᶠ u in 𝓝 (0 : ℝ), α i (s + u) = α i s + u • v)
    (hw : ∀ᶠ u in 𝓝 (0 : ℝ), α j (x + u) = α j x + u • w) (hd : (w * conj v).im ≠ 0)
    (honly : ∀ y ∈ Icc (0 : ℝ) 1, α j y ∈ α i '' Icc 0 1 → y = x) :
    IsHalf α P J₂ J₁ i j (1 - e) x s := by
  have he : 1 - e = 0 ∨ 1 - e = 1 := by rcases h.isEnd with rfl | rfl <;> simp
  have he' : 1 - e ∈ Icc (0 : ℝ) 1 := by rcases he with he | he <;> simp [he]
  have hsub : uIoo x (1 - e) ⊆ Icc (0 : ℝ) 1 :=
    uIoo_subset_uIcc_self.trans (uIcc_subset_Icc (Ioo_subset_Icc_self h.mem) he')
  have hne : ∀ y ∈ uIoo x (1 - e), y ≠ x := by
    rintro y hy rfl
    rcases le_total y (1 - e) with hle | hle
    · rw [uIoo_of_le hle] at hy; exact lt_irrefl _ hy.1
    · rw [uIoo_of_ge hle] at hy; exact lt_irrefl _ hy.2
  have hx : x ∈ uIoo e (1 - e) := by
    rcases h.isEnd with rfl | rfl
    · rw [sub_zero, uIoo_of_lt one_pos]; exact h.mem
    · rw [sub_self, uIoo_of_gt one_pos]; exact h.mem
  have hfree : ∀ y ∈ uIoo x (1 - e), α j y ∉ α i '' Icc 0 1 := fun y hy hm =>
    hne y hy (honly y (hsub hy) hm)
  have hin : α j '' uIoo x (1 - e) ⊆ inside (sphere (0 : ℂ) 1) :=
    h.arcs.image_Ioo_subset j (le_min h.mem.1.le he'.1) (max_le h.mem.2.le he'.2)
  have key := crossing_sides h.cut (z := α i s) (v := v) (f := e) h.contact
    (by rw [inside_sphere one_pos, mem_ball_zero_iff]; exact h.arcs.norm_lt i s h.mem_cut)
    (mem_image_of_mem _ (Ioo_subset_Icc_self h.mem_cut))
    (h.arcs.eventually_on_line h.injOn_cut (Ioo_subset_Icc_self h.mem_cut) rfl hv) hd hw hx
    ((h.arcs.continuousOn j).mono hsub) hin hfree h.subset_inside
  have hne' : 1 - e ≠ x := by
    rcases he with he | he <;> rw [he]
    exacts [h.mem.1.ne, h.mem.2.ne']
  exact ⟨h.arcs, h.cut.symm, h.injOn_cut, h.injOn, h.ne, he, h.mem, h.mem_cut, h.contact,
    fun y hy => hfree y (uIoo_comm x _ ▸ hy), h.arcs.end_mem h.cut.symm h.ne he
      (Ioo_subset_Icc_self h.mem) hne' h.injOn (fun y hy => hfree y (uIoo_comm x _ ▸ hy))
      (uIoo_comm x _ ▸ key)⟩

end IsHalf

/-- Parameters on one side of a cut parameter between it and a given end come in one order. -/
theorem lt_iff_of_mem_uIoo {f y y' z z' : ℝ} (hf : f = 0 ∨ f = 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hy' : y' ∈ Ioo (0 : ℝ) 1) (hz : z ∈ uIoo f y) (hz' : z' ∈ uIoo f y') : z < y ↔ z' < y' := by
  rcases hf with rfl | rfl
  · rw [uIoo_of_lt hy.1] at hz
    rw [uIoo_of_lt hy'.1] at hz'
    exact iff_of_true hz.2 hz'.2
  · rw [uIoo_of_gt hy.2] at hz
    rw [uIoo_of_gt hy'.2] at hz'
    exact iff_of_false hz.1.not_gt hz'.1.not_gt

/-- **Where the last two arcs cross.**  With halves of both on one side of the first, they cross
there exactly if their rim ends come in the order opposite to that of the meetings. -/
theorem IsHalf.mem_uIoo_iff {e f : ℝ} (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂) (hxy : x₀ ≠ y₀)
    (hB : IsHalf α P J₁ J₂ 0 1 e x₁ x₀) (hC : IsHalf α P J₁ J₂ 0 2 f y₂ y₀) {Pa Pb : Set ℂ}
    (ha : IsArc Pa (α 0 0) (α 1 e)) (hb : IsArc Pb (α 1 e) (α 0 1)) (hu : Pa ∪ Pb = J₁)
    (hi : Pa ∩ Pb = {α 1 e}) :
    (z₁ ∈ uIoo e x₁ ↔ (α 2 f ∈ Pa ↔ x₀ < y₀)) ∧ (z₁ ∈ uIoo e x₁ → z₂ ∈ uIoo f y₂) := by
  have h := hB.arcs
  obtain ⟨⟨hx₀, hx₁, ex⟩, ⟨hy₀, hy₂, ey⟩, ⟨hz₁, hz₂, ez⟩, hxz, hyz⟩ := h.triangle_mem hP hxy
  obtain ⟨v₂, w₂, hvw₂, hd₂⟩ := h.cross ((0, y₀), 2, y₂) (by simp [hP, trianglePairs])
  have hC' := hC.opposite (hvw₂.mono fun u hu => hu.1) (hvw₂.mono fun u hu => hu.2) hd₂
    fun y hy ⟨u, hu, he⟩ => (h.eq_meet₀₂ hP hu hy he).2
  have hsplit : ∀ t ∈ Ioo (0 : ℝ) 1, t ≠ y₂ → t ∈ uIoo f y₂ ∨ t ∈ uIoo (1 - f) y₂ := by
    intro t ht hne
    rcases hC.isEnd with rfl | rfl
    · rw [uIoo_of_lt hC.mem.1, sub_zero, uIoo_of_gt hC.mem.2]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [Or.inl ⟨ht.1, hlt⟩, Or.inr ⟨hgt, ht.2⟩]
    · rw [uIoo_of_gt hC.mem.2, sub_self, uIoo_of_lt hC.mem.1]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      exacts [Or.inr ⟨ht.1, hlt⟩, Or.inl ⟨hgt, ht.2⟩]
  have himp : z₁ ∈ uIoo e x₁ → z₂ ∈ uIoo f y₂ := fun hz => by
    refine (hsplit z₂ hz₂ hyz.symm).resolve_right fun hz' => ?_
    exact disjoint_left.1 hB.cut.disjoint_inside (hB.subset_inside (mem_image_of_mem _ hz))
      (ez ▸ hC'.subset_inside (mem_image_of_mem _ hz'))
  have honly : ∀ t ∈ uIcc f y₂, α 2 t ∈ α 1 '' uIcc e x₁ → t = z₂ := fun t ht ⟨u, hu, he⟩ =>
    (h.eq_meet₁₂ hP (uIcc_subset_Icc hB.end_mem (Ioo_subset_Icc_self hx₁) hu)
      (uIcc_subset_Icc hC.end_mem (Ioo_subset_Icc_self hy₂) ht) he).2
  refine ⟨?_, himp⟩
  constructor
  · intro hz
    obtain ⟨v, w, hvw, hd⟩ := h.cross ((1, z₁), 2, z₂) (by simp [hP, trianglePairs])
    rcases hB.of_cross hC ha hb hu hi (by decide) hz (himp hz) ez (hvw.mono fun u hu => hu.1)
      (hvw.mono fun u hu => hu.2) hd honly with ⟨hm, hlt, -⟩ | ⟨hm, hlt, -⟩
    exacts [iff_of_true hm hlt, iff_of_false hm hlt.not_gt]
  · intro hiff
    by_contra hz
    have hd : Disjoint (α 2 '' uIcc f y₂) (α 1 '' uIcc e x₁) := disjoint_left.2 (by
      rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
      refine hz ?_
      have hu' := (h.eq_meet₁₂ hP (uIcc_subset_Icc hB.end_mem (Ioo_subset_Icc_self hx₁) hu)
        (uIcc_subset_Icc hC.end_mem (Ioo_subset_Icc_self hy₂) ht) he).1
      subst hu'
      have hne : u ≠ e := fun he' => by
        rcases hB.isEnd with rfl | rfl
        exacts [hz₁.1.ne' he', hz₁.2.ne he']
      rcases hB.isEnd with rfl | rfl
      · rw [uIcc_of_le hx₁.1.le] at hu
        rw [uIoo_of_lt hx₁.1]
        exact ⟨hz₁.1, lt_of_le_of_ne hu.2 hxz.symm⟩
      · rw [uIcc_of_ge hx₁.2.le] at hu
        rw [uIoo_of_gt hx₁.2]
        exact ⟨lt_of_le_of_ne hu.1 hxz, hz₁.2⟩)
    have := hB.mem_iff_of_disjoint hC ha hb hu hi hd
    rw [this] at hiff
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hlt.not_gt (hiff.2 hlt)
    · exact hgt.not_gt (hiff.1 hgt)

/-- The two halves of one system on the side where they cross, in the form used for the maps. -/
theorem IsHalf.triangle_cells {e f : ℝ} (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂)
    (hxy : x₀ ≠ y₀)
    (hB : IsHalf α P J₁ J₂ 0 1 e x₁ x₀) (hC : IsHalf α P J₁ J₂ 0 2 f y₂ y₀) {Pa Pb : Set ℂ}
    (ha : IsArc Pa (α 0 0) (α 1 e)) (hb : IsArc Pb (α 1 e) (α 0 1)) (hu : Pa ∪ Pb = J₁)
    (hi : Pa ∩ Pb = {α 1 e}) (hz : z₁ ∈ uIoo e x₁) :
    (α 2 f ∈ Pa → α 2 '' uIoo f z₂ ⊆ inside (Pa ∪ α 0 '' Icc 0 x₀ ∪ α 1 '' uIcc e x₁) ∧
      α 2 '' uIoo z₂ y₂ ⊆ inside (Pb ∪ α 0 '' Icc x₀ 1 ∪ α 1 '' uIcc e x₁) ∧ x₀ < y₀) ∧
    (α 2 f ∉ Pa → α 2 '' uIoo f z₂ ⊆ inside (Pb ∪ α 0 '' Icc x₀ 1 ∪ α 1 '' uIcc e x₁) ∧
      α 2 '' uIoo z₂ y₂ ⊆ inside (Pa ∪ α 0 '' Icc 0 x₀ ∪ α 1 '' uIcc e x₁) ∧ y₀ < x₀) := by
  obtain ⟨-, -, ⟨hz₁, hz₂, ez⟩, -⟩ := hB.arcs.triangle_mem hP hxy
  obtain ⟨v, w, hvw, hd⟩ := hB.arcs.cross ((1, z₁), 2, z₂) (by simp [hP, trianglePairs])
  have honly : ∀ t ∈ uIcc f y₂, α 2 t ∈ α 1 '' uIcc e x₁ → t = z₂ := fun t ht ⟨u, hu, he⟩ =>
    (hB.arcs.eq_meet₁₂ hP (uIcc_subset_Icc hB.end_mem (Ioo_subset_Icc_self hB.mem) hu)
      (uIcc_subset_Icc hC.end_mem (Ioo_subset_Icc_self hC.mem) ht) he).2
  rcases hB.of_cross hC ha hb hu hi (by decide) hz
    ((hB.mem_uIoo_iff hP hxy hC ha hb hu hi).2 hz) ez (hvw.mono fun u hu => hu.1)
    (hvw.mono fun u hu => hu.2) hd honly with ⟨hm, hlt, h₁, h₂⟩ | ⟨hm, hlt, h₁, h₂⟩
  · exact ⟨fun _ => ⟨h₁, h₂, hlt⟩, fun hn => absurd hm hn⟩
  · exact ⟨fun hn => absurd hn hm, fun _ => ⟨h₁, h₂, hlt⟩⟩

/-- The map of the disc for two triangles with the same ends and the same order along the first
arc. -/
theorem exists_cellMap_triangle {x₀' x₁' y₀' y₂' z₁' z₂' : ℝ} (h : IsUnitArcs α P)
    (hP : P = trianglePairs x₀ x₁ y₀ y₂ z₁ z₂) (h' : IsUnitArcs β Q)
    (hQ : Q = trianglePairs x₀' x₁' y₀' y₂' z₁' z₂') (hxy : x₀ ≠ y₀) (hxy' : x₀' ≠ y₀')
    (hord : x₀ < y₀ ↔ x₀' < y₀') {T : ℂ ≃ₜ ℂ} (hT : T '' closedBall 0 1 = closedBall 0 1)
    (hends : ∀ i, T (α i 0) = β i 0 ∧ T (α i 1) = β i 1) :
    ∃ (π : Fin 3 → ℝ → ℝ) (F H : ℂ → ℂ), (∀ i, ContinuousOn (π i) (Icc 0 1) ∧
        StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧ π i 1 = 1) ∧
      EqOn F T (sphere 0 1) ∧ (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, F (α i u) = β i (π i u)) ∧
      ContinuousOn H (cell (sphere (0 : ℂ) 1)) ∧ InjOn H (cell (sphere (0 : ℂ) 1)) ∧
      H '' cell (sphere (0 : ℂ) 1) = cell (sphere (0 : ℂ) 1) ∧
      EqOn H F (sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1) := by
  have hinj := h.injOn_triangle hP
  have hinj' := h'.injOn_triangle hQ
  obtain ⟨⟨hx₀, hx₁, ex⟩, ⟨hy₀, hy₂, ey⟩, ⟨hz₁, hz₂, ez⟩, hxz, hyz⟩ := h.triangle_mem hP hxy
  obtain ⟨⟨hx₀', hx₁', ex'⟩, ⟨hy₀', hy₂', ey'⟩, ⟨hz₁', hz₂', ez'⟩, hxz', hyz'⟩ :=
    h'.triangle_mem hQ hxy'
  have hTs := image_sphere_of_image_closedBall hT
  have hTend : ∀ i {u : ℝ}, u = 0 ∨ u = 1 → T (α i u) = β i u := fun i u hu => by
    rcases hu with rfl | rfl
    exacts [(hends i).1, (hends i).2]
  -- the half of the second arc on which the crossing with the third lies
  obtain ⟨e, he, hze⟩ : ∃ e : ℝ, (e = 0 ∨ e = 1) ∧ z₁ ∈ uIoo e x₁ := by
    rcases lt_or_gt_of_ne hxz with hlt | hgt
    · exact ⟨1, Or.inr rfl, by rw [uIoo_of_gt hx₁.2]; exact ⟨hlt, hz₁.2⟩⟩
    · exact ⟨0, Or.inl rfl, by rw [uIoo_of_lt hx₁.1]; exact ⟨hz₁.1, hgt⟩⟩
  obtain ⟨J₁, J₂, hc, hJ⟩ : ∃ J₁ J₂, IsCut (sphere 0 1) J₁ J₂ (α 0 '' Icc 0 1) (α 0 0) (α 0 1) ∧
      α 1 e ∈ J₁ := by
    have hc := h.isCut (hinj 0)
    have hn : ‖α 1 e‖ = 1 := by
      rcases he with rfl | rfl
      exacts [(h.norm_ends 1).1, (h.norm_ends 1).2]
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 hn : α 1 e ∈ _ ∪ _) with hm | hm
    exacts [⟨_, _, hc, hm⟩, ⟨_, _, hc.symm, hm⟩]
  have hc' : IsCut (sphere 0 1) (T '' J₁) (T '' J₂) (β 0 '' Icc 0 1) (β 0 0) (β 0 1) := by
    have h0 := h'.isCut (hinj' 0)
    have hr := isCut_rim_image hTs hc (L' := β 0 '' Icc 0 1)
      (by rw [(hends 0).1, (hends 0).2]; exact h0.arc)
      (by rw [(hends 0).1, (hends 0).2]; exact h0.subset)
    rwa [(hends 0).1, (hends 0).2] at hr
  have hfreeB : ∀ y ∈ uIoo e x₁, α 1 y ∉ α 0 '' Icc 0 1 := fun y hy ⟨u, hu, hue⟩ => by
    have hm : y ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc (by rcases he with rfl | rfl <;> simp)
      (Ioo_subset_Icc_self hx₁) (uIoo_subset_uIcc_self hy)
    have := (h.eq_meet₀₁ hP hu hm hue).2
    subst this
    rcases he with rfl | rfl
    · rw [uIoo_of_lt hx₁.1] at hy; exact lt_irrefl _ hy.2
    · rw [uIoo_of_gt hx₁.2] at hy; exact lt_irrefl _ hy.1
  have hB : IsHalf α P J₁ J₂ 0 1 e x₁ x₀ :=
    ⟨h, hc, hinj 0, hinj 1, by decide, he, hx₁, hx₀, ex.symm, hfreeB, hJ⟩
  -- the half of the third arc on that side
  obtain ⟨v₂, w₂, hvw₂, hd₂⟩ := h.cross ((0, y₀), 2, y₂) (by simp [hP, trianglePairs])
  obtain ⟨f, hC⟩ : ∃ f, IsHalf α P J₁ J₂ 0 2 f y₂ y₀ := by
    have hfree : ∀ y ∈ uIoo (0 : ℝ) y₂, α 2 y ∉ α 0 '' Icc 0 1 := fun y hy ⟨u, hu, hue⟩ => by
      rw [uIoo_of_lt hy₂.1] at hy
      exact hy.2.ne (h.eq_meet₀₂ hP hu ⟨hy.1.le, hy.2.le.trans hy₂.2.le⟩ hue).2
    rcases (hc.union_eq.symm ▸ mem_sphere_zero_iff_norm.2 (h.norm_ends 2).1 :
      α 2 0 ∈ J₁ ∪ J₂) with hm | hm
    · exact ⟨0, h, hc, hinj 0, hinj 2, by decide, Or.inl rfl, hy₂, hy₀, ey.symm, hfree, hm⟩
    · exact ⟨1 - 0, (IsHalf.opposite
        (⟨h, hc.symm, hinj 0, hinj 2, by decide, Or.inl rfl, hy₂, hy₀, ey.symm, hfree, hm⟩ :
          IsHalf α P J₂ J₁ 0 2 0 y₂ y₀)
        (hvw₂.mono fun u hu => hu.1) (hvw₂.mono fun u hu => hu.2) hd₂
        fun y hy ⟨u, hu, hue⟩ => (h.eq_meet₀₂ hP hu hy hue).2)⟩
  have hB' : IsHalf β Q (T '' J₁) (T '' J₂) 0 1 e x₁' x₀' := by
    refine ⟨h', hc', hinj' 0, hinj' 1, by decide, he, hx₁', hx₀', ex'.symm,
      fun y hy ⟨u, hu, hue⟩ => ?_, hTend 1 he ▸ mem_image_of_mem T hJ⟩
    have hm : y ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hB.end_mem (Ioo_subset_Icc_self hx₁')
      (uIoo_subset_uIcc_self hy)
    have := (h'.eq_meet₀₁ hQ hu hm hue).2
    subst this
    rcases he with rfl | rfl
    · rw [uIoo_of_lt hx₁'.1] at hy; exact lt_irrefl _ hy.2
    · rw [uIoo_of_gt hx₁'.2] at hy; exact lt_irrefl _ hy.1
  have hC' : IsHalf β Q (T '' J₁) (T '' J₂) 0 2 f y₂' y₀' := by
    refine ⟨h', hc', hinj' 0, hinj' 2, by decide, hC.isEnd, hy₂', hy₀', ey'.symm,
      fun y hy ⟨u, hu, hue⟩ => ?_, hTend 2 hC.isEnd ▸ mem_image_of_mem T hC.rim⟩
    have hm : y ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hC.end_mem (Ioo_subset_Icc_self hy₂')
      (uIoo_subset_uIcc_self hy)
    have := (h'.eq_meet₀₂ hQ hu hm hue).2
    subst this
    rcases hC.isEnd with rfl | rfl
    · rw [uIoo_of_lt hy₂'.1] at hy; exact lt_irrefl _ hy.2
    · rw [uIoo_of_gt hy₂'.2] at hy; exact lt_irrefl _ hy.1
  obtain ⟨Pa, Pb, ha, hb, hu, hi⟩ := hB.exists_split
  have ha' : IsArc (T '' Pa) (β 0 0) (β 1 e) := by
    rw [← (hends 0).1, ← hTend 1 he]
    exact ha.image T.continuous.continuousOn T.injective.injOn
  have hb' : IsArc (T '' Pb) (β 1 e) (β 0 1) := by
    rw [← (hends 0).2, ← hTend 1 he]
    exact hb.image T.continuous.continuousOn T.injective.injOn
  have hu' : T '' Pa ∪ T '' Pb = T '' J₁ := by rw [← image_union, hu]
  have hi' : T '' Pa ∩ T '' Pb = {β 1 e} := by
    rw [← image_inter T.injective, hi, image_singleton, hTend 1 he]
  have hmemT : β 2 f ∈ T '' Pa ↔ α 2 f ∈ Pa := by
    rw [← hTend 2 hC.isEnd, T.injective.mem_set_image]
  -- the crossing is on that side in both systems
  have hze' : z₁' ∈ uIoo e x₁' := by
    rw [(hB'.mem_uIoo_iff hQ hxy' hC' ha' hb' hu' hi').1, hmemT, ← hord,
      ← (hB.mem_uIoo_iff hP hxy hC ha hb hu hi).1]
    exact hze
  have hzf := (hB.mem_uIoo_iff hP hxy hC ha hb hu hi).2 hze
  have hzf' := (hB'.mem_uIoo_iff hQ hxy' hC' ha' hb' hu' hi').2 hze'
  have hox : z₁ < x₁ ↔ z₁' < x₁' := lt_iff_of_mem_uIoo he hx₁ hx₁' hze hze'
  have hoy : z₂ < y₂ ↔ z₂' < y₂' := lt_iff_of_mem_uIoo hC.isEnd hy₂ hy₂' hzf hzf'
  have reparam : ∀ {x y x' y' : ℝ}, x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
      x' ∈ Ioo (0 : ℝ) 1 → y' ∈ Ioo (0 : ℝ) 1 → x ≠ y → x' ≠ y' → (x < y ↔ x' < y') →
      ∃ φ : ℝ → ℝ, (ContinuousOn φ (Icc 0 1) ∧ StrictMonoOn φ (Icc 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1) ∧
        φ x = x' ∧ φ y = y' := by
    intro x y x' y' hx hy hx' hy' hne hne' hiff
    obtain ⟨φ, hφ, hv⟩ := exists_reparam (p := fun b : Bool => bif b then x else y)
      (q := fun b : Bool => bif b then x' else y') (by rintro (_ | _); exacts [hy, hx])
      (by rintro (_ | _); exacts [hy', hx'])
      (by
        rintro (_ | _) (_ | _) <;>
          simp only [cond_true, cond_false, lt_self_iff_false, IsEmpty.forall_iff]
        · exact fun hlt => lt_of_le_of_ne (not_lt.1 fun hlt' => hlt.not_gt (hiff.2 hlt')) hne'.symm
        · exact hiff.1)
      (by
        rintro (_ | _) (_ | _) <;> simp only [cond_true, cond_false, implies_true]
        · exact fun he => absurd he.symm hne
        · exact fun he => absurd he hne)
    exact ⟨φ, hφ, hv true, hv false⟩
  obtain ⟨π₀, hπ₀, ea₀, eb₀⟩ := reparam hx₀ hy₀ hx₀' hy₀' hxy hxy' hord
  obtain ⟨π₁, hπ₁, ec₁, ea₁⟩ := reparam hz₁ hx₁ hz₁' hx₁' hxz.symm hxz'.symm hox
  obtain ⟨π₂, hπ₂, ec₂, eb₂⟩ := reparam hz₂ hy₂ hz₂' hy₂' hyz.symm hyz'.symm hoy
  set π : Fin 3 → ℝ → ℝ := ![π₀, π₁, π₂]
  have hπ : ∀ i, ContinuousOn (π i) (Icc 0 1) ∧ StrictMonoOn (π i) (Icc 0 1) ∧ π i 0 = 0 ∧
      π i 1 = 1 := by
    intro i
    fin_cases i
    exacts [hπ₀, hπ₁, hπ₂]
  obtain ⟨F, hFc, hFi, hFs, hF⟩ := exists_skeletonMap h h' hT hends hπ (by
    rw [hP, hQ, trianglePairs, trianglePairs, image_insert_eq, image_pair]
    simp [π, ea₀, eb₀, ec₁, ea₁, ec₂, eb₂])
  set W : Set ℂ := sphere 0 1 ∪ ⋃ i, α i '' Icc 0 1
  have hW : ∀ i, α i '' Icc 0 1 ⊆ W := fun i =>
    subset_union_of_subset_right (subset_iUnion (fun j => α j '' Icc 0 1) i) _
  have hπe : π₁ e = e ∧ π₂ f = f ∧ π₁ (1 - e) = 1 - e ∧ π₂ (1 - f) = 1 - f := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases he with rfl | rfl; exacts [hπ₁.2.2.1, hπ₁.2.2.2]
    · rcases hC.isEnd with rfl | rfl; exacts [hπ₂.2.2.1, hπ₂.2.2.2]
    · rcases he with rfl | rfl <;> simp [hπ₁.2.2.1, hπ₁.2.2.2]
    · rcases hC.isEnd with rfl | rfl <;> simp [hπ₂.2.2.1, hπ₂.2.2.2]
  have hA : F '' (α 0 '' Icc 0 1) = β 0 '' Icc 0 1 := by
    rw [image_piece hπ₀.1 hπ₀.2.1 (hF 0) le_rfl zero_le_one le_rfl, hπ₀.2.2.1, hπ₀.2.2.2]
  have hAa : F '' (α 0 '' Icc 0 x₀) = β 0 '' Icc 0 x₀' := by
    rw [image_piece hπ₀.1 hπ₀.2.1 (hF 0) le_rfl hx₀.1.le hx₀.2.le, hπ₀.2.2.1, ea₀]
  have hAb : F '' (α 0 '' Icc x₀ 1) = β 0 '' Icc x₀' 1 := by
    rw [image_piece hπ₀.1 hπ₀.2.1 (hF 0) hx₀.1.le hx₀.2.le le_rfl, hπ₀.2.2.2, ea₀]
  have hN : F '' (α 1 '' uIcc e x₁) = β 1 '' uIcc e x₁' := by
    rw [(image_piece_uIcc hπ₁.1 hπ₁.2.1 (hF 1) hB.end_mem (Ioo_subset_Icc_self hx₁)).1, hπe.1, ea₁]
  have hJi : ∀ K ⊆ sphere (0 : ℂ) 1, F '' K = T '' K := fun K hK => (hFs.mono hK).image_eq
  have hJW : ∀ K ⊆ sphere (0 : ℂ) 1, K ⊆ W := fun K hK => hK.trans subset_union_left
  have hpieceW : ∀ i {x y : ℝ}, x ∈ Icc (0 : ℝ) 1 → y ∈ Icc (0 : ℝ) 1 → α i '' uIcc x y ⊆ W :=
    fun i _ _ hx hy => (image_mono (uIcc_subset_Icc hx hy)).trans (hW i)
  -- the side without the crossing
  obtain ⟨v₁, w₁, hvw₁, hd₁⟩ := h.cross ((0, x₀), 1, x₁) (by simp [hP, trianglePairs])
  obtain ⟨v₁', w₁', hvw₁', hd₁'⟩ := h'.cross ((0, x₀'), 1, x₁') (by simp [hQ, trianglePairs])
  obtain ⟨v₂', w₂', hvw₂', hd₂'⟩ := h'.cross ((0, y₀'), 2, y₂') (by simp [hQ, trianglePairs])
  have oB := hB.opposite (hvw₁.mono fun u hu => hu.1) (hvw₁.mono fun u hu => hu.2) hd₁
    fun y hy ⟨u, hu, hue⟩ => (h.eq_meet₀₁ hP hu hy hue).2
  have oC := hC.opposite (hvw₂.mono fun u hu => hu.1) (hvw₂.mono fun u hu => hu.2) hd₂
    fun y hy ⟨u, hu, hue⟩ => (h.eq_meet₀₂ hP hu hy hue).2
  have oB' := hB'.opposite (hvw₁'.mono fun u hu => hu.1) (hvw₁'.mono fun u hu => hu.2) hd₁'
    fun y hy ⟨u, hu, hue⟩ => (h'.eq_meet₀₁ hQ hu hy hue).2
  have oC' := hC'.opposite (hvw₂'.mono fun u hu => hu.1) (hvw₂'.mono fun u hu => hu.2) hd₂'
    fun y hy ⟨u, hu, hue⟩ => (h'.eq_meet₀₂ hQ hu hy hue).2
  have hdis : Disjoint (α 2 '' uIcc (1 - f) y₂) (α 1 '' uIcc (1 - e) x₁) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hue⟩
    have := (h.eq_meet₁₂ hP (uIcc_subset_Icc oB.end_mem (Ioo_subset_Icc_self hx₁) hu)
      (uIcc_subset_Icc oC.end_mem (Ioo_subset_Icc_self hy₂) ht) hue).1
    subst this
    rcases he with rfl | rfl
    · rw [sub_zero, uIcc_of_ge hx₁.2.le] at hu
      rw [uIoo_of_lt hx₁.1] at hze
      exact hze.2.not_ge hu.1
    · rw [sub_self, uIcc_of_le hx₁.1.le] at hu
      rw [uIoo_of_gt hx₁.2] at hze
      exact hze.1.not_ge hu.2
  have fam₂ : IsPieceFamily F W (J₂ ∪ α 0 '' Icc 0 1) (T '' J₂ ∪ β 0 '' Icc 0 1) Finset.univ
      (fun b : Bool => bif b then α 1 '' uIcc (1 - e) x₁ else α 2 '' uIcc (1 - f) y₂)
      (fun b => bif b then α 1 (1 - e) else α 2 (1 - f))
      (fun b => bif b then α 0 x₀ else α 0 y₀) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _) -
      exacts [oC.isArc.1, oB.isArc.1]
    · rintro (_ | _) -
      exacts [hpieceW 2 oC.end_mem (Ioo_subset_Icc_self hy₂),
        hpieceW 1 oB.end_mem (Ioo_subset_Icc_self hx₁)]
    · rintro (_ | _) -
      exacts [⟨Or.inl oC.rim, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hy₀))⟩,
        ⟨Or.inl oB.rim, Or.inr (mem_image_of_mem _ (Ioo_subset_Icc_self hx₀))⟩]
    · rintro (_ | _) -
      exacts [oC.isArc.2.subset.trans oC.subset_inside, oB.isArc.2.subset.trans oB.subset_inside]
    · rintro (_ | _) -
      · show F '' (α 2 '' uIcc (1 - f) y₂ \ {α 2 (1 - f), α 0 y₀}) ⊆ _
        rw [oC.isArc.2]
        refine (image_piece_uIcc hπ₂.1 hπ₂.2.1 (hF 2) oC.end_mem
          (Ioo_subset_Icc_self hy₂)).2.trans ?_
        rw [hπe.2.2.2, eb₂]
        exact oC'.subset_inside
      · show F '' (α 1 '' uIcc (1 - e) x₁ \ {α 1 (1 - e), α 0 x₀}) ⊆ _
        rw [oB.isArc.2]
        refine (image_piece_uIcc hπ₁.1 hπ₁.2.1 (hF 1) oB.end_mem
          (Ioo_subset_Icc_self hx₁)).2.trans ?_
        rw [hπe.2.2.1, ea₁]
        exact oB'.subset_inside
    · rintro (_ | _) - (_ | _) - hne <;> first | exact absurd rfl hne | skip
      exacts [hdis, hdis.symm]
  obtain ⟨H₂, h₂c, h₂i, h₂m, h₂J, h₂K⟩ := fam₂.exists_homeomorph_cell hc.isJordanCurve_right
    hc'.isJordanCurve_right hFc hFi (union_subset (hJW _ hc.right_subset) (hW 0))
    (by rw [image_union, hA, hJi _ hc.right_subset])
  -- the cut cell, its sides named after the rim end of the third arc
  obtain ⟨Qa, Qb, Qa', Qb', hK, hK', eQa, eQb, hS, hS', hS₁, hS₁', hfm, hym⟩ :
      ∃ Qa Qb Qa' Qb',
        IsCut (J₁ ∪ α 0 '' Icc 0 1) Qa Qb (α 1 '' uIcc e x₁) (α 1 e) (α 0 x₀) ∧
        IsCut (T '' J₁ ∪ β 0 '' Icc 0 1) Qa' Qb' (β 1 '' uIcc e x₁') (β 1 e) (β 0 x₀') ∧
        F '' Qa = Qa' ∧ F '' Qb = Qb' ∧
        α 2 '' uIoo f z₂ ⊆ inside (Qa ∪ α 1 '' uIcc e x₁) ∧
        α 2 '' uIoo z₂ y₂ ⊆ inside (Qb ∪ α 1 '' uIcc e x₁) ∧
        β 2 '' uIoo f z₂' ⊆ inside (Qa' ∪ β 1 '' uIcc e x₁') ∧
        β 2 '' uIoo z₂' y₂' ⊆ inside (Qb' ∪ β 1 '' uIcc e x₁') ∧
        α 2 f ∈ Qa ∧ α 0 y₀ ∈ Qb := by
    have ePa : F '' (Pa ∪ α 0 '' Icc 0 x₀) = T '' Pa ∪ β 0 '' Icc 0 x₀' := by
      rw [image_union, hAa, hJi _ ((subset_union_left.trans hu.subset).trans hc.left_subset)]
    have ePb : F '' (Pb ∪ α 0 '' Icc x₀ 1) = T '' Pb ∪ β 0 '' Icc x₀' 1 := by
      rw [image_union, hAb, hJi _ ((subset_union_right.trans hu.subset).trans hc.left_subset)]
    have hK := hB.isCut_split ha hb hu hi
    have hK' := hB'.isCut_split ha' hb' hu' hi'
    obtain ⟨l₁, l₂⟩ := hB.triangle_cells hP hxy hC ha hb hu hi hze
    obtain ⟨r₁, r₂⟩ := hB'.triangle_cells hQ hxy' hC' ha' hb' hu' hi' hze'
    by_cases hm : α 2 f ∈ Pa
    · obtain ⟨s₁, s₂, hlt⟩ := l₁ hm
      obtain ⟨s₁', s₂', -⟩ := r₁ (hmemT.2 hm)
      exact ⟨_, _, _, _, hK, hK', ePa, ePb, s₁, s₂, s₁', s₂', Or.inl hm,
        Or.inr (mem_image_of_mem _ ⟨hlt.le, hy₀.2.le⟩)⟩
    · obtain ⟨s₁, s₂, hlt⟩ := l₂ hm
      obtain ⟨s₁', s₂', -⟩ := r₂ (fun hm' => hm (hmemT.1 hm'))
      exact ⟨_, _, _, _, hK.symm, hK'.symm, ePb, ePa, s₁, s₂, s₁', s₂',
        Or.inl ((hu.symm ▸ hC.rim : α 2 f ∈ Pa ∪ Pb).resolve_left hm),
        Or.inr (mem_image_of_mem _ ⟨hy₀.1.le, hlt.le⟩)⟩
  have hQW : Qa ⊆ W ∧ Qb ⊆ W := by
    have hKW : J₁ ∪ α 0 '' Icc 0 1 ⊆ W := union_subset (hJW _ hc.left_subset) (hW 0)
    exact ⟨hK.left_subset.trans hKW, hK.right_subset.trans hKW⟩
  have hNW : α 1 '' uIcc e x₁ ⊆ W := hpieceW 1 hB.end_mem (Ioo_subset_Icc_self hx₁)
  have harcS := isArc_image_uIcc (h.continuousOn 2) (hinj 2) hC.end_mem
    (Ioo_subset_Icc_self hz₂)
    (fun he => by rcases hC.isEnd with rfl | rfl; exacts [hz₂.1.ne he, hz₂.2.ne' he])
  have harcS' := isArc_image_uIcc (h.continuousOn 2) (hinj 2) (Ioo_subset_Icc_self hz₂)
    (Ioo_subset_Icc_self hy₂) hyz.symm
  have hzN : α 2 z₂ ∈ α 1 '' uIcc e x₁ := ez ▸ mem_image_of_mem _ (uIoo_subset_uIcc_self hze)
  have famA : IsPieceFamily F W (Qa ∪ α 1 '' uIcc e x₁) (Qa' ∪ β 1 '' uIcc e x₁') Finset.univ
      (fun _ : Unit => α 2 '' uIcc f z₂) (fun _ => α 2 f) (fun _ => α 2 z₂) := by
    refine ⟨fun _ _ => harcS.1, fun _ _ => hpieceW 2 hC.end_mem (Ioo_subset_Icc_self hz₂),
      fun _ _ => ⟨Or.inl hfm, Or.inr hzN⟩, fun _ _ => ?_, fun _ _ => ?_,
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
    · rw [harcS.2]; exact hS
    · rw [harcS.2]
      refine (image_piece_uIcc hπ₂.1 hπ₂.2.1 (hF 2) hC.end_mem
        (Ioo_subset_Icc_self hz₂)).2.trans ?_
      rw [hπe.2.1, ec₂]
      exact hS₁
  have famB : IsPieceFamily F W (Qb ∪ α 1 '' uIcc e x₁) (Qb' ∪ β 1 '' uIcc e x₁') Finset.univ
      (fun _ : Unit => α 2 '' uIcc z₂ y₂) (fun _ => α 2 z₂) (fun _ => α 2 y₂) := by
    refine ⟨fun _ _ => harcS'.1,
      fun _ _ => hpieceW 2 (Ioo_subset_Icc_self hz₂) (Ioo_subset_Icc_self hy₂),
      fun _ _ => ⟨Or.inr hzN, Or.inl (ey ▸ hym)⟩, fun _ _ => ?_, fun _ _ => ?_,
      fun i _ j _ hne => absurd (Subsingleton.elim i j) hne⟩
    · rw [harcS'.2]; exact hS'
    · rw [harcS'.2]
      refine (image_piece_uIcc hπ₂.1 hπ₂.2.1 (hF 2) (Ioo_subset_Icc_self hz₂)
        (Ioo_subset_Icc_self hy₂)).2.trans ?_
      rw [ec₂, eb₂]
      exact hS₁'
  obtain ⟨Ha, hac, hai, ham, haJ, haK⟩ := famA.exists_homeomorph_cell hK.isJordanCurve_left
    hK'.isJordanCurve_left hFc hFi (union_subset hQW.1 hNW) (by rw [image_union, eQa, hN])
  obtain ⟨Hb, hbc, hbi, hbm, hbJ, hbK⟩ := famB.exists_homeomorph_cell hK.isJordanCurve_right
    hK'.isJordanCurve_right hFc hFi (union_subset hQW.2 hNW) (by rw [image_union, eQb, hN])
  obtain ⟨H₁, h₁c, h₁i, h₁m, heA, heB⟩ := exists_glue_cells hK hK' hN hac hai ham
    (haJ.mono subset_union_right) hbc hbi hbm (hbJ.mono subset_union_right)
  have h₁J : EqOn H₁ F (J₁ ∪ α 0 '' Icc 0 1) := fun z hz => by
    rw [← hK.union_eq] at hz
    rcases hz with hz | hz
    · exact (heA (Or.inr (Or.inl hz))).trans (haJ (Or.inl hz))
    · exact (heB (Or.inr (Or.inl hz))).trans (hbJ (Or.inl hz))
  obtain ⟨H, hHc, hHi, hHm, he₁, he₂⟩ := exists_glue_cells hc hc' hA h₁c h₁i h₁m
    (h₁J.mono subset_union_right) h₂c h₂i h₂m (h₂J.mono subset_union_right)
  refine ⟨π, F, H, hπ, hFs, hF, hHc, hHi, hHm, ?_⟩
  -- every point of the skeleton
  have hH₁ : ∀ z ∈ cell (J₁ ∪ α 0 '' Icc 0 1), H₁ z = F z → H z = F z := fun z hz he' =>
    (he₁ hz).trans he'
  have halves : ∀ {g x u : ℝ}, g = 0 ∨ g = 1 → x ∈ Ioo (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 →
      u ∈ uIcc g x ∨ u ∈ uIcc (1 - g) x := by
    intro g x u hg hx hu
    rcases hg with rfl | rfl
    · rw [sub_zero, uIcc_of_le hx.1.le, uIcc_of_ge hx.2.le]
      exact (le_total u x).imp (fun h => ⟨hu.1, h⟩) fun h => ⟨h, hu.2⟩
    · rw [sub_self, uIcc_of_ge hx.2.le, uIcc_of_le hx.1.le]
      exact (le_total x u).imp (fun h => ⟨h, hu.2⟩) fun h => ⟨hu.1, h⟩
  rintro z (hz | hz)
  · rw [← hc.union_eq] at hz
    rcases hz with hz | hz
    · exact hH₁ z (Or.inr (Or.inl hz)) (h₁J (Or.inl hz))
    · exact (he₂ (Or.inr (Or.inl hz))).trans (h₂J (Or.inl hz))
  obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.1 hz
  fin_cases i
  · exact hH₁ _ (Or.inr (Or.inr (mem_image_of_mem _ hu))) (h₁J (Or.inr (mem_image_of_mem _ hu)))
  · rcases halves he hx₁ hu with hm | hm
    · have hmN : α 1 u ∈ α 1 '' uIcc e x₁ := mem_image_of_mem _ hm
      exact hH₁ _ (hK.arc_subset_cell hmN)
        ((heA (Or.inr (Or.inr hmN))).trans (haJ (Or.inr hmN)))
    · have hm' : α 1 u ∈ α 1 '' uIcc (1 - e) x₁ := mem_image_of_mem _ hm
      exact (he₂ (fam₂.subset_cell (i := true) (Finset.mem_univ _) hm')).trans
        (h₂K true (Finset.mem_univ _) hm')
  · rcases halves hC.isEnd hy₂ hu with hm | hm
    · have hsplit : u ∈ uIcc f z₂ ∨ u ∈ uIcc z₂ y₂ := by
        rcases uIcc_subset_uIcc_union_uIcc (b := z₂) hm with hm | hm
        exacts [Or.inl hm, Or.inr hm]
      rcases hsplit with hm | hm
      · have hm' : α 2 u ∈ α 2 '' uIcc f z₂ := mem_image_of_mem _ hm
        have hcell := famA.subset_cell (i := ()) (Finset.mem_univ _) hm'
        exact hH₁ _ (hK.cell_left_subset hcell) ((heA hcell).trans (haK () (Finset.mem_univ _) hm'))
      · have hm' : α 2 u ∈ α 2 '' uIcc z₂ y₂ := mem_image_of_mem _ hm
        have hcell := famB.subset_cell (i := ()) (Finset.mem_univ _) hm'
        exact hH₁ _ (hK.cell_right_subset hcell)
          ((heB hcell).trans (hbK () (Finset.mem_univ _) hm'))
    · have hm' : α 2 u ∈ α 2 '' uIcc (1 - f) y₂ := mem_image_of_mem _ hm
      exact (he₂ (fam₂.subset_cell (i := false) (Finset.mem_univ _) hm')).trans
        (h₂K false (Finset.mem_univ _) hm')

/-- **Three arcs that cross pairwise once** are carried onto any others that do so with
corresponding ends and the same order along the first arc. -/
theorem exists_homeomorph_triangle {c : ℝ × ℝ} {r r' : ℝ} {γ γ' : Fin 3 → ℝ → ℝ × ℝ}
    {T : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {x₀' x₁' y₀' y₂' z₁' z₂' : ℝ}
    (hγ : IsArcs c r γ {((0, x₀), 1, x₁), ((0, y₀), 2, y₂), ((1, z₁), 2, z₂)})
    (hγ' : IsArcs c r' γ' {((0, x₀'), 1, x₁'), ((0, y₀'), 2, y₂'), ((1, z₁'), 2, z₂')})
    (hxy : x₀ ≠ y₀) (hxy' : x₀' ≠ y₀') (hord : x₀ < y₀ ↔ x₀' < y₀')
    (hdisc : T '' roundDisc c r = roundDisc c r')
    (hends : ∀ i, T (γ i 0) = γ' i 0 ∧ T (γ i 1) = γ' i 1) :
    ∃ k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, r' ≤ ‖planeVector c x‖ → k x = x) ∧
      CarriesArcs (k ∘ T) γ γ' := by
  set u₁ := unitChart c hγ.pos
  set u₂ := unitChart c hγ'.pos
  set T' := u₁.symm.trans (T.trans u₂)
  have hT' : T' '' closedBall 0 1 = closedBall 0 1 := by
    have e : ⇑T' = u₂ ∘ T ∘ u₁.symm := rfl
    rw [e, image_comp, image_comp]
    conv_lhs => rw [← image_unitChart c hγ.pos, ← image_comp _ u₁, Homeomorph.symm_comp_self,
      image_id, hdisc, image_unitChart]
  obtain ⟨π, F, H, hπ, hFs, hF, hHc, hHi, hHm, hHF⟩ := exists_cellMap_triangle hγ.unitArcs rfl
    hγ'.unitArcs rfl hxy hxy' hord hT'
    (fun i => by simp [T', u₁, u₂, Homeomorph.trans_apply, (hends i).1, (hends i).2])
  exact exists_carries hγ hdisc hπ hFs hF hHc hHi hHm hHF

end FloerLinks.MovePlacement

end
