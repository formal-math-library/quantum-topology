/-
The value of the last string in a colouring, carried through moves of the other strings.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Invariance
import Canon.Lemmas.LinkHomotopy.Colouring.Straight
import Canon.Lemmas.LinkHomotopy.Colouring.Strand

/-!
# The value of a string under moves of the other strings

A closed subset of the components of a link has, outside the cylinder and at the two ends of an
additional string, the shape of vertical lines.  A colouring that agrees there with a given one
gives the additional string a value, and moves away from the string keep it.  Back at the vertical
lines the value is the one of the given colouring.

## Main definitions and results

* `LinkHomotopy.outside`, `LinkHomotopy.HasValue`.
* `LinkHomotopy.HasValue.move`, `LinkHomotopy.HasValue.of_homotopicIn`: the two steps.
* `LinkHomotopy.HasValue.eq_pathValue`: the value over vertical lines.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

variable {ι : Type*} {q : ι → ℂ} {z : ℂ}

/-- The points off the vertical lines that are outside the cylinder or are an end of the string
over `z`. -/
def outside (q : ι → ℂ) (z : ℂ) : Set (ℂ × ℝ) :=
  {w | (w ∈ cylinder → w = (z, 0) ∨ w = (z, 1)) ∧ ∀ j, w.1 ≠ q j}

/-- Below height zero the points off the lines are outside. -/
theorem mem_outside_of_neg {w : ℂ × ℝ} (h : w.2 < 0) (hw : ∀ j, w.1 ≠ q j) : w ∈ outside q z :=
  ⟨fun hc => absurd hc.2.1 (not_le.2 h), hw⟩

variable {G : Type*} [Group G] {A : ι → Subgroup G}

/-- Flat connections that agree on the edges of a polygon agree on the polygon. -/
theorem pathValue_poly_eq {U U' : Set (ℂ × ℝ)} {c c' : ℂ × ℝ → ℂ × ℝ → G} (hc : IsFlatOn U c)
    (hU : IsOpen U) (hc' : IsFlatOn U' c') (hU' : IsOpen U') :
    ∀ {a : ℂ × ℝ} {l : List (ℂ × ℝ)} {b : ℂ × ℝ},
      Edges (fun x y => segment ℝ x y ⊆ U ∩ U' ∧ c x y = c' x y) a l b →
      pathValue c _ _ (poly a l b) = pathValue c' _ _ (poly a l b)
  | a, [], b, ⟨h, e⟩ => by
    have hm := segment_path_mem (S := segment ℝ a b) subset_rfl
    simp only [poly]
    rw [hc.pathValue_eq_of_convex hU (convex_segment a b) (h.trans inter_subset_left) _ hm,
      hc'.pathValue_eq_of_convex hU' (convex_segment a b) (h.trans inter_subset_right) _ hm, e]
  | a, v :: l, b, ⟨⟨h, e⟩, he⟩ => by
    have h1 : Edges (fun x y => segment ℝ x y ⊆ U) v l b :=
      he.mono fun _ _ hxy => hxy.1.trans inter_subset_left
    have h2 : Edges (fun x y => segment ℝ x y ⊆ U') v l b :=
      he.mono fun _ _ hxy => hxy.1.trans inter_subset_right
    have hm := segment_path_mem (S := segment ℝ a v) subset_rfl
    simp only [poly]
    rw [(hc.isCocycleOn_pathValue hU).1 _ _ (segment_path_mem (h.trans inter_subset_left))
        (poly_mem h1),
      (hc'.isCocycleOn_pathValue hU').1 _ _ (segment_path_mem (h.trans inter_subset_right))
        (poly_mem h2),
      hc.pathValue_eq_of_convex hU (convex_segment a v) (h.trans inter_subset_left) _ hm,
      hc'.pathValue_eq_of_convex hU' (convex_segment a v) (h.trans inter_subset_right) _ hm, e,
      pathValue_poly_eq hc hU hc' hU' he]

/-- A point of the disc off some points of the disc is joined to a point outside the disc by a
segment missing them. -/
theorem exists_route [Finite ι] (hz : ‖z‖ ≤ 1) (hzq : ∀ j, z ≠ q j) :
    ∃ w : ℂ, 1 < ‖w‖ ∧ ∀ x ∈ segment ℝ z w, ∀ j, x ≠ q j := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun j => (q j - z).im / (q j - z).re : Finset ℝ)
  set u : ℂ := ⟨1, s⟩
  have hu : 1 ≤ ‖u‖ := le_trans (by simp [u]) (Complex.abs_re_le_norm u)
  have h3 : 1 < ‖z + 3 • u‖ := by
    have := norm_le_norm_add_norm_sub' (3 • u) z
    have h := norm_sub_norm_le (3 • u) (-z)
    rw [sub_neg_eq_add, norm_neg, nsmul_eq_mul, norm_mul] at h
    rw [nsmul_eq_mul, add_comm]
    norm_num at h ⊢
    linarith
  refine ⟨z + 3 • u, h3, ?_⟩
  rintro x hx j rfl
  rw [segment_eq_image'] at hx
  obtain ⟨t, -, ht⟩ := hx
  have e : q j - z = (t * 3) • u := by rw [← ht]; simp [Complex.real_smul]; ring
  refine hs (Finset.mem_image.2 ⟨j, Finset.mem_univ _, ?_⟩)
  rw [e]
  have : t * 3 ≠ 0 := fun h => hzq j (sub_eq_zero.1 (by rw [e, h, zero_smul])).symm
  simp [u, this]

/-- A colouring of `X` that agrees outside with `c₀` gives the string `γ` the value `g`. -/
def HasValue (A : ι → Subgroup G) (q : ι → ℂ) (c₀ : ℂ × ℝ → ℂ × ℝ → G) (X : ι → Set (ℂ × ℝ))
    (γ : Path ((z, 0) : ℂ × ℝ) (z, 1)) (g : G) : Prop :=
  (∀ j, IsClosed (X j)) ∧ (∀ t, γ t ∈ (⋃ j, X j)ᶜ) ∧ outside q z ⊆ (⋃ j, X j)ᶜ ∧
    ∃ C : Colouring A X, (∀ x y, segment ℝ x y ⊆ outside q z → C.value x y = c₀ x y) ∧
      pathValue C.value _ _ γ = g

variable [Finite ι] {c₀ : ℂ × ℝ → ℂ × ℝ → G} {X X' : ι → Set (ℂ × ℝ)}
  {γ γ' : Path ((z, 0) : ℂ × ℝ) (z, 1)} {g : G}

omit [Finite ι] in
/-- A colouring of the vertical lines gives a string its own value. -/
theorem hasValue_self (C₀ : Colouring A (verticalLines q))
    (hγ : ∀ t, γ t ∈ (⋃ j, verticalLines q j)ᶜ) :
    HasValue A q C₀.value (verticalLines q) γ (pathValue C₀.value _ _ γ) := by
  refine ⟨isClosed_verticalLines q, hγ, fun w hw h => ?_, C₀, fun _ _ _ => rfl, rfl⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact hw.2 j hj

/-- Moving the string in the complement keeps the value. -/
theorem HasValue.of_homotopicIn (h : HasValue A q c₀ X γ g)
    (hγ : γ.HomotopicIn (⋃ j, X j)ᶜ γ') : HasValue A q c₀ X γ' g := by
  obtain ⟨hX, -, ho, C, hC, hg⟩ := h
  exact ⟨hX, hγ.mem_right, ho, C, hC, hg ▸
    ((C.isFlatOn_value.isCocycleOn_pathValue (isOpen_compl_components hX)).2 γ γ' hγ.1 hγ.2.1
      hγ.2.2).symm⟩

/-- A move with the tile in the cylinder and off the string keeps the value. -/
theorem HasValue.move [DecidableEq ι] [∀ j, (A j).Normal]
    (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b) {S : Sweep (ℂ × ℝ)} {i : ι}
    (h : HasValue A q c₀ X γ g) (M : IsMove S i X X') (htile : S.tile ⊆ cylinder)
    (hγt : ∀ t, γ t ∉ S.tile) (hγ' : ∀ t, γ t ∈ (⋃ j, X' j)ᶜ)
    (ho' : outside q z ⊆ (⋃ j, X' j)ᶜ) : HasValue A q c₀ X' γ g := by
  obtain ⟨hX, hγ, ho, C, hC, hg⟩ := h
  obtain ⟨C', hseg, hval⟩ := C.exists_move_pathValue hA M
  refine ⟨fun j => ?_, hγ', ho', C', fun x y hxy => ?_, (hval γ hγ hγ' hγt).trans hg⟩
  · by_cases hj : j = i
    · exact hj ▸ M.isClosed'
    · exact (M.eq_of_ne j hj).symm ▸ M.isClosed j
  · rw [hseg x y (hxy.trans ho) fun w hw hwt => ?_, hC x y hxy]
    rcases (hxy hw).1 (htile hwt) with rfl | rfl
    · exact hγt 0 (by rwa [γ.source])
    · exact hγt 1 (by rwa [γ.target])

/-- **Over vertical lines the value is that of the given colouring.** -/
theorem HasValue.eq_pathValue {C₀ : Colouring A (verticalLines q)}
    (h : HasValue A q C₀.value (verticalLines q) γ g) (hz : ‖z‖ ≤ 1)
    (hq : ∀ j, ‖q j‖ ≤ 1) (hzq : ∀ j, z ≠ q j) : pathValue C₀.value _ _ γ = g := by
  obtain ⟨hX, hγ, ho, C, hC, rfl⟩ := h
  obtain ⟨w, hw, hroute⟩ := exists_route hz hzq
  set U : Set (ℂ × ℝ) := (⋃ j, verticalLines q j)ᶜ
  have hU : IsOpen U := isOpen_compl_components hX
  have hmemU : ∀ x : ℂ × ℝ, x ∈ U ↔ ∀ j, x.1 ≠ q j := by simp [U, verticalLines]
  have hwq : ∀ j, w ≠ q j := fun j e => by linarith [hq j, e ▸ hw]
  -- the way back from the top outside the cylinder
  let ρ : Path ((z, 1) : ℂ × ℝ) (z, 0) := poly _ [(z, 2), (w, 2), (w, -1), (z, -1)] _
  have vert : ∀ {x : ℂ} {s t : ℝ} {u : ℂ × ℝ}, u ∈ segment ℝ ((x, s) : ℂ × ℝ) (x, t) →
      u.1 = x ∧ u.2 ∈ segment ℝ s t := by
    rintro x s t _ ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨by simp [← add_mul, ← Complex.ofReal_add, hab],
      a, b, ha, hb, hab, by simp⟩
  have hor : ∀ {x y : ℂ} {t : ℝ} {u : ℂ × ℝ}, u ∈ segment ℝ ((x, t) : ℂ × ℝ) (y, t) →
      u.1 ∈ segment ℝ x y ∧ u.2 = t := by
    rintro x y t _ ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨⟨a, b, ha, hb, hab, by simp⟩, by simp [← add_mul, hab]⟩
  have hedges : Edges (fun x y => segment ℝ x y ⊆ outside q z) ((z, 1) : ℂ × ℝ)
      [(z, 2), (w, 2), (w, -1), (z, -1)] (z, 0) := by
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_, fun u hu => ?_⟩
    · obtain ⟨h1, h2⟩ := vert hu
      rw [segment_eq_Icc (by norm_num)] at h2
      exact ⟨fun hc => Or.inr (Prod.ext h1 (le_antisymm hc.2.2 h2.1)), fun j => h1 ▸ hzq j⟩
    · obtain ⟨h1, h2⟩ := hor hu
      exact ⟨fun hc => by linarith [hc.2.2], hroute _ h1⟩
    · obtain ⟨h1, -⟩ := vert hu
      exact ⟨fun hc => absurd (mem_closedBall_zero_iff.1 hc.1) (by rw [h1]; linarith),
        fun j => h1 ▸ hwq j⟩
    · obtain ⟨h1, h2⟩ := hor hu
      exact mem_outside_of_neg (by linarith) (hroute _ (segment_symm ℝ w z ▸ h1))
    · obtain ⟨h1, h2⟩ := vert hu
      rw [segment_eq_Icc (by norm_num)] at h2
      exact ⟨fun hc => Or.inl (Prod.ext h1 (le_antisymm h2.2 hc.2.1)), fun j => h1 ▸ hzq j⟩
  have hρU : ∀ t, ρ t ∈ U := poly_mem (hedges.mono fun x y hxy => hxy.trans ho)
  have hρ : pathValue C.value _ _ ρ = pathValue C₀.value _ _ ρ :=
    pathValue_poly_eq C.isFlatOn_value hU C₀.isFlatOn_value hU
      (hedges.mono fun x y hxy => ⟨subset_inter (hxy.trans ho) (hxy.trans ho), hC x y hxy⟩)
  have e : pathValue C.value _ _ (γ.trans ρ) = pathValue C₀.value _ _ (γ.trans ρ) := by
    refine pathValue_eq_of_eq_below C.isFlatOn_value C₀.isFlatOn_value hU
      (fun x hx t => (hmemU (x.1, t)).2 fun j => (hmemU x).1 hx j) (L := -1) (fun x y hxy hx hy => hC x y ?_)
      (fun M hL hM => hC _ _ ?_) (by norm_num) _ (Path.trans_mem hγ hρU)
    · intro u hu
      have : u.2 ≤ -1 :=
        ((convex_Iic (-1 : ℝ)).linear_preimage (LinearMap.snd ℝ ℂ ℝ)).segment_subset hx hy hu
      exact mem_outside_of_neg (by linarith) ((hmemU u).1 (hxy hu))
    · intro u hu
      obtain ⟨h1, h2⟩ := vert hu
      simp only [zero_sub] at h2 hM
      rw [segment_symm, segment_eq_Icc (by linarith)] at h2
      exact ⟨fun hc => Or.inl (Prod.ext h1 (le_antisymm h2.2 hc.2.1)), fun j => h1 ▸ hzq j⟩
  rw [(C.isFlatOn_value.isCocycleOn_pathValue hU).1 γ ρ hγ hρU,
    (C₀.isFlatOn_value.isCocycleOn_pathValue hU).1 γ ρ hγ hρU, hρ] at e
  exact (mul_right_cancel e).symm

end LinkHomotopy

end
