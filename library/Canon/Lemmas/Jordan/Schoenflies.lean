/-
The Schoenflies theorem for Jordan curves in the plane.
-/
import Canon.Lemmas.Jordan.Subdivision
import Canon.Lemmas.Jordan.Access
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The Schoenflies theorem

A homeomorphism between two Jordan curves in the plane extends to a homeomorphism between the
closed cells that they bound.  The proof is a back-and-forth subdivision of the two cells.

* **Limit lemma** (`Jordan.exists_homeomorph_of_cells`).  Let `X` and `Y` be compact subsets of
  metric spaces, and suppose that for each `n` we are given a finite list of pairs `(A, B)` of
  closed sets, the `A`'s covering `X` and the `B`'s covering `Y`, such that two of the `A`'s meet
  if and only if the corresponding `B`'s meet, every pair of stage `n + 1` is contained in a pair
  of stage `n`, and the diameters of the `A`'s and of the `B`'s tend to zero.  Then there is
  exactly one map `H : X → Y` such that for each `n` some pair `(A, B)` of stage `n` has `x ∈ A`
  and `H x ∈ B`, and `H` is a homeomorphism of `X` onto `Y`.
* **Pairings** (`Jordan.IsPairing`).  Given a homeomorphism `h₀` between two Jordan curves `J` and
  `J'`, a pairing is a list of pairs of Jordan curves `(K, K')` such that the `K` bound a cell
  decomposition of the cell of `J`, the `K'` bound a cell decomposition of the cell of `J'`, and
  one homeomorphism between the unions of the curves on the two sides, equal to `h₀` on `J`, maps
  each `K` onto its partner `K'`.  A crosscut of a cell on one side can be answered by a crosscut
  of the partner cell (`Jordan.IsPairing.cut`), so any subdivision of the cells on one side
  extends to a finer pairing (`Jordan.IsPairing.exists_refine`), and the roles of the two sides
  can be exchanged (`Jordan.IsPairing.swap`).
* **The theorem** (`Jordan.exists_homeomorph_cell_of_mesh`): the extension exists as soon as
  Jordan cells can be subdivided into cells of arbitrarily small diameter.
-/

open Set Metric Filter Topology

namespace Jordan

/-! ### The limit lemma -/

/-- Every pair of a later stage is contained in a pair of any earlier stage. -/
theorem exists_mem_of_refines {E F : Type*} {C : ℕ → List (Set E × Set F)}
    (href : ∀ n, ∀ c ∈ C (n + 1), ∃ d ∈ C n, c.1 ⊆ d.1 ∧ c.2 ⊆ d.2) {n N : ℕ} (hnN : n ≤ N) :
    ∀ c ∈ C N, ∃ d ∈ C n, c.1 ⊆ d.1 ∧ c.2 ⊆ d.2 := by
  induction N, hnN using Nat.le_induction with
  | base => exact fun c hc => ⟨c, hc, Subset.rfl, Subset.rfl⟩
  | succ N _ ih =>
    intro c hc
    obtain ⟨d, hd, h1, h2⟩ := href N c hc
    obtain ⟨e, he, h3, h4⟩ := ih d hd
    exact ⟨e, he, h1.trans h3, h2.trans h4⟩

/-- The relation between the two sides defined by a sequence of lists of pairs of sets: for each
stage some pair contains `x` on the left and `y` on the right. -/
def CellRel {E F : Type*} (C : ℕ → List (Set E × Set F)) (x : E) (y : F) : Prop :=
  ∀ n, ∃ c ∈ C n, x ∈ c.1 ∧ y ∈ c.2

/-- Existence of a related point. -/
theorem exists_cellRel {E F : Type*} [MetricSpace F] {X : Set E} {Y : Set F} (hY : IsCompact Y)
    {C : ℕ → List (Set E × Set F)} (hclosed : ∀ n, ∀ c ∈ C n, IsClosed c.2)
    (hcover : ∀ n, X ⊆ ⋃ c ∈ C n, c.1) (hsub : ∀ n, ∀ c ∈ C n, c.2 ⊆ Y)
    (hne : ∀ n, ∀ c ∈ C n, c.1.Nonempty → c.2.Nonempty)
    (href : ∀ n, ∀ c ∈ C (n + 1), ∃ d ∈ C n, c.1 ⊆ d.1 ∧ c.2 ⊆ d.2) {x : E} (hx : x ∈ X) :
    ∃ y ∈ Y, CellRel C x y := by
  classical
  have hex : ∀ n, ∃ y, ∃ c ∈ C n, x ∈ c.1 ∧ y ∈ c.2 := by
    intro n
    obtain ⟨c, hc, hxc⟩ : ∃ c ∈ C n, x ∈ c.1 := by
      have := hcover n hx
      simpa only [mem_iUnion, exists_prop] using this
    obtain ⟨y, hy⟩ := hne n c hc ⟨x, hxc⟩
    exact ⟨y, c, hc, hxc, hy⟩
  choose y c hc hxc hyc using hex
  have hyY : ∀ n, y n ∈ Y := fun n => hsub n (c n) (hc n) (hyc n)
  obtain ⟨y₀, hy₀, φ, hφ, hlim⟩ := hY.tendsto_subseq hyY
  refine ⟨y₀, hy₀, fun n => ?_⟩
  -- the closed set of candidates at stage `n`
  set T : Set F := ⋃ d ∈ {d ∈ C n | x ∈ d.1}, d.2 with hT
  have hTclosed : IsClosed T := by
    have hfin : {d : Set E × Set F | d ∈ C n ∧ x ∈ d.1}.Finite :=
      (List.finite_toSet (C n)).subset fun d hd => hd.1
    exact hfin.isClosed_biUnion fun d hd => hclosed n d hd.1
  have hev : ∀ᶠ m in atTop, y (φ m) ∈ T := by
    filter_upwards [eventually_ge_atTop n] with m hm
    have hle : n ≤ φ m := hm.trans (hφ.id_le m)
    obtain ⟨d, hd, h1, h2⟩ := exists_mem_of_refines href hle (c (φ m)) (hc (φ m))
    exact mem_biUnion (⟨hd, h1 (hxc (φ m))⟩ : d ∈ {d | d ∈ C n ∧ x ∈ d.1}) (h2 (hyc (φ m)))
  have hy₀T : y₀ ∈ T := hTclosed.mem_of_tendsto hlim hev
  rw [hT] at hy₀T
  simp only [mem_iUnion, exists_prop] at hy₀T
  obtain ⟨d, ⟨hd, hxd⟩, hyd⟩ := hy₀T
  exact ⟨d, hd, hxd, hyd⟩

/-- Uniqueness of the related point. -/
theorem cellRel_unique {E F : Type*} [MetricSpace F] {C : ℕ → List (Set E × Set F)}
    (hpat : ∀ n, ∀ c ∈ C n, ∀ d ∈ C n, (c.1 ∩ d.1).Nonempty → (c.2 ∩ d.2).Nonempty)
    (hmesh : ∀ ε > 0, ∃ n, ∀ c ∈ C n, ∀ y ∈ c.2, ∀ y' ∈ c.2, dist y y' < ε) {x : E} {y y' : F}
    (h : CellRel C x y) (h' : CellRel C x y') : y = y' := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨n, hn⟩ := hmesh (ε / 2) (by positivity)
  obtain ⟨c, hc, hxc, hyc⟩ := h n
  obtain ⟨d, hd, hxd, hyd⟩ := h' n
  obtain ⟨w, hwc, hwd⟩ := hpat n c hc d hd ⟨x, hxc, hxd⟩
  have h1 := hn c hc y hyc w hwc
  have h2 := hn d hd w hwd y' hyd
  have := dist_triangle y w y'
  linarith

/-- **The limit lemma.** Two compact sets with matching sequences of finite closed covers whose
meshes tend to zero are homeomorphic, by the unique map compatible with the covers. -/
theorem exists_homeomorph_of_cells {E F : Type*} [MetricSpace E] [MetricSpace F] [Nonempty F]
    {X : Set E} {Y : Set F} (hX : IsCompact X)
    (hY : IsCompact Y) {C : ℕ → List (Set E × Set F)}
    (hclosed : ∀ n, ∀ c ∈ C n, IsClosed c.1 ∧ IsClosed c.2)
    (hcover : ∀ n, ⋃ c ∈ C n, c.1 = X) (hcover' : ∀ n, ⋃ c ∈ C n, c.2 = Y)
    (hpat : ∀ n, ∀ c ∈ C n, ∀ d ∈ C n, (c.1 ∩ d.1).Nonempty ↔ (c.2 ∩ d.2).Nonempty)
    (href : ∀ n, ∀ c ∈ C (n + 1), ∃ d ∈ C n, c.1 ⊆ d.1 ∧ c.2 ⊆ d.2)
    (hmesh : ∀ ε > 0, ∃ n, ∀ c ∈ C n, ∀ x ∈ c.1, ∀ x' ∈ c.1, dist x x' < ε)
    (hmesh' : ∀ ε > 0, ∃ n, ∀ c ∈ C n, ∀ y ∈ c.2, ∀ y' ∈ c.2, dist y y' < ε) :
    ∃ H : E → F, ContinuousOn H X ∧ InjOn H X ∧ H '' X = Y ∧
      ∀ x ∈ X, ∀ y, CellRel C x y → H x = y := by
  classical
  have hsub : ∀ n, ∀ c ∈ C n, c.1 ⊆ X := fun n c hc => by
    rw [← hcover n]; exact subset_biUnion_of_mem (u := fun c : Set E × Set F => c.1) hc
  have hsub' : ∀ n, ∀ c ∈ C n, c.2 ⊆ Y := fun n c hc => by
    rw [← hcover' n]; exact subset_biUnion_of_mem (u := fun c : Set E × Set F => c.2) hc
  have hne : ∀ n, ∀ c ∈ C n, c.1.Nonempty → c.2.Nonempty := fun n c hc h => by
    have := (hpat n c hc c hc).1 (by rwa [inter_self])
    rwa [inter_self] at this
  have hne' : ∀ n, ∀ c ∈ C n, c.2.Nonempty → c.1.Nonempty := fun n c hc h => by
    have := (hpat n c hc c hc).2 (by rwa [inter_self])
    rwa [inter_self] at this
  have hex : ∀ x ∈ X, ∃ y ∈ Y, CellRel C x y := fun x hx =>
    exists_cellRel hY (fun n c hc => (hclosed n c hc).2) (fun n => (hcover n).ge) hsub' hne href hx
  -- the symmetric statements, through the swapped lists
  set C' : ℕ → List (Set F × Set E) := fun n => (C n).map Prod.swap with hC'
  have hmemC' : ∀ n (d : Set F × Set E), d ∈ C' n ↔ d.swap ∈ C n := by
    intro n d
    simp only [hC', List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      simpa using hc
    · intro h
      exact ⟨d.swap, h, by simp⟩
  have hrel' : ∀ x y, CellRel C' y x ↔ CellRel C x y := by
    intro x y
    constructor
    · intro h n
      obtain ⟨d, hd, h1, h2⟩ := h n
      exact ⟨d.swap, (hmemC' n d).1 hd, h2, h1⟩
    · intro h n
      obtain ⟨c, hc, h1, h2⟩ := h n
      exact ⟨c.swap, (hmemC' n c.swap).2 (by simpa using hc), h2, h1⟩
  have hex' : ∀ y ∈ Y, ∃ x ∈ X, CellRel C x y := by
    intro y hy
    have := exists_cellRel (C := C') hX (fun n d hd => (hclosed n d.swap ((hmemC' n d).1 hd)).1)
      (fun n => by
        intro y hy
        have hy' : y ∈ ⋃ c ∈ C n, c.2 := by rw [hcover' n]; exact hy
        simp only [mem_iUnion, exists_prop] at hy' ⊢
        obtain ⟨c, hc, hyc⟩ := hy'
        exact ⟨c.swap, (hmemC' n c.swap).2 (by simpa using hc), hyc⟩)
      (fun n d hd => hsub n d.swap ((hmemC' n d).1 hd))
      (fun n d hd => hne' n d.swap ((hmemC' n d).1 hd))
      (fun n d hd => by
        obtain ⟨e, he, h1, h2⟩ := href n d.swap ((hmemC' (n + 1) d).1 hd)
        exact ⟨e.swap, (hmemC' n e.swap).2 (by simpa using he), h2, h1⟩) hy
    obtain ⟨x, hx, hrel⟩ := this
    exact ⟨x, hx, (hrel' x y).1 hrel⟩
  have huniq : ∀ x y y', CellRel C x y → CellRel C x y' → y = y' := fun x y y' =>
    cellRel_unique (fun n c hc d hd => (hpat n c hc d hd).1) hmesh'
  have huniq' : ∀ x x' y, CellRel C x y → CellRel C x' y → x = x' := by
    intro x x' y h h'
    refine cellRel_unique (C := C') (fun n c hc d hd => ?_) (fun ε hε => ?_)
      ((hrel' x y).2 h) ((hrel' x' y).2 h')
    · exact (hpat n c.swap ((hmemC' n c).1 hc) d.swap ((hmemC' n d).1 hd)).2
    · obtain ⟨n, hn⟩ := hmesh ε hε
      exact ⟨n, fun c hc => hn c.swap ((hmemC' n c).1 hc)⟩
  -- the map
  obtain ⟨y₀⟩ := ‹Nonempty F›
  set H : E → F := fun x => if hx : x ∈ X then (hex x hx).choose else y₀ with hH
  have hHrel : ∀ x ∈ X, CellRel C x (H x) := fun x hx => by
    simp only [hH, dif_pos hx]
    exact (hex x hx).choose_spec.2
  have hHY : ∀ x ∈ X, H x ∈ Y := fun x hx => by
    simp only [hH, dif_pos hx]
    exact (hex x hx).choose_spec.1
  refine ⟨H, ?_, ?_, ?_, fun x hx y hy => huniq x _ _ (hHrel x hx) hy⟩
  · -- continuity
    intro x₀ hx₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨n, hn⟩ := hmesh' (ε / 2) (by positivity)
    set B : Set E := ⋃ d ∈ {d ∈ C n | x₀ ∉ d.1}, d.1 with hB
    have hBclosed : IsClosed B := by
      have hfin : {d : Set E × Set F | d ∈ C n ∧ x₀ ∉ d.1}.Finite :=
        (List.finite_toSet (C n)).subset fun d hd => hd.1
      exact hfin.isClosed_biUnion fun d hd => (hclosed n d hd.1).1
    have hx₀B : x₀ ∉ B := by
      rw [hB]
      simp only [mem_iUnion, exists_prop, not_exists, not_and]
      exact fun d hd hx => hd.2 hx
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hBclosed.isOpen_compl x₀ hx₀B
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    obtain ⟨c, hc, hxc, hyc⟩ := hHrel x hx n
    obtain ⟨c₀, hc₀, hxc₀, hyc₀⟩ := hHrel x₀ hx₀ n
    have hx₀c : x₀ ∈ c.1 := by
      by_contra hcon
      exact hball hdist (mem_biUnion (⟨hc, hcon⟩ : c ∈ {d | d ∈ C n ∧ x₀ ∉ d.1}) hxc)
    obtain ⟨w, hwc, hwc₀⟩ := (hpat n c hc c₀ hc₀).1 ⟨x₀, hx₀c, hxc₀⟩
    have h1 := hn c hc (H x) hyc w hwc
    have h2 := hn c₀ hc₀ w hwc₀ (H x₀) hyc₀
    have := dist_triangle (H x) w (H x₀)
    linarith
  · intro x hx x' hx' hxx'
    exact huniq' x x' (H x) (hHrel x hx) (hxx' ▸ hHrel x' hx')
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hHY x hx
    · obtain ⟨x, hx, hrel⟩ := hex' y hy
      exact ⟨x, hx, huniq x _ _ (hHrel x hx) hrel⟩

/-! ### Paired cell decompositions -/

/-- The union of the sets of a list. -/
def skeleton (l : List (Set ℂ)) : Set ℂ := ⋃ K ∈ l, K

theorem mem_skeleton {l : List (Set ℂ)} {x : ℂ} : x ∈ skeleton l ↔ ∃ K ∈ l, x ∈ K := by
  simp only [skeleton, mem_iUnion, exists_prop]

theorem subset_skeleton {l : List (Set ℂ)} {K : Set ℂ} (hK : K ∈ l) : K ⊆ skeleton l :=
  fun _ hx => mem_skeleton.2 ⟨K, hK, hx⟩

@[simp] theorem skeleton_nil : skeleton [] = ∅ := by
  ext x; simp [mem_skeleton]

@[simp] theorem skeleton_cons (K : Set ℂ) (l : List (Set ℂ)) :
    skeleton (K :: l) = K ∪ skeleton l := by
  ext x; simp [mem_skeleton]

@[simp] theorem skeleton_append (l₁ l₂ : List (Set ℂ)) :
    skeleton (l₁ ++ l₂) = skeleton l₁ ∪ skeleton l₂ := by
  ext x
  simp only [mem_skeleton, List.mem_append, mem_union]
  constructor
  · rintro ⟨K, hK | hK, hx⟩
    · exact Or.inl ⟨K, hK, hx⟩
    · exact Or.inr ⟨K, hK, hx⟩
  · rintro (⟨K, hK, hx⟩ | ⟨K, hK, hx⟩)
    · exact ⟨K, Or.inl hK, hx⟩
    · exact ⟨K, Or.inr hK, hx⟩

theorem isCompact_skeleton {l : List (Set ℂ)} (h : ∀ K ∈ l, IsCompact K) :
    IsCompact (skeleton l) :=
  (List.finite_toSet l).isCompact_biUnion h

variable {J J' : Set ℂ} {h₀ : ℂ → ℂ}

/-- In a cell decomposition, the inside of a cell does not meet the cell of another member. -/
theorem IsCellDecomposition.disjoint_inside_cell {l₁ l₂ : List (Set ℂ)} {K K' : Set ℂ}
    (h : IsCellDecomposition J (l₁ ++ K :: l₂)) (hK' : K' ∈ l₁ ++ l₂) :
    Disjoint (inside K) (cell K') := by
  obtain ⟨-, -, h3⟩ := h
  rw [List.pairwise_append, List.pairwise_cons] at h3
  rcases List.mem_append.1 hK' with hK' | hK'
  · exact (h3.2.2 K' hK' K (List.mem_cons_self ..)).2
  · exact (h3.2.1.1 K' hK').1

/-- In a cell decomposition, the inside of a cell does not meet any of the curves. -/
theorem IsCellDecomposition.disjoint_inside_skeleton {l₁ l₂ : List (Set ℂ)} {K : Set ℂ}
    (h : IsCellDecomposition J (l₁ ++ K :: l₂)) :
    Disjoint (inside K) (skeleton (l₁ ++ K :: l₂)) := by
  rw [disjoint_left]
  intro x hx hx'
  obtain ⟨K', hK', hxK'⟩ := mem_skeleton.1 hx'
  rw [List.mem_append, List.mem_cons] at hK'
  rcases hK' with hK' | rfl | hK'
  · exact (h.disjoint_inside_cell (List.mem_append.2 (Or.inl hK'))).le_bot
      ⟨hx, subset_cell _ hxK'⟩
  · exact (disjoint_inside _).le_bot ⟨hx, hxK'⟩
  · exact (h.disjoint_inside_cell (List.mem_append.2 (Or.inr hK'))).le_bot
      ⟨hx, subset_cell _ hxK'⟩

/-- The curve `J` lies on the curves of any cell decomposition of its cell. -/
theorem IsCellDecomposition.subset_skeleton {l : List (Set ℂ)} (h : IsCellDecomposition J l)
    (hJ : IsJordanCurve J) : J ⊆ skeleton l := by
  intro x hx
  have hx' : x ∈ ⋃ K ∈ l, cell K := by rw [h.2.1]; exact subset_cell J hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨K, hK, hxK⟩ := hx'
  rcases hxK with hxK | hxK
  · exfalso
    have : inside K ⊆ inside J :=
      hJ.subset_inside_of_isOpen (h.1 K hK).isOpen_inside
        ((inside_subset_cell K).trans (h.cell_subset hK))
    exact (disjoint_inside J).le_bot ⟨this hxK, hx⟩
  · exact mem_skeleton.2 ⟨K, hK, hxK⟩

/-- A set that is an arc is the homeomorphic image of any other arc, end points to end points. -/
theorem IsArc.exists_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    {A : Set X} {p q : X} {B : Set Y} {p' q' : Y} (hA : IsArc A p q) (hB : IsArc B p' q') :
    ∃ g : X → Y, ContinuousOn g A ∧ InjOn g A ∧ g '' A = B ∧ g p = p' ∧ g q = q' := by
  obtain ⟨α, hα, hαinj, rfl, rfl, rfl⟩ := hA
  obtain ⟨β, hβ, hβinj, rfl, rfl, rfl⟩ := hB
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hinv : ContinuousOn (Function.invFunOn α (Icc 0 1)) (α '' Icc 0 1) :=
    continuousOn_invFunOn isCompact_Icc hα hαinj
  have hleft : LeftInvOn (Function.invFunOn α (Icc 0 1)) α (Icc 0 1) := hαinj.leftInvOn_invFunOn
  have hmaps : MapsTo (Function.invFunOn α (Icc 0 1)) (α '' Icc 0 1) (Icc 0 1) := by
    rintro _ ⟨t, ht, rfl⟩
    rw [hleft ht]; exact ht
  refine ⟨β ∘ Function.invFunOn α (Icc 0 1), hβ.comp hinv hmaps, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    simp only [Function.comp_apply, hleft hs, hleft ht] at hst
    rw [hβinj hs ht hst]
  · rw [image_comp, hαinj.invFunOn_image Subset.rfl]
  · simp only [Function.comp_apply, hleft h0]
  · simp only [Function.comp_apply, hleft h1]

/-- Crosscuts with prescribed end points exist. -/
theorem IsJordanCurve.exists_crosscut {K : Set ℂ} (hK : IsJordanCurve K) {p q : ℂ} (hp : p ∈ K)
    (hq : q ∈ K) (hpq : p ≠ q) : ∃ L, IsArc L p q ∧ L ⊆ inside K ∪ {p, q} := by
  obtain ⟨γ, hγ, hinj, rfl⟩ := hK
  exact exists_isArc_crosscut_inside hγ hinj hp hq hpq

/-- A list of pairs of Jordan curves is a *pairing* of the cells of `J` and `J'` along the map
`h₀` if the first members bound a cell decomposition of the cell of `J`, the second members bound
a cell decomposition of the cell of `J'`, and some map that is continuous and injective on the
union of the first members and agrees with `h₀` on `J` maps each first member onto the
corresponding second member. -/
def IsPairing (J J' : Set ℂ) (h₀ : ℂ → ℂ) (l : List (Set ℂ × Set ℂ)) : Prop :=
  IsJordanCurve J ∧ IsJordanCurve J' ∧ IsCellDecomposition J (l.map Prod.fst) ∧
    IsCellDecomposition J' (l.map Prod.snd) ∧
    ∃ h : ℂ → ℂ, ContinuousOn h (skeleton (l.map Prod.fst)) ∧
      InjOn h (skeleton (l.map Prod.fst)) ∧ (∀ c ∈ l, h '' c.1 = c.2) ∧ EqOn h h₀ J

/-- The pairing with one pair. -/
theorem isPairing_singleton (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J')
    (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J) (himg : h₀ '' J = J') :
    IsPairing J J' h₀ [(J, J')] := by
  refine ⟨hJ, hJ', isCellDecomposition_singleton hJ, isCellDecomposition_singleton hJ', h₀, ?_, ?_,
    ?_, fun x _ => rfl⟩
  · simpa using hc
  · simpa using hinj
  · intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    exact himg

/-- The map of a pairing sends the union of the first members onto the union of the second. -/
theorem image_skeleton_map {l : List (Set ℂ × Set ℂ)} {h : ℂ → ℂ}
    (himg : ∀ c ∈ l, h '' c.1 = c.2) :
    h '' skeleton (l.map Prod.fst) = skeleton (l.map Prod.snd) := by
  ext y
  simp only [mem_image, mem_skeleton, List.mem_map]
  constructor
  · rintro ⟨x, ⟨_, ⟨c, hc, rfl⟩, hx⟩, rfl⟩
    exact ⟨c.2, ⟨c, hc, rfl⟩, by rw [← himg c hc]; exact mem_image_of_mem h hx⟩
  · rintro ⟨_, ⟨c, hc, rfl⟩, hy⟩
    rw [← himg c hc] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨c.1, ⟨c, hc, rfl⟩, hx⟩, rfl⟩

/-- **Answering a crosscut.** If a cell of a pairing is cut along a crosscut, the partner cell
has a crosscut such that the four new cells, paired in the obvious way, give a pairing again. -/
theorem IsPairing.cut {l₁ l₂ : List (Set ℂ × Set ℂ)} {K K' K₁ K₂ L : Set ℂ} {p q : ℂ}
    (h : IsPairing J J' h₀ (l₁ ++ (K, K') :: l₂)) (hc : IsCut K K₁ K₂ L p q) :
    ∃ (K₁' K₂' L' : Set ℂ) (p' q' : ℂ), IsCut K' K₁' K₂' L' p' q' ∧
      IsPairing J J' h₀ (l₁ ++ (K₁ ∪ L, K₁' ∪ L') :: (K₂ ∪ L, K₂' ∪ L') :: l₂) := by
  classical
  obtain ⟨hJ, hJ', hd, hd', h, hcont, hinj, himg, hh₀⟩ := h
  have himgΓ := image_skeleton_map himg
  simp only [List.map_append, List.map_cons] at hd hd' hcont hinj himgΓ
  set Γ := skeleton (l₁.map Prod.fst ++ K :: l₂.map Prod.fst) with hΓ
  set Γ' := skeleton (l₁.map Prod.snd ++ K' :: l₂.map Prod.snd) with hΓ'
  have hKΓ : K ⊆ Γ := subset_skeleton (by simp)
  have hK' : h '' K = K' := himg (K, K') (by simp)
  have hK'J : IsJordanCurve K' := hd'.1 K' (by simp)
  have hpK : p ∈ K := hc.left_mem
  have hqK : q ∈ K := hc.right_mem
  have hK₁Γ : K₁ ⊆ Γ := hc.left_subset.trans hKΓ
  have hK₂Γ : K₂ ⊆ Γ := hc.right_subset.trans hKΓ
  have hpq' : h p ≠ h q := fun heq => hc.arc.ne (hinj (hKΓ hpK) (hKΓ hqK) heq)
  have hp'K' : h p ∈ K' := hK' ▸ mem_image_of_mem h hpK
  have hq'K' : h q ∈ K' := hK' ▸ mem_image_of_mem h hqK
  obtain ⟨L', hL', hL'sub⟩ := hK'J.exists_crosscut hp'K' hq'K' hpq'
  have hc' : IsCut K' (h '' K₁) (h '' K₂) L' (h p) (h q) := by
    refine ⟨hK'J, hc.left.image (hcont.mono hK₁Γ) (hinj.mono hK₁Γ),
      hc.right.image (hcont.mono hK₂Γ) (hinj.mono hK₂Γ), ?_, ?_, hL', hL'sub⟩
    · rw [← image_union, hc.union_eq, hK']
    · rw [← hinj.image_inter hK₁Γ hK₂Γ, hc.inter_eq, image_pair]
  obtain ⟨g, hgc, hginj, hgimg, hgp, hgq⟩ := hc.arc.exists_map hL'
  -- the crosscut meets the old curves in its end points only
  have hLΓ : ∀ z ∈ L, z ∈ Γ → z = p ∨ z = q := by
    intro z hzL hzΓ
    by_contra hcon
    have hz : z ∈ inside K := hc.arc_diff_subset ⟨hzL, fun h' => hcon (by simpa using h')⟩
    exact hd.disjoint_inside_skeleton.le_bot ⟨hz, hzΓ⟩
  have hnew : ∀ z ∈ Γ, (if z ∈ L then g z else h z) = h z := by
    intro z hz
    split_ifs with hzL
    · rcases hLΓ z hzL hz with rfl | rfl
      · exact hgp
      · exact hgq
    · rfl
  have hginside : ∀ y ∈ L, y ∉ Γ → g y ∈ inside K' := by
    intro y hyL hyΓ
    refine hc'.arc_diff_subset ⟨hgimg ▸ mem_image_of_mem g hyL, ?_⟩
    rintro (h' | h')
    · rw [← hgp] at h'
      exact hyΓ (hginj hyL hc.arc.left_mem h' ▸ hKΓ hpK)
    · rw [mem_singleton_iff, ← hgq] at h'
      exact hyΓ (hginj hyL hc.arc.right_mem h' ▸ hKΓ hqK)
  have hhΓ' : ∀ x ∈ Γ, h x ∈ Γ' := fun x hx => himgΓ ▸ mem_image_of_mem h hx
  have hΓnew : skeleton (l₁.map Prod.fst ++ (K₁ ∪ L) :: (K₂ ∪ L) :: l₂.map Prod.fst) = Γ ∪ L := by
    rw [hΓ]
    simp only [skeleton_append, skeleton_cons]
    rw [← hc.union_eq]
    ext x
    simp only [mem_union]
    tauto
  have hΓclosed : IsClosed Γ := by
    refine (isCompact_skeleton fun K'' hK'' => ?_).isClosed
    exact (hd.1 K'' hK'').isCompact
  refine ⟨h '' K₁, h '' K₂, L', h p, h q, hc', hJ, hJ', ?_, ?_,
    fun z => if z ∈ L then g z else h z, ?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, List.map_cons]
    exact hd.cut hc
  · simp only [List.map_append, List.map_cons]
    exact hd'.cut hc'
  · simp only [List.map_append, List.map_cons]
    rw [hΓnew]
    exact (hcont.congr hnew).union_of_isClosed (hgc.congr fun z hz => if_pos hz) hΓclosed
      hc.arc.isCompact.isClosed
  · simp only [List.map_append, List.map_cons]
    rw [hΓnew]
    have key : ∀ x ∈ Γ ∪ L, (x ∈ Γ ∧ (if x ∈ L then g x else h x) = h x) ∨
        (x ∈ L ∧ x ∉ Γ ∧ (if x ∈ L then g x else h x) = g x) := by
      intro x hx
      by_cases hxΓ : x ∈ Γ
      · exact Or.inl ⟨hxΓ, hnew x hxΓ⟩
      · have hxL : x ∈ L := hx.resolve_left hxΓ
        exact Or.inr ⟨hxL, hxΓ, if_pos hxL⟩
    intro x hx y hy hxy
    simp only at hxy
    rcases key x hx with ⟨hxΓ, ex⟩ | ⟨hxL, hxΓ, ex⟩ <;>
      rcases key y hy with ⟨hyΓ, ey⟩ | ⟨hyL, hyΓ, ey⟩
    · rw [ex, ey] at hxy
      exact hinj hxΓ hyΓ hxy
    · rw [ex, ey] at hxy
      exact absurd (hd'.disjoint_inside_skeleton.le_bot
        ⟨hginside y hyL hyΓ, hxy ▸ hhΓ' x hxΓ⟩) id
    · rw [ex, ey] at hxy
      exact absurd (hd'.disjoint_inside_skeleton.le_bot
        ⟨hginside x hxL hxΓ, hxy ▸ hhΓ' y hyΓ⟩) id
    · rw [ex, ey] at hxy
      exact hginj hxL hyL hxy
  · have hold : ∀ c ∈ l₁ ++ l₂, (fun z => if z ∈ L then g z else h z) '' c.1 = c.2 := by
      intro c hc
      have hcl : c ∈ l₁ ++ (K, K') :: l₂ := by
        rw [List.mem_append] at hc ⊢
        exact hc.imp_right (List.mem_cons_of_mem _)
      have hcΓ : c.1 ⊆ Γ := subset_skeleton (by
        rw [← List.map_cons (f := Prod.fst) (a := (K, K')), ← List.map_append]
        exact List.mem_map_of_mem hcl)
      rw [← himg c hcl]
      exact image_congr fun z hz => hnew z (hcΓ hz)
    have hL : (fun z => if z ∈ L then g z else h z) '' L = L' := by
      rw [← hgimg]
      exact image_congr fun z hz => if_pos hz
    intro c hc
    simp only [List.mem_append, List.mem_cons] at hc
    rcases hc with hc | rfl | rfl | hc
    · exact hold c (List.mem_append.2 (Or.inl hc))
    · rw [image_union, hL]
      congr 1
      exact image_congr fun z hz => hnew z (hK₁Γ hz)
    · rw [image_union, hL]
      congr 1
      exact image_congr fun z hz => hnew z (hK₂Γ hz)
    · exact hold c (List.mem_append.2 (Or.inr hc))
  · intro z hz
    have hzΓ : z ∈ Γ := hd.subset_skeleton hJ hz
    simp only
    rw [hnew z hzΓ]
    exact hh₀ hz

/-- A subdivision of one cell on the first side extends to a pairing. -/
theorem IsPairing.exists_refine_cell {Φ : Set ℂ → Prop} {K : Set ℂ} (hK : Divisible Φ K) :
    ∀ {l₁ l₂ : List (Set ℂ × Set ℂ)} {K' : Set ℂ}, IsPairing J J' h₀ (l₁ ++ (K, K') :: l₂) →
      ∃ m : List (Set ℂ × Set ℂ), IsPairing J J' h₀ (l₁ ++ m ++ l₂) ∧
        ∀ c ∈ m, Φ c.1 ∧ cell c.1 ⊆ cell K ∧ cell c.2 ⊆ cell K' := by
  induction hK with
  | leaf hJ hΦ =>
    intro l₁ l₂ K' h
    refine ⟨[(_, K')], by simpa using h, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact ⟨hΦ, Subset.rfl, Subset.rfl⟩
  | cut hc _ _ ih₁ ih₂ =>
    intro l₁ l₂ K' h
    obtain ⟨K₁', K₂', L', p', q', hc', hP⟩ := h.cut hc
    obtain ⟨m₁, hP₁, hm₁⟩ := ih₁ hP
    obtain ⟨m₂, hP₂, hm₂⟩ := ih₂ hP₁
    refine ⟨m₁ ++ m₂, by simpa [List.append_assoc] using hP₂, fun c hc'' => ?_⟩
    rcases List.mem_append.1 hc'' with hcm | hcm
    · exact ⟨(hm₁ c hcm).1, (hm₁ c hcm).2.1.trans hc.cell_left_subset,
        (hm₁ c hcm).2.2.trans hc'.cell_left_subset⟩
    · exact ⟨(hm₂ c hcm).1, (hm₂ c hcm).2.1.trans hc.cell_right_subset,
        (hm₂ c hcm).2.2.trans hc'.cell_right_subset⟩

/-- If every Jordan cell can be subdivided into cells with the property `Φ`, every pairing has a
finer pairing all of whose first members have the property `Φ`. -/
theorem IsPairing.exists_refine {Φ : Set ℂ → Prop} (hΦ : ∀ K, IsJordanCurve K → Divisible Φ K)
    {l : List (Set ℂ × Set ℂ)} (h : IsPairing J J' h₀ l) :
    ∃ l' : List (Set ℂ × Set ℂ), IsPairing J J' h₀ l' ∧ (∀ c ∈ l', Φ c.1) ∧
      ∀ c ∈ l', ∃ d ∈ l, cell c.1 ⊆ cell d.1 ∧ cell c.2 ⊆ cell d.2 := by
  have key : ∀ todo done : List (Set ℂ × Set ℂ), IsPairing J J' h₀ (done ++ todo) →
      ∃ m : List (Set ℂ × Set ℂ), IsPairing J J' h₀ (done ++ m) ∧
        ∀ c ∈ m, Φ c.1 ∧ ∃ d ∈ todo, cell c.1 ⊆ cell d.1 ∧ cell c.2 ⊆ cell d.2 := by
    intro todo
    induction todo with
    | nil => exact fun done h => ⟨[], h, fun c hc => absurd hc (List.not_mem_nil)⟩
    | cons d t ih =>
      intro done h
      obtain ⟨K, K'⟩ := d
      have hKJ : IsJordanCurve K := h.2.2.1.1 K (by simp)
      obtain ⟨m₁, hP₁, hm₁⟩ := IsPairing.exists_refine_cell (hΦ K hKJ) h
      obtain ⟨m₂, hP₂, hm₂⟩ := ih (done ++ m₁) hP₁
      refine ⟨m₁ ++ m₂, by simpa [List.append_assoc] using hP₂, fun c hc => ?_⟩
      rcases List.mem_append.1 hc with hcm | hcm
      · exact ⟨(hm₁ c hcm).1, (K, K'), List.mem_cons_self .., (hm₁ c hcm).2⟩
      · obtain ⟨hΦc, d, hd, hsub⟩ := hm₂ c hcm
        exact ⟨hΦc, d, List.mem_cons_of_mem _ hd, hsub⟩
  obtain ⟨m, hP, hm⟩ := key l [] (by simpa using h)
  exact ⟨m, by simpa using hP, fun c hc => (hm c hc).1, fun c hc => (hm c hc).2⟩

/-- Exchanging the two sides of a pairing. -/
theorem IsPairing.swap {l : List (Set ℂ × Set ℂ)} {k₀ : ℂ → ℂ} (h : IsPairing J J' h₀ l)
    (hk₀ : ∀ x ∈ J, k₀ (h₀ x) = x) (himg₀ : h₀ '' J = J') :
    IsPairing J' J k₀ (l.map Prod.swap) := by
  obtain ⟨hJ, hJ', hd, hd', h, hcont, hinj, himg, hh₀⟩ := h
  have himgΓ := image_skeleton_map himg
  have h1 : (l.map Prod.swap).map Prod.fst = l.map Prod.snd := by
    rw [List.map_map]; rfl
  have h2 : (l.map Prod.swap).map Prod.snd = l.map Prod.fst := by
    rw [List.map_map]; rfl
  have hΓc : IsCompact (skeleton (l.map Prod.fst)) :=
    isCompact_skeleton fun K hK => (hd.1 K hK).isCompact
  have hleft : LeftInvOn (Function.invFunOn h (skeleton (l.map Prod.fst))) h
      (skeleton (l.map Prod.fst)) := hinj.leftInvOn_invFunOn
  refine ⟨hJ', hJ, by rwa [h1], by rwa [h2],
    Function.invFunOn h (skeleton (l.map Prod.fst)), ?_, ?_, ?_, ?_⟩
  · rw [h1, ← himgΓ]
    exact continuousOn_invFunOn hΓc hcont hinj
  · rw [h1, ← himgΓ]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [hleft hx, hleft hy] at hxy
    rw [hxy]
  · intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    change Function.invFunOn h (skeleton (l.map Prod.fst)) '' d.2 = d.1
    rw [← himg d hd]
    exact hinj.invFunOn_image (subset_skeleton (List.mem_map_of_mem hd))
  · intro y hy
    rw [← himg₀] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hh₀ hx, hleft (hd.subset_skeleton hJ hx), hh₀ hx, hk₀ x hx]

/-- In a pairing, two cells on the first side meet if and only if their partners meet. -/
theorem IsPairing.inter_nonempty_iff {l : List (Set ℂ × Set ℂ)} (h : IsPairing J J' h₀ l)
    {c d : Set ℂ × Set ℂ} (hc : c ∈ l) (hd : d ∈ l) :
    (cell c.1 ∩ cell d.1).Nonempty ↔ (cell c.2 ∩ cell d.2).Nonempty := by
  obtain ⟨hJ, hJ', hdec, hdec', h, hcont, hinj, himg, hh₀⟩ := h
  have hP := (List.pairwise_map.1 hdec.2.2).and (List.pairwise_map.1 hdec'.2.2)
  have hsymm : Std.Symm fun c d : Set ℂ × Set ℂ =>
      ((cell c.1 ∩ cell d.1).Nonempty ↔ (cell c.2 ∩ cell d.2).Nonempty) :=
    ⟨fun c d hcd => by rw [inter_comm, hcd, inter_comm]⟩
  refine List.Pairwise.forall_of_forall (R := fun c d : Set ℂ × Set ℂ =>
      ((cell c.1 ∩ cell d.1).Nonempty ↔ (cell c.2 ∩ cell d.2).Nonempty)) (fun c hc => ?_)
    (hP.imp_of_mem fun {c d} hc hd hR => ?_) hc hd
  · have h1 : (c.1).Nonempty := (hdec.1 c.1 (List.mem_map_of_mem hc)).nonempty
    have h2 : (c.2).Nonempty := (hdec'.1 c.2 (List.mem_map_of_mem hc)).nonempty
    simp only [inter_self]
    exact ⟨fun _ => h2.mono (subset_cell _), fun _ => h1.mono (subset_cell _)⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hR
    have hcΓ : c.1 ⊆ skeleton (l.map Prod.fst) := subset_skeleton (List.mem_map_of_mem hc)
    have hdΓ : d.1 ⊆ skeleton (l.map Prod.fst) := subset_skeleton (List.mem_map_of_mem hd)
    constructor
    · rintro ⟨x, hxc, hxd⟩
      have hxc' : x ∈ c.1 := hxc.resolve_left fun hx => h1.le_bot ⟨hx, hxd⟩
      have hxd' : x ∈ d.1 := hxd.resolve_left fun hx => h2.le_bot ⟨hx, hxc⟩
      exact ⟨h x, subset_cell _ (himg c hc ▸ mem_image_of_mem h hxc'),
        subset_cell _ (himg d hd ▸ mem_image_of_mem h hxd')⟩
    · rintro ⟨y, hyc, hyd⟩
      have hyc' : y ∈ c.2 := hyc.resolve_left fun hy => h3.le_bot ⟨hy, hyd⟩
      have hyd' : y ∈ d.2 := hyd.resolve_left fun hy => h4.le_bot ⟨hy, hyc⟩
      rw [← himg c hc] at hyc'
      rw [← himg d hd] at hyd'
      obtain ⟨x, hx, rfl⟩ := hyc'
      obtain ⟨x', hx', hxx'⟩ := hyd'
      have : x' = x := hinj (hdΓ hx') (hcΓ hx) hxx'
      exact ⟨x, subset_cell _ hx, subset_cell _ (this ▸ hx')⟩

/-- In a pairing, every point of the curve `J` and its image under `h₀` lie in partner cells. -/
theorem IsPairing.exists_mem_cell {l : List (Set ℂ × Set ℂ)} (h : IsPairing J J' h₀ l) {x : ℂ}
    (hx : x ∈ J) : ∃ c ∈ l, x ∈ cell c.1 ∧ h₀ x ∈ cell c.2 := by
  obtain ⟨hJ, hJ', hdec, hdec', h, hcont, hinj, himg, hh₀⟩ := h
  obtain ⟨K, hK, hxK⟩ := mem_skeleton.1 (hdec.subset_skeleton hJ hx)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hK
  exact ⟨c, hc, subset_cell _ hxK, subset_cell _ (hh₀ hx ▸ himg c hc ▸ mem_image_of_mem h hxK)⟩

/-! ### The extension -/

/-- Every pairing has a finer pairing all of whose cells, on both sides, have diameter less than
`ε`, provided Jordan cells can be subdivided into small cells. -/
theorem IsPairing.exists_refine_dist_lt
    (hMesh : ∀ K, IsJordanCurve K → ∀ ε > 0,
      Divisible (fun K' => ∀ x ∈ cell K', ∀ y ∈ cell K', dist x y < ε) K)
    {l : List (Set ℂ × Set ℂ)} (h : IsPairing J J' h₀ l) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') {ε : ℝ} (hε : 0 < ε) :
    ∃ l' : List (Set ℂ × Set ℂ), IsPairing J J' h₀ l' ∧
      (∀ c ∈ l', (∀ x ∈ cell c.1, ∀ y ∈ cell c.1, dist x y < ε) ∧
        ∀ x ∈ cell c.2, ∀ y ∈ cell c.2, dist x y < ε) ∧
      ∀ c ∈ l', ∃ d ∈ l, cell c.1 ⊆ cell d.1 ∧ cell c.2 ⊆ cell d.2 := by
  obtain ⟨l₁, hP₁, hΦ₁, href₁⟩ := h.exists_refine fun K hK => hMesh K hK ε hε
  have hk₀ : ∀ x ∈ J, Function.invFunOn h₀ J (h₀ x) = x := hinj.leftInvOn_invFunOn
  have hP₁' := hP₁.swap hk₀ himg
  obtain ⟨l₂, hP₂, hΦ₂, href₂⟩ := hP₁'.exists_refine fun K hK => hMesh K hK ε hε
  have hk₀' : ∀ y ∈ J', h₀ (Function.invFunOn h₀ J y) = y := by
    intro y hy
    rw [← himg] at hy
    exact Function.invFunOn_eq hy
  have himg' : Function.invFunOn h₀ J '' J' = J := by
    rw [← himg]
    exact hinj.invFunOn_image Subset.rfl
  have hP₃ := hP₂.swap hk₀' himg'
  refine ⟨l₂.map Prod.swap, hP₃, fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, hsub1, hsub2⟩ := href₂ d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    refine ⟨fun x hx y hy => hΦ₁ f hf x (hsub2 hx) y (hsub2 hy), hΦ₂ d hd⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hc
    obtain ⟨e, he, hsub1, hsub2⟩ := href₂ d hd
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 he
    obtain ⟨g, hg, hsub3, hsub4⟩ := href₁ f hf
    exact ⟨g, hg, hsub2.trans hsub3, hsub1.trans hsub4⟩

/-- **The Schoenflies theorem**, assuming that Jordan cells can be subdivided into small cells:
a homeomorphism between two Jordan curves extends to a homeomorphism between their cells. -/
theorem exists_homeomorph_cell_of_mesh
    (hMesh : ∀ K, IsJordanCurve K → ∀ ε > 0,
      Divisible (fun K' => ∀ x ∈ cell K', ∀ y ∈ cell K', dist x y < ε) K)
    (hJ : IsJordanCurve J) (hJ' : IsJordanCurve J') (hc : ContinuousOn h₀ J) (hinj : InjOn h₀ J)
    (himg : h₀ '' J = J') :
    ∃ H : ℂ → ℂ, ContinuousOn H (cell J) ∧ InjOn H (cell J) ∧ H '' cell J = cell J' ∧
      EqOn H h₀ J := by
  obtain ⟨f, hfP, hfR⟩ := exists_seq_of_forall_exists_succ
    (P := fun (n : ℕ) (l : List (Set ℂ × Set ℂ)) => IsPairing J J' h₀ l ∧
      ∀ c ∈ l, (∀ x ∈ cell c.1, ∀ y ∈ cell c.1, dist x y < 1 / ((n : ℝ) + 1)) ∧
        ∀ x ∈ cell c.2, ∀ y ∈ cell c.2, dist x y < 1 / ((n : ℝ) + 1))
    (R := fun _ l l' => ∀ c ∈ l', ∃ d ∈ l, cell c.1 ⊆ cell d.1 ∧ cell c.2 ⊆ cell d.2)
    (by
      obtain ⟨l, hP, hsmall, -⟩ := (isPairing_singleton hJ hJ' hc hinj himg).exists_refine_dist_lt
        hMesh hinj himg (ε := 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)
      exact ⟨l, hP, hsmall⟩)
    (by
      rintro n l ⟨hP, -⟩
      obtain ⟨l', hP', hsmall, href⟩ := hP.exists_refine_dist_lt hMesh hinj himg
        (ε := 1 / (((n + 1 : ℕ) : ℝ) + 1)) (by positivity)
      exact ⟨l', ⟨hP', hsmall⟩, href⟩)
  set C : ℕ → List (Set ℂ × Set ℂ) := fun n => (f n).map fun c => (cell c.1, cell c.2) with hC
  have hmemC : ∀ n (c : Set ℂ × Set ℂ), c ∈ C n ↔ ∃ d ∈ f n, (cell d.1, cell d.2) = c :=
    fun n c => List.mem_map
  have hcover : ∀ n, ⋃ c ∈ C n, c.1 = cell J := by
    intro n
    rw [← (hfP n).1.2.2.1.2.1]
    ext x
    simp only [mem_iUnion, exists_prop, hmemC, List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d.1, ⟨d, hd, rfl⟩, hx⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, hx⟩
  have hcover' : ∀ n, ⋃ c ∈ C n, c.2 = cell J' := by
    intro n
    rw [← (hfP n).1.2.2.2.1.2.1]
    ext x
    simp only [mem_iUnion, exists_prop, hmemC, List.mem_map]
    constructor
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨d.2, ⟨d, hd, rfl⟩, hx⟩
    · rintro ⟨_, ⟨d, hd, rfl⟩, hx⟩
      exact ⟨_, ⟨d, hd, rfl⟩, hx⟩
  obtain ⟨H, hHc, hHinj, hHimg, hHrel⟩ := exists_homeomorph_of_cells (C := C) hJ.isCompact_cell
    hJ'.isCompact_cell
    (by
      intro n c hc
      obtain ⟨d, hd, rfl⟩ := (hmemC n c).1 hc
      exact ⟨((hfP n).1.2.2.1.1 d.1 (List.mem_map_of_mem hd)).isCompact_cell.isClosed,
        ((hfP n).1.2.2.2.1.1 d.2 (List.mem_map_of_mem hd)).isCompact_cell.isClosed⟩)
    hcover hcover'
    (by
      intro n c hc d hd
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      obtain ⟨d', hd', rfl⟩ := (hmemC n d).1 hd
      exact (hfP n).1.inter_nonempty_iff hc' hd')
    (by
      intro n c hc
      obtain ⟨c', hc', rfl⟩ := (hmemC (n + 1) c).1 hc
      obtain ⟨d, hd, h1, h2⟩ := hfR n c' hc'
      exact ⟨_, (hmemC n _).2 ⟨d, hd, rfl⟩, h1, h2⟩)
    (by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun c hc x hx x' hx' => ?_⟩
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      exact (((hfP n).2 c' hc').1 x hx x' hx').trans hn)
    (by
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      refine ⟨n, fun c hc x hx x' hx' => ?_⟩
      obtain ⟨c', hc', rfl⟩ := (hmemC n c).1 hc
      exact (((hfP n).2 c' hc').2 x hx x' hx').trans hn)
  refine ⟨H, hHc, hHinj, hHimg, fun x hx => hHrel x (subset_cell J hx) (h₀ x) fun n => ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := (hfP n).1.exists_mem_cell hx
  exact ⟨_, (hmemC n _).2 ⟨c, hc, rfl⟩, h1, h2⟩

end Jordan
