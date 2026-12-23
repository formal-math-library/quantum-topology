/-
Chains of vertex moves that carry the polygons of a configuration onto nearby polygons.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Value

/-!
# Chains of vertex moves

A polygonal strand is carried onto a polygon with as many vertices by inserting each new vertex
and deleting the old one, and to the straight strand by deleting its vertices.  If the triangles
stay in a set apart from the other strands and from an additional string, the value of the string
is kept.

## Main results

* `LinkHomotopy.exists_shift`: a polygon onto a nearby one.
* `LinkHomotopy.exists_change_all`: all polygons, one after another.
* `LinkHomotopy.exists_grow_shrink`: polygons in a convex set and their chords.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

variable {n : ℕ} {q : Fin n → ℂ} {z : ℂ} {G : Type*} [Group G] {A : Fin n → Subgroup G}
  [∀ j, (A j).Normal] (hA : ∀ j, ∀ a ∈ A j, ∀ b ∈ A j, Commute a b)
  {c₀ : ℂ × ℝ → ℂ × ℝ → G} {γ : Path ((z, 0) : ℂ × ℝ) (z, 1)} {g : G}

omit [∀ j, (A j).Normal] in
/-- Replacing one strand inside a set apart from the others and the string. -/
theorem exists_replace {c : Config q} {i : Fin n} {N : Set (ℂ × ℝ)} (hN : Disjoint N (c.others i))
    (hγN : Disjoint N (range γ)) (ho : outside q z ⊆ (⋃ j, c.extended j)ᶜ)
    (hγ : ∀ t, γ t ∈ (⋃ j, c.extended j)ᶜ) (l : List (ℂ × ℝ))
    (hl : ∀ u ∈ l, u ∈ innerCylinder)
    (hr : range (poly ((q i, 0) : ℂ × ℝ) l (q i, 1)) ⊆ N) :
    ∃ c' : Config q, c'.path i = poly _ l _ ∧ (∀ j, j ≠ i → c'.path j = c.path j) ∧
      (∀ t, γ t ∈ (⋃ j, c'.extended j)ᶜ) ∧ outside q z ⊆ (⋃ j, c'.extended j)ᶜ := by
  have hcyl : ∀ t, poly ((q i, 0) : ℂ × ℝ) l (q i, 1) t ∈ cylinder := fun t =>
    poly_mem_of_convex convex_cylinder (by simpa using c.mem i 0)
      (fun u hu => innerCylinder_subset (hl u hu)) (by simpa using c.mem i 1) t
  let c' := c.update i (poly _ l _)
    (fun t => ⟨hcyl t, Set.disjoint_left.1 hN (hr (mem_range_self t))⟩) (poly_height_mem_of_inner hl)
  have hi : c'.path i = poly _ l _ := Function.update_self _ _ _
  have hj : ∀ j, j ≠ i → c'.path j = c.path j := fun j h => Function.update_of_ne h _ _
  have hsub : ∀ w, w ∈ (⋃ j, c'.extended j) → w ∈ (⋃ j, c.extended j) ∨
      w ∈ range (poly ((q i, 0) : ℂ × ℝ) l (q i, 1)) := by
    intro w hw
    obtain ⟨j, h | h⟩ := mem_iUnion.1 hw
    · by_cases e : j = i
      · subst e; exact Or.inr (hi ▸ h)
      · exact Or.inl (mem_iUnion.2 ⟨j, Or.inl (hj j e ▸ h)⟩)
    · exact Or.inl (mem_iUnion.2 ⟨j, Or.inr h⟩)
  refine ⟨c', hi, hj, fun t h => (hsub _ h).elim (hγ t) fun h =>
    Set.disjoint_left.1 hγN (hr h) (mem_range_self t), fun w hw h => (hsub w h).elim (ho hw) ?_⟩
  intro h
  obtain ⟨t, rfl⟩ := h
  rcases hw.1 (hcyl t) with e | e <;>
    refine Set.disjoint_left.1 hγN (hr (mem_range_self t)) ?_
  exacts [⟨0, γ.source.trans e.symm⟩, ⟨1, γ.target.trans e.symm⟩]

/-- The data of a strand before a step of a chain. -/
structure ChainData (c : Config q) (i : Fin n) (A : Fin n → Subgroup G)
    (c₀ : ℂ × ℝ → ℂ × ℝ → G) (γ : Path ((z, 0) : ℂ × ℝ) (z, 1)) (g : G) (N : Set (ℂ × ℝ))
    (l : List (ℂ × ℝ)) : Prop where
  path_eq : c.path i = poly _ l _
  subset : range (c.path i) ⊆ N
  others : Disjoint N (c.others i)
  string : Disjoint N (range γ)
  value : HasValue A q c₀ c.extended γ g

omit [∀ j, (A j).Normal] in
/-- The other strands of a configuration that differs in one strand. -/
theorem others_congr {c c' : Config q} {i : Fin n} (h : ∀ j, j ≠ i → c'.path j = c.path j) :
    c'.others i = c.others i := by
  ext w
  simp only [Config.mem_others]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [h j hj]

include hA

/-- One vertex move inside a set apart from the other strands and the string. -/
theorem ChainData.step {c : Config q} {i : Fin n} {P : Finset (ℂ × ℝ)} {N : Set (ℂ × ℝ)}
    (hP : IsGeneric P) (h4 : 4 ≤ P.card) (hi : q i ∈ Metric.ball (0 : ℂ) 1)
    {l₁ : List (ℂ × ℝ)} {v : ℂ × ℝ} {l₂ : List (ℂ × ℝ)} {x y : ℂ × ℝ}
    (hx : x = (((q i, 0) : ℂ × ℝ) :: l₁).getLast (List.cons_ne_nil _ _))
    (hy : y = (l₂ ++ [((q i, 1) : ℂ × ℝ)]).head (by simp))
    (hmem : ∀ u ∈ ((q i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((q i, 1) : ℂ × ℝ)]), u ∈ P)
    (hnodup : (((q i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((q i, 1) : ℂ × ℝ)])).Nodup)
    (hin : ∀ u ∈ l₁ ++ v :: l₂, u ∈ innerCylinder) (hhull : convexHull ℝ {x, v, y} ⊆ N) :
    (ChainData c i A c₀ γ g N (l₁ ++ l₂) → ∃ c' : Config q,
      ChainData c' i A c₀ γ g N (l₁ ++ v :: l₂) ∧ ∀ j, j ≠ i → c'.path j = c.path j) ∧
    (ChainData c i A c₀ γ g N (l₁ ++ v :: l₂) → ∃ c' : Config q,
      ChainData c' i A c₀ γ g N (l₁ ++ l₂) ∧ ∀ j, j ≠ i → c'.path j = c.path j) := by
  classical
  have hv : v ∈ cylinder := innerCylinder_subset (hin v (by simp))
  have hcyl : ∀ u ∈ ((q i, 0) : ℂ × ℝ) :: (l₁ ++ l₂ ++ [((q i, 1) : ℂ × ℝ)]), u ∈ cylinder := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    have hb := Metric.ball_subset_closedBall hi
    rintro u (rfl | (h | h) | rfl)
    exacts [⟨hb, le_rfl, zero_le_one⟩, innerCylinder_subset (hin u (by simp [h])),
      innerCylinder_subset (hin u (by simp [h])), ⟨hb, zero_le_one, le_rfl⟩]
  have hxC : x ∈ cylinder := hcyl x (by
    have := hx ▸ List.getLast_mem (List.cons_ne_nil ((q i, 0) : ℂ × ℝ) l₁)
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto)
  have hyC : y ∈ cylinder := hcyl y (by
    have := hy ▸ List.head_mem (l := l₂ ++ [((q i, 1) : ℂ × ℝ)]) (by simp)
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this ⊢
    tauto)
  have htile : convexHull ℝ ({x, v, y} : Set (ℂ × ℝ)) ⊆ cylinder :=
    convexHull_min (by simp [insert_subset_iff, hxC, hyC, hv]) convex_cylinder
  have hseg : ∀ {r s : ℂ × ℝ}, r ∈ ({x, v, y} : Set (ℂ × ℝ)) → s ∈ ({x, v, y} : Set (ℂ × ℝ)) →
      segment ℝ r s ⊆ convexHull ℝ ({x, v, y} : Set (ℂ × ℝ)) := fun hr hs =>
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hr) (subset_convexHull ℝ _ hs)
  have hsplit := polySet_split (a := ((q i, 0) : ℂ × ℝ)) (b := (q i, 1)) hx hy
  have hsplit' := polySet_split_insert (a := ((q i, 0) : ℂ × ℝ)) (v := v) (b := (q i, 1)) hx hy
  have hD : ∀ l, ChainData c i A c₀ γ g N l → VertexMove c i P l₁ v l₂ x y := fun l H =>
    ⟨hP, h4, hx, hy, hmem, hnodup, hin, hi, fun j hj => Set.disjoint_left.2 fun w hw hwh =>
      Set.disjoint_left.1 H.others (hhull hwh) (Config.mem_others.2 ⟨j, hj, hw⟩)⟩
  constructor <;> intro H
  · have hr : range (poly ((q i, 0) : ℂ × ℝ) (l₁ ++ v :: l₂) (q i, 1)) ⊆ N := by
      have h := H.subset
      rw [H.path_eq, range_poly, hsplit] at h
      rw [range_poly, hsplit']
      exact union_subset (union_subset (subset_union_left.trans (subset_union_left.trans h))
        ((union_subset (hseg (by simp) (by simp)) (hseg (by simp) (by simp))).trans hhull))
        (subset_union_right.trans h)
    obtain ⟨hcl, hγ, ho, hC⟩ := H.value
    obtain ⟨c', hc'i, hc', hγ', ho'⟩ := exists_replace H.others H.string ho hγ _ hin hr
    obtain ⟨S, hS, hM⟩ := exists_isMove_insert (hD _ H) H.path_eq hc'i hc'
    exact ⟨c', ⟨hc'i, hc'i ▸ hr, others_congr hc' ▸ H.others, H.string,
      HasValue.move hA ⟨hcl, hγ, ho, hC⟩ hM (hS ▸ htile) (fun t h => Set.disjoint_left.1 H.string
        (hhull (hS ▸ h)) (mem_range_self t)) hγ' ho'⟩, hc'⟩
  · have hr : range (poly ((q i, 0) : ℂ × ℝ) (l₁ ++ l₂) (q i, 1)) ⊆ N := by
      have h := H.subset
      rw [H.path_eq, range_poly, hsplit'] at h
      rw [range_poly, hsplit]
      exact union_subset (union_subset (subset_union_left.trans (subset_union_left.trans h))
        ((hseg (by simp) (by simp)).trans hhull)) (subset_union_right.trans h)
    obtain ⟨hcl, hγ, ho, hC⟩ := H.value
    have hin' : ∀ u ∈ l₁ ++ l₂, u ∈ innerCylinder := fun u hu => hin u (by
      simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto)
    obtain ⟨c', hc'i, hc', hγ', ho'⟩ := exists_replace H.others H.string ho hγ _ hin' hr
    obtain ⟨S, hS, hM⟩ := exists_isMove_delete (hD _ H) H.path_eq hc'i hc'
    exact ⟨c', ⟨hc'i, hc'i ▸ hr, others_congr hc' ▸ H.others, H.string,
      HasValue.move hA ⟨hcl, hγ, ho, hC⟩ hM (hS ▸ htile) (fun t h => Set.disjoint_left.1 H.string
        (hhull (hS ▸ h)) (mem_range_self t)) hγ' ho'⟩, hc'⟩

omit hA in
/-- The triangles that exchange the vertices `u` for `v` one after another lie in `N`. -/
def Ladder (N : Set (ℂ × ℝ)) : ℂ × ℝ → List (ℂ × ℝ) → List (ℂ × ℝ) → ℂ × ℝ → Prop
  | _, [], [], _ => True
  | a, x :: u, y :: v, b => convexHull ℝ {a, x, y} ⊆ N ∧
      convexHull ℝ {x, y, (u ++ [b]).head (by simp)} ⊆ N ∧ Ladder N y u v b
  | _, _, _, _ => False

/-- **A polygon is carried onto a nearby one.** -/
theorem exists_shift {i : Fin n} {P : Finset (ℂ × ℝ)} {N : Set (ℂ × ℝ)} (hP : IsGeneric P)
    (h4 : 4 ≤ P.card) (hi : q i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ (pre u v : List (ℂ × ℝ)) {a : ℂ × ℝ},
    a = (((q i, 0) : ℂ × ℝ) :: pre).getLast (List.cons_ne_nil _ _) →
    Ladder N a u v (q i, 1) →
    (∀ r ∈ ((q i, 0) : ℂ × ℝ) :: (pre ++ u ++ v ++ [((q i, 1) : ℂ × ℝ)]), r ∈ P) →
    (((q i, 0) : ℂ × ℝ) :: (pre ++ u ++ v ++ [((q i, 1) : ℂ × ℝ)])).Nodup →
    (∀ r ∈ pre ++ u ++ v, r ∈ innerCylinder) → ∀ {c : Config q},
    ChainData c i A c₀ γ g N (pre ++ u) → ∃ c' : Config q,
      ChainData c' i A c₀ γ g N (pre ++ v) ∧ ∀ j, j ≠ i → c'.path j = c.path j
  | pre, [], [], a, _, _, _, _, _, c, H => ⟨c, H, fun _ _ => rfl⟩
  | _, [], _ :: _, _, _, hL, _, _, _, _, _ => hL.elim
  | _, _ :: _, [], _, _, hL, _, _, _, _, _ => hL.elim
  | pre, x :: u, y :: v, a, ha, ⟨h1, h2, hL⟩, hmem, hnd, hin, c, H => by
    -- insert the new vertex
    have hnd₁ : (((q i, 0) : ℂ × ℝ) ::
        ((pre ++ [x]) ++ y :: u ++ [((q i, 1) : ℂ × ℝ)]) ++ v).Nodup := by
      refine (List.Perm.nodup_iff ?_).1 hnd
      simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil]
      omega
    obtain ⟨hs₁, -⟩ := (ChainData.step (c := c) (A := A) (c₀ := c₀) (γ := γ) (g := g) (N := N) hA
      hP h4 hi (l₁ := pre ++ [x]) (v := y) (l₂ := u) (x := x) (by simp) rfl
      (fun r hr => hmem r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto))
      (List.nodup_append.1 hnd₁).1
      (fun r hr => hin r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto)) h2)
    obtain ⟨c₁, H₁, hc₁⟩ := hs₁ (by simpa using H)
    -- delete the old one
    obtain ⟨-, hs₂⟩ := (ChainData.step (c := c₁) (A := A) (c₀ := c₀) (γ := γ) (g := g) (N := N) hA
      hP h4 hi (l₁ := pre) (v := x) (l₂ := y :: u) ha rfl
      (fun r hr => hmem r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto))
      (by simpa using (List.nodup_append.1 hnd₁).1)
      (fun r hr => hin r (by
        simp only [List.mem_cons, List.mem_append] at hr ⊢
        tauto)) h1)
    obtain ⟨c₂, H₂, hc₂⟩ := hs₂ (by simpa using H₁)
    obtain ⟨c₃, H₃, hc₃⟩ := exists_shift hP h4 hi (pre ++ [y]) u v (a := y) (by simp) hL
      (fun r hr => hmem r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto))
      (by
        have hp : (((q i, 0) : ℂ × ℝ) :: (pre ++ (x :: u) ++ (y :: v) ++ [((q i, 1) : ℂ × ℝ)])).Perm
            (x :: (((q i, 0) : ℂ × ℝ) :: (pre ++ [y] ++ u ++ v ++ [((q i, 1) : ℂ × ℝ)]))) := by
          simp only [List.perm_iff_count, List.count_cons, List.count_append, List.count_nil]
          omega
        exact (List.nodup_cons.1 (hp.nodup_iff.1 hnd)).2)
      (fun r hr => hin r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto))
      (by simpa using H₂)
    exact ⟨c₃, by simpa using H₃, fun j hj => by rw [hc₃ j hj, hc₂ j hj, hc₁ j hj]⟩

/-- **A polygon in a convex set grows from its chord and shrinks to it.** -/
theorem exists_grow_shrink {i : Fin n} {P : Finset (ℂ × ℝ)} {N K : Set (ℂ × ℝ)}
    (hP : IsGeneric P) (h4 : 4 ≤ P.card) (hi : q i ∈ Metric.ball (0 : ℂ) 1) (hK : Convex ℝ K)
    (hKN : K ⊆ N) (hA0 : ((q i, 0) : ℂ × ℝ) ∈ K) (hB1 : ((q i, 1) : ℂ × ℝ) ∈ K) :
    ∀ l : List (ℂ × ℝ), (∀ r ∈ ((q i, 0) : ℂ × ℝ) :: (l ++ [((q i, 1) : ℂ × ℝ)]), r ∈ P ∧ r ∈ K) →
    (((q i, 0) : ℂ × ℝ) :: (l ++ [((q i, 1) : ℂ × ℝ)])).Nodup → (∀ r ∈ l, r ∈ innerCylinder) →
    ∀ {c : Config q},
    (ChainData c i A c₀ γ g N [] → ∃ c' : Config q,
      ChainData c' i A c₀ γ g N l ∧ ∀ j, j ≠ i → c'.path j = c.path j) ∧
    (ChainData c i A c₀ γ g N l → ∃ c' : Config q,
      ChainData c' i A c₀ γ g N [] ∧ ∀ j, j ≠ i → c'.path j = c.path j)
  | [], _, _, _, c => ⟨fun H => ⟨c, H, fun _ _ => rfl⟩, fun H => ⟨c, H, fun _ _ => rfl⟩⟩
  | v :: l, hmem, hnd, hin, c => by
    have hy : (l ++ [((q i, 1) : ℂ × ℝ)]).head (by simp) ∈ K := by
      have := List.head_mem (l := l ++ [((q i, 1) : ℂ × ℝ)]) (by simp)
      exact (hmem _ (List.mem_cons_of_mem _ (by
        simp only [List.mem_cons, List.mem_append] at this ⊢; tauto))).2
    have hhull : convexHull ℝ {((q i, 0) : ℂ × ℝ), v, (l ++ [((q i, 1) : ℂ × ℝ)]).head (by simp)}
        ⊆ N := (convexHull_min (by
      simp [insert_subset_iff, hA0, hy, (hmem v (by simp)).2]) hK).trans hKN
    have hstep : ∀ d : Config q,
        (ChainData d i A c₀ γ g N l → ∃ c' : Config q,
          ChainData c' i A c₀ γ g N (v :: l) ∧ ∀ j, j ≠ i → c'.path j = d.path j) ∧
        (ChainData d i A c₀ γ g N (v :: l) → ∃ c' : Config q,
          ChainData c' i A c₀ γ g N l ∧ ∀ j, j ≠ i → c'.path j = d.path j) := fun d =>
      ChainData.step hA hP h4 hi (l₁ := []) (l₂ := l) rfl rfl (fun r hr => (hmem r hr).1) hnd hin
        hhull
    have ih := fun d : Config q => exists_grow_shrink hP h4 hi hK hKN hA0 hB1 l
      (fun r hr => hmem r (by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr ⊢
        tauto))
      (hnd.sublist ((List.sublist_cons_self v _).cons_cons _))
      (fun r hr => hin r (List.mem_cons_of_mem _ hr)) (c := d)
    constructor <;> intro H
    · obtain ⟨c₁, H₁, hc₁⟩ := (ih c).1 H
      obtain ⟨c₂, H₂, hc₂⟩ := (hstep c₁).1 H₁
      exact ⟨c₂, H₂, fun j hj => (hc₂ j hj).trans (hc₁ j hj)⟩
    · obtain ⟨c₁, H₁, hc₁⟩ := (hstep c).2 H
      obtain ⟨c₂, H₂, hc₂⟩ := (ih c₁).2 H₁
      exact ⟨c₂, H₂, fun j hj => (hc₂ j hj).trans (hc₁ j hj)⟩

omit hA [∀ j, (A j).Normal] in
/-- Polygons are changed one after another, each inside its own set. -/
theorem exists_change_all {N : Fin n → Set (ℂ × ℝ)}
    (hN : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (hγN : ∀ i, Disjoint (N i) (range γ))
    {u v : Fin n → List (ℂ × ℝ)}
    (hchange : ∀ (i : Fin n) (d : Config q), ChainData d i A c₀ γ g (N i) (u i) →
      ∃ d' : Config q, ChainData d' i A c₀ γ g (N i) (v i) ∧ ∀ j, j ≠ i → d'.path j = d.path j)
    {c : Config q} (hu : ∀ i, c.path i = poly _ (u i) _) (hsub : ∀ i, range (c.path i) ⊆ N i)
    (hc : HasValue A q c₀ c.extended γ g) :
    ∃ c' : Config q, (∀ i, c'.path i = poly _ (v i) _) ∧ (∀ i, range (c'.path i) ⊆ N i) ∧
      HasValue A q c₀ c'.extended γ g := by
  classical
  suffices key : ∀ S : Finset (Fin n), ∃ d : Config q,
      (∀ i, d.path i = poly _ (if i ∈ S then v i else u i) _) ∧
      (∀ i, range (d.path i) ⊆ N i) ∧ HasValue A q c₀ d.extended γ g by
    obtain ⟨d, h1, h2, h3⟩ := key Finset.univ
    exact ⟨d, fun i => by simpa using h1 i, h2, h3⟩
  intro S
  induction S using Finset.induction with
  | empty => exact ⟨c, fun i => by simpa using hu i, hsub, hc⟩
  | @insert a S ha ih =>
    obtain ⟨d, h1, h2, h3⟩ := ih
    obtain ⟨d', H, hd'⟩ := hchange a d
      ⟨by simpa [ha] using h1 a, h2 a, Set.disjoint_left.2 fun w hw hwo => by
        obtain ⟨j, hj, hwj⟩ := Config.mem_others.1 hwo
        exact Set.disjoint_left.1 (hN a j hj.symm) hw (h2 j hwj), hγN a, h3⟩
    refine ⟨d', fun i => ?_, fun i => ?_, H.value⟩ <;> by_cases hi : i = a
    · subst hi; simpa using H.path_eq
    · rw [hd' i hi, h1 i]; simp [hi]
    · subst hi; exact H.subset
    · rw [hd' i hi]; exact h2 i

end LinkHomotopy

end
