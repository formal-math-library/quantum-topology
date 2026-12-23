/-
One elementary move of a strand, carrying another strand along.
-/
import Canon.Lemmas.LinkHomotopy.PolygonConfig
import Canon.Lemmas.LinkHomotopy.Push

/-!
# An elementary move in the presence of one more strand

When the `i`-th strand is a polygon in general position and a triangle off the other strands,
except possibly the `k`-th, is given by the insertion or deletion of a vertex, the move is a link
homotopy once the `k`-th strand has been pushed off the triangle.

## Main results

* `LinkHomotopy.exists_move_insert`, `LinkHomotopy.exists_move_delete`: the two moves.
-/

open Set DiscStringLink
open scoped unitInterval

noncomputable section

namespace LinkHomotopy

/-- A segment between points of a set in general position meets a triangle on three of its points
in at most one point, unless both end points are vertices of the triangle. -/
theorem subsingleton_segment_inter_hull {P : Finset (ℂ × ℝ)} (hP : IsGeneric P)
    {a v b u w : ℂ × ℝ} (ha : a ∈ P) (hv : v ∈ P) (hb : b ∈ P) (hav : a ≠ v) (hab : a ≠ b)
    (hvb : v ≠ b) (hu : u ∈ P) (hne : u ∉ ({a, v, b} : Finset (ℂ × ℝ))) :
    (segment ℝ u w ∩ convexHull ℝ {a, v, b}).Subsingleton := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
  have hvu : vol a v b u ≠ 0 :=
    hP a ha v hv b hb u hu hav hab (Ne.symm hne.1) hvb (Ne.symm hne.2.1) (Ne.symm hne.2.2)
  rintro _ ⟨⟨p, q, -, -, hpq, rfl⟩, hx⟩ _ ⟨⟨p', q', -, -, hpq', rfl⟩, hy⟩
  obtain ⟨β, γ, -, -, -, e⟩ := mem_hull_iff.1 hx
  obtain ⟨β', γ', -, -, -, e'⟩ := mem_hull_iff.1 hy
  have h1 : p * vol a v b u + q * vol a v b w = 0 := by
    rw [← vol_combo a v b u w hpq, e, vol_planePoint]
  have h2 : p' * vol a v b u + q' * vol a v b w = 0 := by
    rw [← vol_combo a v b u w hpq', e', vol_planePoint]
  have h3 : (p - p') * vol a v b u = 0 := by
    linear_combination q' * h1 - q * h2 - (p * vol a v b u) * hpq' + (p' * vol a v b u) * hpq
  obtain rfl : p = p' := sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hvu)
  rw [show q = q' by linarith]

/-- An edge of a polygon between distinct points of a set, other than one given side. -/
def PoolEdge (P : Finset (ℂ × ℝ)) (a b u w : ℂ × ℝ) : Prop :=
  u ∈ P ∧ w ∈ P ∧ u ≠ w ∧ ¬(u = a ∧ w = b) ∧ ¬(u = b ∧ w = a)

/-- A property of edges follows from one of pairs of members. -/
theorem edges_of_mem {Q : ℂ × ℝ → ℂ × ℝ → Prop} : ∀ {A : ℂ × ℝ} {l : List (ℂ × ℝ)} {B : ℂ × ℝ},
    (∀ u w, u ∈ A :: (l ++ [B]) → w ∈ A :: (l ++ [B]) → u ≠ w → Q u w) →
    (A :: (l ++ [B])).Nodup → Edges Q A l B
  | A, [], B, h, hn => h A B (by simp) (by simp) (by simp at hn; exact hn)
  | A, c :: l, B, h, hn => by
    rw [List.cons_append, List.nodup_cons] at hn
    refine ⟨h A c (by simp) (by simp) fun e => hn.1 (by simp [e]), edges_of_mem (fun u w hu hw =>
      h u w (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hw)) hn.2⟩

/-- The two neighbours of a vertex of a polygon without repetition are not joined by an edge. -/
theorem edges_ne_neighbours : ∀ {A : ℂ × ℝ} {l₁ : List (ℂ × ℝ)} {v : ℂ × ℝ} {l₂ : List (ℂ × ℝ)}
    {B x y : ℂ × ℝ}, x = (A :: l₁).getLast (List.cons_ne_nil _ _) →
    y = (l₂ ++ [B]).head (by simp) → (A :: (l₁ ++ v :: l₂ ++ [B])).Nodup →
    Edges (fun u w => ¬(u = x ∧ w = y) ∧ ¬(u = y ∧ w = x)) A (l₁ ++ v :: l₂) B
  | A, [], v, [], B, x, y, hx, hy, hn => by
    obtain rfl : x = A := hx
    obtain rfl : y = B := hy
    simp at hn
    exact ⟨⟨fun h => hn.2 h.2, fun h => hn.1.2 h.1⟩,
      ⟨fun h => hn.1.1 h.1.symm, fun h => hn.2 h.1⟩⟩
  | A, [], v, c :: l, B, x, y, hx, hy, hn => by
    obtain rfl : x = A := hx
    obtain rfl : y = c := hy
    simp only [List.nil_append, List.cons_append, List.nodup_cons, List.mem_cons, not_or] at hn
    obtain ⟨⟨hAv, hAc, hAl⟩, ⟨hvc, hvl⟩, hn⟩ := hn
    refine ⟨⟨fun h => hvc h.2, fun h => hAc h.1⟩, ⟨fun h => hAv h.1.symm, fun h => hvc h.1⟩,
      edges_of_mem (Q := fun u w => ¬(u = x ∧ w = y) ∧ ¬(u = y ∧ w = x)) (fun u w hu hw _ => ?_)
        (List.nodup_cons.2 ⟨hn.1, hn.2⟩)⟩
    have hA : x ∉ y :: (l ++ [B]) := fun h =>
      (List.mem_cons.1 h).elim hAc (fun h => hAl h)
    exact ⟨fun h => hA (h.1 ▸ hu), fun h => hA (h.2 ▸ hw)⟩
  | A, c :: l₁, v, l₂, B, x, y, hx, hy, hn => by
    rw [List.cons_append, List.cons_append, List.nodup_cons] at hn
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, edges_ne_neighbours ?_ hy hn.2⟩
    · refine hn.1 (h.1 ▸ ?_)
      rw [hx, List.getLast_cons_cons]
      have := List.getLast_mem (List.cons_ne_nil c l₁)
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this ⊢
      tauto
    · refine hn.1 (h.1 ▸ ?_)
      have : (l₂ ++ [B]).head (by simp) ∈ l₂ ++ [B] := List.head_mem _
      rw [← hy] at this
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at this ⊢
      tauto
    · rw [hx, List.getLast_cons_cons]

/-- Deleting a vertex keeps the edges in a set that contains the triangle. -/
theorem Edges.remove {S : Set (ℂ × ℝ)} : ∀ {A : ℂ × ℝ} {l₁ : List (ℂ × ℝ)} {v : ℂ × ℝ}
    {l₂ : List (ℂ × ℝ)} {B x y : ℂ × ℝ}, x = (A :: l₁).getLast (List.cons_ne_nil _ _) →
    y = (l₂ ++ [B]).head (by simp) → convexHull ℝ {x, v, y} ⊆ S →
    Edges (fun u w => segment ℝ u w ⊆ S) A (l₁ ++ v :: l₂) B →
    Edges (fun u w => segment ℝ u w ⊆ S) A (l₁ ++ l₂) B
  | A, [], v, [], B, x, y, hx, hy, hS, _ => by
    obtain rfl : x = A := hx
    obtain rfl : y = B := hy
    exact ((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))).trans hS
  | A, [], v, c :: l, B, x, y, hx, hy, hS, h => by
    obtain rfl : x = A := hx
    obtain rfl : y = c := hy
    exact ⟨((convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))).trans hS, h.2.2⟩
  | A, c :: l₁, v, l₂, B, x, y, hx, hy, hS, h =>
    ⟨h.1, h.2.remove (by rw [hx, List.getLast_cons_cons]) hy hS⟩

/-- The free side of a triangle of inner points of the cylinder has inner points. -/
theorem openSegment_subset_inner {a b : ℂ × ℝ} (ha : a ∈ cylinder) (hb : b ∈ innerCylinder) :
    openSegment ℝ a b ⊆ innerCylinder := by
  rintro _ ⟨p, q, hp, hq, hpq, rfl⟩
  rw [add_comm]
  exact combo_mem_innerCylinder hb ha hq hp.le (by linarith)

variable {n : ℕ} {p : Fin n → ℂ}

/-- **The core of the move.**  The `i`-th strand, a polygon in general position, is moved to a path
homotopic to it inside the union of its image and a triangle whose free side it does not run
along; the `k`-th strand is first pushed off the triangle. -/
theorem exists_move_core (c : Config p) {i k : Fin n} (hik : i ≠ k) {P : Finset (ℂ × ℝ)}
    (hP : IsGeneric P) (h4 : 4 ≤ P.card) {a v b : ℂ × ℝ} (haP : a ∈ P) (hvP : v ∈ P) (hbP : b ∈ P)
    (hav : a ≠ v) (hab : a ≠ b) (hvb : v ≠ b) (ha : a ∈ cylinder) (hv : v ∈ cylinder)
    (hb : b ∈ cylinder) (hfree : openSegment ℝ a b ⊆ innerCylinder) {L : List (ℂ × ℝ)}
    (hL : c.path i = poly _ L _) (hedge : Edges (PoolEdge P a b) ((p i, 0) : ℂ × ℝ) L (p i, 1))
    (q : Path ((p i, 0) : ℂ × ℝ) (p i, 1)) (hq : ∀ t, t ≠ 0 → t ≠ 1 → (q t).2 ∈ Ioo (0 : ℝ) 1)
    (hqm : (c.path i).HomotopicIn (range (c.path i) ∪ convexHull ℝ {a, v, b}) q)
    (hfar : ∀ j, j ≠ i → j ≠ k → Disjoint (range (c.path j)) (convexHull ℝ {a, v, b}))
    {ρ : ℝ} (hρ : 0 < ρ) (hend : ∀ w ∈ convexHull ℝ ({a, v, b} : Set (ℂ × ℝ)),
      ρ ≤ dist w (p k, 0) ∧ ρ ≤ dist w (p k, 1)) :
    ∃ c' : Config p, c.Homotopic c' ∧ c'.path i = q ∧ ∀ j, j ≠ i → j ≠ k → c'.path j = c.path j := by
  classical
  set Δ : Set (ℂ × ℝ) := convexHull ℝ {a, v, b} with hΔ
  have hΔcyl : Δ ⊆ cylinder := convexHull_min (by simp [insert_subset_iff, ha, hv, hb]) convex_cylinder
  -- the strands meet the triangle in finitely many points and in two sides
  set Q : Set (ℂ × ℝ) := ⋃ u ∈ (P \ {a, v, b} : Finset (ℂ × ℝ)), ⋃ w ∈ P,
    (segment ℝ u w ∪ segment ℝ w u) ∩ Δ with hQdef
  have hQ : Q.Finite := by
    refine (Finset.finite_toSet _).biUnion fun u hu => (Finset.finite_toSet _).biUnion fun w _ => ?_
    rw [Finset.mem_coe, Finset.mem_sdiff] at hu
    rw [segment_symm ℝ w u, union_self]
    exact (subsingleton_segment_inter_hull hP haP hvP hbP hav hab hvb hu.1 hu.2).finite
  set C := c.others k with hCdef
  have hCQ : C ∩ Δ ⊆ Q ∪ segment ℝ a v ∪ segment ℝ v b := by
    rintro x ⟨hx, hxΔ⟩
    obtain ⟨j, hjk, t, rfl⟩ := Config.mem_others.1 hx
    rcases eq_or_ne j i with rfl | hji
    swap
    · exact absurd hxΔ (Set.disjoint_left.1 (hfar j hji hjk) (mem_range_self t))
    suffices hS : Edges (fun u w => segment ℝ u w ⊆ {x | x ∈ Δ → x ∈ Q ∪ segment ℝ a v ∪ segment ℝ v b})
        ((p j, 0) : ℂ × ℝ) L (p j, 1) by
      have := poly_mem hS t
      rw [← hL] at this
      exact this hxΔ
    refine hedge.mono fun u w ⟨hu, hw, huw, h1, h2⟩ x hx hxΔ => ?_
    by_cases hu' : u ∈ ({a, v, b} : Finset (ℂ × ℝ))
    · by_cases hw' : w ∈ ({a, v, b} : Finset (ℂ × ℝ))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hu' hw'
        rcases hu' with rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl huw
          | exact absurd ⟨rfl, rfl⟩ h1
          | exact absurd ⟨rfl, rfl⟩ h2
          | exact Or.inl (Or.inr hx)
          | exact Or.inr hx
          | exact Or.inl (Or.inr ((segment_symm ℝ _ _).subset hx))
          | exact Or.inr ((segment_symm ℝ _ _).subset hx)
      · refine Or.inl (Or.inl (mem_iUnion₂.2 ⟨w, Finset.mem_sdiff.2 ⟨hw, hw'⟩,
          mem_iUnion₂.2 ⟨u, hu, Or.inr hx, hxΔ⟩⟩))
    · exact Or.inl (Or.inl (mem_iUnion₂.2 ⟨u, Finset.mem_sdiff.2 ⟨hu, hu'⟩,
        mem_iUnion₂.2 ⟨w, hw, Or.inl hx, hxΔ⟩⟩))
  have hC : IsClosed C := (c.isCompact_others k).isClosed
  -- a fine polygon in general position for the `k`-th strand
  obtain ⟨ε, hε, hεC⟩ : ∃ ε > 0, ∀ t, ∀ x ∈ C, ε ≤ dist (c.path k t) x := by
    have hne : Disjoint (range (c.path k)) C := Set.disjoint_left.2 (by
      rintro _ ⟨t, rfl⟩ hC'
      obtain ⟨j, hjk, s, hs⟩ := Config.mem_others.1 hC'
      exact c.path_ne j k hjk s t hs)
    obtain ⟨ε, hε, h⟩ :=
      hne.exists_thickenings (isCompact_range (c.path k).continuous) hC
    refine ⟨ε, hε, fun t x hx => le_of_not_gt fun hlt => ?_⟩
    exact Set.disjoint_left.1 h (Metric.mem_thickening_iff.2 ⟨_, mem_range_self t, by rwa [dist_comm]⟩)
      (Metric.self_subset_thickening hε C hx)
  set η := min ε ρ / 4 with hηdef
  have hη : 0 < η := by positivity
  have hηε : 4 * η ≤ ε := by rw [hηdef]; linarith [min_le_left ε ρ]
  have hηρ : 4 * η ≤ ρ := by rw [hηdef]; linarith [min_le_right ε ρ]
  obtain ⟨ω, hω, hωd⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous (c.path k).continuous) η hη
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (1 / ω)
  set M := M₀ + 1 with hMdef
  have hM : ∀ s t : I, |(s : ℝ) - t| ≤ 1 / (M + 1) → dist (c.path k s) (c.path k t) < η :=
    fun s t h => hωd (lt_of_le_of_lt h (by
      rw [div_lt_iff₀ (by positivity)]
      have h' : 1 / ω * ω < M₀ * ω := mul_lt_mul_of_pos_right hM₀ hω
      rw [div_mul_cancel₀ _ hω.ne'] at h'
      push_cast [hMdef]
      nlinarith))
  obtain ⟨w, P', hP', hPP', hwinj, hw⟩ := hP.exists_extend h4
    (fun l : Fin M => Metric.ball (c.path k (sampleTime M (l + 1))) η ∩ innerCylinder)
    (fun l => Metric.isOpen_ball.inter isOpen_innerCylinder)
    (fun l => nonempty_ball_inter_inner (c.mem k _) hη)
  let w' : ℕ → ℂ × ℝ := fun l => if h : 1 ≤ l ∧ l ≤ M then w ⟨l - 1, by omega⟩ else 0
  have hw' : ∀ l, 1 ≤ l → l ≤ M → w' l ∈ innerCylinder ∧
      dist (w' l) (c.path k (sampleTime M l)) < η ∧ w' l ∈ P' ∧ w' l ∉ P := fun l h1 h2 => by
    obtain ⟨⟨k1, k2⟩, k3, k4⟩ := hw ⟨l - 1, by omega⟩
    simp only [Nat.sub_add_cancel h1] at k1
    simp only [w', dif_pos (And.intro h1 h2)]
    exact ⟨k2, k1, k3, k4⟩
  have happrox : (c.path k).HomotopicIn (cylinder \ C) (poly _ (sampleList w' 1 M) _) :=
    homotopicIn_poly (S := cylinder \ C) convex_cylinder (c.path k) (η := η) (fun t x hx => ⟨hx.2, fun hxC => by
      have := hεC t x hxC
      have h' := Metric.mem_ball.1 hx.1
      rw [dist_comm] at h'
      linarith⟩) (c.mem k) hM w' fun l h1 h2 => ⟨innerCylinder_subset (hw' l h1 h2).1, (hw' l h1 h2).2.1⟩
  -- its edges are good
  have hgood : Edges (EdgeGood C a v b) ((p k, 0) : ℂ × ℝ) (sampleList w' 1 M) (p k, 1) := by
    have hseg := edges_of_poly_mem happrox.mem_right
    have h0 : sampleTime M 0 = 0 := Subtype.ext (by simp [sampleTime_val])
    have h1 : sampleTime M (M + 1) = 1 := Subtype.ext (by
      rw [sampleTime_val le_rfl]; push_cast; exact div_self (by positivity))
    have hstep : ∀ l, l ≤ M → dist (c.path k (sampleTime M l)) (c.path k (sampleTime M (l + 1))) < η :=
      fun l hl => hM _ _ (by
        rw [sampleTime_val (by omega), sampleTime_val (by omega)]
        push_cast
        rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < M + 1 by positivity)]
        simp)
    have hstub : ∀ z u, (∀ x ∈ Δ, ρ ≤ dist x z) → dist u z < 2 * η →
        segment ℝ z u ⊆ Δᶜ := fun z u hz hu x hx hxΔ => by
      have := (convex_ball z (2 * η)).segment_subset (Metric.mem_ball_self (by linarith))
        (Metric.mem_ball.2 hu) hx
      linarith [Metric.mem_ball.1 this, hz x hxΔ]
    have hmid : ∀ u u', (u ∈ innerCylinder ∧ u ∈ P' ∧ u ∉ P) → (u' ∈ innerCylinder ∧ u' ∈ P' ∧ u' ∉ P) →
        u ≠ u' → segment ℝ u u' ⊆ cylinder \ C → EdgeGood C a v b u u' := by
      intro u u' hu hu' hne hs
      have hmem : ∀ z ∈ P, z ∈ P' ∧ u ≠ z ∧ u' ≠ z := fun z hz =>
        ⟨hPP' hz, fun e => hu.2.2 (e ▸ hz), fun e => hu'.2.2 (e ▸ hz)⟩
      obtain ⟨ha', hua, hua'⟩ := hmem a haP
      obtain ⟨hv', huv, huv'⟩ := hmem v hvP
      obtain ⟨hb', hub, hub'⟩ := hmem b hbP
      refine Or.inr ⟨fun x hx => ⟨convex_innerCylinder.segment_subset hu.1 hu'.1 hx, (hs hx).2⟩,
        hP' a ha' v hv' b hb' u hu.2.1 hav hab hua.symm hvb huv.symm hub.symm,
        hP' a ha' v hv' b hb' u' hu'.2.1 hav hab hua'.symm hvb huv'.symm hub'.symm,
        hP' u hu.2.1 u' hu'.2.1 a ha' v hv' hne hua huv hua' huv' hav,
        hP' u hu.2.1 u' hu'.2.1 v hv' b hb' hne huv hub huv' hub' hvb,
        hP' u hu.2.1 u' hu'.2.1 a ha' b hb' hne hua hub hua' hub' hab⟩
    have hinj : ∀ l l', 1 ≤ l → l ≤ M → 1 ≤ l' → l' ≤ M → w' l = w' l' → l = l' :=
      fun l l' a1 a2 b1 b2 e => by
        simp only [w', dif_pos (And.intro a1 a2), dif_pos (And.intro b1 b2)] at e
        have := congrArg Fin.val (hwinj e)
        simp at this
        omega
    have key : ∀ m l, 1 ≤ l → l + m = M →
        Edges (fun z u => segment ℝ z u ⊆ cylinder \ C) (w' l) (sampleList w' (l + 1) m) (p k, 1) →
        Edges (EdgeGood C a v b) (w' l) (sampleList w' (l + 1) m) (p k, 1) := by
      intro m
      induction m with
      | zero =>
        intro l hl1 hl _
        refine Or.inl ?_
        rw [segment_symm]
        refine hstub _ _ (fun x hx => (hend x hx).2) ?_
        have e := hstep M le_rfl
        rw [h1, Path.target] at e
        have := (hw' l hl1 (by omega)).2.1
        rw [show l = M by omega] at this ⊢
        linarith [dist_triangle (w' M) (c.path k (sampleTime M M)) (p k, (1 : ℝ))]
      | succ m ih =>
        intro l hl1 hl hs
        obtain ⟨a1, -, a3, a4⟩ := hw' l hl1 (by omega)
        obtain ⟨b1, -, b3, b4⟩ := hw' (l + 1) (by omega) (by omega)
        exact ⟨hmid _ _ ⟨a1, a3, a4⟩ ⟨b1, b3, b4⟩
          (fun e => by have := hinj l (l + 1) hl1 (by omega) (by omega) (by omega) e; omega) hs.1,
          ih (l + 1) (by omega) (by omega) hs.2⟩
    rw [hMdef, sampleList] at hseg ⊢
    refine ⟨Or.inl (hstub _ _ (fun x hx => (hend x hx).1) ?_),
      key M₀ 1 le_rfl (by omega) hseg.2⟩
    have e := hstep 0 (Nat.zero_le _)
    rw [h0, Path.source, dist_comm] at e
    have := (hw' 1 le_rfl (by omega)).2.1
    linarith [dist_triangle (w' 1) (c.path k (sampleTime M (0 + 1))) (p k, (0 : ℝ))]
  have hlin : ∀ u ∈ sampleList w' 1 M, u ∈ innerCylinder := fun u hu => by
    obtain ⟨l, h1, h2, rfl⟩ := mem_sampleList.1 hu
    exact (hw' l h1 (by omega)).1
  obtain ⟨l', hl', -, hpush, havoid⟩ :=
    exists_poly_avoid hC hQ ha hb hCQ hfree hlin (edges_of_poly_mem happrox.mem_right) hgood
  -- the two homotopies
  let c₁ := c.update k (poly _ l' _) hpush.mem_right (poly_height_mem_of_inner hl')
  have hc₁k : c₁.path k = poly _ l' _ := Function.update_self _ _ _
  have hc₁ : ∀ j, j ≠ k → c₁.path j = c.path j := fun j hj => Function.update_of_ne hj _ _
  have hsafe : range (c.path i) ∪ Δ ⊆ cylinder \ c₁.others i := by
    intro x hx
    refine ⟨hx.elim (fun ⟨t, ht⟩ => ht ▸ c.mem i t) (fun h => hΔcyl h), fun hxo => ?_⟩
    obtain ⟨j, hji, t, ht⟩ := Config.mem_others.1 hxo
    rcases eq_or_ne j k with rfl | hjk
    · rw [hc₁k] at ht
      rcases hx with ⟨s, hs⟩ | hx
      · exact (hpush.mem_right t).2 (Config.mem_others.2 ⟨i, hik, s, hs.trans ht.symm⟩)
      · have := poly_mem (S := Δᶜ) havoid t
        exact this (ht ▸ hx)
    · rw [hc₁ j hjk] at ht
      rcases hx with ⟨s, hs⟩ | hx
      · exact c.path_ne j i hji t s (ht.trans hs.symm)
      · exact Set.disjoint_left.1 (hfar j hji hjk) ⟨t, ht⟩ hx
  have hq' : ∀ t, q t ∈ cylinder \ c₁.others i := fun t => hsafe (hqm.mem_right t)
  let c₂ := c₁.update i q hq' hq
  refine ⟨c₂, (Config.homotopic_update ?_ hc₁).trans (Config.homotopic_update (i := i) ?_ ?_),
    Function.update_self _ _ _, fun j hji hjk => ?_⟩
  · rw [hc₁k]
    exact happrox.trans hpush
  · rw [show c₂.path i = q from Function.update_self _ _ _, hc₁ i hik]
    exact hqm.mono hsafe
  · exact fun j hj => Function.update_of_ne hj _ _
  · exact (Function.update_of_ne hji _ _).trans (hc₁ j hjk)

/-- The edges of a polygon without repetition among pool points. -/
theorem edges_mem_pool {P : Finset (ℂ × ℝ)} {A : ℂ × ℝ} {l : List (ℂ × ℝ)} {B : ℂ × ℝ}
    (hP : ∀ u ∈ A :: (l ++ [B]), u ∈ P) (hn : (A :: (l ++ [B])).Nodup) :
    Edges (fun u w => u ∈ P ∧ w ∈ P ∧ u ≠ w) A l B :=
  edges_of_mem (fun u w hu hw h => ⟨hP u hu, hP w hw, h⟩) hn

/-- Two properties of edges hold together. -/
theorem Edges.and {Q R : ℂ × ℝ → ℂ × ℝ → Prop} : ∀ {A : ℂ × ℝ} {l : List (ℂ × ℝ)} {B : ℂ × ℝ},
    Edges Q A l B → Edges R A l B → Edges (fun u w => Q u w ∧ R u w) A l B
  | _, [], _, h, h' => ⟨h, h'⟩
  | _, _ :: _, _, h, h' => ⟨⟨h.1, h'.1⟩, h.2.and h'.2⟩

/-- The data common to the insertion and the deletion of a vertex. -/
structure MoveData (c : Config p) (i k : Fin n) (P : Finset (ℂ × ℝ))
    (l₁ : List (ℂ × ℝ)) (v : ℂ × ℝ) (l₂ : List (ℂ × ℝ)) (x y : ℂ × ℝ) : Prop where
  ne : i ≠ k
  generic : IsGeneric P
  four_le : 4 ≤ P.card
  last : x = (((p i, 0) : ℂ × ℝ) :: l₁).getLast (List.cons_ne_nil _ _)
  head : y = (l₂ ++ [((p i, 1) : ℂ × ℝ)]).head (by simp)
  mem_pool : ∀ u ∈ ((p i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((p i, 1) : ℂ × ℝ)]), u ∈ P
  nodup : (((p i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((p i, 1) : ℂ × ℝ)])).Nodup
  inner : ∀ u ∈ l₁ ++ v :: l₂, u ∈ innerCylinder
  far : ∀ j, j ≠ i → j ≠ k → Disjoint (range (c.path j)) (convexHull ℝ {x, v, y})
  far_end : ∃ ρ > 0, ∀ w ∈ convexHull ℝ ({x, v, y} : Set (ℂ × ℝ)),
    ρ ≤ dist w (p k, 0) ∧ ρ ≤ dist w (p k, 1)
  mem_cylinder : ((p i, 0) : ℂ × ℝ) ∈ cylinder ∧ ((p i, 1) : ℂ × ℝ) ∈ cylinder

namespace MoveData

variable {c : Config p} {i k : Fin n} {P : Finset (ℂ × ℝ)} {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ}

/-- The three vertices of the triangle: they are distinct pool points of the cylinder, and the
new vertex is inner. -/
theorem vertices (D : MoveData c i k P l₁ v l₂ x y) :
    (x ∈ P ∧ v ∈ P ∧ y ∈ P) ∧ (x ≠ v ∧ x ≠ y ∧ v ≠ y) ∧ (x ∈ cylinder ∧ y ∈ cylinder) ∧
      v ∈ innerCylinder := by
  have hx : x ∈ ((p i, 0) : ℂ × ℝ) :: l₁ := D.last ▸ List.getLast_mem _
  have hy : y ∈ l₂ ++ [((p i, 1) : ℂ × ℝ)] := D.head ▸ List.head_mem _
  have hn := D.nodup
  rw [List.append_assoc, ← List.cons_append] at hn
  obtain ⟨-, hn2, hd⟩ := List.nodup_append.1 hn
  rw [List.cons_append, List.nodup_cons] at hn2
  have hx' : x ≠ v := hd x hx v (by simp)
  have hxy : x ≠ y := hd x hx y (by simp only [List.cons_append, List.mem_cons]; exact Or.inr hy)
  have hcyl : ∀ u, u ∈ ((p i, 0) : ℂ × ℝ) :: l₁ ∨ u ∈ l₂ ++ [((p i, 1) : ℂ × ℝ)] →
      u ∈ cylinder := by
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro u ((rfl | h) | (h | rfl))
    exacts [D.mem_cylinder.1, innerCylinder_subset (D.inner u (by simp [h])),
      innerCylinder_subset (D.inner u (by simp [h])), D.mem_cylinder.2]
  refine ⟨⟨D.mem_pool x ?_, D.mem_pool v (by simp), D.mem_pool y ?_⟩,
    ⟨hx', hxy, fun e => hn2.1 (e ▸ hy)⟩, ⟨hcyl x (Or.inl hx), hcyl y (Or.inr hy)⟩,
    D.inner v (by simp)⟩
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
    tauto
  · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy ⊢
    tauto

end MoveData

/-- **Insertion of a vertex.** -/
theorem exists_move_insert (c : Config p) {i k : Fin n} {P : Finset (ℂ × ℝ)}
    {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ} (D : MoveData c i k P l₁ v l₂ x y)
    (hc : c.path i = poly _ (l₁ ++ l₂) _) :
    ∃ c' : Config p, c.Homotopic c' ∧ c'.path i = poly _ (l₁ ++ v :: l₂) _ ∧
      ∀ j, j ≠ i → j ≠ k → c'.path j = c.path j := by
  obtain ⟨⟨hxP, hvP, hyP⟩, ⟨hxv, hxy, hvy⟩, ⟨hxc, hyc⟩, hvI⟩ := D.vertices
  have hperm : (({x, y, v} : Set (ℂ × ℝ))) = {x, v, y} := by rw [Set.pair_comm y v]
  have hn : (((p i, 0) : ℂ × ℝ) :: (l₁ ++ l₂ ++ [((p i, 1) : ℂ × ℝ)])).Nodup ∧
      v ∉ ((p i, 0) : ℂ × ℝ) :: (l₁ ++ l₂ ++ [((p i, 1) : ℂ × ℝ)]) := by
    have h := D.nodup
    have e : ((p i, 0) : ℂ × ℝ) :: (l₁ ++ v :: l₂ ++ [((p i, 1) : ℂ × ℝ)]) =
        (((p i, 0) : ℂ × ℝ) :: l₁) ++ v :: (l₂ ++ [((p i, 1) : ℂ × ℝ)]) := by simp
    rw [e, List.nodup_middle, List.nodup_cons] at h
    rw [show ((p i, 0) : ℂ × ℝ) :: (l₁ ++ l₂ ++ [((p i, 1) : ℂ × ℝ)]) =
        (((p i, 0) : ℂ × ℝ) :: l₁) ++ (l₂ ++ [((p i, 1) : ℂ × ℝ)]) by simp]
    exact ⟨h.2, h.1⟩
  obtain ⟨ρ, hρ, hend⟩ := D.far_end
  refine exists_move_core c (a := x) (v := y) (b := v) D.ne D.generic D.four_le hxP hyP hvP hxy hxv
    hvy.symm hxc hyc (innerCylinder_subset hvI) (openSegment_subset_inner hxc hvI) hc ?_ _
    (poly_height_mem_of_inner D.inner) ?_ (hperm ▸ D.far) hρ (hperm ▸ hend)
  · refine (edges_of_mem (Q := fun u w => u ∈ P ∧ w ∈ P ∧ u ≠ w ∧ v ≠ u ∧ v ≠ w) (fun u w hu hw h =>
      ⟨D.mem_pool u ?_, D.mem_pool w ?_, h, fun e => hn.2 (e ▸ hu), fun e => hn.2 (e ▸ hw)⟩)
      hn.1).mono fun u w ⟨h1, h2, h3, h4, h5⟩ =>
        ⟨h1, h2, h3, fun e => h5 e.2.symm, fun e => h4 e.1.symm⟩
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu ⊢
      tauto
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw ⊢
      tauto
  · rw [hperm, hc]
    exact (poly_homotopicIn_insert D.last D.head subset_union_right
      ((edges_subset_range _ _ _).mono fun _ _ h => h.trans subset_union_left)).symm

/-- **Deletion of a vertex.** -/
theorem exists_move_delete (c : Config p) {i k : Fin n} {P : Finset (ℂ × ℝ)}
    {l₁ l₂ : List (ℂ × ℝ)} {v x y : ℂ × ℝ} (D : MoveData c i k P l₁ v l₂ x y)
    (hfree : openSegment ℝ x y ⊆ innerCylinder) (hc : c.path i = poly _ (l₁ ++ v :: l₂) _) :
    ∃ c' : Config p, c.Homotopic c' ∧ c'.path i = poly _ (l₁ ++ l₂) _ ∧
      ∀ j, j ≠ i → j ≠ k → c'.path j = c.path j := by
  obtain ⟨⟨hxP, hvP, hyP⟩, ⟨hxv, hxy, hvy⟩, ⟨hxc, hyc⟩, hvI⟩ := D.vertices
  obtain ⟨ρ, hρ, hend⟩ := D.far_end
  refine exists_move_core c D.ne D.generic D.four_le hxP hvP hyP hxv hxy hvy hxc
    (innerCylinder_subset hvI) hyc hfree hc ?_ _
    (poly_height_mem_of_inner fun u hu => D.inner u (by
      simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto)) ?_ D.far hρ hend
  · exact ((edges_mem_pool D.mem_pool D.nodup).and
      (edges_ne_neighbours D.last D.head D.nodup)).mono
        fun u w ⟨⟨h1, h2, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩
  · rw [hc]
    exact poly_homotopicIn_insert D.last D.head subset_union_right
      (((edges_subset_range _ _ _).mono fun _ _ h => h.trans subset_union_left).remove D.last D.head
        subset_union_right)

end LinkHomotopy
