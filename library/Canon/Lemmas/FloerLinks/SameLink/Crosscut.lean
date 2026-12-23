/-
Straightening a polygonal crosscut of a convex set.
-/
import Canon.Lemmas.FloerLinks.SameLink.EarVertex
import Canon.Lemmas.FloerLinks.SameLink.Tents

/-!
# Straightening a polygonal crosscut

A simple polygonal arc across a convex set is carried onto the segment between its ends by pushes
that fix the points off the interior, and finitely many germs of lines stay straight on the way: a
germ on the arc lies inside an edge along it, and every stage is affine on every edge; at a germ
off the arc the pushes are made constant.  The pushes take the vertices away one by one: a straight
vertex is dropped, and at an ear a tent carries the vertex onto the middle of the side opposite.

## Main results

* `FloerLinks.SameLink.exists_pushes_avoid`: pushes made constant near given points.
* `FloerLinks.SameLink.exists_straighten_crosscut`: the straightening.
-/

open Set Filter Topology AffineMap
open GlFoam (planeCross)

open scoped NNReal

namespace FloerLinks.SameLink

variable {v : ℕ → ℝ × ℝ} {n : ℕ}

/-- A map is straight on the line through `c` along `w` if a shift by `r • w` goes to a shift by
a multiple of `r`. -/
theorem isStraightAt_add_iff {f : ℝ × ℝ → ℝ × ℝ} {c w : ℝ × ℝ} :
    IsStraightAt f c (c + w) 0 ↔
      ∃ w', ∀ᶠ r : ℝ in 𝓝 0, f (c + r • w) = f c + r • w' := by
  have h : ∀ r : ℝ, lineMap c (c + w) r = c + r • w := fun r => by
    rw [lineMap_apply_module', add_sub_cancel_left, add_comm]
  simp [IsStraightAt, h]

/-- Pushes with small constants are made constant near finitely many points off a closed set,
keeping every stage on this set and fixing the points off an open set. -/
theorem exists_pushes_avoid {U : Set (ℝ × ℝ)} (hU : IsOpen U) (l : List (ℝ × ℝ → ℝ × ℝ))
    (hl : ∀ d ∈ l, IsPush d ∧ LipschitzWith (1 / 4) d)
    (hfix : ∀ j, ∀ x ∉ U, motion (l.take j) x = x) {F : Set (ℝ × ℝ)} (hF : IsCompact F)
    {C : Set (ℝ × ℝ)} (hC : C.Finite) (hCU : C ⊆ U) (hCF : Disjoint C F) :
    ∃ l' : List (ℝ × ℝ → ℝ × ℝ), l'.length = l.length ∧ (∀ d ∈ l', IsPush d) ∧
      (∀ j, ∀ x ∉ U, motion (l'.take j) x = x) ∧
      (∀ j, EqOn (motion (l'.take j)) (motion (l.take j)) F) ∧
      ∀ j, ∀ c ∈ C, ∃ τ, ∀ᶠ x in 𝓝 c, motion (l'.take j) x = x + τ := by
  induction l generalizing F C with
  | nil => exact ⟨[], rfl, by simp, by simp, fun j x _ => by simp,
      fun j c _ => ⟨0, Eventually.of_forall fun x => by simp⟩⟩
  | cons d l ih =>
    obtain ⟨hd, hdL⟩ := hl d List.mem_cons_self
    have hd0 : ∀ x ∉ U, d x = 0 := fun x hx => by simpa using hfix 1 x hx
    have hdisj : Disjoint C (F ∪ Uᶜ) :=
      hCF.union_right (disjoint_compl_right_iff_subset.2 hCU)
    obtain ⟨d', hd', -, heq, hconst, -⟩ := exists_push_const_near hd.1 hdL
      (by rw [← NNReal.coe_lt_coe]; norm_num) hC (hF.isClosed.union hU.isClosed_compl) hdisj
    have hinj : Function.Injective fun x => x + d' x := fun x y h =>
      hd'.injective ⟨zero_le_one, le_rfl⟩ (by simpa using h)
    have hd'0 : ∀ x ∉ U, d' x = 0 := fun x hx => (heq (Or.inr hx)).trans (hd0 x hx)
    have hF' : IsCompact ((fun x => x + d x) '' F) :=
      hF.image (continuous_id.add hdL.continuous)
    have hCU' : (fun x => x + d' x) '' C ⊆ U := by
      rintro _ ⟨c, hc, rfl⟩
      by_contra hcU
      have h : c + d' c = c := hinj (by simp [hd'0 _ hcU])
      exact hcU (show c + d' c ∈ U by rw [h]; exact hCU hc)
    have hCF' : Disjoint ((fun x => x + d' x) '' C) ((fun x => x + d x) '' F) := by
      refine disjoint_left.2 ?_
      rintro _ ⟨c, hc, rfl⟩ ⟨y, hy, hye⟩
      have h : c = y := hinj (by simp only [heq (Or.inl hy)]; exact hye.symm)
      exact hCF.notMem_of_mem_left hc (h ▸ hy)
    obtain ⟨l', hlen, hpush, hfix', heq', htr⟩ := ih
      (fun e he => hl e (List.mem_cons_of_mem d he))
      (fun j x hx => by simpa [hd0 x hx] using hfix (j + 1) x hx)
      hF' (hC.image _) hCU' hCF'
    refine ⟨d' :: l', by simp [hlen], List.forall_mem_cons.2 ⟨hd', hpush⟩, ?_, ?_, ?_⟩
    · rintro (_ | j) x hx
      · simp
      · simp [hd'0 x hx, hfix' j x hx]
    · rintro (_ | j) x hx
      · simp
      · simp only [List.take_succ_cons, motion_cons, heq (Or.inl hx)]
        exact heq' j (mem_image_of_mem _ hx)
    · rintro (_ | j) c hc
      · exact ⟨0, Eventually.of_forall fun x => by simp⟩
      · obtain ⟨τ, hτ⟩ := htr j _ (mem_image_of_mem _ hc)
        refine ⟨d' c + τ, ?_⟩
        have ht : Tendsto (fun x => x + d' x) (𝓝 c) (𝓝 (c + d' c)) := by
          obtain ⟨K, -, hK⟩ := hd'.2
          exact (continuous_id.add hK.continuous).tendsto c
        filter_upwards [ht.eventually hτ, hconst c hc] with x hx hxc
        have hdc : d' c = d c := (hconst c hc).self_of_nhds
        simp only [List.take_succ_cons, motion_cons]
        rw [hx, hxc, ← hdc, add_assoc]

/-- The arc without the vertex after `i`. -/
abbrev dropVertex (v : ℕ → ℝ × ℝ) (i : ℕ) : ℕ → ℝ × ℝ := fun k => if k ≤ i then v k else v (k + 1)

/-- The edges of the arc without a vertex. -/
theorem dropVertex_edge (i k : ℕ) :
    (k < i → dropVertex v i k = v k ∧ dropVertex v i (k + 1) = v (k + 1)) ∧
    (k = i → dropVertex v i k = v i ∧ dropVertex v i (k + 1) = v (i + 2)) ∧
    (i < k → dropVertex v i k = v (k + 1) ∧ dropVertex v i (k + 1) = v (k + 2)) := by
  refine ⟨fun h => ?_, ?_, fun h => ?_⟩
  · simp [dropVertex, h.le, show k + 1 ≤ i by omega]
  · rintro rfl
    simp [dropVertex, show ¬(k + 1 ≤ k) by omega]
  · simp [dropVertex, show ¬(k ≤ i) by omega, show ¬(k + 1 ≤ i) by omega]

/-- A vertex is dropped from a simple arc when the other edges meet the new one in its ends
alone. -/
theorem isSimplePolyline_dropVertex (hv : IsSimplePolyline v n) {i : ℕ} (hi : i + 2 ≤ n)
    (hmeet : ∀ k < n, k ≠ i → k ≠ i + 1 → ∀ z ∈ segment ℝ (v k) (v (k + 1)),
      z ∈ segment ℝ (v i) (v (i + 2)) → z = v i ∨ z = v (i + 2)) :
    IsSimplePolyline (dropVertex v i) (n - 1) := by
  refine ⟨fun k hk => ?_, fun k l hkl hl x hx => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := dropVertex_edge (v := v) i k
    rcases lt_trichotomy k i with h | h | h
    · rw [(h1 h).1, (h1 h).2]
      exact hv.1 k (by omega)
    · rw [(h2 h).1, (h2 h).2]
      exact fun e => by have := hv.eq_of_apply_eq (by omega) hi e; omega
    · rw [(h3 h).1, (h3 h).2]
      exact hv.1 (k + 1) (by omega)
  obtain ⟨k1, k2, k3⟩ := dropVertex_edge (v := v) i k
  obtain ⟨l1, l2, l3⟩ := dropVertex_edge (v := v) i l
  obtain ⟨hxk, hxl⟩ := hx
  rcases lt_trichotomy l i with h | h | h
  · rw [(l1 h).1, (l1 h).2] at hxl
    rw [(k1 (by omega)).1, (k1 (by omega)).2] at hxk
    obtain ⟨h', h''⟩ := hv.2 k l hkl (by omega) ⟨hxk, hxl⟩
    exact ⟨h', by rw [(l1 h).1]; exact h''⟩
  · rw [(l2 h).1, (l2 h).2] at hxl
    rw [(k1 (by omega)).1, (k1 (by omega)).2] at hxk
    rcases hmeet k (by omega) (by omega) (by omega) x hxk hxl with rfl | rfl <;>
      rcases hv.mem_edge (by omega) (show k < n by omega) hxk with e | e <;>
      first | omega | exact ⟨by omega, (l2 h).1.symm⟩
  · rw [(l3 h).1, (l3 h).2] at hxl
    rcases lt_trichotomy k i with h' | h' | h'
    · rw [(k1 h').1, (k1 h').2] at hxk
      obtain ⟨h1, -⟩ := hv.2 k (l + 1) (by omega) (by omega) ⟨hxk, hxl⟩
      omega
    · rw [(k2 h').1, (k2 h').2] at hxk
      rcases hmeet (l + 1) (by omega) (by omega) (by omega) x hxl hxk with rfl | rfl <;>
        rcases hv.mem_edge (by omega) (show l + 1 < n by omega) hxl with e | e <;>
        first | omega | exact ⟨by omega, ((l3 h).1.trans (congrArg v e.symm)).symm⟩
    · rw [(k3 h').1, (k3 h').2] at hxk
      obtain ⟨h1, h2⟩ := hv.2 (k + 1) (l + 1) (by omega) (by omega) ⟨hxk, hxl⟩
      exact ⟨by omega, by rw [(l3 h).1]; exact h2⟩

/-- A point on a segment cuts it in two. -/
theorem segment_union_lineMap (a b : ℝ × ℝ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    segment ℝ a (lineMap a b θ) ∪ segment ℝ (lineMap a b θ) b = segment ℝ a b := by
  have h1 : segment ℝ a (lineMap a b θ) = lineMap a b '' segment ℝ (0 : ℝ) θ := by
    rw [image_segment, lineMap_apply_zero]
  have h2 : segment ℝ (lineMap a b θ) b = lineMap a b '' segment ℝ θ 1 := by
    rw [image_segment, lineMap_apply_one]
  rw [h1, h2, ← image_union, segment_eq_Icc hθ.1, segment_eq_Icc hθ.2,
    Icc_union_Icc_eq_Icc hθ.1 hθ.2, segment_eq_image_lineMap]

/-- A motion whose stages are affine on every edge and that ends with a vertex on the segment
between its neighbours takes this vertex away, and keeps finitely many germs straight. -/
theorem exists_dropVertex {K : Set (ℝ × ℝ)} {i : ℕ} (hi : i + 2 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (l : List (ℝ × ℝ → ℝ × ℝ))
    (hl : ∀ d ∈ l, IsPush d ∧ LipschitzWith (1 / 4) d)
    (hfix : ∀ j, ∀ x ∉ interior K, motion (l.take j) x = x)
    (hedge : ∀ j, ∃ u, (l.length ≤ j → u = lineMap (v i) (v (i + 2)) θ) ∧
      ∀ k < n, ∀ s ∈ Icc (0 : ℝ) 1, motion (l.take j) (lineMap (v k) (v (k + 1)) s) =
        lineMap (Function.update v (i + 1) u k) (Function.update v (i + 1) u (k + 1)) s)
    {G : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hG : G.Finite) (hGK : ∀ g ∈ G, g.1 ∈ interior K)
    (hGv : ∀ g ∈ G, g.1 ∈ polyline v n → ∃ k < n, g.1 ∈ openSegment ℝ (v k) (v (k + 1)) ∧
      ∃ t : ℝ, g.2 = t • (v (k + 1) - v k)) :
    ∃ l' : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l', IsPush d) ∧
      (∀ j, ∀ x ∉ interior K, motion (l'.take j) x = x) ∧
      motion l' '' polyline v n = polyline (dropVertex v i) (n - 1) ∧
      ∀ g ∈ G, (∀ j, IsStraightAt (motion (l'.take j)) g.1 (g.1 + g.2) 0) ∧
        ∃ w, (∀ᶠ r : ℝ in 𝓝 0, motion l' (g.1 + r • g.2) = motion l' g.1 + r • w) ∧
          (motion l' g.1 ∈ polyline (dropVertex v i) (n - 1) → ∃ k < n - 1,
            motion l' g.1 ∈ openSegment ℝ (dropVertex v i k) (dropVertex v i (k + 1)) ∧
            ∃ t : ℝ, w = t • (dropVertex v i (k + 1) - dropVertex v i k)) := by
  classical
  set C := (Prod.fst '' G) \ polyline v n with hC
  have hCU : C ⊆ interior K := by
    rintro _ ⟨⟨g, hg, rfl⟩, -⟩
    exact hGK g hg
  obtain ⟨l', hlen, hpush, hfix', heq, htr⟩ := exists_pushes_avoid isOpen_interior l hl hfix
    (isSegmentUnion_polyline v n).isCompact ((hG.image _).sdiff) hCU disjoint_sdiff_left
  refine ⟨l', hpush, hfix', ?_⟩
  have hfull : motion l' = motion (l'.take l.length) := by
    rw [List.take_of_length_le hlen.le]
  obtain ⟨u, hu, hue⟩ := hedge l.length
  obtain rfl := hu le_rfl
  set P := lineMap (v i) (v (i + 2)) θ
  have hP : ∀ k, k ≠ i + 1 → Function.update v (i + 1) P k = v k := fun k hk =>
    Function.update_of_ne hk _ _
  have himage : motion l' '' polyline v n = polyline (dropVertex v i) (n - 1) := by
    have himg : ∀ k < n, motion l' '' segment ℝ (v k) (v (k + 1)) =
        segment ℝ (Function.update v (i + 1) P k) (Function.update v (i + 1) P (k + 1)) := by
      intro k hk
      rw [segment_eq_image_lineMap, segment_eq_image_lineMap, ← image_comp]
      refine image_congr fun s hs => ?_
      rw [Function.comp_apply, hfull, heq _ (segment_subset_polyline hk
        (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs)), hue k hk s hs]
    have hsplit := segment_union_lineMap (v i) (v (i + 2)) (Ioo_subset_Icc_self hθ)
    ext x
    simp only [polyline, image_iUnion, mem_iUnion]
    constructor
    · rintro ⟨k, hk, hx⟩
      rw [himg k hk] at hx
      obtain ⟨k1, k2, -⟩ := dropVertex_edge (v := v) i k
      rcases lt_trichotomy k i with h | h | h
      · refine ⟨k, by omega, ?_⟩
        rw [(k1 h).1, (k1 h).2]
        rwa [hP k (by omega), hP (k + 1) (by omega)] at hx
      · subst h
        refine ⟨k, by omega, ?_⟩
        rw [(k2 rfl).1, (k2 rfl).2, ← hsplit]
        rw [hP k (by omega), Function.update_self] at hx
        exact Or.inl hx
      rcases eq_or_ne k (i + 1) with rfl | h'
      · obtain ⟨-, i2, -⟩ := dropVertex_edge (v := v) i i
        refine ⟨i, by omega, ?_⟩
        rw [(i2 rfl).1, (i2 rfl).2, ← hsplit]
        rw [Function.update_self, hP (i + 1 + 1) (by omega)] at hx
        exact Or.inr hx
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨-, -, k3⟩ := dropVertex_edge (v := v) i k'
        refine ⟨k', by omega, ?_⟩
        rw [(k3 (by omega)).1, (k3 (by omega)).2]
        rwa [hP _ (by omega), hP _ (by omega)] at hx
    · rintro ⟨k, hk, hx⟩
      obtain ⟨k1, k2, k3⟩ := dropVertex_edge (v := v) i k
      rcases lt_trichotomy k i with h | h | h
      · rw [(k1 h).1, (k1 h).2] at hx
        refine ⟨k, by omega, ?_⟩
        rwa [himg k (by omega), hP k (by omega), hP (k + 1) (by omega)]
      · rw [(k2 h).1, (k2 h).2, ← hsplit] at hx
        rcases hx with hx | hx
        · refine ⟨i, by omega, ?_⟩
          rwa [himg i (by omega), hP i (by omega), Function.update_self]
        · refine ⟨i + 1, by omega, ?_⟩
          rwa [himg (i + 1) (by omega), Function.update_self, hP (i + 1 + 1) (by omega)]
      · rw [(k3 h).1, (k3 h).2] at hx
        refine ⟨k + 1, by omega, ?_⟩
        rwa [himg (k + 1) (by omega), hP (k + 1) (by omega), hP (k + 1 + 1) (by omega)]
  refine ⟨himage, fun g hg => ?_⟩
  obtain ⟨c, w⟩ := g
  by_cases hc : c ∈ polyline v n
  · obtain ⟨k, hk, hck, t, ht⟩ := hGv (c, w) hg hc
    simp only at hck ht ⊢
    rw [openSegment_eq_image_lineMap] at hck
    obtain ⟨s₀, hs₀, rfl⟩ := hck
    -- the stages near the germ
    have hline : ∀ j u, (∀ s ∈ Icc (0 : ℝ) 1, motion (l.take j) (lineMap (v k) (v (k + 1)) s) =
          lineMap (Function.update v (i + 1) u k) (Function.update v (i + 1) u (k + 1)) s) →
        ∀ᶠ r : ℝ in 𝓝 0, motion (l'.take j) (lineMap (v k) (v (k + 1)) s₀ + r • w) =
          motion (l'.take j) (lineMap (v k) (v (k + 1)) s₀) +
            r • t • (Function.update v (i + 1) u (k + 1) - Function.update v (i + 1) u k) := by
      intro j u hju
      have hev : ∀ᶠ r : ℝ in 𝓝 0, s₀ + r * t ∈ Ioo (0 : ℝ) 1 :=
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun r : ℝ => s₀ + r * t)).eventually_mem
          (show (0 : ℝ) ∈ (fun r : ℝ => s₀ + r * t) ⁻¹' Ioo 0 1 by simpa using hs₀)
      filter_upwards [hev] with r hr
      have e : lineMap (v k) (v (k + 1)) s₀ + r • w =
          lineMap (v k) (v (k + 1)) (s₀ + r * t) := by
        rw [ht, lineMap_apply_module', lineMap_apply_module']
        module
      have hmem : ∀ s ∈ Icc (0 : ℝ) 1, lineMap (v k) (v (k + 1)) s ∈ polyline v n := fun s hs =>
        segment_subset_polyline hk (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs)
      rw [e, heq j (hmem _ (Ioo_subset_Icc_self hr)), heq j (hmem _ (Ioo_subset_Icc_self hs₀)),
        hju _ (Ioo_subset_Icc_self hr), hju _ (Ioo_subset_Icc_self hs₀), lineMap_apply_module',
        lineMap_apply_module']
      module
    refine ⟨fun j => ?_, t • (Function.update v (i + 1) P (k + 1) - Function.update v (i + 1) P k),
      ?_, fun _ => ?_⟩
    · obtain ⟨u, -, hju⟩ := hedge j
      exact isStraightAt_add_iff.2 ⟨_, hline j u (hju k hk)⟩
    · rw [hfull]
      exact hline _ P (hue k hk)
    · rw [hfull, heq _ (segment_subset_polyline hk (by
        rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ (Ioo_subset_Icc_self hs₀))),
        hue k hk s₀ (Ioo_subset_Icc_self hs₀)]
      obtain ⟨k1, k2, -⟩ := dropVertex_edge (v := v) i k
      rcases lt_trichotomy k i with h | h | h
      · refine ⟨k, by omega, ?_, t, ?_⟩
        · rw [hP k (by omega), hP (k + 1) (by omega), (k1 h).1, (k1 h).2,
            openSegment_eq_image_lineMap]
          exact mem_image_of_mem _ hs₀
        · rw [hP k (by omega), hP (k + 1) (by omega), (k1 h).1, (k1 h).2]
      · subst h
        rw [hP k (by omega), Function.update_self]
        refine ⟨k, by omega, ?_, t * θ, ?_⟩
        · rw [(k2 rfl).1, (k2 rfl).2, openSegment_eq_image_lineMap]
          refine ⟨θ * s₀, ⟨mul_pos hθ.1 hs₀.1, by nlinarith [hθ.2, hs₀.2, hs₀.1]⟩, ?_⟩
          simp only [P, lineMap_apply_module']
          module
        · rw [(k2 rfl).1, (k2 rfl).2]
          simp only [P, lineMap_apply_module']
          module
      rcases eq_or_ne k (i + 1) with rfl | h'
      · obtain ⟨-, i2, -⟩ := dropVertex_edge (v := v) i i
        rw [Function.update_self, hP (i + 1 + 1) (by omega)]
        refine ⟨i, by omega, ?_, t * (1 - θ), ?_⟩
        · rw [(i2 rfl).1, (i2 rfl).2, openSegment_eq_image_lineMap]
          refine ⟨θ + s₀ * (1 - θ), ⟨by nlinarith [hθ.1, hθ.2, hs₀.1],
            by nlinarith [hθ.2, hs₀.2]⟩, ?_⟩
          simp only [P, lineMap_apply_module']
          module
        · rw [(i2 rfl).1, (i2 rfl).2]
          simp only [P, lineMap_apply_module']
          module
      · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        obtain ⟨-, -, k3⟩ := dropVertex_edge (v := v) i k'
        rw [hP (k' + 1) (by omega), hP (k' + 1 + 1) (by omega)]
        refine ⟨k', by omega, ?_, t, ?_⟩
        · rw [(k3 (by omega)).1, (k3 (by omega)).2, openSegment_eq_image_lineMap]
          exact mem_image_of_mem _ hs₀
        · rw [(k3 (by omega)).1, (k3 (by omega)).2]
  · have hline : ∀ j, ∀ᶠ r : ℝ in 𝓝 0,
        motion (l'.take j) (c + r • w) = motion (l'.take j) c + r • w := by
      intro j
      obtain ⟨τ, hτ⟩ := htr j c ⟨⟨(c, w), hg, rfl⟩, hc⟩
      have ht : Tendsto (fun r : ℝ => c + r • w) (𝓝 0) (𝓝 c) :=
        (by fun_prop : Continuous fun r : ℝ => c + r • w).tendsto' 0 c (by simp)
      filter_upwards [ht.eventually hτ] with r hr
      rw [hr, hτ.self_of_nhds]
      abel
    refine ⟨fun j => isStraightAt_add_iff.2 ⟨w, hline j⟩, w, hfull ▸ hline _, fun hmem => ?_⟩
    rw [← himage] at hmem
    obtain ⟨x, hx, hxc⟩ := hmem
    exact absurd ((show x = c from injective_motion hpush hxc) ▸ hx) hc

/-- A simple arc with a straight vertex or an ear loses this vertex by pushes with small
constants that are affine on every edge at every stage. -/
theorem exists_step {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsClosed K)
    (hv : IsSimplePolyline v n) (h0 : v 0 ∈ frontier K) (hn : v n ∈ frontier K)
    (hpq : openSegment ℝ (v 0) (v n) ⊆ interior K)
    (hin : ∀ x ∈ polyline v n, x ≠ v 0 → x ≠ v n → x ∈ interior K) (hn2 : 2 ≤ n) :
    ∃ i, i + 2 ≤ n ∧
      (∀ k < n, k ≠ i → k ≠ i + 1 → ∀ z ∈ segment ℝ (v k) (v (k + 1)),
        z ∈ segment ℝ (v i) (v (i + 2)) → z = v i ∨ z = v (i + 2)) ∧
      openSegment ℝ (v i) (v (i + 2)) ⊆ interior K ∧
      ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ l : List (ℝ × ℝ → ℝ × ℝ),
        (∀ d ∈ l, IsPush d ∧ LipschitzWith (1 / 4) d) ∧
        (∀ j, ∀ x ∉ interior K, motion (l.take j) x = x) ∧
        ∀ j, ∃ u, (l.length ≤ j → u = lineMap (v i) (v (i + 2)) θ) ∧
          ∀ k < n, ∀ s ∈ Icc (0 : ℝ) 1, motion (l.take j) (lineMap (v k) (v (k + 1)) s) =
            lineMap (Function.update v (i + 1) u k) (Function.update v (i + 1) u (k + 1)) s := by
  classical
  have hpK : ∀ m ≤ n, v m ∈ K := fun m hm => by
    by_cases h : v m = v 0 ∨ v m = v n
    · rcases h with h | h <;> rw [h]
      · exact hKc.frontier_subset h0
      · exact hKc.frontier_subset hn
    · push Not at h
      exact interior_subset (hin _ (mem_polyline (by omega) hm) h.1 h.2)
  have hvK : ∀ m, 0 < m → m < n → v m ∈ interior K := fun m h1 h2 =>
    hin _ (mem_polyline (by omega) h2.le)
      (fun e => by have := hv.eq_of_apply_eq h2.le (Nat.zero_le n) e; omega)
      (fun e => by have := hv.eq_of_apply_eq h2.le le_rfl e; omega)
  have hopen : ∀ i, i + 2 ≤ n → openSegment ℝ (v i) (v (i + 2)) ⊆ interior K := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rcases hi.eq_or_lt with h | h
      · rwa [h]
      · exact hK.openSegment_closure_interior_subset_interior (subset_closure (hpK 0 (by omega)))
          (hvK _ (by omega) h)
    · exact hK.openSegment_interior_closure_subset_interior (hvK i hi0 (by omega))
        (subset_closure (hpK _ hi))
  have hsides : ∀ i, i + 2 ≤ n → ∀ k < n, k ≠ i → k ≠ i + 1 →
      ∀ z ∈ segment ℝ (v k) (v (k + 1)), z ∈ segment ℝ (v i) (v (i + 1)) ∪
        segment ℝ (v (i + 1)) (v (i + 2)) → z = v i ∨ z = v (i + 2) := by
    intro i hi k hk hki hki' z hz hz'
    rcases hz' with hz' | hz'
    · rcases hv.eq_of_mem_edges hk (show i < n by omega) hki hz hz' with ⟨-, e⟩ | ⟨e, -⟩
      · exact Or.inl e
      · omega
    · rcases hv.eq_of_mem_edges hk (show i + 1 < n by omega) hki' hz hz' with ⟨e, -⟩ | ⟨e, e'⟩
      · omega
      · exact Or.inr (by rw [e', e])
  by_cases hstraight : ∃ i, i + 2 ≤ n ∧
      planeCross (v i - v (i + 1)) (v (i + 2) - v (i + 1)) = 0
  · -- a straight vertex
    obtain ⟨i, hi, hcr⟩ := hstraight
    set A := v i - v (i + 1) with hA
    set B := v (i + 2) - v (i + 1) with hB
    have hA0 : A ≠ 0 := sub_ne_zero.2 (hv.1 i (by omega))
    have hB0 : B ≠ 0 := sub_ne_zero.2 (hv.1 (i + 1) (by omega)).symm
    obtain ⟨t, ht⟩ : ∃ t : ℝ, B = t • A := by
      simp only [planeCross] at hcr
      by_cases hA1 : A.1 = 0
      · have hA2 : A.2 ≠ 0 := fun h => hA0 (Prod.ext hA1 h)
        refine ⟨B.2 / A.2, ?_⟩
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        · rw [hA1, mul_zero]
          rw [hA1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcr
          exact hcr.resolve_left hA2
        · field_simp
      · refine ⟨B.1 / A.1, ?_⟩
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp
        linarith
    have htneg : t < 0 := by
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact h
      · exact absurd (by rw [ht, zero_smul]) hB0
      exfalso
      -- the two edges would overlap
      have hμ : 0 < min 1 t := lt_min one_pos h
      have h1 : v (i + 1) + min 1 t • A ∈ segment ℝ (v i) (v (i + 1)) := by
        rw [segment_symm, segment_eq_image_lineMap]
        exact ⟨min 1 t, ⟨hμ.le, min_le_left _ _⟩, by rw [lineMap_apply_module', add_comm]⟩
      have h2 : v (i + 1) + min 1 t • A ∈ segment ℝ (v (i + 1)) (v (i + 1 + 1)) := by
        rw [segment_eq_image_lineMap]
        refine ⟨min 1 t / t, ⟨by positivity, (div_le_one h).2 (min_le_right _ _)⟩, ?_⟩
        rw [lineMap_apply_module', show v (i + 1 + 1) - v (i + 1) = B from rfl, ht, smul_smul,
          div_mul_cancel₀ _ h.ne', add_comm]
      have h3 := (hv.2 i (i + 1) (by omega) (by omega) ⟨h1, h2⟩).2
      rw [add_eq_left, smul_eq_zero] at h3
      exact h3.elim hμ.ne' hA0
    have hθ : 1 / (1 - t) ∈ Ioo (0 : ℝ) 1 :=
      ⟨by positivity [show 0 < 1 - t by linarith],
        (div_lt_one (by linarith)).2 (by linarith)⟩
    have hmid : v (i + 1) = lineMap (v i) (v (i + 2)) (1 / (1 - t)) := by
      have hne : (1 : ℝ) - t ≠ 0 := by linarith
      have h : v (i + 2) - v i = (t - 1) • A := by
        rw [sub_smul, one_smul, ← ht, hA, hB]
        abel
      rw [lineMap_apply_module', h, smul_smul, show 1 / (1 - t) * (t - 1) = -1 by
        field_simp; ring, hA]
      module
    refine ⟨i, hi, fun k hk hki hki' z hz hz' => hsides i hi k hk hki hki' z hz ?_, hopen i hi,
      1 / (1 - t), hθ, [], by simp, by simp, fun j => ⟨v (i + 1), fun _ => hmid, fun k _ s _ => ?_⟩⟩
    · rwa [← segment_union_lineMap (v i) (v (i + 2)) (Ioo_subset_Icc_self hθ), ← hmid] at hz'
    · simp
  push Not at hstraight
  -- an ear
  obtain ⟨i, hi, T, hT⟩ := exists_ear hK hKc hv h0 hn hin hn2 hstraight
  obtain ⟨ha1, hv1, hb1, ha2, hv2, hb2⟩ := T.coords
  have hout : ∀ k < n, k ≠ i → k ≠ i + 1 → ∀ z ∈ segment ℝ (v k) (v (k + 1)), z ∈ T.tri →
      z = v i ∨ z = v (i + 2) := by
    intro k hk hki hki' z hz hzT
    have hend : ∀ m ≤ n, m ≠ i + 1 → v m ∈ T.tri → v m = v i ∨ v m = v (i + 2) :=
      fun m hm hne hmT => by
        rcases hT m hm hmT with rfl | h | rfl
        · exact Or.inl rfl
        · exact absurd h hne
        · exact Or.inr rfl
    refine T.eq_of_mem_segment (hsides i hi k hk hki hki') (hend k hk.le hki')
      (hend (k + 1) hk (by omega)) ?_ ?_ ?_ ?_ hz hzT
    · exact fun h => (hv.mem_edge (by omega) hk h).imp (congrArg v) (congrArg v)
    · exact fun h => (hv.mem_edge hi hk h).imp (congrArg v) (congrArg v)
    · exact fun h => hki (hv.eq_of_apply_eq hk.le (by omega) h.1)
    · intro h
      have h1 := hv.eq_of_apply_eq hk.le hi h.1
      have h2 := hv.eq_of_apply_eq hk (show i ≤ n by omega) h.2
      omega
  have hbase : segment ℝ (v i) (v (i + 2)) ⊆ T.tri := by
    rw [segment_eq_image_lineMap]
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [apply_lineMap, lineMap_apply_ring', ha1, hb1, ha2, hb2] <;>
      linarith [hr.1, hr.2]
  obtain ⟨ℓ, hℓv, hℓM, hℓa, hℓb, hℓK, hℓout⟩ := T.exists_quad hK (subset_closure (hpK i (by omega)))
    (subset_closure (hpK _ hi)) (hvK _ (by omega) (by omega)) (hopen i hi)
    (fun k : {k : Fin n // k.1 ≠ i ∧ k.1 ≠ i + 1} => v k.1.1) (fun k => v (k.1.1 + 1))
    (fun k => hout k.1.1 k.1.2 k.2.1 k.2.2)
    (fun k => ⟨fun h => (hv.mem_edge (by omega) k.1.2 h).imp (congrArg v) (congrArg v),
      fun h => (hv.mem_edge hi k.1.2 h).imp (congrArg v) (congrArg v)⟩)
  obtain ⟨l, hl, hlfix, hlend, hlcone⟩ := exists_pushes_move ℓ hℓv hℓM
    (show (0 : ℝ≥0) < 1 / 4 by norm_num)
  refine ⟨i, hi, fun k hk hki hki' z hz hz' => hout k hk hki hki' z hz (hbase hz'), hopen i hi,
    1 / 2, ⟨by norm_num, by norm_num⟩, l, fun d hd => ⟨(hl d hd).1, (hl d hd).2.1⟩,
    fun j x hx => ?_, fun j => ?_⟩
  · obtain ⟨k, hk⟩ : ∃ k, ℓ k x ≤ 0 := by
      by_contra h
      push Not at h
      exact hx (hℓK x h)
    exact hlfix j x k hk
  obtain ⟨u, -, hu⟩ := hlcone j
  refine ⟨u, fun hj => ?_, fun k hk s hs => ?_⟩
  · have h := hu (v i) hℓa.1 hℓa.2 0 (left_mem_Icc.2 zero_le_one)
    rw [List.take_of_length_le hj, lineMap_apply_zero, lineMap_apply_zero, hlend] at h
    rw [← h, midpoint, invOf_eq_inv, one_div]
  rcases eq_or_ne k i with rfl | hki
  · rw [Function.update_self, Function.update_of_ne (by omega), ← lineMap_apply_one_sub,
      hu _ hℓa.1 hℓa.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩, lineMap_apply_one_sub]
  rcases eq_or_ne k (i + 1) with rfl | hki'
  · rw [Function.update_self, Function.update_of_ne (by omega)]
    exact hu _ hℓb.1 hℓb.2 s hs
  obtain ⟨m, hm⟩ := hℓout ⟨⟨k, hk⟩, hki, hki'⟩ _
    (by rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hs)
  rw [Function.update_of_ne hki', Function.update_of_ne (by omega), hlfix j _ m hm]

/-- **Straightening a crosscut.**  Pushes that fix the points off the interior of a convex body
carry a simple polygonal crosscut onto the segment between its ends and keep finitely many germs
straight, those on the arc being inside edges along them. -/
theorem exists_straighten_crosscut {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKc : IsCompact K)
    {p q : ℝ × ℝ} (hp : p ∈ frontier K) (hq : q ∈ frontier K)
    (hpq : openSegment ℝ p q ⊆ interior K) {v : ℕ → ℝ × ℝ} {n : ℕ}
    (hv : IsSimplePolyline v n) (h0 : v 0 = p) (hn : v n = q)
    (hin : ∀ x ∈ polyline v n, x ≠ p → x ≠ q → x ∈ interior K)
    {G : Set ((ℝ × ℝ) × (ℝ × ℝ))} (hG : G.Finite) (hGK : ∀ g ∈ G, g.1 ∈ interior K)
    (hGv : ∀ g ∈ G, g.1 ∈ polyline v n → ∃ i < n, g.1 ∈ openSegment ℝ (v i) (v (i + 1)) ∧
      ∃ t : ℝ, g.2 = t • (v (i + 1) - v i)) :
    ∃ l : List (ℝ × ℝ → ℝ × ℝ), (∀ d ∈ l, IsPush d) ∧
      (∀ j x, x ∉ interior K → motion (l.take j) x = x) ∧
      (∀ g ∈ G, ∀ j, IsStraightAt (motion (l.take j)) g.1 (g.1 + g.2) 0) ∧
      motion l '' polyline v n = segment ℝ p q := by
  classical
  induction n using Nat.strong_induction_on generalizing v G with
  | _ n ih =>
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · obtain rfl : n = 1 := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · refine absurd (hpq ?_) hp.2
        rw [← h0, ← hn, openSegment_same]
        rfl
      · omega
    refine ⟨[], by simp, by simp, fun g _ j => isStraightAt_add_iff.2 ⟨g.2, ?_⟩, ?_⟩
    · exact Eventually.of_forall fun r => by simp
    · have h1 : polyline v 1 = segment ℝ p q := by simp [polyline, ← h0, ← hn]
      simp [h1, funext motion_nil]
  obtain ⟨i, hi, hmeet, hopen, θ, hθ, l₀, hl₀, hfix₀, hedge⟩ :=
    exists_step hK hKc.isClosed hv (h0 ▸ hp) (hn ▸ hq) (by rwa [h0, hn])
      (by rwa [h0, hn]) hn2
  obtain ⟨l₁, hpush₁, hfix₁, himage, hgerm⟩ :=
    exists_dropVertex hi hθ l₀ hl₀ hfix₀ hedge hG hGK hGv
  choose! w hw hwplaced using fun g hg => (hgerm g hg).2
  have hv' := isSimplePolyline_dropVertex hv hi hmeet
  have h0' : dropVertex v i 0 = p := by simp [dropVertex, h0]
  have hn' : dropVertex v i (n - 1) = q := by
    simp [dropVertex, show ¬(n - 1 ≤ i) by omega, show n - 1 + 1 = n by omega, hn]
  have hmotion : ∀ x ∉ interior K, motion l₁ x = x := fun x hx => by
    simpa using hfix₁ l₁.length x hx
  have hin' : ∀ x ∈ polyline (dropVertex v i) (n - 1), x ≠ p → x ≠ q → x ∈ interior K := by
    intro x hx hxp hxq
    rw [← himage] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_contra hout
    have h : motion l₁ y = y := injective_motion hpush₁ (hmotion _ hout)
    rw [h] at hout hxp hxq
    exact hout (hin y hy hxp hxq)
  have hGK' : ∀ g ∈ G, motion l₁ g.1 ∈ interior K := fun g hg => by
    by_contra hout
    have h : motion l₁ g.1 = g.1 := injective_motion hpush₁ (hmotion _ hout)
    exact hout (h.symm ▸ hGK g hg)
  obtain ⟨l₂, hpush₂, hfix₂, hstraight₂, himage₂⟩ := ih (n - 1) (by omega) hv' h0' hn' hin'
    (G := (fun g => (motion l₁ g.1, w g)) '' G) (hG.image _)
    (by rintro _ ⟨g, hg, rfl⟩; exact hGK' g hg)
    (by rintro _ ⟨g, hg, rfl⟩; exact hwplaced g hg)
  refine ⟨l₁ ++ l₂, List.forall_mem_append.2 ⟨hpush₁, hpush₂⟩, fun j x hx => ?_,
    fun g hg j => ?_, ?_⟩
  · rw [List.take_append, motion_append, hfix₁ j x hx, hfix₂ _ x hx]
  · rw [List.take_append]
    rcases le_total j l₁.length with hj | hj
    · rw [Nat.sub_eq_zero_of_le hj, List.take_zero, List.append_nil]
      exact (hgerm g hg).1 j
    · rw [List.take_of_length_le hj]
      obtain ⟨w', hw'⟩ := isStraightAt_add_iff.1 (hstraight₂ _ (mem_image_of_mem _ hg)
        (j - l₁.length))
      refine isStraightAt_add_iff.2 ⟨w', ?_⟩
      filter_upwards [hw g hg, hw'] with r h1 h2
      rw [motion_append, motion_append, h1, h2]
  · rw [show motion (l₁ ++ l₂) = motion l₂ ∘ motion l₁ from funext (motion_append l₁ l₂),
      image_comp, himage, himage₂]

end FloerLinks.SameLink
