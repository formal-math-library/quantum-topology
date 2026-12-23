/-
The recorded empty rectangles between two grid states are the empty rectangles of the torus that
connect them.
-/
import Canon.Lemmas.Grid.TorusRectangle

/-!
# Rectangles on the torus between grid states

A grid state `x` is drawn on the torus as the points in which each vertical circle `i` meets the
horizontal circle `x i`. An embedded rectangle connects `x` to `y` by a condition on its corners
and on the boundary orientation of its horizontal sides. In the numbers recorded by `Grid.RectB`,
this says that the lower left and the upper right corner belong to `x`, the two others to `y`, and
that the states agree elsewhere; so the recorded empty rectangles `Grid.EmptyRectB` are the empty
rectangles of the torus.

## Main results

* `Grid.IsEmbeddedRectangle.connects_iff`: the condition in terms of the recorded rectangle.
* `Grid.EmptyRectB.bijOn_region`: the recorded empty rectangles from `x` to `y` correspond to the
  embedded rectangles that connect `x` to `y` and have no point of `x` in their interior.
* `Grid.ncard_connects`: if `x` and `y` differ on exactly two horizontal circles, then exactly two
  embedded rectangles connect `x` to `y`.
-/

open Set unitInterval Topology

namespace Grid

section Circle

variable {p u v : ℝ}

theorem eventually_add_mem (h : u < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((u + t : ℝ) : AddCircle p) ∈ ((↑) : ℝ → AddCircle p) '' Icc u v := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
  exact ⟨_, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

theorem eventually_sub_mem (h : u < v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((v - t : ℝ) : AddCircle p) ∈ ((↑) : ℝ → AddCircle p) '' Icc u v := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
  exact ⟨_, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

theorem eventually_add_notMem (h : u ≤ v) (h' : v < u + p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((v + t : ℝ) : AddCircle p) ∉ ((↑) : ℝ → AddCircle p) '' Icc u v := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h')] with t ht
  exact coe_notMem_arc h ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem eventually_sub_notMem (h : u ≤ v) (h' : v < u + p) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ((u - t : ℝ) : AddCircle p) ∉ ((↑) : ℝ → AddCircle p) '' Icc u v := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h')] with t ht
  rw [← AddCircle.coe_add_period]
  exact coe_notMem_arc h ⟨by linarith [ht.2], by linarith [ht.1]⟩

end Circle

variable {n : ℕ}

/-- The points of a grid state on the torus: the vertical circle `i` carries its point of
intersection with the horizontal circle `x i`. -/
def torusPoints (x : Equiv.Perm (Fin n)) : Set (GridTorus n) :=
  range fun i : Fin n => toTorus n ((i : ℝ), (x i : ℝ))

theorem toTorus_mem_torusPoints_iff {x : Equiv.Perm (Fin n)} {i j : Fin n} :
    toTorus n ((i : ℝ), (j : ℝ)) ∈ torusPoints x ↔ x i = j := by
  constructor
  · rintro ⟨i', h⟩
    obtain rfl := coe_fin_injective (congrArg Prod.fst h)
    exact coe_fin_injective (congrArg Prod.snd h)
  · rintro rfl
    exact ⟨i, rfl⟩

/-- A horizontal arc on the boundary of the region `R` runs from `P` to `Q` in the direction of the
boundary orientation, which keeps `R` on the left: `R` lies above an arc that runs to the right
(`e = 1`) and below an arc that runs to the left (`e = -1`). -/
def IsPositiveArc (R : Set (GridTorus n)) (P Q : GridTorus n) : Prop :=
  ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ ∃ l > 0, Q = P + toTorus n (e * l, 0) ∧
    ∀ s ∈ Ioo 0 l, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      P + toTorus n (e * s, e * t) ∈ R ∧ P + toTorus n (e * s, -(e * t)) ∉ R

/-- The embedded rectangle `f` connects the grid state `x` to the grid state `y`: the two states
have different points on exactly two horizontal circles, every corner of `f` belongs to one of them,
and in the boundary orientation each horizontal side starts in `x` and ends in `y`. -/
structure Connects (f : C(I × I, GridTorus n)) (x y : Equiv.Perm (Fin n)) : Prop where
  ncard_ne : {j | x.symm j ≠ y.symm j}.ncard = 2
  corner_mem : ∀ s ∈ ({0, 1} : Set I), ∀ t ∈ ({0, 1} : Set I),
    f (s, t) ∈ torusPoints x ∪ torusPoints y
  side : ∀ t ∈ ({0, 1} : Set I),
    IsPositiveArc (range f) (f (0, t)) (f (1, t)) ∧
        f (0, t) ∈ torusPoints x ∧ f (1, t) ∈ torusPoints y ∨
      IsPositiveArc (range f) (f (1, t)) (f (0, t)) ∧
        f (1, t) ∈ torusPoints x ∧ f (0, t) ∈ torusPoints y

namespace RectB

theorem toTorus_mem_region_iff (r : RectB n) (x y : ℝ) : toTorus n (x, y) ∈ r.region ↔
    (x : AddCircle (n : ℝ)) ∈
        ((↑) : ℝ → AddCircle (n : ℝ)) '' Icc (r.left : ℝ) (arcEnd r.left r.right) ∧
      (y : AddCircle (n : ℝ)) ∈
        ((↑) : ℝ → AddCircle (n : ℝ)) '' Icc (r.bottom : ℝ) (arcEnd r.bottom r.top) := by
  rw [r.region_eq]
  rfl

theorem isPositiveArc_bottom (r : RectB n) :
    IsPositiveArc r.region (toTorus n (r.left, r.bottom)) (toTorus n (r.right, r.bottom)) := by
  have h1 := lt_arcEnd r.left r.right
  refine ⟨1, .inl rfl, arcEnd r.left r.right - r.left, sub_pos.2 h1, ?_, fun s hs => ?_⟩
  · rw [toTorus_add, one_mul, add_sub_cancel, add_zero, toTorus_arcEnd_left]
  · filter_upwards [eventually_add_mem (lt_arcEnd r.bottom r.top),
      eventually_sub_notMem (lt_arcEnd r.bottom r.top).le (arcEnd_lt r.bottom_ne_top)] with t h2 h3
    rw [toTorus_add, toTorus_add, r.toTorus_mem_region_iff, r.toTorus_mem_region_iff, one_mul,
      one_mul, ← sub_eq_add_neg]
    exact ⟨⟨⟨_, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, h2⟩, fun h => h3 h.2⟩

theorem isPositiveArc_top (r : RectB n) :
    IsPositiveArc r.region (toTorus n (r.right, r.top)) (toTorus n (r.left, r.top)) := by
  have h1 := lt_arcEnd r.left r.right
  rw [← toTorus_arcEnd_left r.left r.right, ← toTorus_arcEnd_right r.bottom r.top,
    ← toTorus_arcEnd_right r.bottom r.top]
  refine ⟨-1, .inr rfl, arcEnd r.left r.right - r.left, sub_pos.2 h1, ?_, fun s hs => ?_⟩
  · rw [toTorus_add, neg_one_mul, neg_sub, add_sub_cancel, add_zero]
  · filter_upwards [eventually_sub_mem (lt_arcEnd r.bottom r.top),
      eventually_add_notMem (lt_arcEnd r.bottom r.top).le (arcEnd_lt r.bottom_ne_top)] with t h2 h3
    rw [toTorus_add, toTorus_add, r.toTorus_mem_region_iff, r.toTorus_mem_region_iff, neg_one_mul,
      neg_one_mul, neg_neg, ← sub_eq_add_neg, ← sub_eq_add_neg]
    exact ⟨⟨⟨_, ⟨by linarith [hs.2], by linarith [hs.1]⟩, rfl⟩, h2⟩, fun h => h3 h.2⟩

theorem not_isPositiveArc_bottom (r : RectB n) :
    ¬ IsPositiveArc r.region (toTorus n (r.right, r.bottom)) (toTorus n (r.left, r.bottom)) := by
  rw [← toTorus_arcEnd_left r.left r.right]
  rintro ⟨e, rfl | rfl, l, hl, -, h⟩
  · obtain ⟨s, hs, hs'⟩ := ((eventually_add_notMem (lt_arcEnd r.left r.right).le
      (arcEnd_lt r.left_ne_right)).and (Ioo_mem_nhdsGT hl)).exists
    obtain ⟨t, ht, -⟩ := (h s hs').exists
    rw [toTorus_add, r.toTorus_mem_region_iff, one_mul] at ht
    exact hs ht.1
  · obtain ⟨t, ht, ht'⟩ := ((h (l / 2) ⟨by linarith, by linarith⟩).and (eventually_sub_notMem
      (lt_arcEnd r.bottom r.top).le (arcEnd_lt r.bottom_ne_top))).exists
    rw [toTorus_add, r.toTorus_mem_region_iff, neg_one_mul t, ← sub_eq_add_neg] at ht
    exact ht' ht.1.2

theorem not_isPositiveArc_top (r : RectB n) :
    ¬ IsPositiveArc r.region (toTorus n (r.left, r.top)) (toTorus n (r.right, r.top)) := by
  rw [← toTorus_arcEnd_right r.bottom r.top]
  rintro ⟨e, rfl | rfl, l, hl, -, h⟩
  · obtain ⟨t, ht, ht'⟩ := ((h (l / 2) ⟨by linarith, by linarith⟩).and (eventually_add_notMem
      (lt_arcEnd r.bottom r.top).le (arcEnd_lt r.bottom_ne_top))).exists
    rw [toTorus_add, r.toTorus_mem_region_iff, one_mul t] at ht
    exact ht' ht.1.2
  · obtain ⟨s, hs, hs'⟩ := ((eventually_sub_notMem (lt_arcEnd r.left r.right).le
      (arcEnd_lt r.left_ne_right)).and (Ioo_mem_nhdsGT hl)).exists
    obtain ⟨t, ht, -⟩ := (h s hs').exists
    rw [toTorus_add, r.toTorus_mem_region_iff, neg_one_mul s, ← sub_eq_add_neg] at ht
    exact hs ht.1

/-- The conditions on a recorded rectangle under which it connects the grid state `x` to the grid
state `y`. -/
structure Joins (r : RectB n) (x y : Equiv.Perm (Fin n)) : Prop where
  src_left : x r.left = r.bottom
  src_right : x r.right = r.top
  tgt_left : y r.left = r.top
  tgt_right : y r.right = r.bottom
  agree : ∀ i, i ≠ r.left → i ≠ r.right → y i = x i

theorem setOf_symm_ne {r : RectB n} {x y : Equiv.Perm (Fin n)} (x1 : x r.left = r.bottom)
    (x2 : x r.right = r.top) (y1 : y r.left = r.top) (y2 : y r.right = r.bottom) :
    {r.bottom, r.top} ⊆ {j | x.symm j ≠ y.symm j} := by
  rintro _ (rfl | rfl)
  · change x.symm _ ≠ y.symm _
    rw [← x1, Equiv.symm_apply_apply, x1, ← y2, Equiv.symm_apply_apply]
    exact r.left_ne_right
  · change x.symm _ ≠ y.symm _
    rw [← x2, Equiv.symm_apply_apply, x2, ← y1, Equiv.symm_apply_apply]
    exact r.left_ne_right.symm

end RectB

/-- An embedded rectangle connects `x` to `y` exactly when its lower left and its upper right corner
are points of `x`, the two other corners are points of `y`, and `x` and `y` agree on all other
vertical circles. -/
theorem IsEmbeddedRectangle.connects_iff {f : C(I × I, GridTorus n)} (hf : IsEmbeddedRectangle f)
    {r : RectB n} (hr : range f = r.region) (x y : Equiv.Perm (Fin n)) :
    Connects f x y ↔ r.Joins x y := by
  obtain ⟨r', s, s', t, t', hs, ht, hr', h1, h2, h3, h4⟩ := hf.exists_rect
  obtain rfl := RectB.region_injective (hr'.symm.trans hr)
  have c1 : f (s, t) = toTorus n (r'.left, r'.bottom) := Prod.ext (h1 t) (h3 s)
  have c2 : f (s', t) = toTorus n (r'.right, r'.bottom) := Prod.ext (h2 t) (h3 s')
  have c3 : f (s, t') = toTorus n (r'.left, r'.top) := Prod.ext (h1 t') (h4 s)
  have c4 : f (s', t') = toTorus n (r'.right, r'.top) := Prod.ext (h2 t') (h4 s')
  have hpair : ∀ {u v : I}, (u = 0 ∧ v = 1 ∨ u = 1 ∧ v = 0) → ∀ P : I → Prop,
      (∀ w ∈ ({0, 1} : Set I), P w) ↔ P u ∧ P v := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) P
    · simp
    · simp [and_comm]
  have hside : ∀ w, (IsPositiveArc (range f) (f (0, w)) (f (1, w)) ∧
          f (0, w) ∈ torusPoints x ∧ f (1, w) ∈ torusPoints y ∨
        IsPositiveArc (range f) (f (1, w)) (f (0, w)) ∧
          f (1, w) ∈ torusPoints x ∧ f (0, w) ∈ torusPoints y) ↔
      IsPositiveArc (range f) (f (s, w)) (f (s', w)) ∧
          f (s, w) ∈ torusPoints x ∧ f (s', w) ∈ torusPoints y ∨
        IsPositiveArc (range f) (f (s', w)) (f (s, w)) ∧
          f (s', w) ∈ torusPoints x ∧ f (s, w) ∈ torusPoints y := by
    intro w
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact or_comm
  constructor
  · intro hc
    have h5 := (hpair ht _).1 hc.side
    rw [hside, hside, hr, c1, c2, c3, c4] at h5
    simp only [toTorus_mem_torusPoints_iff, r'.isPositiveArc_bottom, r'.isPositiveArc_top,
      r'.not_isPositiveArc_bottom, r'.not_isPositiveArc_top, true_and, false_and, or_false,
      false_or] at h5
    obtain ⟨⟨x1, y2⟩, x2, y1⟩ := h5
    refine ⟨x1, x2, y1, y2, fun i hi hi' => ?_⟩
    have heq := eq_of_subset_of_ncard_le (RectB.setOf_symm_ne x1 x2 y1 y2)
      (by rw [hc.ncard_ne, ncard_pair r'.bottom_ne_top])
    have hxi : x i ∉ ({r'.bottom, r'.top} : Set (Fin n)) := by
      rintro (h | h)
      · exact hi (x.injective (h.trans x1.symm))
      · exact hi' (x.injective (Eq.trans h x2.symm))
    rw [heq] at hxi
    have := not_not.1 hxi
    rw [Equiv.symm_apply_apply] at this
    exact (Equiv.eq_symm_apply _).1 this
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · rw [← ncard_pair r'.bottom_ne_top]
      refine congrArg ncard (Subset.antisymm (fun j hj => ?_)
        (RectB.setOf_symm_ne h.src_left h.src_right h.tgt_left h.tgt_right))
      by_contra! hne
      refine hj ?_
      rw [Equiv.eq_symm_apply, h.agree, Equiv.apply_symm_apply]
      · exact fun h' => hne (.inl (by rw [← h.src_left, ← h', Equiv.apply_symm_apply]))
      · exact fun h' => hne (.inr (by rw [← h.src_right, ← h', Equiv.apply_symm_apply]; rfl))
    · refine (hpair hs _).2 ⟨(hpair ht _).2 ⟨?_, ?_⟩, (hpair ht _).2 ⟨?_, ?_⟩⟩
      · exact .inl (c1 ▸ toTorus_mem_torusPoints_iff.2 h.src_left)
      · exact .inr (c3 ▸ toTorus_mem_torusPoints_iff.2 h.tgt_left)
      · exact .inr (c2 ▸ toTorus_mem_torusPoints_iff.2 h.tgt_right)
      · exact .inl (c4 ▸ toTorus_mem_torusPoints_iff.2 h.src_right)
    · refine (hpair ht _).2 ?_
      rw [hside, hside, hr, c1, c2, c3, c4]
      simp only [toTorus_mem_torusPoints_iff, r'.isPositiveArc_bottom, r'.isPositiveArc_top,
        r'.not_isPositiveArc_bottom, r'.not_isPositiveArc_top, true_and, false_and, or_false,
        false_or]
      exact ⟨⟨h.src_left, h.tgt_right⟩, h.src_right, h.tgt_left⟩

/-- **Recorded and embedded empty rectangles.** The recorded empty rectangles from `x` to `y`
correspond to the embedded rectangles of the torus that connect `x` to `y` and have no point of `x`
in their interior. -/
theorem EmptyRectB.bijOn_region (x y : Equiv.Perm (Fin n)) :
    BijOn (fun r : EmptyRectB n => r.rect.region) {r | r.src = x ∧ r.tgt = y}
      {R | ∃ f, IsEmbeddedRectangle f ∧ range f = R ∧ Connects f x y ∧
        Disjoint (interior R) (torusPoints x)} := by
  have hdisj : ∀ r : RectB n, Disjoint (interior r.region) (torusPoints x) ↔
      ∀ i, InOpenArc r.left r.right i → ¬ InOpenArc r.bottom r.top (x i) := by
    intro r
    rw [r.interior_region, disjoint_comm, Set.disjoint_left]
    unfold torusPoints
    simp only [forall_mem_range, ← coe_mem_arc_iff r.left_ne_right,
      ← coe_mem_arc_iff r.bottom_ne_top]
    exact forall_congr' fun i => not_and
  refine ⟨?_, ?_, ?_⟩
  · rintro r ⟨rfl, rfl⟩
    obtain ⟨f, hf, h⟩ := r.rect.exists_isEmbeddedRectangle
    exact ⟨f, hf, h, (hf.connects_iff h _ _).2
      ⟨r.src_left, r.src_right, r.tgt_left, r.tgt_right, r.agree⟩, (hdisj r.rect).2 r.empty⟩
  · rintro r ⟨rfl, rfl⟩ r' ⟨h1, h2⟩ h
    have h3 := RectB.region_injective h
    cases r
    cases r'
    simp_all
  · rintro _ ⟨f, hf, rfl, hc, hd⟩
    obtain ⟨r, -, hr⟩ := RectB.bijOn_region.surjOn ⟨f, hf, rfl⟩
    have h := (hf.connects_iff hr.symm x y).1 hc
    exact ⟨⟨x, y, r, h.src_left, h.src_right, h.tgt_left, h.tgt_right, h.agree,
      (hdisj r).1 (hr ▸ hd)⟩, ⟨rfl, rfl⟩, hr⟩

/-- If two grid states have different points on exactly two horizontal circles, then exactly two
embedded rectangles connect the first to the second. -/
theorem ncard_connects {x y : Equiv.Perm (Fin n)} (h : {j | x.symm j ≠ y.symm j}.ncard = 2) :
    {R | ∃ f, IsEmbeddedRectangle f ∧ range f = R ∧ Connects f x y}.ncard = 2 := by
  have himg : {R | ∃ f, IsEmbeddedRectangle f ∧ range f = R ∧ Connects f x y} =
      RectB.region '' {r | r.Joins x y} := by
    apply Subset.antisymm
    · rintro _ ⟨f, hf, rfl, hc⟩
      obtain ⟨r, -, hr⟩ := RectB.bijOn_region.surjOn ⟨f, hf, rfl⟩
      exact ⟨r, (hf.connects_iff hr.symm x y).1 hc, hr⟩
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨f, hf, h⟩ := r.exists_isEmbeddedRectangle
      exact ⟨f, hf, h, (hf.connects_iff h x y).2 hr⟩
  obtain ⟨c, d, hcd, hS⟩ := ncard_eq_two.1 h
  obtain ⟨a, rfl⟩ := x.surjective c
  obtain ⟨b, rfl⟩ := x.surjective d
  have hab : a ≠ b := fun h => hcd (congrArg x h)
  have hne : ∀ i, y i ≠ x i ↔ i = a ∨ i = b := fun i => by
    have h1 : x i ∈ {j | x.symm j ≠ y.symm j} ↔ y i ≠ x i := by
      change x.symm (x i) ≠ y.symm (x i) ↔ _
      rw [Equiv.symm_apply_apply, Ne, Equiv.eq_symm_apply]
    rw [← h1, hS, mem_insert_iff, mem_singleton_iff, x.injective.eq_iff, x.injective.eq_iff]
  have hy : ∀ {a b : Fin n}, (∀ i, y i ≠ x i ↔ i = a ∨ i = b) → y a = x b := by
    intro a b hne
    obtain ⟨i, hi⟩ := x.surjective (y a)
    by_cases h1 : i = b
    · rw [← hi, h1]
    · have h2 : i ≠ a := fun h2 => (hne a).2 (.inl rfl) (by rw [← hi, h2])
      have h3 : y i = x i := not_not.1 fun h3 => ((hne i).1 h3).elim h2 h1
      exact absurd (y.injective (h3.trans hi)) h2
  have hya := hy hne
  have hyb := hy fun i => (hne i).trans or_comm
  have hJ : {r : RectB n | r.Joins x y} =
      {⟨a, b, x a, x b, hab, hcd⟩, ⟨b, a, x b, x a, hab.symm, hcd.symm⟩} := by
    apply Subset.antisymm
    · rintro ⟨l, r, c, d, hlr, hcd'⟩ hr
      have h1 := hr.src_left
      have h2 := hr.src_right
      have h3 := hr.tgt_left
      have h4 := hr.tgt_right
      dsimp only at h1 h2 h3 h4
      subst h1 h2
      rcases (hne l).1 (h3 ▸ hcd'.symm) with rfl | rfl <;>
        rcases (hne r).1 (h4 ▸ hcd') with rfl | rfl
      · exact absurd rfl hlr
      · exact .inl rfl
      · exact .inr rfl
      · exact absurd rfl hlr
    · have h5 : ∀ i, i ≠ a → i ≠ b → y i = x i := fun i h1 h2 =>
        not_not.1 fun h3 => ((hne i).1 h3).elim h1 h2
      rintro _ (rfl | rfl)
      · exact ⟨rfl, rfl, hya, hyb, h5⟩
      · exact ⟨rfl, rfl, hyb, hya, fun i h1 h2 => h5 i h2 h1⟩
  rw [himg, ncard_image_of_injective _ RectB.region_injective, hJ, ncard_pair]
  exact fun h => hab (congrArg RectB.left h)

end Grid
