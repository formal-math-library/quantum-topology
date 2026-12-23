/-
Flat connections on the punctured plane, counting crossings of the rays below the punctures.
-/
import Canon.Lemmas.LinkHomotopy.Colouring.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Flat connections on the punctured plane

Give each puncture a group element.  A segment gets the product of the elements of the punctures
whose downward rays it crosses from left to right, in the order of the punctures, and inverse
elements in the other direction.  This is flat off the punctures with a nontrivial element.  It
colours a system of vertical lines in space.

## Main definitions and results

* `LinkHomotopy.planeValue`: the connection.
* `LinkHomotopy.isFlatOn_planeValue`: flatness.
* `LinkHomotopy.exists_colouring_vertical`: the colouring of vertical lines.
-/

open Set

noncomputable section

namespace LinkHomotopy

variable {ι : Type*} {G : Type*} [Group G] (p : ι → ℂ) (l : List ι) (g : ι → G)

/-- The height at the abscissa `r` of the line through `x` and `y`. -/
def lineHeight (x y : ℂ) (r : ℝ) : ℝ :=
  x.im + (r - x.re) / (y.re - x.re) * (y.im - x.im)

open scoped Classical in
/-- The contribution of a puncture to a segment running to the right. -/
def crossTerm (x y : ℂ) (j : ι) : G :=
  if x.re < (p j).re ∧ (p j).re ≤ y.re ∧ lineHeight x y (p j).re < (p j).im then g j else 1

/-- The product of the contributions to a segment running to the right. -/
def rightValue (x y : ℂ) : G :=
  (l.map (crossTerm p g x y)).prod

open scoped Classical in
/-- The connection on segments of the punctured plane. -/
def planeValue (x y : ℂ) : G :=
  if x.re ≤ y.re then rightValue p l g x y else (rightValue p l g y x)⁻¹

/-- Splitting a product at an abscissa. -/
theorem prod_map_split {r : ι → ℝ} {l : List ι} (hl : l.Pairwise fun i j => r i ≤ r j) {b : ℝ}
    {f f₁ f₂ : ι → G} (h : ∀ j ∈ l, (r j ≤ b → f j = f₁ j ∧ f₂ j = 1) ∧
      (b < r j → f j = f₂ j ∧ f₁ j = 1)) :
    (l.map f₁).prod * (l.map f₂).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.1 hl
    have ih := ih hl fun j hj => h j (List.mem_cons_of_mem a hj)
    obtain ⟨h1, h2⟩ := h a List.mem_cons_self
    rcases le_or_gt (r a) b with hab | hab
    · obtain ⟨e1, e2⟩ := h1 hab
      simp only [List.map_cons, List.prod_cons, e1, e2, one_mul, ← ih, mul_assoc]
    · have e : ∀ j ∈ a :: l, f j = f₂ j ∧ f₁ j = 1 := fun j hj => by
        refine (h j hj).2 ?_
        rcases List.mem_cons.1 hj with rfl | hj
        · exact hab
        · exact hab.trans_le (ha j hj)
      rw [List.prod_eq_one (l := (a :: l).map f₁) (by simpa using fun j hj => (e j hj).2),
        one_mul, List.map_congr_left fun j hj => (e j hj).1.symm]

/-- The point of a segment over an abscissa between those of its ends. -/
theorem lineHeight_mem_segment {x y : ℂ} {r : ℝ} (h : x.re < y.re) (h₁ : x.re ≤ r)
    (h₂ : r ≤ y.re) : (⟨r, lineHeight x y r⟩ : ℂ) ∈ segment ℝ x y := by
  have hd : 0 < y.re - x.re := sub_pos.2 h
  rw [segment_eq_image']
  refine ⟨(r - x.re) / (y.re - x.re), ⟨div_nonneg (by linarith) hd.le,
    (div_le_one hd).2 (by linarith)⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.add_re, Complex.smul_re, Complex.sub_re, smul_eq_mul]
    field_simp
    ring
  · simp only [lineHeight, Complex.add_im, Complex.smul_im, Complex.sub_im, smul_eq_mul]

/-- A puncture outside a convex set is on the same side of two of its points over its
abscissa. -/
theorem lt_iff_lt_of_notMem {K : Set ℂ} (hK : Convex ℝ K) {z : ℂ} (hz : z ∉ K) {s t : ℝ}
    (hs : (⟨z.re, s⟩ : ℂ) ∈ K) (ht : (⟨z.re, t⟩ : ℂ) ∈ K) : s < z.im ↔ t < z.im := by
  have key : ∀ {s t : ℝ}, (⟨z.re, s⟩ : ℂ) ∈ K → (⟨z.re, t⟩ : ℂ) ∈ K → s ≤ z.im → z.im ≤ t →
      False := by
    intro s t hs ht h₁ h₂
    obtain ⟨a, b, ha, hb, hab, he⟩ :=
      (Convex.mem_Icc (h₁.trans h₂)).1 (⟨h₁, h₂⟩ : z.im ∈ Set.Icc s t)
    refine hz ?_
    have : z = a • (⟨z.re, s⟩ : ℂ) + b • (⟨z.re, t⟩ : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
        rw [← add_mul, hab, one_mul]
      · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
        exact he.symm
    rw [this]
    exact hK hs ht ha hb hab
  constructor <;> intro h <;> by_contra hc
  · exact key hs ht h.le (not_lt.1 hc)
  · exact key ht hs h.le (not_lt.1 hc)

variable {p l g}

/-- A point and itself have trivial value. -/
theorem rightValue_of_re_eq {x y : ℂ} (h : x.re = y.re) : rightValue p l g x y = 1 := by
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
  exact if_neg fun hc => (hc.1.trans_le hc.2.1).ne h

/-- Segments running to the right compose on a triangle off the punctures. -/
theorem rightValue_mul (hl : l.Pairwise fun i j => (p i).re ≤ (p j).re) {x m y : ℂ}
    (hxm : x.re ≤ m.re) (hmy : m.re ≤ y.re) {K : Set ℂ} (hK : Convex ℝ K) (hx : x ∈ K)
    (hm : m ∈ K) (hy : y ∈ K) (hp : ∀ j ∈ l, p j ∈ K → g j = 1) :
    rightValue p l g x m * rightValue p l g m y = rightValue p l g x y := by
  refine prod_map_split (r := fun j => (p j).re) hl (b := m.re) fun j hj => ?_
  by_cases hg : g j = 1
  · simp [crossTerm, hg]
  have hz : p j ∉ K := fun h => hg (hp j hj h)
  refine ⟨fun h => ⟨?_, if_neg fun hc => hc.1.not_ge h⟩,
    fun h => ⟨?_, if_neg fun hc => hc.2.1.not_gt h⟩⟩
  · simp only [crossTerm]
    by_cases hxj : x.re < (p j).re
    swap
    · rw [if_neg fun hc => hxj hc.1, if_neg fun hc => hxj hc.1]
    have e := lt_iff_lt_of_notMem hK hz
      (hK.segment_subset hx hy (lineHeight_mem_segment
        (hxj.trans_le (h.trans hmy)) hxj.le (h.trans hmy)))
      (hK.segment_subset hx hm (lineHeight_mem_segment (hxj.trans_le h) hxj.le h))
    simp only [hxj, h, h.trans hmy, e, true_and]
  · simp only [crossTerm]
    by_cases hjy : (p j).re ≤ y.re
    swap
    · rw [if_neg fun hc => hjy hc.2.1, if_neg fun hc => hjy hc.2.1]
    have e := lt_iff_lt_of_notMem hK hz
      (hK.segment_subset hx hy (lineHeight_mem_segment
        ((hxm.trans_lt h).trans_le hjy) (hxm.trans h.le) hjy))
      (hK.segment_subset hm hy (lineHeight_mem_segment (h.trans_le hjy) h.le hjy))
    simp only [hxm.trans_lt h, h, hjy, e, true_and]

/-- The connection is flat off the punctures with a nontrivial element. -/
theorem planeValue_mul (hl : l.Pairwise fun i j => (p i).re ≤ (p j).re) {x y z : ℂ} {K : Set ℂ}
    (hK : Convex ℝ K) (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K)
    (hp : ∀ j ∈ l, p j ∈ K → g j = 1) :
    planeValue p l g x y * planeValue p l g y z = planeValue p l g x z := by
  classical
  have R : ∀ {a b c : ℂ}, a ∈ K → b ∈ K → c ∈ K → a.re ≤ b.re → b.re ≤ c.re →
      rightValue p l g a b * rightValue p l g b c = rightValue p l g a c :=
    fun ha hb hc h1 h2 => rightValue_mul hl h1 h2 hK ha hb hc hp
  have pos : ∀ {a b : ℂ}, a.re ≤ b.re → planeValue p l g a b = rightValue p l g a b :=
    fun h => if_pos h
  have neg : ∀ {a b : ℂ}, b.re ≤ a.re → planeValue p l g a b = (rightValue p l g b a)⁻¹ :=
    fun {a b} h => by
      rcases eq_or_lt_of_le h with e | e
      · rw [pos e.ge, rightValue_of_re_eq e.symm, rightValue_of_re_eq e, inv_one]
      · exact if_neg e.not_ge
  rcases le_total x.re y.re with h1 | h1 <;> rcases le_total y.re z.re with h2 | h2 <;>
    rcases le_total x.re z.re with h3 | h3
  · rw [pos h1, pos h2, pos h3, R hx hy hz h1 h2]
  · rw [pos h1, pos h2, pos (h1.trans h2), R hx hy hz h1 h2]
  · rw [pos h1, neg h2, pos h3, ← R hx hz hy h3 h2, mul_inv_cancel_right]
  · rw [pos h1, neg h2, neg h3, ← R hz hx hy h3 h1]; group
  · rw [neg h1, pos h2, pos h3, ← R hy hx hz h1 h3, inv_mul_cancel_left]
  · rw [neg h1, pos h2, neg h3, ← R hy hz hx h2 h3]; group
  · rw [neg h1, neg h2, neg (h2.trans h1), ← R hz hy hx h2 h1, mul_inv_rev]
  · rw [neg h1, neg h2, neg h3, ← R hz hy hx h2 h1, mul_inv_rev]

/-- The connection is flat off the punctures with a nontrivial element. -/
theorem isFlatOn_planeValue (hl : l.Pairwise fun i j => (p i).re ≤ (p j).re) {U : Set ℂ}
    (hU : ∀ j ∈ l, p j ∈ U → g j = 1) : IsFlatOn U (planeValue p l g) :=
  fun x y z h => planeValue_mul hl (convex_convexHull ℝ ({x, y, z} : Set ℂ))
    (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
    (subset_convexHull ℝ _ (by simp)) fun j hj hj' => hU j hj (h hj')

/-- The connection is natural in the group. -/
theorem map_planeValue {H : Type*} [Group H] (φ : G →* H) (x y : ℂ) :
    φ (planeValue p l g x y) = planeValue p l (φ ∘ g) x y := by
  classical
  have h : ∀ a b : ℂ, φ (rightValue p l g a b) = rightValue p l (φ ∘ g) a b := fun a b => by
    simp only [rightValue, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, crossTerm]
    split_ifs <;> simp
  simp only [planeValue]
  split_ifs <;> simp [h]

/-- The lines over the punctures. -/
def verticalLines (p : ι → ℂ) (j : ι) : Set (ℂ × ℝ) :=
  {z | z.1 = p j}

/-- The lines over the punctures are closed. -/
theorem isClosed_verticalLines (p : ι → ℂ) (j : ι) : IsClosed (verticalLines p j) :=
  isClosed_eq continuous_fst continuous_const

/-- There is a list of all indices by increasing abscissa. -/
theorem exists_sorted_list [Fintype ι] (p : ι → ℂ) :
    ∃ l : List ι, (l.Pairwise fun i j => (p i).re ≤ (p j).re) ∧ l.Nodup ∧ ∀ j, j ∈ l := by
  classical
  let le : ι → ι → Bool := fun i j => decide ((p i).re ≤ (p j).re)
  refine ⟨(Finset.univ : Finset ι).toList.mergeSort le, ?_,
    (List.mergeSort_perm _ le).nodup_iff.2 (Finset.nodup_toList _), fun j =>
    (List.mergeSort_perm _ le).mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ j))⟩
  have := List.pairwise_mergeSort (le := le)
    (fun a b c h₁ h₂ => by simp only [le, decide_eq_true_eq] at *; exact h₁.trans h₂)
    (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (Finset.univ : Finset ι).toList
  exact this.imp fun h => by simpa [le] using h

/-- **The colouring of vertical lines** with given elements of the subgroups. -/
theorem exists_colouring_vertical {A : ι → Subgroup G}
    (hl : l.Pairwise fun i j => (p i).re ≤ (p j).re) (hg : ∀ j, g j ∈ A j) :
    ∃ C : Colouring A (verticalLines p), ∀ T x y,
      C.val T x y = QuotientGroup.mk' (subgroupSpan A T) (planeValue p l g x.1 y.1) := by
  classical
  refine ⟨⟨fun T x y => QuotientGroup.mk' _ (planeValue p l g x.1 y.1), fun T x y z h => ?_,
    fun T T' h x y _ => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [map_planeValue]
    refine planeValue_mul hl (convex_convexHull ℝ ({x.1, y.1, z.1} : Set ℂ))
      (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) fun j _ hj => ?_
    by_cases hT : j ∈ T
    · exact (QuotientGroup.eq_one_iff _).2 (le_subgroupSpan hT (hg j))
    exfalso
    have him := (LinearMap.fst ℝ ℂ ℝ).image_convexHull ({x, y, z} : Set (ℂ × ℝ))
    simp only [Set.image_insert_eq, Set.image_singleton, LinearMap.fst_apply] at him
    rw [← him] at hj
    obtain ⟨w, hw, hwj⟩ := hj
    exact h hw (mem_otherComponents.2 ⟨j, hT, hwj⟩)
  · exact project_mk h _

end LinkHomotopy

end
