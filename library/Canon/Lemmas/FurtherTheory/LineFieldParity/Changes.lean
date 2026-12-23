/-
Changes of labels along the edges of triangles.
-/
import Canon.Lemmas.FurtherTheory.LineFieldParity.PairFamily
import Mathlib.Data.ZMod.Basic

/-!
# Changes along edges

Choose one point `q v` of the pair at each vertex `v`.  Along an edge a continuous choice of a
point of each pair leads from one label to the other or to the other point.  Round a triangle
over which the pairs are a continuous family the number of changes is even.

## Main definitions and results

* `LineFieldParity.change`: whether the labels change along an edge, modulo two.
* `LineFieldParity.change_pair`: the change read off a continuous point over a larger set.
* `LineFieldParity.sum_change_triangle`: the changes round a triangle.
-/

open Set Topology

namespace LineFieldParity

variable {Y E : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace E]
  {Q : Y × ℝ → Sym2 E} {J : Set ℝ} {r : ℝ} {q : Y → E}

open Classical in
/-- Whether the point `a` of the pairs differs from the label at `v`, modulo two. -/
noncomputable def offset (r : ℝ) (q : Y → E) (a : Y × ℝ → E) (v : Y) : ZMod 2 :=
  if a (v, r) = q v then 0 else 1

open Classical in
/-- Whether the labels `q`, points of the pairs at the time `r`, change along the edge `e`, modulo
two: `0` if a continuous point over the edge takes the label at both ends. -/
noncomputable def change (Q : Y × ℝ → Sym2 E) (J : Set ℝ) (r : ℝ) (q : Y → E) (e : Finset Y) :
    ZMod 2 :=
  if ∃ a, IsPointOf Q (convexHull ℝ (e : Set Y) ×ˢ J) a ∧ ∀ v ∈ e, a (v, r) = q v then 0 else 1

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace E] in
/-- Two points of a pair with the same offset are equal. -/
theorem eq_of_offset_eq {v : Y} (hv : q v ∈ Q (v, r)) {a b : Y × ℝ → E} (ha : a (v, r) ∈ Q (v, r))
    (hb : b (v, r) ∈ Q (v, r)) (h : offset r q a v = offset r q b v) : a (v, r) = b (v, r) := by
  unfold offset at h
  split_ifs at h with h1 h2 h2
  exacts [h1.trans h2.symm, absurd h (by decide), absurd h (by decide),
    eq_of_ne_of_ne ha hb hv h1 h2]

variable [T2Space E]

/-- The change along an edge is that of the labels against any continuous point. -/
theorem change_pair [DecidableEq Y] {S : Set Y} (hQ : IsPairFamilyOn Q (S ×ˢ J))
    (hJ : Convex ℝ J) (hr : r ∈ J) {v w : Y} (hS : convexHull ℝ {v, w} ⊆ S)
    (hv : q v ∈ Q (v, r)) (hw : q w ∈ Q (w, r)) {a : Y × ℝ → E} (ha : IsPointOf Q (S ×ˢ J) a) :
    change Q J r q {v, w} = offset r q a v + offset r q a w := by
  have hc : Convex ℝ (convexHull ℝ ({v, w} : Set Y) ×ˢ J) := (convex_convexHull ℝ _).prod hJ
  replace hQ := hQ.mono (prod_mono_left hS)
  replace ha := ha.mono (prod_mono_left hS)
  have hv' : (v, r) ∈ convexHull ℝ ({v, w} : Set Y) ×ˢ J := ⟨subset_convexHull _ _ (by simp), hr⟩
  have hw' : (w, r) ∈ convexHull ℝ ({v, w} : Set Y) ×ˢ J := ⟨subset_convexHull _ _ (by simp), hr⟩
  have hno : ∀ {x y}, (x, r) ∈ convexHull ℝ ({v, w} : Set Y) ×ˢ J →
      (y, r) ∈ convexHull ℝ ({v, w} : Set Y) ×ˢ J → a (x, r) = q x → a (y, r) ≠ q y →
      ¬∃ b, IsPointOf Q (convexHull ℝ ({v, w} : Set Y) ×ˢ J) b ∧ b (x, r) = q x ∧ b (y, r) = q y :=
    fun hx hy h1 h2 ⟨b, hb, hbx, hby⟩ =>
      h2 ((hQ.eqOn hc.isPreconnected ha hb hx (h1.trans hbx.symm) hy).trans hby)
  have hiff : (∃ b, IsPointOf Q (convexHull ℝ (({v, w} : Finset Y) : Set Y) ×ˢ J) b ∧
      ∀ u ∈ ({v, w} : Finset Y), b (u, r) = q u) ↔
      ∃ b, IsPointOf Q (convexHull ℝ ({v, w} : Set Y) ×ˢ J) b ∧ b (v, r) = q v ∧
        b (w, r) = q w := by
    simp
  unfold change offset
  by_cases h1 : a (v, r) = q v <;> by_cases h2 : a (w, r) = q w
  · rw [if_pos (hiff.2 ⟨a, ha, h1, h2⟩), if_pos h1, if_pos h2, add_zero]
  · rw [if_neg (mt hiff.1 (hno hv' hw' h1 h2)), if_pos h1, if_neg h2, zero_add]
  · rw [if_neg (mt hiff.1 fun ⟨b, hb, h⟩ => hno hw' hv' h2 h1 ⟨b, hb, h.symm⟩), if_neg h1,
      if_pos h2, add_zero]
  · obtain ⟨b, hb, hbv⟩ := hQ.exists_isPointOf hc hv' hv
    have hbw : b (w, r) = q w := eq_of_ne_of_ne (hb.2 _ hw') hw (ha.2 _ hw')
      (fun h => h1 ((hQ.eqOn hc.isPreconnected ha hb hw' h.symm hv').trans hbv)) (Ne.symm h2)
    rw [if_pos (hiff.2 ⟨b, hb, hbv, hbw⟩), if_neg h1, if_neg h2]
    rfl

/-- Round a triangle the labels change along an even number of sides. -/
theorem sum_change_triangle [DecidableEq Y] {t : Finset Y} (ht : t.card = 3)
    (hQ : IsPairFamilyOn Q (convexHull ℝ (t : Set Y) ×ˢ J)) (hJ : Convex ℝ J) (hr : r ∈ J)
    (hq : ∀ v ∈ t, q v ∈ Q (v, r)) : ∑ e ∈ t.powersetCard 2, change Q J r q e = 0 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.1 ht
  obtain ⟨a, ha, -⟩ := hQ.exists_isPointOf ((convex_convexHull ℝ _).prod hJ)
    (y := (x, r)) ⟨subset_convexHull _ _ (by simp), hr⟩ (hq x (by simp))
  have h : ∀ {v w}, v ∈ ({x, y, z} : Finset Y) → w ∈ ({x, y, z} : Finset Y) →
      change Q J r q {v, w} = offset r q a v + offset r q a w := fun {v w} hv hw =>
    change_pair hQ hJ hr (convexHull_mono (by grind)) (hq v hv) (hq w hw) ha
  have he : ({x, y, z} : Finset Y).powersetCard 2 = {{x, y}, {x, z}, {y, z}} := by
    ext e
    simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, h2⟩
      obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 h2
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_insert,
        Finset.mem_singleton] at he
      grind
    · rintro (rfl | rfl | rfl) <;> simp [Finset.insert_subset_iff, *]
  rw [he, Finset.sum_insert (by grind), Finset.sum_pair (by grind), h (by simp) (by simp),
    h (by simp) (by simp), h (by simp) (by simp)]
  have h2 : ∀ u v w : ZMod 2, u + v + (u + w + (v + w)) = 0 := by decide
  exact h2 _ _ _

end LineFieldParity
