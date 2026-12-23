/-
Points of a chain of cells of an arrangement span simplices that meet in common faces.
-/
import Canon.Published2.Arrangement.SignVector
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic.Linarith

/-!
# Points in a chain of cells

Finitely many points that lie in different cells of an arrangement, each cell a face of the next,
are affinely independent, and two simplices of this kind meet in the simplex on their common
vertices. Both follow from the fact that an affine dependence has a highest point on both of its
sides.

## Main results

* `Published2.Arrangement.affineIndependent_of_isChain`
* `Published2.Arrangement.convexHull_inter_subset_of_isChain`
-/

namespace Published2.Arrangement

variable {ι E : Type*} [AddCommGroup E] [Module ℝ E] {f : ι → E →ᵃ[ℝ] ℝ}

/-- Every sign vector is a face of itself. -/
theorem IsFace.refl (σ : ι → SignType) : IsFace σ σ := fun _ _ => rfl

/-- A face of a face is a face. -/
theorem IsFace.trans {ρ σ τ : ι → SignType} (h : IsFace ρ σ) (h' : IsFace σ τ) : IsFace ρ τ :=
  fun i hi => (h i hi).trans (h' i (h i hi ▸ hi))

/-- Two sign vectors that are faces of each other are equal. -/
theorem IsFace.antisymm {σ τ : ι → SignType} (h : IsFace σ τ) (h' : IsFace τ σ) : σ = τ := by
  funext i
  by_cases hi : σ i = 0
  · by_contra hne
    exact hne (h' i fun h₀ => hne (hi.trans h₀.symm)).symm
  · exact h i hi

/-- Among finitely many points whose cells form a chain there is one whose cell has all the others
as faces. -/
theorem exists_isFace_top {s : Finset E} (hs : s.Nonempty)
    (h : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) (s : Set E)) :
    ∃ m ∈ s, ∀ x ∈ s, IsFace (signVector f x) (signVector f m) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, by simp, by simp [IsFace.refl]⟩
  | cons a s ha hs ih =>
    obtain ⟨m, hm, hmax⟩ := ih (h.mono (by simp))
    have hne : a ≠ m := fun e => ha (e ▸ hm)
    rcases h (by simp) (by simp [hm]) hne with h₁ | h₁
    · refine ⟨m, by simp [hm], fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      exacts [h₁, hmax x hx]
    · refine ⟨a, by simp, fun x hx => ?_⟩
      rcases Finset.mem_cons.1 hx with rfl | hx
      exacts [IsFace.refl _, (hmax x hx).trans h₁]

/-- The weighted sum of the values of an affine function. -/
theorem sum_mul_apply (g : E →ᵃ[ℝ] ℝ) (s : Finset E) (w : E → ℝ) :
    ∑ x ∈ s, w x * g x = g.linear (∑ x ∈ s, w x • x) + (∑ x ∈ s, w x) * g 0 := by
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_smul, smul_eq_mul, ← mul_add]
  exact congrArg (w x * ·) (congrFun g.decomp x)

/-- A sum of values of an affine function with positive weights has the sign of the value at the
highest point. -/
theorem sign_sum_mul {s : Finset E} {w : E → ℝ} (hw : ∀ x ∈ s, 0 < w x) {m : E} (hm : m ∈ s)
    (hmax : ∀ x ∈ s, IsFace (signVector f x) (signVector f m)) (i : ι) :
    SignType.sign (∑ x ∈ s, w x * f i x) = signVector f m i := by
  have key : ∀ x ∈ s, f i x = 0 ∨ SignType.sign (f i x) = SignType.sign (f i m) := fun x hx =>
    (em (f i x = 0)).imp_right fun h₀ => hmax x hx i (by simpa [signVector] using h₀)
  unfold signVector
  rcases lt_trichotomy (f i m) 0 with h | h | h
  · rw [sign_neg h, sign_eq_neg_one_iff]
    refine Finset.sum_neg' (fun x hx => ?_) ⟨m, hm, mul_neg_of_pos_of_neg (hw m hm) h⟩
    rcases key x hx with h' | h'
    · simp [h']
    · rw [sign_neg h, sign_eq_neg_one_iff] at h'
      exact (mul_neg_of_pos_of_neg (hw x hx) h').le
  · rw [h, sign_zero, sign_eq_zero_iff]
    refine Finset.sum_eq_zero fun x hx => ?_
    rcases key x hx with h' | h'
    · simp [h']
    · rw [h, sign_zero, sign_eq_zero_iff] at h'
      simp [h']
  · rw [sign_pos h, sign_eq_one_iff]
    refine Finset.sum_pos' (fun x hx => ?_) ⟨m, hm, mul_pos (hw m hm) h⟩
    rcases key x hx with h' | h'
    · simp [h']
    · rw [sign_pos h, sign_eq_one_iff] at h'
      exact (mul_pos (hw x hx) h').le

/-- There is no affine dependence between points of different cells in which the cells of the points
of positive weight form a chain and those of the points of negative weight do too. -/
theorem weights_eq_zero {u : Finset E} (hu : Set.InjOn (signVector f) u) {d : E → ℝ}
    (h₀ : ∑ x ∈ u, d x = 0) (h₁ : ∑ x ∈ u, d x • x = 0)
    (hpos : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) {x | x ∈ u ∧ 0 < d x})
    (hneg : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) {x | x ∈ u ∧ d x < 0}) :
    ∀ x ∈ u, d x = 0 := by
  classical
  let p := u.filter fun x => 0 < d x
  let q := u.filter fun x => d x < 0
  have split : ∀ g : E → ℝ, ∑ x ∈ u, d x * g x = ∑ x ∈ p, d x * g x - ∑ x ∈ q, -d x * g x := by
    intro g
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases lt_trichotomy (d x) 0 with h | h | h
    · simp [h, h.not_gt]
    · simp [h]
    · simp [h, h.not_gt]
  have hsum : ∑ x ∈ p, d x = ∑ x ∈ q, -d x := by
    have := split fun _ => 1
    simp only [mul_one, h₀] at this
    linarith
  have haff : ∀ i, ∑ x ∈ p, d x * f i x = ∑ x ∈ q, -d x * f i x := by
    intro i
    have := split (f i)
    rw [sum_mul_apply, h₀, h₁, map_zero, zero_mul, add_zero] at this
    linarith
  have hp : p = ∅ := by
    by_contra hne
    have hpn : p.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
    have hqn : q.Nonempty := by
      by_contra hq
      rw [Finset.not_nonempty_iff_eq_empty.1 hq, Finset.sum_empty] at hsum
      exact (Finset.sum_pos (fun x hx => (Finset.mem_filter.1 hx).2) hpn).ne' hsum
    obtain ⟨m, hm, hmax⟩ :=
      exists_isFace_top (f := f) hpn (hpos.mono fun x hx => by simpa [p] using hx)
    obtain ⟨m', hm', hmax'⟩ :=
      exists_isFace_top (f := f) hqn (hneg.mono fun x hx => by simpa [q] using hx)
    have heq : signVector f m = signVector f m' := funext fun i => by
      rw [← sign_sum_mul (fun x hx => (Finset.mem_filter.1 hx).2) hm hmax i, haff i,
        sign_sum_mul (fun x hx => neg_pos.2 (Finset.mem_filter.1 hx).2) hm' hmax' i]
    have := hu (Finset.mem_filter.1 hm).1 (Finset.mem_filter.1 hm').1 heq
    subst this
    exact lt_asymm (Finset.mem_filter.1 hm).2 (Finset.mem_filter.1 hm').2
  have hq : q = ∅ := by
    by_contra hne
    rw [hp, Finset.sum_empty] at hsum
    exact (Finset.sum_pos (fun x hx => neg_pos.2 (Finset.mem_filter.1 hx).2)
      (Finset.nonempty_iff_ne_empty.2 hne)).ne hsum
  intro x hx
  refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
  · exact Finset.notMem_empty x (hp ▸ Finset.mem_filter.2 ⟨hx, h⟩)
  · exact Finset.notMem_empty x (hq ▸ Finset.mem_filter.2 ⟨hx, h⟩)

/-- Points of different cells that form a chain are affinely independent. -/
theorem affineIndependent_of_isChain {s : Finset E} (hs : Set.InjOn (signVector f) s)
    (h : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) (s : Set E)) :
    AffineIndependent ℝ ((↑) : s → E) := by
  classical
  rw [affineIndependent_iff]
  intro t w h₀ h₁ e he
  let d : E → ℝ := fun x => if hx : x ∈ s then (if (⟨x, hx⟩ : s) ∈ t then w ⟨x, hx⟩ else 0) else 0
  have hd : ∀ x : s, d x = if x ∈ t then w x else 0 := fun x => by simp [d]
  have := weights_eq_zero (f := f) hs (d := d) ?_ ?_ (h.mono fun x hx => hx.1)
    (h.mono fun x hx => hx.1) e e.2
  · simpa [hd, he] using this
  · rw [← Finset.sum_coe_sort s d]
    simpa only [hd, Finset.sum_ite_mem, Finset.univ_inter] using h₀
  · rw [← Finset.sum_coe_sort s fun x => d x • x]
    simpa only [hd, ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter] using h₁

/-- Two simplices whose vertices lie in chains of cells, with at most one vertex in each cell, meet
in the simplex on their common vertices. -/
theorem convexHull_inter_subset_of_isChain [DecidableEq E] {s t : Finset E}
    (hst : Set.InjOn (signVector f) (s ∪ t : Finset E))
    (hs : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) (s : Set E))
    (ht : IsChain (fun x y => IsFace (signVector f x) (signVector f y)) (t : Set E)) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆ convexHull ℝ (s ∩ t : Set E) := by
  rintro p ⟨hp, hp'⟩
  rw [Finset.mem_convexHull'] at hp hp'
  obtain ⟨w, hw₀, hw₁, rfl⟩ := hp
  obtain ⟨v, hv₀, hv₁, hv⟩ := hp'
  let w' : E → ℝ := fun x => if x ∈ s then w x else 0
  let v' : E → ℝ := fun x => if x ∈ t then v x else 0
  have hw' : ∀ x, 0 ≤ w' x := fun x => by
    simp only [w']
    split_ifs with h
    exacts [hw₀ x h, le_rfl]
  have hv' : ∀ x, 0 ≤ v' x := fun x => by
    simp only [v']
    split_ifs with h
    exacts [hv₀ x h, le_rfl]
  have e₁ : ∑ x ∈ s ∪ t, w' x = 1 := by
    simp [w', Finset.sum_ite_mem, Finset.union_inter_cancel_left, hw₁]
  have e₂ : ∑ x ∈ s ∪ t, v' x = 1 := by
    simp [v', Finset.sum_ite_mem, Finset.union_inter_cancel_right, hv₁]
  have e₃ : ∑ x ∈ s ∪ t, w' x • x = ∑ x ∈ s, w x • x := by
    simp [w', ite_smul, Finset.sum_ite_mem, Finset.union_inter_cancel_left]
  have e₄ : ∑ x ∈ s ∪ t, v' x • x = ∑ x ∈ t, v x • x := by
    simp [v', ite_smul, Finset.sum_ite_mem, Finset.union_inter_cancel_right]
  have key := weights_eq_zero (f := f) hst (d := fun x => w' x - v' x)
    (by rw [Finset.sum_sub_distrib, e₁, e₂, sub_self])
    (by simp only [sub_smul, Finset.sum_sub_distrib, e₃, e₄, hv, sub_self])
    (hs.mono fun x hx => by
      by_contra h
      have h' : w' x = 0 := if_neg h
      have := hv' x
      have := hx.2
      simp only [h'] at this
      linarith)
    (ht.mono fun x hx => by
      by_contra h
      have h' : v' x = 0 := if_neg h
      have := hw' x
      have := hx.2
      simp only [h'] at this
      linarith)
  have hzero : ∀ x ∈ s, x ∉ t → w x = 0 := fun x hx hxt => by
    have := key x (Finset.mem_union_left _ hx)
    simpa [w', v', hx, hxt] using this
  rw [← Finset.coe_inter, Finset.mem_convexHull']
  refine ⟨w, fun x hx => hw₀ x (Finset.mem_inter.1 hx).1, ?_, ?_⟩
  · rw [← hw₁]
    exact Finset.sum_subset Finset.inter_subset_left fun x hx h =>
      hzero x hx fun h' => h (Finset.mem_inter.2 ⟨hx, h'⟩)
  · exact Finset.sum_subset Finset.inter_subset_left fun x hx h => by
      rw [hzero x hx fun h' => h (Finset.mem_inter.2 ⟨hx, h'⟩), zero_smul]

end Published2.Arrangement
