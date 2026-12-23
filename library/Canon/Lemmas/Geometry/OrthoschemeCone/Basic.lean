/-
The cone of a finite graded interval with the orthoscheme metric.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Preorder.Chain

/-!
# The orthoscheme cone of an interval of a graded poset

For elements `a`, `b` of a finite poset with a grading `r`, a point of the cone of the interval
is a weight on the elements `z` with `a < z ≤ b` whose support is a chain, non-negative except at
`b`. Its coordinate in a place `i` with `r a ≤ i` is the weight of the elements of rank above `i`.
The cone is built from the closed chambers of the chains, glued along common faces, and carries
the length metric. It is the tangent space of the orthoscheme complex at an interior point of
its diagonal, hence splits off the line of the weights at `b`.

## Main definitions

* `Geometry.OrthoschemeCone N r a b`: the cone, with its length metric.
* `Geometry.OrthoschemeCone.Joined p q`: a chamber contains both points.
* `Geometry.OrthoschemeCone.vec p`: the coordinates of a point.

## Main results

* `Geometry.OrthoschemeCone.norm_vec_sub_le_dist`: the coordinates are `1`-Lipschitz.
* `Geometry.OrthoschemeCone.dist_eq_of_joined`: in a chamber the distance is Euclidean.
* `Geometry.OrthoschemeCone.abs_weight_sub_le_dist`: the weights are `2`-Lipschitz.
-/

open Set Function

namespace Geometry

variable {P : Type*} [PartialOrder P]

/-- The cone of the interval from `a` to `b` for the grading `r`, with coordinates in the places
below `N`. -/
@[ext]
structure OrthoschemeCone (N : ℕ) (r : P → ℕ) (a b : P) where
  /-- The weights of the elements. -/
  weight : P → ℝ
  mem : ∀ z, weight z ≠ 0 → a < z ∧ z ≤ b
  chain : IsChain (· ≤ ·) (support weight)
  nonneg : ∀ z, z ≠ b → 0 ≤ weight z

namespace OrthoschemeCone

variable {N : ℕ} {r : P → ℕ} {a b : P}

/-- Two points lie in one closed chamber: their supports together form a chain. -/
def Joined (p q : OrthoschemeCone N r a b) : Prop :=
  IsChain (· ≤ ·) (support p.weight ∪ support q.weight)

theorem Joined.symm {p q : OrthoschemeCone N r a b} (h : Joined p q) : Joined q p := by
  rwa [Joined, union_comm]

theorem joined_self (p : OrthoschemeCone N r a b) : Joined p p := by
  rw [Joined, union_self]
  exact p.chain

open Classical in
/-- The point with the weight of `p` at `b` and none elsewhere. -/
noncomputable def axisPart (p : OrthoschemeCone N r a b) : OrthoschemeCone N r a b where
  weight z := if z = b then p.weight z else 0
  mem z hz := p.mem z fun h => hz (by simp [h])
  chain := Set.Subsingleton.isChain fun x hx y hy => by
    rw [mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx hy
    exact hx.1.trans hy.1.symm
  nonneg z hz := by simp [hz]

theorem eq_of_axisPart_ne_zero {p : OrthoschemeCone N r a b} {z : P}
    (hz : (axisPart p).weight z ≠ 0) : z = b := by
  by_contra h
  exact hz (by simp [axisPart, h])

theorem joined_axisPart (p : OrthoschemeCone N r a b) : Joined p (axisPart p) := by
  have h : support (axisPart p).weight ⊆ support p.weight := fun z hz => by
    have e := eq_of_axisPart_ne_zero hz
    subst e
    simpa [axisPart] using hz
  rw [Joined, union_eq_self_of_subset_right h]
  exact p.chain

theorem joined_axisPart_axisPart (p q : OrthoschemeCone N r a b) :
    Joined (axisPart p) (axisPart q) :=
  Set.Subsingleton.isChain fun _ hx _ hy =>
    (hx.elim eq_of_axisPart_ne_zero eq_of_axisPart_ne_zero).trans
      (hy.elim eq_of_axisPart_ne_zero eq_of_axisPart_ne_zero).symm

variable [Fintype P]

/-- The weight of the elements of rank above `i`. -/
noncomputable def tail (r : P → ℕ) (i : ℕ) (w : P → ℝ) : ℝ :=
  ∑ z, if i < r z then w z else 0

/-- The coordinates of a point: the weight above each place from the rank of `a` on. -/
noncomputable def vec (p : OrthoschemeCone N r a b) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun i => if r a ≤ i then tail r i p.weight else 0

/-- There is a broken line from `p` to `q` with segments in chambers and length `L`. -/
inductive Broken (p : OrthoschemeCone N r a b) : OrthoschemeCone N r a b → ℝ → Prop
  | refl : Broken p p 0
  | step {q q' : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) (hj : Joined q q') :
      Broken p q' (L + ‖vec q - vec q'‖)

theorem Broken.nonneg {p q : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) : 0 ≤ L := by
  induction h with
  | refl => exact le_rfl
  | step _ _ ih => exact add_nonneg ih (norm_nonneg _)

theorem Broken.trans {p q o : OrthoschemeCone N r a b} {L L' : ℝ} (h : Broken p q L)
    (h' : Broken q o L') : Broken p o (L + L') := by
  induction h' with
  | refl => simpa using h
  | step _ hj ih => simpa [add_assoc] using ih.step hj

theorem Broken.single {p q : OrthoschemeCone N r a b} (h : Joined p q) :
    Broken p q ‖vec p - vec q‖ := by
  simpa using Broken.refl.step h

theorem Broken.symm {p q : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) :
    Broken q p L := by
  induction h with
  | refl => exact .refl
  | step _ hj ih =>
    have := (Broken.single hj.symm).trans ih
    rwa [norm_sub_rev, add_comm] at this

theorem exists_broken (p q : OrthoschemeCone N r a b) : ∃ L, Broken p q L :=
  ⟨_, ((Broken.single (joined_axisPart p)).trans (.single (joined_axisPart_axisPart p q))).trans
    (.single (joined_axisPart q).symm)⟩

/-- The length distance of the cone: the infimum of the lengths of broken lines. -/
noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (OrthoschemeCone N r a b) where
  dist p q := sInf {L | Broken p q L}
  dist_self p := le_antisymm (csInf_le ⟨0, fun _ hL => hL.nonneg⟩ .refl)
    (le_csInf ⟨0, .refl⟩ fun _ hL => hL.nonneg)
  dist_comm p q := by
    congr 1
    exact Set.ext fun L => ⟨Broken.symm, Broken.symm⟩
  dist_triangle p q o := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨L, hL, hL'⟩ := exists_lt_of_csInf_lt (exists_broken p q)
      (lt_add_of_pos_right (sInf {L | Broken p q L}) (half_pos hε))
    obtain ⟨L₂, hL₂, hL₂'⟩ := exists_lt_of_csInf_lt (exists_broken q o)
      (lt_add_of_pos_right (sInf {L | Broken q o L}) (half_pos hε))
    have h₃ : sInf {L | Broken p o L} ≤ L + L₂ :=
      csInf_le ⟨0, fun _ h => h.nonneg⟩ (hL.trans hL₂)
    linarith

theorem dist_le_of_broken {p q : OrthoschemeCone N r a b} {L : ℝ} (h : Broken p q L) :
    dist p q ≤ L :=
  csInf_le ⟨0, fun _ hL => hL.nonneg⟩ h

theorem le_dist_of_forall_broken {p q : OrthoschemeCone N r a b} {c : ℝ}
    (h : ∀ L, Broken p q L → c ≤ L) : c ≤ dist p q :=
  le_csInf (exists_broken p q) h

theorem exists_broken_lt {p q : OrthoschemeCone N r a b} {c : ℝ} (h : dist p q < c) :
    ∃ L < c, Broken p q L := by
  obtain ⟨L, hL, hL'⟩ := exists_lt_of_csInf_lt (exists_broken p q) h
  exact ⟨L, hL', hL⟩

/-- A function that is `K`-Lipschitz for the coordinates on each chamber is `K`-Lipschitz. -/
theorem abs_sub_le_of_forall_joined {K : ℝ} (hK : 0 ≤ K) (f : OrthoschemeCone N r a b → ℝ)
    (hf : ∀ p q, Joined p q → |f p - f q| ≤ K * ‖vec p - vec q‖)
    (p q : OrthoschemeCone N r a b) : |f p - f q| ≤ K * dist p q := by
  have key : ∀ L, Broken p q L → |f p - f q| ≤ K * L := fun L h => by
    induction h with
    | refl => simp
    | step _ hj ih =>
      rw [mul_add]
      exact (abs_sub_le _ _ _).trans (add_le_add ih (hf _ _ hj))
  rcases hK.eq_or_lt with rfl | hK'
  · obtain ⟨L, hL⟩ := exists_broken p q
    simpa using key L hL
  rw [mul_comm, ← div_le_iff₀ hK']
  exact le_dist_of_forall_broken fun L hL => (div_le_iff₀ hK').2 (by linarith [key L hL])

/-- The coordinates are `1`-Lipschitz. -/
theorem norm_vec_sub_le_dist (p q : OrthoschemeCone N r a b) : ‖vec p - vec q‖ ≤ dist p q := by
  refine le_dist_of_forall_broken fun L h => ?_
  induction h with
  | refl => simp
  | step _ hj ih => exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add_left ih _)

/-- In a chamber the distance is the Euclidean one. -/
theorem dist_eq_of_joined {p q : OrthoschemeCone N r a b} (h : Joined p q) :
    dist p q = ‖vec p - vec q‖ :=
  le_antisymm (dist_le_of_broken (.single h)) (norm_vec_sub_le_dist p q)

/-- The weight of an element of a chain is the difference of two tails. -/
theorem eq_tail_sub_tail {T : Set P} (hT : IsChain (· ≤ ·) T) (hr : StrictMono r) {w : P → ℝ}
    (hw : support w ⊆ T) {z : P} (hz : z ∈ T) (hz0 : 1 ≤ r z) :
    w z = tail r (r z - 1) w - tail r (r z) w := by
  rw [tail, tail, ← Finset.sum_sub_distrib, Finset.sum_eq_single z]
  · simp [show r z - 1 < r z by omega]
  · intro y _ hy
    by_cases hyT : y ∈ T
    · have hne : r y ≠ r z := fun e => by
        rcases hT hyT hz hy with h | h
        · exact (hr (lt_of_le_of_ne h hy)).ne e
        · exact (hr (lt_of_le_of_ne h hy.symm)).ne e.symm
      split_ifs <;> first | omega | simp
    · simp [notMem_support.1 fun h => hyT (hw h)]
  · simp

/-- A tail from the rank of `a` on is a coordinate or vanishes. -/
theorem abs_tail_sub_tail_le (hN : ∀ z, r z ≤ N) (p q : OrthoschemeCone N r a b) {i : ℕ}
    (hi : r a ≤ i) : |tail r i p.weight - tail r i q.weight| ≤ ‖vec p - vec q‖ := by
  rcases lt_or_ge i N with h | h
  · have := PiLp.norm_apply_le (vec p - vec q) (⟨i, h⟩ : Fin N)
    simpa [vec, hi] using this
  · have : ∀ w : P → ℝ, tail r i w = 0 := fun w =>
      Finset.sum_eq_zero fun z _ => if_neg (not_lt.2 ((hN z).trans h))
    simp [this]

/-- The weights are `2`-Lipschitz. -/
theorem abs_weight_sub_le_dist (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    (p q : OrthoschemeCone N r a b) (z : P) : |p.weight z - q.weight z| ≤ 2 * dist p q := by
  refine abs_sub_le_of_forall_joined zero_le_two (fun o => o.weight z) (fun o o' h => ?_) p q
  by_cases hz : o.weight z = 0 ∧ o'.weight z = 0
  · rw [hz.1, hz.2, sub_self, abs_zero]
    positivity
  have hzT : z ∈ support o.weight ∪ support o'.weight := by
    rw [mem_union, mem_support, mem_support]
    tauto
  have haz : a < z := hzT.elim (fun h => (o.mem z h).1) (fun h => (o'.mem z h).1)
  have hra := hr haz
  have h₁ := eq_tail_sub_tail h hr subset_union_left hzT (by omega)
  have h₂ := eq_tail_sub_tail h hr subset_union_right hzT (by omega)
  have h₃ := abs_tail_sub_tail_le hN o o' (i := r z - 1) (by omega)
  have h₄ := abs_tail_sub_tail_le hN o o' hra.le
  rw [abs_le] at h₃ h₄ ⊢
  constructor <;> linarith

/-- Points at distance `0` are equal. -/
theorem eq_of_dist_eq_zero (hr : StrictMono r) (hN : ∀ z, r z ≤ N)
    {p q : OrthoschemeCone N r a b} (h : dist p q = 0) : p = q :=
  OrthoschemeCone.ext <| funext fun z => sub_eq_zero.1 <| abs_nonpos_iff.1 <| by
    simpa [h] using abs_weight_sub_le_dist hr hN p q z

end OrthoschemeCone

end Geometry
