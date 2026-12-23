/-
Abelian groups acting on a subcomplex of a product of two trees.
-/
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Planes invariant under abelian groups in products of trees

A set of points that maps to two trees, is determined by the two images and has connected fibres,
is a subcomplex of the product of the trees.  An abelian group without involutions that acts on
it freely, and does not embed in the integers, translates along an axis in either tree, and
all pairs of points of the two axes occur: they form an invariant plane.

## Main results

* `Knot.Menasco.exists_axis_or_fixed_sq`: an automorphism of a tree has an axis, or its square
  fixes a point;
* `Knot.Menasco.TreePair.exists_plane`: the invariant plane.
-/

namespace Knot.Menasco

open SimpleGraph

section Tree

variable {T : Type*} {Γ : SimpleGraph T} (hΓ : Γ.IsTree)
include hΓ

/-- A point has at most one neighbour nearer a given one. -/
theorem eq_of_dist_lt {u x y z : T} (hy : Γ.Adj x y) (hz : Γ.Adj x z)
    (h : Γ.dist u y < Γ.dist u x) (h' : Γ.dist u z < Γ.dist u x) : y = z := by
  have key : ∀ y, Γ.Adj x y → Γ.dist u y < Γ.dist u x →
      ∀ p : Γ.Walk u x, p.IsPath → y = p.penultimate := by
    intro y hy h p hp
    obtain ⟨q, hq, hql⟩ := hΓ.connected.exists_path_of_dist u y
    have hd : Γ.dist u x = Γ.dist u y + 1 := by
      rcases hΓ.dist_eq_dist_add_one_of_adj u hy with e | e <;> omega
    have hq' : (q.concat hy.symm).IsPath :=
      Walk.isPath_of_length_eq_dist _ (by rw [Walk.length_concat, hql, hd])
    have e : q.concat hy.symm = p :=
      congrArg Subtype.val ((hΓ.isAcyclic.subsingleton_path u x).elim ⟨_, hq'⟩ ⟨_, hp⟩)
    rw [← e, Walk.penultimate_concat]
  obtain ⟨p, hp, -⟩ := hΓ.connected.exists_path_of_dist u x
  exact (key y hy h p hp).trans (key z hz h' p hp).symm

omit hΓ in
/-- A point other than `u` has a neighbour nearer `u`. -/
theorem exists_dist_add_one (hΓ : Γ.Connected) {u x : T} (h : x ≠ u) :
    ∃ y, Γ.Adj x y ∧ Γ.dist u y + 1 = Γ.dist u x := by
  obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist x u
  cases p with
  | nil => exact absurd rfl h
  | @cons _ y _ hxy q =>
    refine ⟨y, hxy, le_antisymm ?_ ?_⟩
    · rw [dist_comm, dist_comm (u := u)]
      have := dist_le q
      simp only [Walk.length_cons] at hp
      omega
    · rw [dist_comm, dist_comm (u := u) (v := y)]
      exact (hΓ.dist_triangle).trans (by rw [dist_eq_one_iff_adj.2 hxy, add_comm])

/-- A point `c` is between `x` and `y` if the step from it towards `x` leads away from `y`. -/
theorem dist_eq_add {x y c : T}
    (h : ∀ c', Γ.Adj c c' → Γ.dist x c' < Γ.dist x c → Γ.dist y c < Γ.dist y c') :
    Γ.dist x y = Γ.dist x c + Γ.dist c y := by
  induction hm : Γ.dist c y generalizing c with
  | zero => rw [hΓ.connected.dist_eq_zero_iff.1 hm]; omega
  | succ m ih =>
    have hne : c ≠ y := by
      rintro rfl
      simp at hm
    obtain ⟨c₁, h₁, hd⟩ := exists_dist_add_one hΓ.connected (u := y) hne
    rw [dist_comm (u := y) (v := c), hm] at hd
    have hx : Γ.dist x c₁ = Γ.dist x c + 1 := by
      rcases hΓ.dist_eq_dist_add_one_of_adj x h₁ with e | e
      · have := h c₁ h₁ (by omega)
        rw [dist_comm (u := y) (v := c), hm] at this
        omega
      · omega
    rw [ih (c := c₁) (fun c' hc' hlt => ?_) (by rw [dist_comm]; omega)]
    · omega
    · obtain rfl := eq_of_dist_lt hΓ h₁.symm hc' (by omega) hlt
      rw [dist_comm (u := y) (v := c), hm]
      omega

/-- The nearest point of a connected set is between a point and all points of the set. -/
theorem dist_eq_add_of_forall_le {Y : Set T} {y z w : T} (hz : z ∈ Y)
    (hmin : ∀ v ∈ Y, Γ.dist y z ≤ Γ.dist y v)
    (hw : Relation.ReflTransGen (fun a b => Γ.Adj a b ∧ b ∈ Y) z w) :
    Γ.dist y w = Γ.dist y z + Γ.dist z w ∧ w ∈ Y := by
  induction hw with
  | refl => exact ⟨by simp, hz⟩
  | @tail v w _ hvw ih =>
    obtain ⟨hadj, hwY⟩ := hvw
    refine ⟨?_, hwY⟩
    have htri : Γ.dist y w ≤ Γ.dist y z + Γ.dist z w := hΓ.connected.dist_triangle
    rcases hΓ.dist_eq_dist_add_one_of_adj y hadj with e | e <;>
      rcases hΓ.dist_eq_dist_add_one_of_adj z hadj with e' | e' <;> try omega
    -- the step from `v` towards `y` would lead away from `z`
    exfalso
    have hne : v ≠ z := by
      rintro rfl
      have := hmin w hwY
      omega
    obtain ⟨u, hu, hud⟩ := exists_dist_add_one hΓ.connected (u := z) hne
    have : Γ.dist y u ≤ Γ.dist y z + Γ.dist z u := hΓ.connected.dist_triangle
    obtain rfl := eq_of_dist_lt hΓ (u := y) hu hadj (by omega) (by omega)
    omega

/-- A connected set contains the points between two of its points. -/
theorem mem_of_dist_add_dist {Y : Set T} {x y c : T} (hx : x ∈ Y) (hy : y ∈ Y)
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, Relation.ReflTransGen (fun a b => Γ.Adj a b ∧ b ∈ Y) a b)
    (h : Γ.dist x c + Γ.dist c y = Γ.dist x y) : c ∈ Y := by
  classical
  have hne : ∃ r, ∃ z ∈ Y, Γ.dist c z = r := ⟨_, x, hx, rfl⟩
  obtain ⟨z, hz, hzd⟩ := Nat.find_spec hne
  have hmin : ∀ v ∈ Y, Γ.dist c z ≤ Γ.dist c v :=
    fun v hv => hzd.trans_le (Nat.find_min' hne ⟨v, hv, rfl⟩)
  have h1 := (dist_eq_add_of_forall_le hΓ hz hmin (hY z hz x hx)).1
  have h2 := (dist_eq_add_of_forall_le hΓ hz hmin (hY z hz y hy)).1
  have h3 : Γ.dist x y ≤ Γ.dist x z + Γ.dist z y := hΓ.connected.dist_triangle
  rw [dist_comm (u := x) (v := z)] at h3
  rw [dist_comm (u := x) (v := c)] at h
  have : Γ.dist c z = 0 := by omega
  exact hΓ.connected.dist_eq_zero_iff.1 this ▸ hz

omit hΓ in
/-- An automorphism keeps distances. -/
theorem dist_apply_apply (hΓ : Γ.Connected) (f : Γ ≃g Γ) (x y : T) :
    Γ.dist (f x) (f y) = Γ.dist x y := by
  have key : ∀ (f : Γ ≃g Γ) (x y : T), Γ.dist (f x) (f y) ≤ Γ.dist x y := fun f x y => by
    obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist x y
    exact (dist_le (p.map f.toHom)).trans ((Walk.length_map _ _).trans hp).le
  exact le_antisymm (key f x y) (by simpa using key f.symm (f x) (f y))

/-- An infinite line of a graph. -/
structure IsLine (Γ : SimpleGraph T) (l : ℤ → T) : Prop where
  adj : ∀ i, Γ.Adj (l i) (l (i + 1))
  ne : ∀ i, l (i + 1) ≠ l (i - 1)

variable {l : ℤ → T}

omit hΓ in
theorem IsLine.neg (hl : IsLine Γ l) : IsLine Γ fun i => l (-i) := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · have h := (hl.adj (-(i + 1))).symm
    rwa [show -(i + 1) + 1 = -i by ring] at h
  · have h := (hl.ne (-i)).symm
    rwa [show -i - 1 = -(i + 1) by ring, show -i + 1 = -(i - 1) by ring] at h

/-- If one step along a line leads away from a point, all further steps do. -/
theorem IsLine.dist_add_natCast (hl : IsLine Γ l) {x : T} {k : ℤ}
    (h : Γ.dist x (l k) ≤ Γ.dist x (l (k + 1))) (n : ℕ) :
    Γ.dist x (l (k + n)) = Γ.dist x (l k) + n := by
  suffices H : Γ.dist x (l (k + n)) = Γ.dist x (l k) + n ∧
      Γ.dist x (l (k + n + 1)) = Γ.dist x (l k) + n + 1 from H.1
  induction n with
  | zero =>
    refine ⟨by simp, ?_⟩
    simp only [Nat.cast_zero, add_zero]
    rcases hΓ.dist_eq_dist_add_one_of_adj x (hl.adj k) with e | e <;> omega
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by push_cast; ring
    rw [e]
    refine ⟨by omega, ?_⟩
    rcases hΓ.dist_eq_dist_add_one_of_adj x (hl.adj (k + n + 1)) with e | e
    · exfalso
      have hadj := (hl.adj (k + n)).symm
      have := eq_of_dist_lt hΓ (u := x) (hl.adj (k + n + 1)) hadj (by omega) (by omega)
      have hne := hl.ne (k + n + 1)
      rw [add_sub_cancel_right] at hne
      exact hne this
    · omega

/-- A line is a geodesic. -/
theorem IsLine.dist_eq (hl : IsLine Γ l) (i j : ℤ) : Γ.dist (l i) (l j) = (j - i).natAbs := by
  rcases le_total i j with h | h
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    rw [hl.dist_add_natCast hΓ (by simp)]
    simp
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    rw [dist_comm, hl.dist_add_natCast hΓ (by simp)]
    simp

/-- A line does not meet itself. -/
theorem IsLine.injective (hl : IsLine Γ l) : Function.Injective l := fun i j h => by
  have := hl.dist_eq hΓ i j
  rw [h, dist_self] at this
  omega

/-- The distances from a point to a line grow linearly from the nearest point. -/
theorem IsLine.exists_proj (hl : IsLine Γ l) (x : T) :
    ∃ k, ∀ j, Γ.dist x (l j) = Γ.dist x (l k) + (j - k).natAbs := by
  classical
  have hne : ∃ r, ∃ k, Γ.dist x (l k) = r := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hne
  have hmin : ∀ j, Γ.dist x (l k) ≤ Γ.dist x (l j) :=
    fun j => hk.trans_le (Nat.find_min' hne ⟨j, rfl⟩)
  refine ⟨k, fun j => ?_⟩
  rcases le_total k j with h | h
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    rw [hl.dist_add_natCast hΓ (hmin _)]
    simp
  · obtain ⟨n, rfl⟩ := Int.le.dest h
    have := hl.neg.dist_add_natCast hΓ (x := x) (k := -(j + n))
      (by simpa using hmin _) n
    simp only [neg_neg] at this
    rw [show -(-(j + (n : ℤ)) + n) = j by ring] at this
    rw [this]
    simp

variable {f : Γ ≃g Γ} {n : ℕ}

/-- The points between a point and its image under a translation along a line. -/
theorem IsLine.dist_add_dist (hl : IsLine Γ l) (hn : 0 < n) (hf : ∀ i, f (l i) = l (i + n))
    {x : T} {k : ℤ} (hk : ∀ j, Γ.dist x (l j) = Γ.dist x (l k) + (j - k).natAbs) :
    Γ.dist x (f x) = 2 * Γ.dist x (l k) + n ∧ ∀ j, k ≤ j → j ≤ k + n →
      Γ.dist x (l j) + Γ.dist (l j) (f x) = Γ.dist x (f x) := by
  have hfx : ∀ j, Γ.dist (f x) (l j) = Γ.dist x (l k) + (j - (k + n)).natAbs := fun j => by
    rw [show j = j - n + n by ring, ← hf, dist_apply_apply hΓ.connected, hk]
    congr 2
    ring
  have hmain : Γ.dist x (f x) = Γ.dist x (l (k + n)) + Γ.dist (l (k + n)) (f x) := by
    refine dist_eq_add hΓ fun c hc hlt => ?_
    have hprev : Γ.Adj (l (k + n)) (l (k + n - 1)) := by
      have := (hl.adj (k + n - 1)).symm
      rwa [sub_add_cancel] at this
    obtain rfl := eq_of_dist_lt hΓ hc hprev hlt (by rw [hk, hk (k + n)]; omega)
    rw [hfx, hfx]
    omega
  rw [hk, dist_comm (u := l _), hfx] at hmain
  refine ⟨by omega, fun j h1 h2 => ?_⟩
  rw [hk, dist_comm (u := l _), hfx]
  omega

/-- The points that a translation along a line moves least lie on the line. -/
theorem IsLine.exists_eq_of_dist (hl : IsLine Γ l) (hn : 0 < n) (hf : ∀ i, f (l i) = l (i + n))
    {x : T} (hx : Γ.dist x (f x) = n) : ∃ k, x = l k := by
  obtain ⟨k, hk⟩ := hl.exists_proj hΓ x
  have := (hl.dist_add_dist hΓ hn hf hk).1
  exact ⟨k, hΓ.connected.dist_eq_zero_iff.1 (by omega)⟩

/-- An automorphism that commutes with a translation along a line translates along it. -/
theorem IsLine.exists_shift (hl : IsLine Γ l) (hn : 0 < n) (hf : ∀ i, f (l i) = l (i + n))
    (g : Γ ≃g Γ) (hg : ∀ x, f (g x) = g (f x)) : ∃ c : ℤ, ∀ i, g (l i) = l (i + c) := by
  have hon : ∀ i, ∃ k, g (l i) = l k := fun i => hl.exists_eq_of_dist hΓ hn hf (by
    rw [hg, dist_apply_apply hΓ.connected, hf, hl.dist_eq hΓ]
    simp)
  choose k hk using hon
  have hd : ∀ i j, (k j - k i).natAbs = (j - i).natAbs := fun i j => by
    rw [← hl.dist_eq hΓ, ← hk, ← hk, dist_apply_apply hΓ.connected, hl.dist_eq hΓ]
  have hkn : ∀ i, k (i + n) = k i + n := fun i => hl.injective hΓ (by rw [← hk, ← hf, ← hg, hk, hf])
  refine ⟨k 0, fun i => (hk i).trans (congrArg l ?_)⟩
  have h1 := hd 0 i
  have h2 := hd 0 n
  have h3 := hd i n
  have h4 := hkn 0
  simp only [zero_add] at h4
  omega

/-- An automorphism of a tree translates along a line, or its square fixes a point. -/
theorem exists_axis_or_fixed_sq (f : Γ ≃g Γ) :
    (∃ x, f (f x) = x) ∨
      ∃ (l : ℤ → T) (n : ℕ), IsLine Γ l ∧ 0 < n ∧ ∀ i, f (l i) = l (i + n) := by
  classical
  by_cases hfix : ∃ x, f (f x) = x
  · exact .inl hfix
  refine .inr ?_
  push Not at hfix
  have hΓc := hΓ.connected
  have : Nonempty T := hΓc.nonempty
  have hne : ∃ r, ∃ x, Γ.dist x (f x) = r := ⟨_, Classical.arbitrary T, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hne
  have hmin : ∀ y, Γ.dist x (f x) ≤ Γ.dist y (f y) :=
    fun y => hx.trans_le (Nat.find_min' hne ⟨y, rfl⟩)
  have hn : 0 < Γ.dist x (f x) := by
    rcases Nat.eq_zero_or_pos (Γ.dist x (f x)) with h | h
    · have := hΓc.dist_eq_zero_iff.1 h
      exact absurd (by rw [← this, ← this]) (hfix x)
    · exact h
  obtain ⟨p, hp, hpl⟩ := hΓc.exists_path_of_dist x (f x)
  set n := Γ.dist x (f x)
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  -- the translates of the segment
  let e : ℤ → T → T := fun i y => (f.toEquiv ^ i : Equiv.Perm T) y
  have he : ∀ i y, e (i + 1) y = f (e i y) := fun i y => by
    simp only [e, add_comm i, zpow_one_add]
    rfl
  have hea : ∀ (i : ℤ) (a b : T), Γ.Adj a b → Γ.Adj (e i a) (e i b) := by
    intro i a b h
    induction i with
    | zero => simpa [e] using h
    | succ k ih => rw [he, he]; exact f.map_adj_iff.2 ih
    | pred k ih =>
      refine f.map_adj_iff.1 ?_
      rw [← he, ← he, sub_add_cancel]
      exact ih
  set L : ℤ → T := fun i => e (i / n) (p.getVert (i % n).toNat) with hLdef
  have hef : ∀ i y, e (i + 1) y = e i (f y) := fun i y => by
    simp only [e, zpow_add_one]
    rfl
  have hL : ∀ (q : ℤ) (r : ℕ), r ≤ n → L (q * n + r) = e q (p.getVert r) := by
    intro q r hr
    rcases hr.lt_or_eq with h | rfl
    · obtain ⟨h1, h2⟩ := (Int.ediv_emod_unique hn').2
        (⟨by ring, by omega, by exact_mod_cast h⟩ :
          (r : ℤ) + (n : ℤ) * q = q * n + r ∧ (0 : ℤ) ≤ r ∧ (r : ℤ) < n)
      simp [L, h1, h2]
    · rw [show q * (n : ℤ) + n = (q + 1) * n by ring]
      simp only [L, Int.mul_ediv_cancel _ hn'.ne', Int.mul_emod_left, Int.toNat_zero,
        Walk.getVert_zero, hef]
      rw [← hpl, Walk.getVert_length]
  have hdiv : ∀ i : ℤ, ∃ (q : ℤ) (r : ℕ), r < n ∧ i = q * n + r := fun i => by
    refine ⟨i / n, (i % n).toNat, ?_, ?_⟩ <;>
      have := Int.emod_nonneg i hn'.ne' <;> have := Int.emod_lt_of_pos i hn'
    · omega
    · rw [Int.toNat_of_nonneg (by omega), mul_comm, Int.mul_ediv_add_emod]
  have hinj : ∀ q, Function.Injective (e q) := fun q => (f.toEquiv ^ q).injective
  refine ⟨L, n, ⟨fun i => ?_, fun i => ?_⟩, hn, fun i => ?_⟩ <;>
    obtain ⟨q, r, hr, rfl⟩ := hdiv i
  · rw [hL q r hr.le, show q * (n : ℤ) + r + 1 = q * n + (r + 1 : ℕ) by push_cast; ring,
      hL q _ hr]
    exact hea q _ _ (p.adj_getVert_succ (by omega))
  · rw [show q * (n : ℤ) + r + 1 = q * n + (r + 1 : ℕ) by push_cast; ring, hL q _ hr]
    rcases r with _ | r
    · rw [show q * (n : ℤ) + ((0 : ℕ) : ℤ) - 1 = (q - 1) * n + (n - 1 : ℕ) by
        push_cast [Nat.cast_sub (show 1 ≤ n by omega)]; ring, hL _ _ (by omega),
        show e q = fun y => e (q - 1) (f y) from funext fun y => by rw [← hef, sub_add_cancel]]
      intro he'
      have h1 := hinj _ he'
      rcases eq_or_lt_of_le (show 1 ≤ n from hn) with h | h
      · apply hfix x
        rw [← h] at h1
        simpa [show p.getVert 1 = f x by rw [show (1 : ℕ) = p.length by omega]; simp] using h1
      · have h2 := hmin (p.getVert 1)
        have hd : Γ.dist (p.getVert 1) (p.getVert (n - 1)) ≤ n - 2 := by
          have := dist_le ((p.drop 1).take (n - 2))
          simp only [Walk.take_length, Walk.drop_getVert] at this
          rw [show 1 + (n - 2) = n - 1 by omega] at this
          omega
        rw [h1] at h2
        omega
    · rw [show q * (n : ℤ) + ((r + 1 : ℕ) : ℤ) - 1 = q * n + (r : ℕ) by push_cast; ring,
        hL q r (by omega)]
      intro he'
      have := hp.getVert_injOn (by simp; omega) (by simp; omega) (hinj _ he')
      omega
  · rw [hL q r hr.le, show q * (n : ℤ) + r + n = (q + 1) * n + r by ring, hL _ r hr.le, he]

end Tree

/-- A set with maps to two trees, determined by the two images, with two kinds of steps: a step
moves the image in one tree to a neighbour and keeps the other, and the fibres are connected. -/
structure TreePair (X T₁ T₂ : Type*) where
  /-- The first tree. -/
  Γ₁ : SimpleGraph T₁
  /-- The second tree. -/
  Γ₂ : SimpleGraph T₂
  isTree₁ : Γ₁.IsTree
  isTree₂ : Γ₂.IsTree
  /-- The image in the first tree. -/
  p₁ : X → T₁
  /-- The image in the second tree. -/
  p₂ : X → T₂
  surjective₁ : Function.Surjective p₁
  surjective₂ : Function.Surjective p₂
  eq_of_eq : ∀ {x y}, p₁ x = p₁ y → p₂ x = p₂ y → x = y
  /-- The steps in the first tree. -/
  E₁ : X → X → Prop
  /-- The steps in the second tree. -/
  E₂ : X → X → Prop
  symm₁ : ∀ {x y}, E₁ x y → E₁ y x
  symm₂ : ∀ {x y}, E₂ x y → E₂ y x
  adj₁ : ∀ {x y}, E₁ x y → Γ₁.Adj (p₁ x) (p₁ y) ∧ p₂ x = p₂ y
  adj₂ : ∀ {x y}, E₂ x y → Γ₂.Adj (p₂ x) (p₂ y) ∧ p₁ x = p₁ y
  exists₁ : ∀ {a b}, Γ₁.Adj a b → ∃ x y, E₁ x y ∧ p₁ x = a ∧ p₁ y = b
  exists₂ : ∀ {a b}, Γ₂.Adj a b → ∃ x y, E₂ x y ∧ p₂ x = a ∧ p₂ y = b
  connected₁ : ∀ {x y}, p₂ x = p₂ y → Relation.ReflTransGen E₁ x y
  connected₂ : ∀ {x y}, p₁ x = p₁ y → Relation.ReflTransGen E₂ x y

namespace TreePair

variable {X T₁ T₂ : Type*} (P : TreePair X T₁ T₂)

/-- The pair with the two trees exchanged. -/
def swap : TreePair X T₂ T₁ where
  Γ₁ := P.Γ₂
  Γ₂ := P.Γ₁
  isTree₁ := P.isTree₂
  isTree₂ := P.isTree₁
  p₁ := P.p₂
  p₂ := P.p₁
  surjective₁ := P.surjective₂
  surjective₂ := P.surjective₁
  eq_of_eq h h' := P.eq_of_eq h' h
  E₁ := P.E₂
  E₂ := P.E₁
  symm₁ := P.symm₂
  symm₂ := P.symm₁
  adj₁ := P.adj₂
  adj₂ := P.adj₁
  exists₁ := P.exists₂
  exists₂ := P.exists₁
  connected₁ := P.connected₂
  connected₂ := P.connected₁

/-- The image of a fibre in the second tree is connected. -/
theorem connected_image (t : T₁) {a b : T₂} (ha : a ∈ P.p₂ '' {x | P.p₁ x = t})
    (hb : b ∈ P.p₂ '' {x | P.p₁ x = t}) :
    Relation.ReflTransGen (fun a b => P.Γ₂.Adj a b ∧ b ∈ P.p₂ '' {x | P.p₁ x = t}) a b := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  have key : ∀ z, Relation.ReflTransGen P.E₂ x z → P.p₁ z = t ∧
      Relation.ReflTransGen (fun a b => P.Γ₂.Adj a b ∧ b ∈ P.p₂ '' {x | P.p₁ x = t})
        (P.p₂ x) (P.p₂ z) := by
    intro z hz
    induction hz with
    | refl => exact ⟨hx, .refl⟩
    | tail _ h ih =>
      have h' := P.adj₂ h
      exact ⟨h'.2.symm.trans ih.1, ih.2.tail ⟨h'.1, _, h'.2.symm.trans ih.1, rfl⟩⟩
  exact (key y (P.connected₂ ((show P.p₁ x = t from hx).trans (show P.p₁ y = t from hy).symm))).2

/-- Two points of one fibre whose other images are neighbours are one step apart. -/
theorem step_of_adj {x y : X} (h : P.p₂ x = P.p₂ y) (hadj : P.Γ₁.Adj (P.p₁ x) (P.p₁ y)) :
    P.E₁ x y := by
  let R : X → X → Prop := fun a b =>
    P.E₁ a b ∧ P.Γ₁.dist (P.p₁ x) (P.p₁ b) = P.Γ₁.dist (P.p₁ x) (P.p₁ a) + 1
  have key : ∀ z, Relation.ReflTransGen P.E₁ x z →
      P.p₂ z = P.p₂ x ∧ Relation.ReflTransGen R x z := by
    intro z hz
    induction hz with
    | refl => exact ⟨rfl, .refl⟩
    | @tail v w _ hvw ih =>
      obtain ⟨hA, hp⟩ := P.adj₁ hvw
      refine ⟨hp.symm.trans ih.1, ?_⟩
      rcases P.isTree₁.dist_eq_dist_add_one_of_adj (P.p₁ x) hA with e | e
      · rcases ih.2.cases_tail with hv | ⟨u, hu, huv, hd⟩
        · subst hv
          simp at e
        · obtain ⟨hA', hp'⟩ := P.adj₁ huv
          obtain rfl : u = w := P.eq_of_eq
            (eq_of_dist_lt P.isTree₁ (u := P.p₁ x) hA'.symm hA (by omega) (by omega))
            (hp'.trans hp)
          exact hu
      · exact ih.2.tail ⟨hvw, e⟩
  have h1 := dist_eq_one_iff_adj.2 hadj
  rcases (key y (P.connected₁ h)).2.cases_tail with hy | ⟨u, hu, huy, hd⟩
  · subst hy
    exact absurd hadj (P.Γ₁.irrefl)
  · rcases hu.cases_tail with hux | ⟨v, -, -, hd'⟩
    · exact hux ▸ huy
    · omega

variable {A : Type*} [CommGroup A] [MulAction A X]

/-- The action commutes with the two kinds of steps. -/
def IsInvariant (A : Type*) [CommGroup A] [MulAction A X] : Prop :=
  (∀ (a : A) x y, P.E₁ x y → P.E₁ (a • x) (a • y)) ∧
    ∀ (a : A) x y, P.E₂ x y → P.E₂ (a • x) (a • y)

variable (hA : P.IsInvariant A)
include hA

/-- Points with one image in the first tree go to such points. -/
theorem p₁_smul_congr (a : A) {x y : X} (h : P.p₁ x = P.p₁ y) :
    P.p₁ (a • x) = P.p₁ (a • y) := by
  induction P.connected₂ h with
  | refl => rfl
  | @tail v w hv hvw ih =>
    have hxv : P.p₁ x = P.p₁ v := h.trans (P.adj₂ hvw).2.symm
    exact (ih hxv).trans (P.adj₂ (hA.2 a v w hvw)).2

/-- The automorphism of the first tree given by a group element. -/
noncomputable def auto (a : A) : P.Γ₁ ≃g P.Γ₁ where
  toFun t := P.p₁ (a • Function.surjInv P.surjective₁ t)
  invFun t := P.p₁ (a⁻¹ • Function.surjInv P.surjective₁ t)
  left_inv t := by
    dsimp only
    rw [P.p₁_smul_congr hA a⁻¹ (Function.surjInv_eq P.surjective₁ _), inv_smul_smul,
      Function.surjInv_eq P.surjective₁]
  right_inv t := by
    dsimp only
    rw [P.p₁_smul_congr hA a (Function.surjInv_eq P.surjective₁ _), smul_inv_smul,
      Function.surjInv_eq P.surjective₁]
  map_rel_iff' {s t} := by
    have key : ∀ (a : A) x y, P.Γ₁.Adj (P.p₁ x) (P.p₁ y) →
        P.Γ₁.Adj (P.p₁ (a • x)) (P.p₁ (a • y)) := by
      intro a x y h
      obtain ⟨x', y', he, hx, hy⟩ := P.exists₁ h
      rw [← P.p₁_smul_congr hA a hx, ← P.p₁_smul_congr hA a hy]
      exact (P.adj₁ (hA.1 a x' y' he)).1
    constructor
    · intro h
      have := key a⁻¹ _ _ h
      simpa [Function.surjInv_eq P.surjective₁] using this
    · intro h
      exact key a _ _ (by simpa [Function.surjInv_eq P.surjective₁] using h)

/-- The automorphism on the image of a point. -/
theorem auto_p₁ (a : A) (x : X) : P.auto hA a (P.p₁ x) = P.p₁ (a • x) :=
  P.p₁_smul_congr hA a (Function.surjInv_eq P.surjective₁ _)

/-- The automorphisms compose as the group elements. -/
theorem auto_mul (a b : A) (t : T₁) : P.auto hA (a * b) t = P.auto hA a (P.auto hA b t) := by
  obtain ⟨x, rfl⟩ := P.surjective₁ t
  rw [auto_p₁, auto_p₁, auto_p₁, mul_smul]

omit hA in
theorem IsInvariant.swap (hA : P.IsInvariant A) : P.swap.IsInvariant A := ⟨hA.2, hA.1⟩

/-- An element fixing a point in both trees is trivial when the action is free. -/
theorem eq_one_of_fixed (hfree : ∀ (a : A) (x : X), a • x = x → a = 1) {a : A} {t : T₁} {t' : T₂}
    (h : P.auto hA a t = t) (h' : P.swap.auto hA.swap a t' = t') : a = 1 := by
  classical
  set Y := P.p₂ '' {x | P.p₁ x = t}
  obtain ⟨x₀, hx₀⟩ := P.surjective₁ t
  have hne : ∃ r, ∃ z ∈ Y, P.Γ₂.dist t' z = r := ⟨_, _, ⟨x₀, hx₀, rfl⟩, rfl⟩
  obtain ⟨z, hz, hzd⟩ := Nat.find_spec hne
  have hmin : ∀ v ∈ Y, P.Γ₂.dist t' z ≤ P.Γ₂.dist t' v :=
    fun v hv => hzd.trans_le (Nat.find_min' hne ⟨v, hv, rfl⟩)
  have hz₀ := hz
  obtain ⟨x, hx, rfl⟩ := hz₀
  have hx' : P.p₁ (a • x) = t := by
    rw [← P.auto_p₁ hA, show P.p₁ x = t from hx, h]
  have e : P.Γ₂.dist t' (P.p₂ (a • x)) = P.Γ₂.dist t' (P.p₂ x) := by
    have h2 : P.swap.auto hA.swap a (P.p₂ x) = P.p₂ (a • x) := P.swap.auto_p₁ hA.swap a x
    conv_lhs => rw [← h', ← h2]
    exact dist_apply_apply P.isTree₂.connected _ _ _
  have := (dist_eq_add_of_forall_le P.isTree₂ hz hmin
    (P.connected_image t hz ⟨a • x, hx', rfl⟩)).1
  exact hfree a x (P.eq_of_eq (hx'.trans hx.symm)
    (P.isTree₂.connected.dist_eq_zero_iff.1 (by omega)).symm)

variable (hfree : ∀ (a : A) (x : X), a • x = x → a = 1) (hsq : ∀ a : A, a * a = 1 → a = 1)
  (hrank : ∀ τ : A →* Multiplicative ℤ, ¬Function.Injective τ)

omit hA in
/-- An axis of one element is a line along which all elements translate. -/
theorem exists_shiftHom (hA : P.IsInvariant A) {l : ℤ → T₁} (hl : IsLine P.Γ₁ l) {b : A} {n : ℕ}
    (hn : 0 < n) (hb : ∀ i, P.auto hA b (l i) = l (i + n)) :
    ∃ τ : A →* Multiplicative ℤ, τ b = .ofAdd (n : ℤ) ∧
      ∀ a i, P.auto hA a (l i) = l (i + (τ a).toAdd) := by
  have h : ∀ a, ∃ c : ℤ, ∀ i, P.auto hA a (l i) = l (i + c) := fun a =>
    hl.exists_shift P.isTree₁ hn hb (P.auto hA a) fun t => by
      rw [← P.auto_mul hA, ← P.auto_mul hA, mul_comm]
  choose c hc using h
  have huniq : ∀ a d, (∀ i, P.auto hA a (l i) = l (i + d)) → c a = d := fun a d hd => by
    simpa using hl.injective P.isTree₁ ((hc a 0).symm.trans (hd 0))
  refine ⟨MonoidHom.mk' (fun a => .ofAdd (c a)) fun a a' => ?_,
    congrArg Multiplicative.ofAdd (huniq b n hb), hc⟩
  rw [← ofAdd_add]
  refine congrArg _ (huniq _ _ fun i => ?_)
  rw [P.auto_mul hA, hc, hc]
  congr 1
  ring

include hfree hsq hrank in
/-- In either tree there is an axis. -/
theorem exists_axis : ∃ (l : ℤ → T₁) (τ : A →* Multiplicative ℤ), IsLine P.Γ₁ l ∧ τ ≠ 1 ∧
    ∀ a i, P.auto hA a (l i) = l (i + (τ a).toAdd) := by
  by_contra hno
  have h1 : ∀ a : A, ∃ t, P.auto hA (a * a) t = t := fun a => by
    rcases exists_axis_or_fixed_sq P.isTree₁ (P.auto hA a) with ⟨t, ht⟩ | ⟨l, n, hl, hn, hb⟩
    · exact ⟨t, (P.auto_mul hA a a t).trans ht⟩
    · obtain ⟨τ, hτ, h⟩ := P.exists_shiftHom hA hl hn hb
      refine absurd ⟨l, τ, hl, fun e => ?_, h⟩ hno
      rw [e] at hτ
      have := congrArg Multiplicative.toAdd hτ
      simp at this
      omega
  by_cases h2 : ∃ (l : ℤ → T₂) (b : A) (n : ℕ), IsLine P.Γ₂ l ∧ 0 < n ∧
      ∀ i, P.swap.auto hA.swap b (l i) = l (i + n)
  · obtain ⟨l, b, n, hl, hn, hb⟩ := h2
    obtain ⟨τ, -, h⟩ := P.swap.exists_shiftHom hA.swap hl hn hb
    refine hrank τ ((injective_iff_map_eq_one τ).2 fun a ha => hsq a ?_)
    obtain ⟨t, ht⟩ := h1 a
    refine P.eq_one_of_fixed hA hfree ht (t' := l 0) ?_
    simp [P.swap.auto_mul hA.swap, h, ha]
  · refine hrank 1 ((injective_iff_map_eq_one (1 : A →* Multiplicative ℤ)).2 fun a _ => hsq a
      (hsq _ ?_))
    obtain ⟨t, ht⟩ := h1 (a * a)
    rcases exists_axis_or_fixed_sq P.isTree₂ (P.swap.auto hA.swap (a * a)) with
      ⟨t', ht'⟩ | ⟨l, n, hl, hn, hb⟩
    · exact P.eq_one_of_fixed hA hfree ht (t' := t') ((P.swap.auto_mul hA.swap _ _ t').trans ht')
    · exact absurd ⟨l, _, n, hl, hn, hb⟩ h2

include hfree hsq hrank in
/-- **The invariant plane**: all pairs of points of the two axes occur, and the group translates
the plane that they form. -/
theorem exists_plane : ∃ (w : ℤ → ℤ → X) (τ₁ τ₂ : A →* Multiplicative ℤ),
    (∀ i j, P.E₁ (w i j) (w (i + 1) j)) ∧ (∀ i j, P.E₂ (w i j) (w i (j + 1))) ∧
      (∀ i j, w (i + 1) j ≠ w (i - 1) j) ∧ (∀ i j, w i (j + 1) ≠ w i (j - 1)) ∧
      ∀ a i j, a • w i j = w (i + (τ₁ a).toAdd) (j + (τ₂ a).toAdd) := by
  obtain ⟨l₁, τ₁, hl₁, -, h₁⟩ := P.exists_axis hA hfree hsq hrank
  obtain ⟨l₂, τ₂, hl₂, -, h₂⟩ := P.swap.exists_axis hA.swap hfree hsq hrank
  -- an element that fixes the first axis translates along the second
  obtain ⟨k, hk1, hk2⟩ : ∃ k, τ₁ k = 1 ∧ 0 < (τ₂ k).toAdd := by
    obtain ⟨k, hk, hne⟩ : ∃ k, τ₁ k = 1 ∧ k ≠ 1 := by
      simpa [injective_iff_map_eq_one] using hrank τ₁
    have hz : (τ₂ k).toAdd ≠ 0 := fun h0 => hne (P.eq_one_of_fixed hA hfree (t := l₁ 0) (t' := l₂ 0)
      (by simp [h₁, hk]) (by simp [h₂, h0]))
    rcases lt_or_gt_of_ne hz with h | h
    · exact ⟨k⁻¹, by simp [hk], by simpa using h⟩
    · exact ⟨k, hk, h⟩
  have hex : ∀ i j, ∃ x, P.p₁ x = l₁ i ∧ P.p₂ x = l₂ j := by
    intro i j
    obtain ⟨x, hx⟩ := P.surjective₁ (l₁ i)
    have hfix : ∀ (e : ℤ), P.p₁ ((k ^ e) • x) = l₁ i := fun e => by
      rw [← P.auto_p₁ hA, hx, h₁, map_zpow, hk1]
      simp
    obtain ⟨k₀, hk₀⟩ := hl₂.exists_proj P.isTree₂ (P.p₂ x)
    set M : ℤ := (j - k₀).natAbs + 1 with hM
    set c := (τ₂ k).toAdd with hc
    have hmove : ∀ e j, P.swap.auto hA.swap (k ^ e) (l₂ j) = l₂ (j + e * c) := fun e j => by
      rw [h₂, map_zpow, toAdd_zpow, smul_eq_mul]
    have hcM : 0 < c * M := mul_pos hk2 (by omega)
    set x' := (k ^ (-M)) • x
    have hproj : ∀ j', P.Γ₂.dist (P.p₂ x') (l₂ j') =
        P.Γ₂.dist (P.p₂ x') (l₂ (k₀ - c * M)) + (j' - (k₀ - c * M)).natAbs := by
      have hd : ∀ j', P.Γ₂.dist (P.p₂ x') (l₂ j') = P.Γ₂.dist (P.p₂ x) (l₂ (j' + c * M)) := by
        intro j'
        have e1 := (P.swap.auto_p₁ hA.swap (k ^ (-M)) x).symm
        change P.p₂ x' = _ at e1
        rw [e1, show l₂ j' = P.swap.auto hA.swap (k ^ (-M)) (l₂ (j' + c * M)) by
          rw [hmove]; congr 1; ring]
        exact dist_apply_apply P.isTree₂.connected _ _ _
      intro j'
      rw [hd, hd, sub_add_cancel, hk₀]
      congr 2
      ring
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℤ) = 2 * (c * M) :=
      ⟨(2 * (c * M)).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hbetween := (hl₂.dist_add_dist P.isTree₂ (f := P.swap.auto hA.swap (k ^ (2 * M)))
      (n := N) (by omega) (fun j' => (hmove _ j').trans (by rw [hN]; congr 1; ring)) hproj).2 j
      (by nlinarith [abs_le.1 (le_refl |j - k₀|), Int.abs_eq_natAbs (j - k₀)])
      (by rw [hN]; nlinarith [abs_le.1 (le_refl |j - k₀|), Int.abs_eq_natAbs (j - k₀)])
    have hend : P.swap.auto hA.swap (k ^ (2 * M)) (P.p₂ x') = P.p₂ ((k ^ M) • x) := by
      refine (P.swap.auto_p₁ hA.swap _ x').trans (congrArg P.p₂ ?_)
      rw [smul_smul, ← zpow_add]
      congr 2
      ring
    replace hbetween : P.Γ₂.dist (P.p₂ x') (l₂ j) + P.Γ₂.dist (l₂ j) (P.p₂ ((k ^ M) • x)) =
        P.Γ₂.dist (P.p₂ x') (P.p₂ ((k ^ M) • x)) := hend ▸ hbetween
    obtain ⟨y, hy, hy'⟩ := mem_of_dist_add_dist P.isTree₂ (Y := P.p₂ '' {x | P.p₁ x = l₁ i})
      ⟨x', hfix _, rfl⟩ ⟨_, hfix M, rfl⟩ (fun a ha b hb => P.connected_image _ ha hb) hbetween
    exact ⟨y, hy, hy'⟩
  choose w hw₁ hw₂ using hex
  refine ⟨w, τ₁, τ₂, fun i j => ?_, fun i j => ?_, fun i j h => ?_, fun i j h => ?_,
    fun a i j => P.eq_of_eq ?_ ?_⟩
  · exact P.step_of_adj (by rw [hw₂, hw₂]) (by rw [hw₁, hw₁]; exact hl₁.adj i)
  · exact P.swap.step_of_adj (show P.p₁ _ = P.p₁ _ by rw [hw₁, hw₁])
      (show P.Γ₂.Adj (P.p₂ _) (P.p₂ _) by rw [hw₂, hw₂]; exact hl₂.adj j)
  · exact hl₁.ne i (by rw [← hw₁ (i + 1) j, h, hw₁])
  · exact hl₂.ne j (by rw [← hw₂ i (j + 1), h, hw₂])
  · rw [← P.auto_p₁ hA, hw₁, h₁, hw₁]
  · refine (P.swap.auto_p₁ hA.swap a (w i j)).symm.trans ?_
    show P.swap.auto hA.swap a (P.p₂ (w i j)) = P.p₂ _
    rw [hw₂, h₂, hw₂]

end TreePair

end Knot.Menasco
