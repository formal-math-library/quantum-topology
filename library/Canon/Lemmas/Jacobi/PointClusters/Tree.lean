/-
Coordinates near collisions of finitely many points of space.
-/
import Canon.Lemmas.Jacobi.Convergence.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Logic.Equiv.Option

/-!
# Trees of colliding points

A tree on `m` points of `ℝ³` orders them and makes each of them either free or hang on an earlier
point or on the origin, with the coordinate in which the difference to that support is largest
and its sign.  The parameters of a point that hangs are the ratio of its scale to the previous
one and the two other coordinates of the direction.  In these coordinates the configuration is a
polynomial, and the difference of two points of one tree is a scale times a smooth function that
is bounded below on the admissible parameters.

## Main definitions

* `Jacobi.PointClusters.Tree`: the combinatorial data.
* `Jacobi.PointClusters.Tree.point`: the points with given parameters.
* `Jacobi.PointClusters.Tree.Admissible`: parameters of a configuration of the sector.

## Main results

* `Jacobi.PointClusters.Tree.exists_factor`: the factorisation of the differences.
* `Jacobi.PointClusters.Tree.eq_of_point_eq`: positive parameters are determined by the points.

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff

noncomputable section

namespace Jacobi.PointClusters

/-- The three-dimensional space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The combinatorial data of coordinates near collisions of `m` points and the origin. -/
structure Tree (m : ℕ) where
  /-- The order of the points. -/
  rank : Equiv.Perm (Fin m)
  /-- The support of a point: nothing for a free point, else the origin or another point. -/
  parent : Fin m → Option (Option (Fin m))
  /-- The coordinate in which the difference to the support is largest. -/
  face : Fin m → Fin 3
  /-- Whether that coordinate is positive. -/
  sign : Fin m → Bool

/-- There are finitely many trees. -/
instance {m : ℕ} : Finite (Tree m) :=
  Finite.of_injective (fun S => (S.rank, S.parent, S.face, S.sign)) fun a b h => by
    cases a; cases b; simp_all

namespace Tree

variable {m : ℕ} (S : Tree m)

/-- The place of a point in the order, the origin coming first. -/
def lvl : Option (Fin m) → ℕ :=
  Option.elim' 0 fun v => (S.rank v : ℕ) + 1

@[simp]
theorem lvl_none : S.lvl none = 0 := rfl

@[simp]
theorem lvl_some (v : Fin m) : S.lvl (some v) = (S.rank v : ℕ) + 1 := rfl

/-- Different points have different places. -/
theorem lvl_injective : Function.Injective S.lvl := by
  rintro (_ | v) (_ | w) h
  · rfl
  · simp at h
  · simp at h
  · simp only [lvl_some, add_left_inj] at h
    rw [S.rank.injective (Fin.ext h)]

/-- Each support comes earlier. -/
def Valid : Prop :=
  ∀ v a, S.parent v = some a → S.lvl a < S.lvl (some v)

/-- The free point or origin on which a point finally hangs. -/
def root : Option (Fin m) → Option (Fin m)
  | none => none
  | some v =>
    match S.parent v with
    | none => some v
    | some a => if _h : S.lvl a < S.lvl (some v) then root a else some v
termination_by a => S.lvl a
decreasing_by assumption

theorem root_none : S.root none = none := by rw [root]

theorem root_free {v : Fin m} (h : S.parent v = none) : S.root (some v) = some v := by
  rw [root, h]

theorem root_hanging (hS : S.Valid) {v : Fin m} {a : Option (Fin m)} (h : S.parent v = some a) :
    S.root (some v) = S.root a := by
  rw [root, h]
  exact dif_pos (hS v a h)

/-- A root does not come later. -/
theorem lvl_root_le (hS : S.Valid) (a : Option (Fin m)) : S.lvl (S.root a) ≤ S.lvl a := by
  induction hn : S.lvl a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rcases a with _ | v
    · rw [root_none]
      exact hn.le
    · rcases hp : S.parent v with _ | b
      · rw [S.root_free hp]
        exact hn.le
      · rw [S.root_hanging hS hp]
        have hlt := hS v b hp
        exact (ih (S.lvl b) (hn ▸ hlt) b rfl).trans (hn ▸ hlt).le

/-- The sign of the face. -/
def sgn (v : Fin m) : ℝ := if S.sign v then 1 else -1

theorem abs_sgn (v : Fin m) : |S.sgn v| = 1 := by
  unfold sgn
  split <;> simp

/-- The direction of the difference to the support. -/
def dir (p : Fin m → E3) (v : Fin m) : E3 :=
  p v + (S.sgn v - p v (S.face v)) • EuclideanSpace.single (S.face v) (1 : ℝ)

theorem dir_apply_face (p : Fin m → E3) (v : Fin m) : S.dir p v (S.face v) = S.sgn v := by
  simp [dir]

theorem dir_apply_of_ne (p : Fin m → E3) (v : Fin m) {i : Fin 3} (h : i ≠ S.face v) :
    S.dir p v i = p v i := by
  simp [dir, h]

theorem one_le_norm_dir (p : Fin m → E3) (v : Fin m) : 1 ≤ ‖S.dir p v‖ := by
  have h := PiLp.norm_apply_le (S.dir p v) (S.face v)
  rwa [Real.norm_eq_abs, dir_apply_face, abs_sgn] at h

/-- The product of the ratios of the hanging points up to the place of `v`. -/
def scale (p : Fin m → E3) (v : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l => S.parent l ≠ none ∧ S.rank l ≤ S.rank v), p l (S.face l)

/-- The product of the ratios of the hanging points before the place of `v`. -/
def prevScale (p : Fin m → E3) (v : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.filter (fun l => S.parent l ≠ none ∧ S.rank l < S.rank v), p l (S.face l)

/-- The product of the ratios of the hanging points after `k` up to `v`. -/
def between (p : Fin m → E3) (k v : Fin m) : ℝ :=
  ∏ l ∈ Finset.univ.filter
    (fun l => S.parent l ≠ none ∧ S.rank k < S.rank l ∧ S.rank l ≤ S.rank v), p l (S.face l)

theorem scale_eq_mul_between (p : Fin m → E3) {k v : Fin m} (h : S.rank k ≤ S.rank v) :
    S.scale p v = S.scale p k * S.between p k v := by
  rw [scale, scale, between, ← Finset.prod_union]
  · refine Finset.prod_congr ?_ fun _ _ => rfl
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt (S.rank l) (S.rank k) with h3 | h3
      · exact Or.inl ⟨h1, h3⟩
      · exact Or.inr ⟨h1, h3, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, -, h2⟩)
      · exact ⟨h1, h2.trans h⟩
      · exact ⟨h1, h2⟩
  · rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_filter] at hl hl'
    exact absurd hl'.2.2.1 (not_lt.2 hl.2.2)

theorem scale_eq_ratio_mul (p : Fin m → E3) {v : Fin m} (h : S.parent v ≠ none) :
    S.scale p v = p v (S.face v) * S.prevScale p v := by
  rw [scale, prevScale, ← Finset.prod_insert (f := fun l => p l (S.face l))
    (s := Finset.univ.filter fun l => S.parent l ≠ none ∧ S.rank l < S.rank v) (a := v) (by simp)]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    rcases h2.lt_or_eq with h3 | h3
    · exact Or.inr ⟨h1, h3⟩
    · exact Or.inl (S.rank.injective h3)
  · rintro (rfl | ⟨h1, h2⟩)
    · exact ⟨h, le_rfl⟩
    · exact ⟨h1, h2.le⟩

/-- The points with parameters `p`, the origin included. -/
def point (p : Fin m → E3) : Option (Fin m) → E3
  | none => 0
  | some v =>
    match S.parent v with
    | none => p v
    | some a => if _h : S.lvl a < S.lvl (some v) then point p a + S.scale p v • S.dir p v else 0
termination_by a => S.lvl a
decreasing_by assumption

theorem point_none (p : Fin m → E3) : S.point p none = 0 := by rw [point]

theorem point_free (p : Fin m → E3) {v : Fin m} (h : S.parent v = none) :
    S.point p (some v) = p v := by
  rw [point, h]

theorem point_hanging (hS : S.Valid) (p : Fin m → E3) {v : Fin m} {a : Option (Fin m)}
    (h : S.parent v = some a) :
    S.point p (some v) = S.point p a + S.scale p v • S.dir p v := by
  rw [point, h]
  exact dif_pos (hS v a h)

/-- A coordinate of a parameter is a smooth function of the parameters. -/
theorem contDiff_coord (l : Fin m) (i : Fin 3) : ContDiff ℝ ∞ fun p : Fin m → E3 => p l i :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (contDiff_apply ℝ E3 l)

theorem contDiff_scale (v : Fin m) : ContDiff ℝ ∞ fun p => S.scale p v :=
  contDiff_prod fun l _ => contDiff_coord l _

theorem contDiff_between (k v : Fin m) : ContDiff ℝ ∞ fun p => S.between p k v :=
  contDiff_prod fun l _ => contDiff_coord l _

theorem contDiff_dir (v : Fin m) : ContDiff ℝ ∞ fun p => S.dir p v :=
  (contDiff_apply ℝ E3 v).add ((contDiff_const.sub (contDiff_coord v _)).smul contDiff_const)

theorem contDiff_point (hS : S.Valid) (a : Option (Fin m)) :
    ContDiff ℝ ∞ fun p => S.point p a := by
  induction hn : S.lvl a using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    rcases a with _ | v
    · simp only [point_none]
      exact contDiff_const
    · rcases hp : S.parent v with _ | b
      · simp only [S.point_free _ hp]
        exact contDiff_apply ℝ E3 v
      · simp only [S.point_hanging hS _ hp]
        exact (ih _ (hn ▸ hS v b hp) b rfl).add ((S.contDiff_scale v).smul (S.contDiff_dir v))

/-- The ratios are positive. -/
def Pos (p : Fin m → E3) : Prop :=
  ∀ l, S.parent l ≠ none → 0 < p l (S.face l)

theorem scale_pos {p : Fin m → E3} (hp : S.Pos p) (v : Fin m) : 0 < S.scale p v :=
  Finset.prod_pos fun l hl => hp l (Finset.mem_filter.1 hl).2.1

theorem prevScale_pos {p : Fin m → E3} (hp : S.Pos p) (v : Fin m) : 0 < S.prevScale p v :=
  Finset.prod_pos fun l hl => hp l (Finset.mem_filter.1 hl).2.1

/-- The parameters of a configuration of the sector: positive ratios of at most two, directions
of coordinates at most one, and each scale is at most the distance of two earlier points of one
tree. -/
def Admissible (p : Fin m → E3) : Prop :=
  S.Pos p ∧ (∀ l, S.parent l ≠ none → p l (S.face l) ≤ 2 ∧ ∀ i, |S.dir p l i| ≤ 1) ∧
    ∀ l, S.parent l ≠ none → ∀ a b, a ≠ b → S.root a = S.root b → S.lvl a ≤ S.lvl (some l) →
      S.lvl b ≤ S.lvl (some l) → S.scale p l ≤ ‖S.point p b - S.point p a‖

theorem norm_dir_le_two {p : Fin m → E3} (hp : S.Admissible p) {v : Fin m}
    (hv : S.parent v ≠ none) : ‖S.dir p v‖ ≤ 2 := by
  have h := (hp.2.1 v hv).2
  refine abs_le_of_sq_le_sq' ?_ zero_le_two |>.2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  nlinarith [sq_abs (S.dir p v 0), sq_abs (S.dir p v 1), sq_abs (S.dir p v 2), h 0, h 1, h 2,
    abs_nonneg (S.dir p v 0), abs_nonneg (S.dir p v 1), abs_nonneg (S.dir p v 2)]

/-- The factorisation, for a later point `some v` and an earlier one `a` of its tree. -/
theorem exists_factor_step (hS : S.Valid) {v : Fin m} {a : Option (Fin m)}
    (hlt : S.lvl a < S.lvl (some v)) (hroot : S.root a = S.root (some v))
    (ih : ∀ a' b', S.root a' = S.root b' → a' ≠ b' → max (S.lvl a') (S.lvl b') < S.lvl (some v) →
      ∃ (k : Fin m) (g : (Fin m → E3) → E3), S.parent k ≠ none ∧
        S.lvl (some k) ≤ max (S.lvl a') (S.lvl b') ∧ ContDiff ℝ ∞ g ∧
        (∀ p, S.point p b' - S.point p a' = S.scale p k • g p) ∧
        ∀ p, S.Admissible p → (1 / 3) ^ max (S.lvl a') (S.lvl b') ≤ ‖g p‖) :
    ∃ (k : Fin m) (g : (Fin m → E3) → E3), S.parent k ≠ none ∧
      S.lvl (some k) ≤ S.lvl (some v) ∧ ContDiff ℝ ∞ g ∧
      (∀ p, S.point p (some v) - S.point p a = S.scale p k • g p) ∧
      ∀ p, S.Admissible p → (1 / 3) ^ S.lvl (some v) ≤ ‖g p‖ := by
  rcases hp : S.parent v with _ | u
  · exfalso
    rw [S.root_free hp] at hroot
    have := S.lvl_root_le hS a
    rw [hroot] at this
    omega
  have hv : S.parent v ≠ none := by simp [hp]
  by_cases hau : a = u
  · subst hau
    refine ⟨v, fun p => S.dir p v, hv, le_rfl, S.contDiff_dir v, fun p => ?_, fun p _ => ?_⟩
    · rw [S.point_hanging hS p hp, add_sub_cancel_left]
    · exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (S.one_le_norm_dir p v)
  · have hu := hS v u hp
    have hru : S.root a = S.root u := hroot.trans (S.root_hanging hS hp)
    obtain ⟨k, g, hk, hkle, hg, hid, hbd⟩ := ih a u hru hau (max_lt hlt hu)
    have hkv : S.lvl (some k) < S.lvl (some v) := hkle.trans_lt (max_lt hlt hu)
    have hrank : S.rank k ≤ S.rank v := by
      simp only [lvl_some, add_lt_add_iff_right, Fin.val_fin_lt] at hkv
      exact hkv.le
    refine ⟨k, fun p => S.between p k v • S.dir p v + g p, hk, hkv.le,
      ((S.contDiff_between k v).smul (S.contDiff_dir v)).add hg, fun p => ?_, fun p hA => ?_⟩
    · rw [smul_add, smul_smul, ← S.scale_eq_mul_between p hrank, ← hid, S.point_hanging hS p hp]
      abel
    · have hσ := S.scale_pos hA.1 k
      have hid' : S.point p (some v) - S.point p a =
          S.scale p k • (S.between p k v • S.dir p v + g p) := by
        rw [smul_add, smul_smul, ← S.scale_eq_mul_between p hrank, ← hid, S.point_hanging hS p hp]
        abel
      have h1 : S.scale p v ≤ ‖S.point p (some v) - S.point p a‖ :=
        hA.2.2 v hv a (some v) (fun e => by rw [e] at hlt; exact lt_irrefl _ hlt) hroot hlt.le le_rfl
      have h2 : ‖S.point p (some v) - S.point p u‖ ≤ 2 * S.scale p v := by
        rw [S.point_hanging hS p hp, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (S.scale_pos hA.1 v).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (S.norm_dir_le_two hA hv) (S.scale_pos hA.1 v).le
      have h3 : S.scale p k * (1 / 3) ^ max (S.lvl a) (S.lvl u) ≤
          ‖S.point p u - S.point p a‖ := by
        rw [hid, norm_smul, Real.norm_of_nonneg hσ.le]
        exact mul_le_mul_of_nonneg_left (hbd p hA) hσ.le
      have h4 : ‖S.point p u - S.point p a‖ ≤
          ‖S.point p (some v) - S.point p a‖ + ‖S.point p (some v) - S.point p u‖ := by
        refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
        congr 1
        abel
      rw [hid', norm_smul, Real.norm_of_nonneg hσ.le] at h1 h4
      have h5 : S.scale p k * (1 / 3) ^ max (S.lvl a) (S.lvl u) ≤
          S.scale p k * (3 * ‖S.between p k v • S.dir p v + g p‖) := by linarith
      have h6 := le_of_mul_le_mul_left h5 hσ
      have h7 : (1 / 3 : ℝ) ^ S.lvl (some v) ≤ (1 / 3) ^ (max (S.lvl a) (S.lvl u) + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (max_lt hlt hu)
      rw [pow_succ] at h7
      linarith

/-- **Factorisation of the differences**: the difference of two points of one tree is a scale
times a smooth function which is bounded below at the admissible parameters. -/
theorem exists_factor (hS : S.Valid) (a b : Option (Fin m)) (hroot : S.root a = S.root b)
    (hab : a ≠ b) :
    ∃ (k : Fin m) (g : (Fin m → E3) → E3), S.parent k ≠ none ∧
      S.lvl (some k) ≤ max (S.lvl a) (S.lvl b) ∧ ContDiff ℝ ∞ g ∧
      (∀ p, S.point p b - S.point p a = S.scale p k • g p) ∧
      ∀ p, S.Admissible p → (1 / 3) ^ max (S.lvl a) (S.lvl b) ≤ ‖g p‖ := by
  induction hn : max (S.lvl a) (S.lvl b) using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    have hne : S.lvl a ≠ S.lvl b := fun e => hab (S.lvl_injective e)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rcases b with _ | v
      · simp at hlt
      rw [max_eq_right hlt.le] at hn
      subst hn
      exact S.exists_factor_step hS hlt hroot fun a' b' h1 h2 h3 => ih _ h3 a' b' h1 h2 rfl
    · rcases a with _ | v
      · simp at hlt
      rw [max_eq_left hlt.le] at hn
      subst hn
      obtain ⟨k, g, hk, hkle, hg, hid, hbd⟩ :=
        S.exists_factor_step hS hlt hroot.symm fun a' b' h1 h2 h3 => ih _ h3 a' b' h1 h2 rfl
      refine ⟨k, fun p => -g p, hk, hkle, hg.neg, fun p => ?_, fun p hA => ?_⟩
      · rw [smul_neg, ← hid, neg_sub]
      · rw [norm_neg]
        exact hbd p hA

/-- Parameters with the points of positive parameters are equal to them. -/
theorem eq_of_point_eq (hS : S.Valid) {p q : Fin m → E3} (hq : S.Pos q)
    (h : ∀ a, S.point p a = S.point q a) : p = q := by
  funext v
  induction hn : (S.rank v : ℕ) using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    rcases hpar : S.parent v with _ | a
    · simpa [S.point_free _ hpar] using h (some v)
    · have hv : S.parent v ≠ none := by simp [hpar]
      have h1 : S.scale p v • S.dir p v = S.scale q v • S.dir q v := by
        have h2 := h (some v)
        rw [S.point_hanging hS p hpar, S.point_hanging hS q hpar, h a] at h2
        exact add_left_cancel h2
      have hne : S.sgn v ≠ 0 := fun e => by simpa [e] using S.abs_sgn v
      have hsc : S.scale p v = S.scale q v := by
        have h2 := congrArg (fun x : E3 => x (S.face v)) h1
        simp only [PiLp.smul_apply, smul_eq_mul, dir_apply_face] at h2
        exact mul_right_cancel₀ hne h2
      have hdir : S.dir p v = S.dir q v := by
        rw [hsc] at h1
        exact smul_right_injective E3 (S.scale_pos hq v).ne' h1
      have hprev : S.prevScale p v = S.prevScale q v :=
        Finset.prod_congr rfl fun l hl => by
          rw [ih _ (hn ▸ (Finset.mem_filter.1 hl).2.2) l rfl]
      rw [S.scale_eq_ratio_mul p hv, S.scale_eq_ratio_mul q hv, hprev] at hsc
      have hr := mul_right_cancel₀ (S.prevScale_pos hq v).ne' hsc
      ext i
      by_cases hi : i = S.face v
      · rw [hi, hr]
      · rw [← S.dir_apply_of_ne p v hi, ← S.dir_apply_of_ne q v hi, hdir]

end Tree

end Jacobi.PointClusters

end
