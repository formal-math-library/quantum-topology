/-
Closest trees of configurations and the vectors that scale with their weights.
-/
import Canon.Lemmas.Jacobi.Universality.Circle
import Canon.Lemmas.Jacobi.Convergence.Integrable

/-!
# The frame of a closest tree

In a configuration the steps of a closest tree decrease along the order, and a step that
separates two vertices is bounded by their distance.  To each half-edge belongs a vector: a
trivalent vertex moves with all that follows it by a multiple of its weight, a leg moves the
parameters of the legs and, with the velocity of their leg, the trivalent vertices that follow it
by short steps.  These vectors are triangular in the coordinates with the weights on the diagonal
and change every difference of two points by at most a constant times this difference.

## Main results

* `Jacobi.Universality.Tree.exists_tree`: every configuration has a closest tree.
* `Jacobi.Universality.Tree.step_le_of_separated`: a separating step is short.
* `Jacobi.Universality.Tree.norm_frameVel_sub_le`: the vectors respect the differences.

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff

noncomputable section

namespace Jacobi.Universality.Tree

open Convergence (configBasis velocity)

variable {t s : ℕ} (S : Tree t s) {γ : ℝ → Space} {P : Finset ℝ} {r η C : ℝ}
  {c : (Fin s → ℝ) × (Fin t → Space)}

/-! ### The order and the chains in it -/

theorem index_lt (v : Fin t ⊕ Fin s) : S.index v < t + s :=
  (S.order.symm v).isLt

/-- `x` is reached from `v` by steps to followers that satisfy `Q`. -/
inductive Linked (Q : Fin t ⊕ Fin s → Prop) (v : Fin t ⊕ Fin s) : Fin t ⊕ Fin s → Prop
  | refl : Linked Q v v
  | step {x : Fin t ⊕ Fin s} : S.index x ≠ 0 → Q x → Linked Q v (S.parent x) → Linked Q v x

/-- `x` follows `v` in the tree or is `v`. -/
def Below (v x : Fin t ⊕ Fin s) : Prop :=
  S.Linked (fun _ => True) v x

variable {S}

theorem Linked.toBelow {Q : Fin t ⊕ Fin s → Prop} {v x : Fin t ⊕ Fin s} (h : S.Linked Q v x) :
    S.Below v x := by
  induction h with
  | refl => exact Linked.refl
  | step h0 _ _ ih => exact Linked.step h0 trivial ih

theorem Linked.index_le (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop} {v x : Fin t ⊕ Fin s}
    (h : S.Linked Q v x) : S.index v ≤ S.index x := by
  induction h with
  | refl => rfl
  | step h0 _ _ ih => exact ih.trans (hS.parent_lt _ h0).le

theorem Linked.eq_or {Q : Fin t ⊕ Fin s → Prop} {v x : Fin t ⊕ Fin s} (h : S.Linked Q v x) :
    x = v ∨ S.index x ≠ 0 ∧ Q x ∧ S.Linked Q v (S.parent x) := by
  cases h with
  | refl => exact Or.inl rfl
  | step h0 hQ hl => exact Or.inr ⟨h0, hQ, hl⟩

theorem below_iff_parent {v x : Fin t ⊕ Fin s} (hx : S.index x ≠ 0) (hvx : x ≠ v) :
    S.Below v x ↔ S.Below v (S.parent x) :=
  ⟨fun h => ((Linked.eq_or h).resolve_left hvx).2.2, fun h => Linked.step hx trivial h⟩

/-- Everything follows the first vertex. -/
theorem below_of_index_eq_zero (hS : S.Valid) {v : Fin t ⊕ Fin s} (hv : S.index v = 0)
    (x : Fin t ⊕ Fin s) : S.Below v x := by
  induction hn : S.index x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases eq_or_ne (S.index x) 0 with h0 | h0
    · rw [S.index_injective (h0.trans hv.symm)]
      exact Linked.refl
    · exact Linked.step h0 trivial (ih _ (hn ▸ hS.parent_lt x h0) _ rfl)

/-- Only legs are followed by legs. -/
theorem Linked.isRight (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop} {v x : Fin t ⊕ Fin s}
    (h : S.Linked Q v x) (hx : x.isRight = true) : v.isRight = true := by
  induction h with
  | refl => exact hx
  | step h0 _ _ ih => exact ih (hS.parent_leg _ h0 hx)

/-- A chain passes through every vertex between its ends. -/
theorem Linked.linked_between (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop}
    {v z x : Fin t ⊕ Fin s} (h : S.Linked Q v x) (hz : S.Below z x)
    (hvz : S.index v ≤ S.index z) : S.Linked Q v z := by
  induction h with
  | refl =>
    rw [S.index_injective (le_antisymm (Linked.index_le hS hz) hvz)]
    exact Linked.refl
  | @step x h0 hQ hl ih =>
    rcases eq_or_ne x z with rfl | hne
    · exact Linked.step h0 hQ hl
    · exact ih ((below_iff_parent h0 hne).1 hz)

/-- A chain that is broken has a first missing step. -/
theorem exists_break (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop} {v x : Fin t ⊕ Fin s}
    (h : S.Below v x) (hne : ¬ S.Linked Q v x) :
    ∃ z, S.index z ≠ 0 ∧ S.Below z x ∧ S.Linked Q v (S.parent z) ∧ ¬ Q z ∧
      S.index v < S.index z := by
  induction h with
  | refl => exact absurd Linked.refl hne
  | @step x h0 _ hl ih =>
    by_cases hp : S.Linked Q v (S.parent x)
    · exact ⟨x, h0, Linked.refl, hp, fun hQ => hne (Linked.step h0 hQ hp),
        (hp.index_le hS).trans_lt (hS.parent_lt x h0)⟩
    · obtain ⟨z, hz0, hzx, hrest⟩ := ih hp
      exact ⟨z, hz0, Linked.step h0 trivial hzx, hrest⟩

/-- Every vertex hangs by trivalent steps on a leg. -/
theorem exists_anchor (hS : S.Valid) (x : Fin t ⊕ Fin s) :
    ∃ l, S.Linked (fun z => z.isLeft = true) (Sum.inr l) x := by
  induction hn : S.index x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rcases x with v | l
    · have h0 : S.index (Sum.inl v) ≠ 0 := fun h => by
        simpa using hS.root_leg _ h
      obtain ⟨l, hl⟩ := ih _ (hn ▸ hS.parent_lt _ h0) _ rfl
      exact ⟨l, Linked.step h0 rfl hl⟩
    · exact ⟨l, Linked.refl⟩

/-- The leg on which a vertex hangs by trivalent steps. -/
def anchor (hS : S.Valid) (x : Fin t ⊕ Fin s) : Fin s :=
  (exists_anchor hS x).choose

theorem linked_anchor (hS : S.Valid) (x : Fin t ⊕ Fin s) :
    S.Linked (fun z => z.isLeft = true) (Sum.inr (anchor hS x)) x :=
  (exists_anchor hS x).choose_spec

theorem anchor_eq (hS : S.Valid) {x : Fin t ⊕ Fin s} {l : Fin s}
    (h : S.Linked (fun z => z.isLeft = true) (Sum.inr l) x) : anchor hS x = l := by
  have key : ∀ {m m' : Fin s} {x : Fin t ⊕ Fin s},
      S.Linked (fun z => z.isLeft = true) (Sum.inr m) x →
        S.Linked (fun z => z.isLeft = true) (Sum.inr m') x → m = m' := by
    intro m m' x hm hm'
    induction hm with
    | refl =>
      rcases hm'.eq_or with e | ⟨-, hQ, -⟩
      · exact Sum.inr_injective e
      · simp at hQ
    | step h0 hQ _ ih =>
      rcases hm'.eq_or with e | ⟨-, -, hl⟩
      · simp [e] at hQ
      · exact ih hl
  exact key (linked_anchor hS x) h

@[simp] theorem anchor_inr (hS : S.Valid) (l : Fin s) : anchor hS (Sum.inr l) = l :=
  anchor_eq hS Linked.refl

theorem anchor_parent (hS : S.Valid) {x : Fin t ⊕ Fin s} (h0 : S.index x ≠ 0)
    (hx : x.isLeft = true) : anchor hS x = anchor hS (S.parent x) :=
  anchor_eq hS (Linked.step h0 hx (linked_anchor hS _))

/-- All that follows a trivalent vertex hangs on the same leg. -/
theorem anchor_of_below (hS : S.Valid) {z x : Fin t ⊕ Fin s} (hz : z.isLeft = true)
    (h : S.Below z x) : anchor hS x = anchor hS z := by
  induction h with
  | refl => rfl
  | @step x h0 _ hl ih =>
    have hx : x.isLeft = true := by
      by_contra hx
      have hx' : x.isRight = true := by cases x <;> simp_all
      have := Linked.isRight hS (Linked.step h0 trivial hl : S.Below z x) hx'
      cases z <;> simp_all
    rw [anchor_parent hS h0 hx, ih]

variable (S)

/-! ### Closest trees -/

/-- The distance of a vertex from its predecessor. -/
def stepLength (γ : ℝ → Space) (c : (Fin s → ℝ) × (Fin t → Space)) (v : Fin t ⊕ Fin s) : ℝ :=
  ‖Diagram.knotPosition γ c v - Diagram.knotPosition γ c (S.parent v)‖

/-- The parameter of a leg, zero at a trivalent vertex. -/
def param (c : (Fin s → ℝ) × (Fin t → Space)) : Fin t ⊕ Fin s → ℝ :=
  Sum.elim (fun _ => 0) c.1

/-- Every configuration with a leg has a closest tree. -/
theorem exists_tree (γ : ℝ → Space) (hs : 0 < s) (c : (Fin s → ℝ) × (Fin t → Space)) :
    ∃ S : Tree t s, S.Valid ∧ S.IsClosest γ c := by
  classical
  set x := Diagram.knotPosition γ c with hx
  obtain ⟨e, par, hroot, hpar⟩ := Convergence.exists_closestPair_order
    (fun a b => ‖x a - x b‖) (fun v : Fin t ⊕ Fin s => v.isRight = true)
    (fun a b => norm_sub_rev _ _) ⟨Sum.inr ⟨0, hs⟩, rfl⟩ (n := t + s) (by simp)
  refine ⟨⟨e, par⟩, ⟨fun v hv => ?_, fun v hv => ?_, fun v hv hvr => ?_⟩,
    fun v hv y z hyz hzv => ?_⟩
  · simpa using hroot (e.symm v) hv
  · simpa [index, parent] using (hpar (e.symm v) hv).1
  · simpa [parent] using (hpar (e.symm v) hv).2.1 (by simpa using hvr)
  · simpa [parent, hx] using
      (hpar (e.symm v) hv).2.2 (e.symm y) (e.symm z) hyz hzv

variable {S}

/-- The steps decrease along the order. -/
theorem stepLength_anti (hS : S.Valid) (hc : S.IsClosest γ c) {v w : Fin t ⊕ Fin s}
    (hv : S.index v ≠ 0) (hvw : S.index v ≤ S.index w) :
    S.stepLength γ c w ≤ S.stepLength γ c v := by
  have h := hc w (by omega) (S.parent v) v (hS.parent_lt v hv) hvw
  rw [norm_sub_rev (Diagram.knotPosition γ c (S.parent v))] at h
  exact h

/-- The constant of separation. -/
def sepConst (t s : ℕ) : ℝ :=
  2 ^ (2 * (t + s))

theorem one_le_sepConst (t s : ℕ) : 1 ≤ sepConst t s :=
  one_le_pow₀ one_le_two

/-- A step that separates two vertices is bounded by their distance. -/
theorem step_le_of_separated (hS : S.Valid) (hc : S.IsClosest γ c) {v : Fin t ⊕ Fin s}
    (hv : S.index v ≠ 0) {x y : Fin t ⊕ Fin s} (h : ¬ (S.Below v x ↔ S.Below v y)) :
    S.stepLength γ c v ≤
      sepConst t s * ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖ := by
  set X := Diagram.knotPosition γ c
  suffices key : ∀ n x y, S.index x + S.index y = n → ¬ (S.Below v x ↔ S.Below v y) →
      S.stepLength γ c v ≤ 2 ^ n * ‖X x - X y‖ by
    refine (key _ x y rfl h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_right₀ one_le_two (by have := S.index_lt x; have := S.index_lt y; omega)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y hn hxy
    wlog hle : S.index y ≤ S.index x generalizing x y
    · rw [norm_sub_rev]
      exact this y x (by omega) (fun e => hxy e.symm) (by omega)
    have hlt : S.index y < S.index x := lt_of_le_of_ne hle fun e =>
      hxy (by rw [S.index_injective e])
    have hone : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    rcases le_or_gt (S.index x) (S.index v) with hxv | hxv
    · refine (hc v hv y x hlt hxv).trans ?_
      rw [norm_sub_rev]
      exact le_mul_of_one_le_left (norm_nonneg _) hone
    · have hx0 : S.index x ≠ 0 := by omega
      have hxv' : x ≠ v := fun e => by subst e; omega
      have hp := hS.parent_lt x hx0
      have hstep : ‖X x - X (S.parent x)‖ ≤ ‖X x - X y‖ := by
        refine (hc x hx0 y x hlt le_rfl).trans ?_
        rw [norm_sub_rev]
      have hdist : ‖X (S.parent x) - X y‖ ≤ 2 * ‖X x - X y‖ := by
        have := norm_sub_le_norm_sub_add_norm_sub (X (S.parent x)) (X x) (X y)
        rw [norm_sub_rev (X (S.parent x)) (X x)] at this
        linarith
      have h2 := ih (S.index (S.parent x) + S.index y) (by omega) _ _ rfl
        (fun e => hxy ((below_iff_parent hx0 hxv').trans e))
      have h3 : (2 : ℝ) ^ (S.index (S.parent x) + S.index y) * 2 ≤ 2 ^ n := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ one_le_two (by omega)
      calc S.stepLength γ c v
          ≤ 2 ^ (S.index (S.parent x) + S.index y) * (2 * ‖X x - X y‖) :=
            h2.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        _ ≤ 2 ^ n * ‖X x - X y‖ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)

/-- The ends of a chain of short steps are near. -/
theorem Linked.norm_sub_le (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop} {R : ℝ} (hR : 0 ≤ R)
    {v x : Fin t ⊕ Fin s} (h : S.Linked Q v x)
    (hQ : ∀ z, S.index z ≠ 0 → Q z → S.Below v z → S.Below z x → S.stepLength γ c z ≤ R) :
    ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c v‖ ≤ (t + s : ℕ) * R := by
  suffices key : ∀ x, S.Linked Q v x →
      (∀ z, S.index z ≠ 0 → Q z → S.Below v z → S.Below z x → S.stepLength γ c z ≤ R) →
      ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c v‖ ≤ (S.index x : ℕ) * R from
    (key x h hQ).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (S.index_lt x).le) hR)
  intro x hx hQ
  induction hx with
  | refl => simpa using mul_nonneg (Nat.cast_nonneg _) hR
  | @step x h0 hq hl ih =>
    have h1 := ih fun z hz0 hzq hvz hzx => hQ z hz0 hzq hvz (Linked.step h0 trivial hzx)
    have h2 : S.stepLength γ c x ≤ R := hQ x h0 hq (Linked.step h0 trivial hl.toBelow) Linked.refl
    have h3 : ((S.index (S.parent x) : ℕ) : ℝ) + 1 ≤ (S.index x : ℕ) := by
      exact_mod_cast hS.parent_lt x h0
    have h4 := norm_sub_le_norm_sub_add_norm_sub (Diagram.knotPosition γ c x)
      (Diagram.knotPosition γ c (S.parent x)) (Diagram.knotPosition γ c v)
    rw [stepLength] at h2
    nlinarith

/-- The parameters at the ends of a chain of short steps are near. -/
theorem Linked.circleDist_le (hS : S.Valid) {Q : Fin t ⊕ Fin s → Prop} {R : ℝ} (hR : 0 ≤ R)
    {v x : Fin t ⊕ Fin s} (h : S.Linked Q v x) (hx : x.isRight = true)
    (hQ : ∀ z, S.index z ≠ 0 → Q z → z.isRight = true →
      circleDist (param c z) (param c (S.parent z)) ≤ R) :
    circleDist (param c x) (param c v) ≤ (t + s : ℕ) * R := by
  suffices key : ∀ x, S.Linked Q v x → x.isRight = true →
      circleDist (param c x) (param c v) ≤ (S.index x : ℕ) * R from
    (key x h hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (S.index_lt x).le) hR)
  intro x hl hx
  induction hl with
  | refl => simpa [circleDist_self] using mul_nonneg (Nat.cast_nonneg _) hR
  | @step x h0 hq hl ih =>
    have h1 := ih (hS.parent_leg x h0 hx)
    have h2 := hQ x h0 hq hx
    have h3 : ((S.index (S.parent x) : ℕ) : ℝ) + 1 ≤ (S.index x : ℕ) := by
      exact_mod_cast hS.parent_lt x h0
    have h4 := circleDist_triangle (param c x) (param c (S.parent x)) (param c v)
    nlinarith

/-! ### The weights -/

theorem weight_inl (v : Fin t) :
    S.weight γ P r c (Sum.inl v) = S.stepLength γ c (Sum.inl v) :=
  rfl

theorem weight_leg_le_scaleAt (l : Fin s) :
    S.weight γ P r c (Sum.inr l) ≤ scaleAt P r (c.1 l) := by
  rw [weight]
  split_ifs
  exacts [le_rfl, min_le_right _ _]

theorem weight_leg_le (h : CurveBounds γ P r η C) (l : Fin s) :
    S.weight γ P r c (Sum.inr l) ≤ 1 + Real.pi :=
  (weight_leg_le_scaleAt l).trans ((scaleAt_le P r _).trans (by linarith [h.r_le]))

/-- The weight of a later leg is bounded by its step. -/
theorem weight_le_mul_stepLength (hS : S.Valid) (h : CurveBounds γ P r η C) {l : Fin s}
    (h0 : S.index (Sum.inr l) ≠ 0) :
    S.weight γ P r c (Sum.inr l) ≤ C * S.stepLength γ c (Sum.inr l) := by
  obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 (hS.parent_leg _ h0 rfl)
  rw [weight, if_neg h0, stepLength, hl']
  refine le_trans (min_le_min le_rfl ?_) (h.long (c.1 l) (c.1 l'))
  linarith [h.scaleAt_pos (c.1 l')]

/-- The weights of a configuration of distinct points are positive. -/
theorem weight_pos (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (v : Fin t ⊕ Fin s) :
    0 < S.weight γ P r c v := by
  have hne : ∀ v, S.index v ≠ 0 → Diagram.knotPosition γ c v ≠
      Diagram.knotPosition γ c (S.parent v) := fun v h0 e =>
    (hS.parent_lt v h0).ne (congrArg S.index (hinj e)).symm
  rcases v with v | l
  · have h0 : S.index (Sum.inl v) ≠ 0 := fun h => by simpa using hS.root_leg _ h
    exact norm_pos_iff.2 (sub_ne_zero.2 (hne _ h0))
  · rw [weight]
    split_ifs with h0
    · exact h.scaleAt_pos _
    · obtain ⟨l', hl'⟩ := Sum.isRight_iff.1 (hS.parent_leg _ h0 rfl)
      refine lt_min ?_ (h.scaleAt_pos _)
      rw [hl']
      refine lt_of_le_of_ne (circleDist_nonneg _ _) fun e => hne _ h0 (sub_eq_zero.1 ?_)
      rw [← norm_le_zero_iff, hl']
      exact (h.norm_sub_le (c.1 l) (c.1 l')).trans (by rw [Sum.elim_inr] at e; simp [← e])

/-! ### The frame -/

variable (S)

/-- The fraction of the weight of a leg up to which steps are short for it. -/
def shortFraction (t s : ℕ) (η : ℝ) : ℝ :=
  η / (8 * (t + s + 1 : ℕ) * (Real.pi + 1))

/-- A step is short against the leg `l`: by length at a trivalent vertex, by parameter at a
leg. -/
def IsShort (γ : ℝ → Space) (P : Finset ℝ) (r η : ℝ) (c : (Fin s → ℝ) × (Fin t → Space))
    (l : Fin s) : Fin t ⊕ Fin s → Prop
  | Sum.inl v => S.stepLength γ c (Sum.inl v) ≤
      shortFraction t s η * S.weight γ P r c (Sum.inr l)
  | Sum.inr m => circleDist (c.1 m) (param c (S.parent (Sum.inr m))) ≤
      shortFraction t s η * S.weight γ P r c (Sum.inr l)

/-- The vertices moved by the vector of a half-edge. -/
def IsMoved (γ : ℝ → Space) (P : Finset ℝ) (r η : ℝ) (c : (Fin s → ℝ) × (Fin t → Space)) :
    HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Prop
  | Sum.inl a => S.Below (Sum.inl a.1)
  | Sum.inr l => S.Linked (S.IsShort γ P r η c l) (Sum.inr l)

open Classical in
/-- The velocity of a vertex under the vector of a half-edge. -/
def frameVel (hS : S.Valid) (γ : ℝ → Space) (P : Finset ℝ) (r η : ℝ)
    (c : (Fin s → ℝ) × (Fin t → Space)) (a : HalfEdge (Fin t) (Fin s)) (x : Fin t ⊕ Fin s) :
    Space :=
  if S.IsMoved γ P r η c a x then
    S.weight γ P r c (Diagram.vertexOf a) •
      Sum.elim (fun b => EuclideanSpace.single b.2 (1 : ℝ))
        (fun _ => deriv γ (c.1 (anchor hS x))) a
  else 0

open Classical in
/-- The vector of a half-edge. -/
def frame (hS : S.Valid) (γ : ℝ → Space) (P : Finset ℝ) (r η : ℝ)
    (c : (Fin s → ℝ) × (Fin t → Space)) (a : HalfEdge (Fin t) (Fin s)) :
    (Fin s → ℝ) × (Fin t → Space) :=
  (fun m => if S.IsMoved γ P r η c a (Sum.inr m) then S.weight γ P r c (Diagram.vertexOf a) else 0,
    fun v => S.frameVel hS γ P r η c a (Sum.inl v))

variable {S}

/-- The coordinates in the basis named by the half-edges. -/
theorem configBasis_repr (q : (Fin s → ℝ) × (Fin t → Space)) (a : HalfEdge (Fin t) (Fin s)) :
    (configBasis (t := t) (s := s)).repr q a =
      Sum.elim (fun b => q.2 b.1 b.2) (fun l => q.1 l) a := by
  rw [configBasis, Module.Basis.repr_reindex_apply]
  rcases a with ⟨v, i⟩ | l <;> simp

/-- Vertices moved by the vector of a trivalent half-edge are trivalent. -/
theorem not_isMoved_inl_inr (hS : S.Valid) (b : Fin t × Fin 3) (m : Fin s) :
    ¬ S.IsMoved γ P r η c (Sum.inl b) (Sum.inr m) := fun h => by
  simpa using Linked.isRight hS h rfl

theorem IsMoved.index_le (hS : S.Valid) {a : HalfEdge (Fin t) (Fin s)} {x : Fin t ⊕ Fin s}
    (h : S.IsMoved γ P r η c a x) : S.index (Diagram.vertexOf a) ≤ S.index x := by
  rcases a with b | l <;> exact Linked.index_le hS h

/-- The velocity of the vector of a half-edge at a vertex. -/
theorem velocity_frame (hS : S.Valid) (a : HalfEdge (Fin t) (Fin s)) (x : Fin t ⊕ Fin s) :
    velocity γ c x (S.frame hS γ P r η c a) = S.frameVel hS γ P r η c a x := by
  classical
  rcases x with v | m
  · simp [velocity, frame]
  · rcases a with b | l
    · simp [velocity, frame, frameVel, not_isMoved_inl_inr hS]
    · by_cases h : S.IsMoved γ P r η c (Sum.inr l) (Sum.inr m) <;>
        simp [velocity, frame, frameVel, h]

/-- The vectors are triangular in the order of the vertices. -/
theorem frame_repr_eq_zero (hS : S.Valid) {a a' : HalfEdge (Fin t) (Fin s)} (hne : a' ≠ a)
    (h : S.index (Diagram.vertexOf a') ≤ S.index (Diagram.vertexOf a)) :
    (configBasis (t := t) (s := s)).repr (S.frame hS γ P r η c a) a' = 0 := by
  classical
  rw [configBasis_repr]
  have hmv : ∀ x, S.IsMoved γ P r η c a x → x = Diagram.vertexOf a' → x = Diagram.vertexOf a :=
    fun x hx e => S.index_injective (le_antisymm (e ▸ h) (hx.index_le hS))
  rcases a' with ⟨v, i⟩ | m
  · simp only [Sum.elim_inl, frame, frameVel]
    split_ifs with hm
    · have e := hmv _ hm rfl
      rcases a with ⟨w, j⟩ | l
      · have hij : i ≠ j := fun e' => hne (by rw [Sum.inl_injective e, e'])
        simp [hij]
      · simp [Diagram.vertexOf] at e
    · simp
  · simp only [Sum.elim_inr, frame]
    split_ifs with hm
    · rcases a with ⟨w, j⟩ | l
      · exact absurd hm (not_isMoved_inl_inr hS _ _)
      · exact absurd (congrArg Sum.inr (Sum.inr_injective (hmv _ hm rfl))) hne
    · rfl

/-- The diagonal entries are the weights. -/
theorem frame_repr_self (hS : S.Valid) (a : HalfEdge (Fin t) (Fin s)) :
    (configBasis (t := t) (s := s)).repr (S.frame hS γ P r η c a) a =
      S.weight γ P r c (Diagram.vertexOf a) := by
  classical
  rw [configBasis_repr]
  rcases a with ⟨v, i⟩ | l
  · have hm : S.IsMoved γ P r η c (Sum.inl (v, i)) (Sum.inl v) := Linked.refl
    simp [frame, frameVel, hm, Diagram.vertexOf]
  · have hm : S.IsMoved γ P r η c (Sum.inr l) (Sum.inr l) := Linked.refl
    simp [frame, hm, Diagram.vertexOf]

/-- The speed of the vector of a half-edge is at most a multiple of its weight. -/
theorem norm_frameVel_le (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (a : HalfEdge (Fin t) (Fin s))
    (x : Fin t ⊕ Fin s) :
    ‖S.frameVel hS γ P r η c a x‖ ≤ C * S.weight γ P r c (Diagram.vertexOf a) := by
  have hw := (weight_pos hS h hinj (Diagram.vertexOf a)).le
  classical
  unfold frameVel
  split_ifs
  · rw [norm_smul, Real.norm_of_nonneg hw, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ hw
    rcases a with ⟨v, i⟩ | l
    · simpa using h.one_le
    · simpa using h.speed _
  · simpa using mul_nonneg h.nonneg hw

theorem shortFraction_pos (h : CurveBounds γ P r η C) : 0 < shortFraction t s η := by
  have := h.eta_pos
  unfold shortFraction
  positivity

/-- The bounds on the short fraction of the weight of a leg. -/
theorem short_bounds (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (l : Fin s) :
    8 * ((t + s : ℕ) * (shortFraction t s η * S.weight γ P r c (Sum.inr l))) ≤
        S.weight γ P r c (Sum.inr l) ∧
      4 * ((t + s : ℕ) * (shortFraction t s η * S.weight γ P r c (Sum.inr l))) ≤ η ∧
      2 * (shortFraction t s η * S.weight γ P r c (Sum.inr l)) ≤
        S.weight γ P r c (Sum.inr l) := by
  have hw := (weight_pos hS h hinj (Sum.inr l)).le
  have hw1 := weight_leg_le (S := S) (c := c) h l
  have hη := h.eta_pos
  have hη' := h.eta_le
  have hπ := Real.pi_pos
  set W := S.weight γ P r c (Sum.inr l)
  set N : ℝ := ((t + s : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hd : 8 * ((N + 1) * (shortFraction t s η * W)) = η / (Real.pi + 1) * W := by
    have h1 : ((t + s + 1 : ℕ) : ℝ) = N + 1 := by simp [N]
    unfold shortFraction
    rw [h1]
    field_simp
  have h0 : 0 ≤ shortFraction t s η * W := mul_nonneg (shortFraction_pos h).le hw
  have he1 : η / (Real.pi + 1) * W ≤ W :=
    mul_le_of_le_one_left hw ((div_le_one (by positivity)).2 (by linarith))
  have he2 : η / (Real.pi + 1) * W ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) hη.le
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- A vertex moved by the vector of a leg hangs on a leg moved by it. -/
theorem linked_anchor_of_isShort (hS : S.Valid) {l : Fin s} {x : Fin t ⊕ Fin s}
    (h : S.Linked (S.IsShort γ P r η c l) (Sum.inr l) x) :
    S.Linked (S.IsShort γ P r η c l) (Sum.inr l) (Sum.inr (anchor hS x)) ∧
      S.Linked (fun z => z.isLeft = true ∧ S.IsShort γ P r η c l z)
        (Sum.inr (anchor hS x)) x := by
  induction h with
  | refl => rw [anchor_inr]; exact ⟨Linked.refl, Linked.refl⟩
  | @step x h0 hQ hl ih =>
    rcases x with v | m
    · rw [anchor_parent hS h0 rfl]
      exact ⟨ih.1, Linked.step h0 ⟨rfl, hQ⟩ ih.2⟩
    · rw [anchor_inr]
      exact ⟨Linked.step h0 hQ hl, Linked.refl⟩

/-- A leg moved by the vector of a leg has a parameter near that of this leg, hence a scale of at
least half its weight. -/
theorem moved_leg_bounds (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) {l m : Fin s}
    (hm : S.Linked (S.IsShort γ P r η c l) (Sum.inr l) (Sum.inr m)) :
    circleDist (c.1 m) (c.1 l) ≤
        (t + s : ℕ) * (shortFraction t s η * S.weight γ P r c (Sum.inr l)) ∧
      S.weight γ P r c (Sum.inr l) ≤ 2 * scaleAt P r (c.1 m) := by
  have hτ : 0 ≤ shortFraction t s η * S.weight γ P r c (Sum.inr l) :=
    mul_nonneg (shortFraction_pos h).le (weight_pos hS h hinj _).le
  have h1 : circleDist (c.1 m) (c.1 l) ≤
      (t + s : ℕ) * (shortFraction t s η * S.weight γ P r c (Sum.inr l)) :=
    by
    have h0 := Linked.circleDist_le (c := c) hS hτ hm rfl fun z _ hz hzr => by
      obtain ⟨m', rfl⟩ := Sum.isRight_iff.1 hzr
      simpa only [IsShort, param, Sum.elim_inr] using hz
    simpa only [param, Sum.elim_inr] using h0
  refine ⟨h1, ?_⟩
  have h2 := weight_leg_le_scaleAt (S := S) (γ := γ) (P := P) (r := r) (c := c) l
  have h3 := scaleAt_le_add_circleDist P r (c.1 l) (c.1 m)
  have h4 := (short_bounds hS h hinj l).1
  have h5 := weight_pos hS h hinj (Sum.inr l)
  rw [circleDist_comm] at h3
  linarith

/-- The vertices moved by a vector are within a multiple of its weight of its vertex. -/
theorem norm_position_sub_le_of_isMoved (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (hc : S.IsClosest γ c)
    {a : HalfEdge (Fin t) (Fin s)} {x : Fin t ⊕ Fin s} (hx : S.IsMoved γ P r η c a x) :
    ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c (Diagram.vertexOf a)‖ ≤
      ((t + s : ℕ) + C) * S.weight γ P r c (Diagram.vertexOf a) := by
  have hw := (weight_pos hS h hinj (Diagram.vertexOf a)).le
  rcases a with ⟨v, i⟩ | l
  · have h0 : S.index (Sum.inl v) ≠ 0 := fun h => by simpa using hS.root_leg _ h
    have he : Diagram.vertexOf (Sum.inl (v, i) : HalfEdge (Fin t) (Fin s)) = Sum.inl v := rfl
    rw [he, weight_inl] at hw ⊢
    have h1 := Linked.norm_sub_le (γ := γ) (c := c) (R := S.stepLength γ c (Sum.inl v)) hS hw hx
      fun z _ _ hvz _ => stepLength_anti hS hc h0 (Linked.index_le hS hvz)
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [h.nonneg]) hw)
  · obtain ⟨hl, hch⟩ := linked_anchor_of_isShort hS hx
    set W := S.weight γ P r c (Sum.inr l)
    set τ := shortFraction t s η * W
    have hτ : 0 ≤ τ := mul_nonneg (shortFraction_pos h).le hw
    obtain ⟨hb, -, hb2⟩ := short_bounds hS h hinj l
    have h1 := Linked.norm_sub_le (γ := γ) (c := c) hS hτ hch fun z _ hz _ _ => by
      obtain ⟨hzl, hzs⟩ := hz
      obtain ⟨z', rfl⟩ := Sum.isLeft_iff.1 hzl
      exact hzs
    have h2 := (h.norm_sub_le (c.1 (anchor hS x)) (c.1 l)).trans
      (mul_le_mul_of_nonneg_left (moved_leg_bounds hS h hinj hl).1 h.nonneg)
    have h3 := norm_sub_le_norm_sub_add_norm_sub (Diagram.knotPosition γ c x)
      (γ (c.1 (anchor hS x))) (γ (c.1 l))
    simp only [Diagram.vertexOf]
    change ‖Diagram.knotPosition γ c x - γ (c.1 (anchor hS x))‖ ≤ _ at h1
    have hN : (0 : ℝ) ≤ (t + s : ℕ) := Nat.cast_nonneg _
    have h5 : ((t + s : ℕ) : ℝ) * τ ≤ (t + s : ℕ) * W := mul_le_mul_of_nonneg_left (by linarith) hN
    have h6 : C * ((t + s : ℕ) * τ) ≤ C * W := mul_le_mul_of_nonneg_left (by linarith) h.nonneg
    change ‖Diagram.knotPosition γ c x - γ (c.1 l)‖ ≤ ((t + s : ℕ) + C) * W
    have h7 : C * ((t + s : ℕ) * τ) ≤ C * W := h6
    simp only [τ, W] at h1 h5 h7 ⊢
    linarith [add_mul ((t + s : ℕ) : ℝ) C (S.weight γ P r c (Sum.inr l))]

/-- The constant of the frame. -/
def frameConst (t s : ℕ) (η C : ℝ) : ℝ :=
  sepConst t s * (4 * C ^ 2 * (1 + 2 * (t + s : ℕ))) + C ^ 2 * sepConst t s / shortFraction t s η

/-- Where a vector moves one of two vertices alone its weight is bounded by their distance. -/
theorem weight_le_of_isMoved (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (hc : S.IsClosest γ c)
    {a : HalfEdge (Fin t) (Fin s)} {x y : Fin t ⊕ Fin s} (hx : S.IsMoved γ P r η c a x)
    (hy : ¬ S.IsMoved γ P r η c a y) :
    C * S.weight γ P r c (Diagram.vertexOf a) ≤ frameConst t s η C *
      ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖ := by
  set d := ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hC := h.one_le
  have hC0 := h.nonneg
  have hs1 := one_le_sepConst t s
  have hf := shortFraction_pos (t := t) (s := s) h
  have hN : (0 : ℝ) ≤ (t + s : ℕ) := Nat.cast_nonneg _
  have hA : C ^ 2 * (sepConst t s * d) ≤ frameConst t s η C * d := by
    unfold frameConst
    rw [add_mul]
    have : 0 ≤ C ^ 2 * sepConst t s / shortFraction t s η * d := by positivity
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C) (by positivity : 0 ≤ sepConst t s))
      (mul_nonneg hN hd), mul_nonneg (mul_nonneg (sq_nonneg C)
      (by positivity : 0 ≤ sepConst t s)) hd]
  rcases a with ⟨v, i⟩ | l
  · have h0 : S.index (Sum.inl v) ≠ 0 := fun h => by simpa using hS.root_leg _ h
    have h1 : S.weight γ P r c (Sum.inl v) ≤ sepConst t s * d :=
      step_le_of_separated hS hc h0 fun e => hy (e.1 hx)
    refine le_trans ?_ hA
    change C * S.weight γ P r c (Sum.inl v) ≤ _
    exact (mul_le_mul_of_nonneg_left h1 hC0).trans (mul_le_mul_of_nonneg_right (by nlinarith)
      (by positivity))
  · change C * S.weight γ P r c (Sum.inr l) ≤ _
    set W := S.weight γ P r c (Sum.inr l)
    by_cases hby : S.Below (Sum.inr l) y
    · obtain ⟨z, hz0, hzy, hpz, hzQ, hlz⟩ := exists_break hS hby hy
      have hzx : ¬ S.Below z x := fun hzx => by
        rcases (Linked.linked_between hS hx hzx hlz.le).eq_or with e | ⟨-, hQ, -⟩
        · exact hlz.ne' (congrArg S.index e)
        · exact hzQ hQ
      have h1 : S.stepLength γ c z ≤ sepConst t s * d :=
        step_le_of_separated hS hc hz0 fun e => hzx (e.2 hzy)
      have hτ : shortFraction t s η * W ≤ C * (sepConst t s * d) := by
        rcases z with z | m
        · exact (not_le.1 hzQ).le.trans (h1.trans (le_mul_of_one_le_left (by positivity) hC))
        · obtain ⟨m', hm'⟩ := Sum.isRight_iff.1 (hS.parent_leg _ hz0 rfl)
          rw [hm'] at hpz
          obtain ⟨-, hm2⟩ := moved_leg_bounds hS h hinj hpz
          have hb := (short_bounds hS h hinj l).2.2
          have hl := h.long (c.1 m) (c.1 m')
          have hzQ' := not_le.1 hzQ
          rw [hm', param, Sum.elim_inr] at hzQ'
          rw [stepLength, hm'] at h1
          have := h.scaleAt_pos (c.1 m)
          calc shortFraction t s η * W
              ≤ min (circleDist (c.1 m) (c.1 m'))
                  (scaleAt P r (c.1 m) + scaleAt P r (c.1 m')) :=
                le_min hzQ'.le (by linarith)
            _ ≤ _ := hl.trans (mul_le_mul_of_nonneg_left h1 hC0)
      calc C * W ≤ C ^ 2 * sepConst t s / shortFraction t s η * d := by
            rw [div_mul_eq_mul_div, le_div_iff₀ hf]
            calc C * W * shortFraction t s η = C * (shortFraction t s η * W) := by ring
              _ ≤ C * (C * (sepConst t s * d)) := mul_le_mul_of_nonneg_left hτ hC0
              _ = _ := by ring
        _ ≤ _ := by
            unfold frameConst
            rw [add_mul]
            exact le_add_of_nonneg_left (by positivity)
    · have h0 : S.index (Sum.inr l) ≠ 0 := fun h0 => hby (below_of_index_eq_zero hS h0 y)
      have h1 : S.stepLength γ c (Sum.inr l) ≤ sepConst t s * d :=
        step_le_of_separated hS hc h0 fun e => hby (e.1 (Linked.toBelow hx))
      refine le_trans ?_ hA
      calc C * W ≤ C * (C * (sepConst t s * d)) := mul_le_mul_of_nonneg_left
            ((weight_le_mul_stepLength hS h h0).trans (mul_le_mul_of_nonneg_left h1 hC0)) hC0
        _ = _ := by ring

/-- Two vertices that hang on different legs have these legs near. -/
theorem norm_anchor_sub_le (hS : S.Valid) (hc : S.IsClosest γ c) {x y : Fin t ⊕ Fin s}
    (hne : anchor hS x ≠ anchor hS y) :
    ‖γ (c.1 (anchor hS x)) - γ (c.1 (anchor hS y))‖ ≤
      sepConst t s * (1 + 2 * (t + s : ℕ)) *
        ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖ := by
  set X := Diagram.knotPosition γ c
  set d := ‖X x - X y‖
  have key : ∀ {x y : Fin t ⊕ Fin s}, anchor hS x ≠ anchor hS y →
      ‖X x - X (Sum.inr (anchor hS x))‖ ≤ (t + s : ℕ) * (sepConst t s * ‖X x - X y‖) := by
    intro x y hne
    exact Linked.norm_sub_le (γ := γ) (c := c) hS (R := sepConst t s * ‖X x - X y‖) (mul_nonneg
      (zero_le_one.trans (one_le_sepConst t s)) (norm_nonneg _)) (linked_anchor hS x)
      fun z hz0 hzl _ hzx => step_le_of_separated (x := x) (y := y) hS hc hz0 fun e => hne
        ((anchor_of_below hS hzl hzx).trans (anchor_of_below hS hzl (e.1 hzx)).symm)
  have hX : ∀ m, X (Sum.inr m) = γ (c.1 m) := fun _ => rfl
  have hx := key hne
  have hy := key hne.symm
  rw [hX] at hx hy
  rw [norm_sub_rev (X y) (X x)] at hy
  rw [norm_sub_rev] at hx
  have h1 := norm_sub_le_norm_sub_add_norm_sub (γ (c.1 (anchor hS x))) (X x)
    (γ (c.1 (anchor hS y)))
  have h2 := norm_sub_le_norm_sub_add_norm_sub (X x) (X y) (γ (c.1 (anchor hS y)))
  have hd : 0 ≤ d := norm_nonneg _
  nlinarith [one_le_sepConst t s]

/-- The vectors change the difference of two points by at most a multiple of it. -/
theorem norm_frameVel_sub_le (hS : S.Valid) (h : CurveBounds γ P r η C)
    (hinj : Function.Injective (Diagram.knotPosition γ c)) (hc : S.IsClosest γ c)
    (a : HalfEdge (Fin t) (Fin s)) (x y : Fin t ⊕ Fin s) :
    ‖S.frameVel hS γ P r η c a x - S.frameVel hS γ P r η c a y‖ ≤
      frameConst t s η C * ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖ := by
  classical
  set d := ‖Diagram.knotPosition γ c x - Diagram.knotPosition γ c y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hC0 := h.nonneg
  have hf := shortFraction_pos (t := t) (s := s) h
  have hs1 := one_le_sepConst t s
  have hA : sepConst t s * (4 * C ^ 2 * (1 + 2 * (t + s : ℕ))) * d ≤ frameConst t s η C * d := by
    refine mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ?_) hd
    positivity
  have hK : 0 ≤ frameConst t s η C * d := le_trans (by positivity) hA
  have hw := norm_frameVel_le hS h hinj a
  by_cases hx : S.IsMoved γ P r η c a x <;> by_cases hy : S.IsMoved γ P r η c a y
  · rcases a with ⟨v, i⟩ | l
    · simpa [frameVel, hx, hy] using hK
    · rcases eq_or_ne (anchor hS x) (anchor hS y) with e | hne
      · simpa [frameVel, hx, hy, e] using hK
      obtain ⟨hA1, -⟩ := linked_anchor_of_isShort hS hx
      obtain ⟨hB1, -⟩ := linked_anchor_of_isShort hS hy
      obtain ⟨hax, hsx⟩ := moved_leg_bounds hS h hinj hA1
      obtain ⟨hbx, -⟩ := moved_leg_bounds hS h hinj hB1
      obtain ⟨hb1, hb2, -⟩ := short_bounds hS h hinj l
      set W := S.weight γ P r c (Sum.inr l) with hW
      have hW0 : 0 < W := weight_pos hS h hinj _
      set u := c.1 (anchor hS x)
      set u' := c.1 (anchor hS y)
      have hdist : circleDist u' u ≤ circleDist u' (c.1 l) + circleDist u (c.1 l) := by
        rw [circleDist_comm u (c.1 l)]
        exact circleDist_triangle _ _ _
      have hsh := h.short u' u (by linarith [circleDist_nonneg u' u])
      have hlip := h.norm_deriv_sub_le (u := u') (v := u) (by linarith)
      rw [norm_sub_rev (γ u') (γ u)] at hsh
      have hg := norm_anchor_sub_le hS hc hne
      have hρ := h.scaleAt_pos u
      have hx' : S.frameVel hS γ P r η c (Sum.inr l) x -
          S.frameVel hS γ P r η c (Sum.inr l) y = W • (deriv γ u - deriv γ u') := by
        simp [frameVel, hx, hy, smul_sub, W, u, u', Diagram.vertexOf]
      rw [hx', norm_smul, Real.norm_of_nonneg hW0.le, norm_sub_rev]
      calc W * ‖deriv γ u' - deriv γ u‖
          ≤ W * (2 * C / scaleAt P r u * circleDist u' u) :=
            mul_le_mul_of_nonneg_left hlip hW0.le
        _ ≤ 2 * scaleAt P r u * (2 * C / scaleAt P r u * circleDist u' u) :=
            mul_le_mul_of_nonneg_right hsx
              (mul_nonneg (by positivity) (circleDist_nonneg _ _))
        _ = 4 * C * circleDist u' u := by field_simp; ring
        _ ≤ 4 * C * (C * (sepConst t s * (1 + 2 * (t + s : ℕ)) * d)) :=
            mul_le_mul_of_nonneg_left (hsh.trans (mul_le_mul_of_nonneg_left hg hC0))
              (by positivity)
        _ ≤ _ := le_trans (le_of_eq (by ring)) hA
  · have h1 := weight_le_of_isMoved hS h hinj hc hx hy
    have h2 : S.frameVel hS γ P r η c a y = 0 := by simp [frameVel, hy]
    rw [h2, sub_zero]
    exact (hw x).trans h1
  · have h1 := weight_le_of_isMoved hS h hinj hc hy hx
    have h2 : S.frameVel hS γ P r η c a x = 0 := by simp [frameVel, hx]
    rw [h2, zero_sub, norm_neg]
    rw [norm_sub_rev] at h1
    exact (hw y).trans h1
  · simpa [frameVel, hx, hy] using hK

end Jacobi.Universality.Tree
