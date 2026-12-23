/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Rays
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Gluing.Link
import Canon.Lemmas.Tangle.CupClosureDiagram
import Canon.Lemmas.Tangle.Ext

/-!
# Closing a tangle by the mirror image of another one

Let `T₀` and `T` be tangles in boxes of one height, with the same end points, that run on along the
half-lines outside their boxes.  The mirror image of `T₀` outside the box, run backwards, closes `T`
to a link.

## Main definitions

* `FurtherTheorems.TangleCobordism.EndsAgree`: the two tangles have the same end points.
* `FurtherTheorems.TangleCobordism.closePiece`: the pieces of the link, the components of `T` and those
  of the mirror image of `T₀`.
* `FurtherTheorems.TangleCobordism.isWeave_closePiece`: they continue one another to closed curves.
* `FurtherTheorems.TangleCobordism.closeLink`: the link.
-/

open Set
open scoped ContDiff Topology Manifold

namespace FurtherTheorems.TangleCobordism

open TangleB (proj toDiagramSpace toDiagramSpaceL toDiagramSpace_injective)

/-- Pieces that continue one another still do so after an injective linear map. -/
theorem IsWeave.map {J V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {σ : Equiv.Perm J} {c : J → ℝ → V} (h : IsWeave σ c) (A : V →L[ℝ] W)
    (hA : Function.Injective A) : IsWeave σ fun j s => A (c j s) where
  contDiff j := A.contDiff.comp (h.contDiff j)
  next j := (h.next j).mono fun _ hs => congrArg A hs
  deriv_ne_zero j s hs he := by
    have h1 := A.hasFDerivAt.comp_hasDerivAt s
      ((h.contDiff j).differentiable (by simp)).differentiableAt.hasDerivAt
    exact h.deriv_ne_zero j s hs (hA ((h1.deriv.symm.trans he).trans (map_zero A).symm))
  injective j j' s hs s' hs' he := h.injective j j' s hs s' hs' (hA he)

/-- The parameter of the arcs of the first tangle on the pieces of its mirror image, which are run
backwards: from `4` to `-3`, with speed `3` at the ends and in the middle. -/
noncomputable def backPar (u : ℝ) : ℝ :=
  2 - 3 * u - 2 * Real.smoothTransition (12 * u - 9) + 2 * Real.smoothTransition (3 - 12 * u)

theorem contDiff_backPar : ContDiff ℝ ∞ backPar :=
  ((contDiff_const.sub (contDiff_const.mul contDiff_id)).sub (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (by fun_prop)))).add (contDiff_const.mul
      (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem backPar_of_le {u : ℝ} (h : u ≤ 1 / 6) : backPar u = 4 - 3 * u := by
  rw [backPar, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem backPar_of_ge {u : ℝ} (h : 5 / 6 ≤ u) : backPar u = -(3 * u) := by
  rw [backPar, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem backPar_of_mem_Icc {u : ℝ} (h : u ∈ Icc (1 / 4 : ℝ) (3 / 4)) : backPar u = 2 - 3 * u := by
  rw [backPar, Real.smoothTransition.zero_of_nonpos (by linarith [h.2]),
    Real.smoothTransition.zero_of_nonpos (by linarith [h.1])]
  ring

theorem strictAnti_backPar : StrictAnti backPar := by
  intro u v h
  have h1 := Real.smoothTransition.monotone (show 12 * u - 9 ≤ 12 * v - 9 by linarith)
  have h2 := Real.smoothTransition.monotone (show 3 - 12 * v ≤ 3 - 12 * u by linarith)
  rw [backPar, backPar]
  linarith

theorem backPar_mem {u : ℝ} (h : u ∈ Ico (0 : ℝ) 1) : backPar u ∈ Ioc (-3 : ℝ) 4 := by
  have h0 : backPar 0 = 4 := by rw [backPar_of_le (by norm_num)]; norm_num
  have h1 : backPar 1 = -3 := by rw [backPar_of_ge (by norm_num)]; norm_num
  exact ⟨h1 ▸ strictAnti_backPar h.2, h0 ▸ strictAnti_backPar.antitone h.1⟩

/-- The pieces are run with a speed that vanishes nowhere. -/
theorem deriv_backPar_neg (u : ℝ) : deriv backPar u < 0 := by
  have hs (x : ℝ) : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)).differentiableAt.hasDerivAt
  have h0 (x : ℝ) : 0 ≤ deriv Real.smoothTransition x :=
    Real.smoothTransition.monotone.deriv_nonneg
  have h1 : HasDerivAt (fun u : ℝ => 12 * u - 9) 12 u := by
    simpa using ((hasDerivAt_id u).const_mul 12).sub_const 9
  have h2 : HasDerivAt (fun u : ℝ => 3 - 12 * u) (-12) u := by
    simpa using ((hasDerivAt_id u).const_mul 12).const_sub 3
  have h3 : HasDerivAt (fun u : ℝ => 2 - 3 * u) (-3) u := by
    simpa using ((hasDerivAt_id u).const_mul 3).const_sub 2
  have h4 := (h3.sub (((hs _).comp u h1).const_mul 2)).add (((hs _).comp u h2).const_mul 2)
  have h5 : deriv backPar u = _ := h4.deriv
  rw [h5]
  linarith [h0 (12 * u - 9), h0 (3 - 12 * u)]

variable {k l k₀ l₀ : ℕ}

/-- The pieces in the coordinates of the box: the components of `T`, an arc with its half-lines up
to the distance `1` from the box, and the components of the mirror image of `T₀`, run backwards. -/
noncomputable def boxPiece (T₀ : TangleB k₀ l₀) (T : TangleB k l) :
    (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀) → ℝ → ℝ × ℝ × ℝ
  | Sum.inl (Sum.inl i), u => T.arc i (3 * u - 1)
  | Sum.inl (Sum.inr j), u => T.circle j u
  | Sum.inr (Sum.inl i), u => outerSpace T₀.height (T₀.arc i (backPar u))
  | Sum.inr (Sum.inr j), u => outerSpace T₀.height (T₀.circle j (-u))

/-- The arc of `T` with the number `i` starts where the arc of `T₀` with the number `a i` does, and
ends where the arc with the number `b i` does. -/
structure EndsAgree (T₀ : TangleB k₀ l₀) (T : TangleB k l) (a b : Fin k ≃ Fin k₀) : Prop where
  height : T.height = T₀.height
  start : ∀ i, T.arc i 0 = T₀.arc (a i) 0
  stop : ∀ i, T.arc i 1 = T₀.arc (b i) 1

/-- After an arc of `T` comes the mirror image of the arc of `T₀` that ends there, and after this
one the arc of `T` that starts at its other end. -/
def closePerm (l l₀ : ℕ) (a b : Fin k ≃ Fin k₀) :
    Equiv.Perm ((Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl (b i))
    | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl (a.symm i))
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  invFun
    | Sum.inl (Sum.inl i) => Sum.inr (Sum.inl (a i))
    | Sum.inl (Sum.inr j) => Sum.inl (Sum.inr j)
    | Sum.inr (Sum.inl i) => Sum.inl (Sum.inl (b.symm i))
    | Sum.inr (Sum.inr j) => Sum.inr (Sum.inr j)
  left_inv := by rintro ((i | j) | (i | j)) <;> simp
  right_inv := by rintro ((i | j) | (i | j)) <;> simp

variable {T₀ : TangleB k₀ l₀} {T : TangleB k l} {a b : Fin k ≃ Fin k₀}

theorem contDiff_boxPiece (T₀ : TangleB k₀ l₀) (T : TangleB k l)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) : ContDiff ℝ ∞ (boxPiece T₀ T x) := by
  rcases x with (i | j) | (i | j)
  · exact (T.arc_contDiff i).comp (by fun_prop)
  · exact T.circle_contDiff j
  · exact (contDiff_outerSpace _).comp ((T₀.arc_contDiff i).comp contDiff_backPar)
  · exact (contDiff_outerSpace _).comp ((T₀.circle_contDiff j).comp contDiff_neg)

/-- The pieces continue one another. -/
theorem boxPiece_one_add (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) {s : ℝ} (hs : s ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    boxPiece T₀ T x (1 + s) = boxPiece T₀ T (closePerm l l₀ a b x) s := by
  rcases x with (i | j) | (i | j)
  · show T.arc i (3 * (1 + s) - 1) = outerSpace T₀.height (T₀.arc (b i) (backPar s))
    rw [backPar_of_le hs.2.le, show 4 - 3 * s = 1 + (3 - 3 * s) by ring,
      h₀.stop _ _ (by linarith [hs.2]), outerSpace_rayPoint T₀.height_pos (height_arc_one T₀ _)
        (by linarith [hs.2]), ← he.stop, ← h.stop _ _ (by linarith [hs.1])]
    congr 1
    ring
  · show T.circle j (1 + s) = T.circle j s
    rw [add_comm, T.circle_periodic j s]
  · show outerSpace T₀.height (T₀.arc i (backPar (1 + s))) = T.arc (a.symm i) (3 * s - 1)
    rw [backPar_of_ge (by linarith [hs.1]), h₀.start _ _ (by linarith [hs.1]),
      outerSpace_rayPoint T₀.height_pos (height_arc_zero T₀ _) (by linarith [hs.1]),
      show T₀.arc i 0 = T.arc (a.symm i) 0 by rw [he.start, Equiv.apply_symm_apply],
      ← h.start _ _ (by linarith [hs.2])]
    congr 1
    ring
  · show outerSpace T₀.height (T₀.circle j (-(1 + s))) = outerSpace T₀.height (T₀.circle j (-s))
    rw [← T₀.circle_periodic j (-(1 + s))]
    congr 2
    ring

/-- The parameter on the components of `T` of the points of its pieces. -/
def innerPar : Fin k ⊕ Fin l → ℝ → ℝ
  | Sum.inl _, u => 3 * u - 1
  | Sum.inr _, u => u

theorem boxPiece_inl (T₀ : TangleB k₀ l₀) (T : TangleB k l) (x : Fin k ⊕ Fin l) (u : ℝ) :
    boxPiece T₀ T (Sum.inl x) u = T.curve x (innerPar x u) := by
  rcases x with i | j <;> rfl

/-- The parameters of the pieces are run with a speed that vanishes nowhere. -/
theorem deriv_innerPar_pos (x : Fin k ⊕ Fin l) (u : ℝ) : 0 < deriv (innerPar x) u := by
  rcases x with i | j
  · have h1 : HasDerivAt (fun u : ℝ => 3 * u - 1) 3 u := by
      simpa using ((hasDerivAt_id u).const_mul 3).sub_const 1
    exact h1.deriv.symm ▸ three_pos
  · exact (deriv_id u).symm ▸ one_pos

/-- The parameter on the components of `T₀` of the points of the pieces of its mirror image. -/
noncomputable def curvePar : Fin k₀ ⊕ Fin l₀ → ℝ → ℝ
  | Sum.inl _, u => backPar u
  | Sum.inr _, u => -u

theorem boxPiece_inr (T₀ : TangleB k₀ l₀) (T : TangleB k l) (x : Fin k₀ ⊕ Fin l₀) (u : ℝ) :
    boxPiece T₀ T (Sum.inr x) u = outerSpace T₀.height (T₀.curve x (curvePar x u)) := by
  rcases x with i | j <;> rfl

/-- The mirror images are run backwards. -/
theorem deriv_curvePar_neg (x : Fin k₀ ⊕ Fin l₀) (u : ℝ) : deriv (curvePar x) u < 0 := by
  rcases x with i | j
  · exact deriv_backPar_neg u
  · show deriv (fun u : ℝ => -u) u < 0
    simp

/-- The points of the tangle `T₀` that are moved outside the box are at most by `3` below or above
the box. -/
theorem curve_mem_strip (h₀ : HasRays T₀) (x : Fin k₀ ⊕ Fin l₀) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < (T₀.curve x (curvePar x u)).1 ∧ -3 ≤ (T₀.curve x (curvePar x u)).2.2 ∧
      (T₀.curve x (curvePar x u)).2.2 ≤ T₀.height + 3 := by
  rcases x with i | j
  · have h1 := backPar_mem hu
    exact h₀.arc_mem_strip i (s := backPar u) (by norm_num) h1.1.le (by linarith [h1.2])
  · obtain ⟨h1, -, -, -, h2, h3⟩ := T₀.circle_mem_openBox j (-u)
    exact ⟨h1, (by norm_num : (-3 : ℝ) ≤ 0).trans h2.le, h3.le.trans (by linarith)⟩

theorem curve_mem_outerStrip (h₀ : HasRays T₀) (x : Fin k₀ ⊕ Fin l₀) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) : proj (T₀.curve x (curvePar x u)) ∈ outerStrip T₀.height := by
  obtain ⟨h1, h2, h3⟩ := curve_mem_strip h₀ x hu
  exact ⟨h1, (by norm_num : (-4 : ℝ) ≤ -3).trans h2, h3.trans (by linarith)⟩

/-- The pieces of the mirror image avoid the box and its surroundings, except for their starting
points. -/
theorem boxPiece_inr_notMem (h₀ : HasRays T₀) (x : Fin k₀ ⊕ Fin l₀) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (h0 : (∃ j, x = Sum.inr j) ∨ 0 < u)
    (hx : 0 ≤ (boxPiece T₀ T (Sum.inr x) u).1) :
    (boxPiece T₀ T (Sum.inr x) u).2.2 < -1 ∨
      T₀.height + 1 < (boxPiece T₀ T (Sum.inr x) u).2.2 := by
  rw [boxPiece_inr] at hx ⊢
  have h1 : 0 < (T₀.curve x (curvePar x u)).1 ∧ -3 < (T₀.curve x (curvePar x u)).2.2 ∧
      (T₀.curve x (curvePar x u)).2.2 < T₀.height + 3 := by
    rcases x with i | j
    · have h0 : 0 < u := h0.resolve_left (by simp)
      have h1 := (backPar_mem hu).1
      have h2 : backPar u < 4 := by
        have := strictAnti_backPar h0
        rwa [backPar_of_le (u := 0) (by norm_num), mul_zero, sub_zero] at this
      obtain ⟨D, hD, h3⟩ := exists_between (show max 0 (max (-backPar u) (backPar u - 1)) < 3 from
        max_lt (by norm_num) (max_lt (by linarith) (by linarith)))
      obtain ⟨h4, h5⟩ := max_lt_iff.1 hD
      obtain ⟨h5, h6⟩ := max_lt_iff.1 h5
      obtain ⟨h7, h8, h9⟩ := h₀.arc_mem_strip i h4.le (show -D ≤ backPar u by linarith)
        (by linarith)
      exact ⟨h7, lt_of_lt_of_le (by linarith) h8, lt_of_le_of_lt h9 (by linarith)⟩
    · obtain ⟨h1, -, -, -, h2, h3⟩ := T₀.circle_mem_openBox j (-u)
      exact ⟨h1, (by norm_num : (-3 : ℝ) < 0).trans h2, h3.trans (by linarith)⟩
  exact outer_notMem_box (p := proj (T₀.curve x (curvePar x u))) T₀.height_pos h1.1 h1.2.1 h1.2.2
    hx

/-- The velocity of a curve that is run with another speed. -/
theorem deriv_comp_par {c : ℝ → ℝ × ℝ × ℝ} {f : ℝ → ℝ} {s : ℝ} (hc : deriv c (f s) ≠ 0)
    (hf : deriv f s ≠ 0) : deriv (fun s => c (f s)) s = deriv f s • deriv c (f s) :=
  ((differentiableAt_of_deriv_ne_zero hc).hasDerivAt.scomp s
    (differentiableAt_of_deriv_ne_zero hf).hasDerivAt).deriv

/-- The components of a tangle have a velocity on their half-lines too. -/
theorem HasRays.deriv_curve_ne_zero (h : HasRays T) (x : Fin k ⊕ Fin l) (s : ℝ) :
    deriv (T.curve x) s ≠ 0 := by
  rcases x with i | j
  · exact h.deriv_ne_zero i s
  · exact T.circle_deriv_ne_zero j s

/-- The velocity of a piece of `T`. -/
theorem deriv_boxPiece_inl (T₀ : TangleB k₀ l₀) (h : HasRays T) (x : Fin k ⊕ Fin l) (s : ℝ) :
    deriv (boxPiece T₀ T (Sum.inl x)) s =
      deriv (innerPar x) s • deriv (T.curve x) (innerPar x s) := by
  rw [show boxPiece T₀ T (Sum.inl x) = fun u => T.curve x (innerPar x u) from
    funext fun u => boxPiece_inl T₀ T x u]
  exact deriv_comp_par (h.deriv_curve_ne_zero x _) (deriv_innerPar_pos x s).ne'

/-- The projected velocity of a piece of the mirror image. -/
theorem proj_deriv_boxPiece_inr (h₀ : HasRays T₀) (T : TangleB k l) (x : Fin k₀ ⊕ Fin l₀) (s : ℝ) :
    proj (deriv (boxPiece T₀ T (Sum.inr x)) s) = deriv (curvePar x) s •
      fderiv ℝ (outer T₀.height) (proj (T₀.curve x (curvePar x s)))
        (proj (deriv (T₀.curve x) (curvePar x s))) := by
  have h1 := deriv_comp_par (h₀.deriv_curve_ne_zero x _) (deriv_curvePar_neg x s).ne
  have h2 : deriv (fun s => T₀.curve x (curvePar x s)) s ≠ 0 :=
    h1.symm ▸ smul_ne_zero (deriv_curvePar_neg x s).ne (h₀.deriv_curve_ne_zero x _)
  rw [show boxPiece T₀ T (Sum.inr x) = fun u => outerSpace T₀.height (T₀.curve x (curvePar x u))
    from funext fun u => boxPiece_inr T₀ T x u,
    (deriv_outerSpace_comp (differentiableAt_of_deriv_ne_zero h2)).1, h1, ← map_smul]
  rfl

theorem deriv_boxPiece_ne_zero (h₀ : HasRays T₀) (h : HasRays T)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    deriv (boxPiece T₀ T x) s ≠ 0 := by
  rcases x with x | x
  · rw [deriv_boxPiece_inl T₀ h]
    exact smul_ne_zero (deriv_innerPar_pos x s).ne' (h.deriv_curve_ne_zero x _)
  · rw [show boxPiece T₀ T (Sum.inr x) = fun u => outerSpace T₀.height
      (T₀.curve x (curvePar x u)) from funext fun u => boxPiece_inr T₀ T x u]
    refine deriv_outerSpace_comp_ne_zero T₀.height_pos (c := fun u => T₀.curve x (curvePar x u))
      (curve_mem_strip h₀ x hs).1 ?_
    rw [deriv_comp_par (h₀.deriv_curve_ne_zero x _) (deriv_curvePar_neg x s).ne]
    exact smul_ne_zero (deriv_curvePar_neg x s).ne (h₀.deriv_curve_ne_zero x _)

/-- The pieces of `T` lie in the box, up to the distance `1`. -/
theorem boxPiece_inl_mem (h : HasRays T) (x : Fin k ⊕ Fin l) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    0 < (boxPiece T₀ T (Sum.inl x) u).1 ∧ -1 ≤ (boxPiece T₀ T (Sum.inl x) u).2.2 ∧
      (boxPiece T₀ T (Sum.inl x) u).2.2 ≤ T.height + 1 := by
  rcases x with i | j
  · exact h.arc_mem_strip i zero_le_one (by linarith [hu.1]) (by linarith [hu.2])
  · obtain ⟨h1, -, -, -, h2, h3⟩ := T.circle_mem_openBox j u
    exact ⟨h1, (by norm_num : (-1 : ℝ) ≤ 0).trans h2.le, h3.le.trans (by linarith)⟩

/-- The projections of the pieces of `T` do not meet those of the pieces of the mirror image. -/
theorem proj_boxPiece_inl_ne_inr (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (x : Fin k ⊕ Fin l) (y : Fin k₀ ⊕ Fin l₀) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) :
    proj (boxPiece T₀ T (Sum.inl x) u) ≠ proj (boxPiece T₀ T (Sum.inr y) v) := by
  intro e
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  simp only [proj] at e1 e2
  obtain ⟨h1, h2, h3⟩ := boxPiece_inl_mem (T₀ := T₀) h x hu
  by_cases h4 : (∃ j, y = Sum.inr j) ∨ 0 < v
  · rw [e1] at h1
    rw [e2] at h2 h3
    rw [he.height] at h3
    rcases boxPiece_inr_notMem (T := T) h₀ y hv h4 h1.le with h5 | h5 <;> linarith
  · obtain ⟨h5, h6⟩ := not_or.1 h4
    obtain rfl : v = 0 := le_antisymm (not_lt.1 h6) hv.1
    rcases y with i | j
    · -- the starting point of the mirror image of an arc is the end of an arc of `T`
      have h7 := boxPiece_one_add h₀ h he (Sum.inl (Sum.inl (b.symm i))) (s := 0)
        ⟨by norm_num, by norm_num⟩
      have h8 : closePerm l l₀ a b (Sum.inl (Sum.inl (b.symm i))) = Sum.inr (Sum.inl i) := by
        simp [closePerm]
      have h9 : boxPiece T₀ T (Sum.inl (Sum.inl (b.symm i))) (1 + 0) = T.arc (b.symm i) 2 :=
        congrArg (T.arc (b.symm i)) (by norm_num)
      rw [h8, h9] at h7
      rw [← h7] at e
      have h10 : (2 : ℝ) ∉ Icc (0 : ℝ) 1 := fun h => absurd h.2 (by norm_num)
      rcases x with i' | j'
      · have h11 := (h.arc_injective (h.eq_of_proj_eq h10 (Sum.inl i') (3 * u - 1) e.symm)).2
        linarith [hu.2]
      · exact h.arc_ne_circle _ _ _ _ (h.eq_of_proj_eq h10 (Sum.inr j') u e.symm)
    · exact h5 ⟨j, rfl⟩

/-- The pieces do not meet and have no double points. -/
theorem boxPiece_injective (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b)
    (x y : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (hv : v ∈ Ico (0 : ℝ) 1) (e : boxPiece T₀ T x u = boxPiece T₀ T y v) : x = y ∧ u = v := by
  rcases x with x | x <;> rcases y with y | y
  · rcases x with i | j <;> rcases y with i' | j'
    · obtain ⟨rfl, h1⟩ := h.arc_injective e
      exact ⟨rfl, by linarith⟩
    · exact absurd e (h.arc_ne_circle _ _ _ _)
    · exact absurd e.symm (h.arc_ne_circle _ _ _ _)
    · obtain ⟨rfl, h1⟩ := T.circle_injective j j' u hu v hv e
      exact ⟨rfl, h1⟩
  · exact absurd (congrArg proj e) (proj_boxPiece_inl_ne_inr h₀ h he x y hu hv)
  · exact absurd (congrArg proj e.symm) (proj_boxPiece_inl_ne_inr h₀ h he y x hv hu)
  · rw [boxPiece_inr, boxPiece_inr] at e
    have e' := eq_of_outerSpace_eq T₀.height_pos (curve_mem_outerStrip h₀ x hu)
      (curve_mem_outerStrip h₀ y hv) e
    rcases x with i | j <;> rcases y with i' | j'
    · obtain ⟨rfl, h1⟩ := h₀.arc_injective e'
      exact ⟨rfl, strictAnti_backPar.injective h1⟩
    · exact absurd e' (h₀.arc_ne_circle _ _ _ _)
    · exact absurd e'.symm (h₀.arc_ne_circle _ _ _ _)
    · obtain ⟨rfl, n, hn⟩ := T₀.circle_eq_imp e'
      refine ⟨rfl, ?_⟩
      have h1 : |(n : ℝ)| < 1 := by
        rw [← hn, abs_lt]
        show -1 < -u - -v ∧ -u - -v < 1
        constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
      have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      have h3 : -u - -v = n := hn
      rw [h2, Int.cast_zero] at h3
      linarith

/-- Every point of `T` is a point of its pieces. -/
theorem exists_boxPiece_inl (T₀ : TangleB k₀ l₀) {p : ℝ × ℝ × ℝ} (hp : p ∈ T.carrier) :
    ∃ x, ∃ u ∈ Ico (0 : ℝ) 1, boxPiece T₀ T (Sum.inl x) u = p := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    refine ⟨Sum.inl i, (t + 1) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    exact congrArg (T.arc i) (by ring)
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    refine ⟨Sum.inr j, Int.fract t, ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, ?_⟩
    have h1 := (T.circle_periodic j).sub_int_mul_eq (x := t) ⌊t⌋
    rwa [mul_one] at h1

/-- Every point of `T₀` is seen on the pieces of its mirror image. -/
theorem exists_curve_curvePar_eq {p : ℝ × ℝ × ℝ} (hp : p ∈ T₀.carrier) :
    ∃ x, ∃ u ∈ Ico (0 : ℝ) 1, T₀.curve x (curvePar x u) = p := by
  rcases hp with hp | hp
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hp
    refine ⟨Sum.inl i, (2 - t) / 3, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    refine congrArg (T₀.arc i) ((backPar_of_mem_Icc ⟨?_, ?_⟩).trans (by ring)) <;>
      linarith [ht.1, ht.2]
  · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp
    refine ⟨Sum.inr j, Int.fract (-t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    have h1 := (T₀.circle_periodic j).int_mul ⌊-t⌋ t
    rw [mul_one] at h1
    rw [← h1]
    refine congrArg (T₀.circle j) ?_
    show -Int.fract (-t) = t + ⌊-t⌋
    rw [Int.fract]
    ring

/-- The components of `T` and those of the mirror image of `T₀` form closed curves. -/
theorem isWeave_boxPiece (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b) :
    IsWeave (closePerm l l₀ a b) (boxPiece T₀ T) where
  contDiff := contDiff_boxPiece T₀ T
  next x := by
    filter_upwards [Ioo_mem_nhds (show (-1 / 6 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 / 6 by norm_num)] with s hs
    exact boxPiece_one_add h₀ h he x hs
  deriv_ne_zero x _ hs := deriv_boxPiece_ne_zero h₀ h x hs
  injective x y _ hu _ hv := boxPiece_injective h₀ h he x y hu hv

/-- The pieces of the link in Euclidean space, where the plane of the diagram is horizontal. -/
noncomputable def closePiece (T₀ : TangleB k₀ l₀) (T : TangleB k l)
    (x : (Fin k ⊕ Fin l) ⊕ (Fin k₀ ⊕ Fin l₀)) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toDiagramSpace (boxPiece T₀ T x u)

theorem isWeave_closePiece (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b) :
    IsWeave (closePerm l l₀ a b) (closePiece T₀ T) :=
  (isWeave_boxPiece h₀ h he).map toDiagramSpaceL toDiagramSpace_injective

/-- The tangle `T`, closed to a link by the mirror image of the tangle `T₀` outside the box. -/
noncomputable def closeLink (h₀ : HasRays T₀) (h : HasRays T) (he : EndsAgree T₀ T a b) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (numCyc (closePerm l l₀ a b)) :=
  glueLink (isWeave_closePiece h₀ h he)

end FurtherTheorems.TangleCobordism
