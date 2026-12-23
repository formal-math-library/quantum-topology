/-
Knots cut by a pair of sides: closing circles, closures, and curves that follow a cut knot.
-/
import Canon.Lemmas.Knot.PrimeGenus
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.SumPrinciple.FlatGerm
import Canon.Lemmas.Knot.SumPrinciple.Glue

/-!
# Knots cut by two sides

Let `A` and `B` be disjoint sets of `ℝ³`, thought of as the two sides of a surface.  A knot `j`
is *cut* by `A`, `B` with *closing circle* `w` (`Knot.IsCutBy A B j w`) when `j` lies in `A` at
the parameters with `cos t < 0`, in `B` at those with `cos t > 0`, in neither at those with
`cos t = 0`, and `w` is a second closed curve with the same two properties that agrees with `j`
near the parameters with `cos t = 0`.  The two halves of `j` are then closed by the halves of
`w`: the *left closure* follows `j` where `cos t ≤ 0` and `w` elsewhere, the *right closure*
follows `w` where `cos t ≤ 0` and `j` elsewhere.

A closed curve `w` is a *sum circle* for `A`, `B` (`Knot.IsSumCircle A B w`) when the sum
principle holds along it: every knot cut by `A`, `B` with closing circle `w` is a connected sum
of its two closures.  This file contains what follows from it by algebra:

* a knot that *follows* a cut knot on one side (`Knot.FollowsLeft`, `Knot.FollowsRight`) is cut
  by the same sides with the same closing circle, and has the same closure on that side;
* a closure of a cut knot, in another parametrisation, follows every knot that the knot itself
  follows, as soon as the room that was closed off lies on the far side
  (`Knot.FollowsLeft.comp_rightClosure`, `Knot.FollowsRight.comp_rightClosure`, and the variants
  for left closures).
-/

open scoped Manifold ContDiff Topology

namespace Knot

variable {A B A' B' : Set (EuclideanSpace ℝ (Fin 3))}
  {j w g j' w' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-! ### Changes of parameter -/

/-- A *change of parameter* of the circle: a smooth map `θ : ℝ → ℝ` with positive derivative
that commutes with the shift by `2π`. -/
structure IsParamChange (θ : ℝ → ℝ) : Prop where
  /-- The map is smooth. -/
  contDiff : ContDiff ℝ ∞ θ
  /-- The derivative is positive. -/
  deriv_pos : ∀ t, 0 < deriv θ t
  /-- The map commutes with the shift by the period. -/
  map_add : ∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi

/-- A change of parameter is continuous. -/
theorem IsParamChange.continuous {θ : ℝ → ℝ} (h : IsParamChange θ) : Continuous θ :=
  h.contDiff.continuous

/-- The composite of two changes of parameter is a change of parameter. -/
theorem IsParamChange.comp {θ θ' : ℝ → ℝ} (h : IsParamChange θ) (h' : IsParamChange θ') :
    IsParamChange fun t => θ (θ' t) := by
  refine ⟨h.contDiff.comp h'.contDiff, fun t => ?_, fun t => ?_⟩
  · have hd : HasDerivAt (fun t => θ (θ' t)) (deriv θ (θ' t) * deriv θ' t) t :=
      ((h.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp t
        ((h'.contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [hd.deriv]
    exact mul_pos (h.deriv_pos _) (h'.deriv_pos _)
  · simp only [h'.map_add, h.map_add]

/-- A knot in a new parameter: the knot `L` precomposed with a change of parameter is a knot,
isotopic to `L`. -/
theorem IsParamChange.exists_link {θ : ℝ → ℝ} (h : IsParamChange θ)
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, L' 0 t = L 0 (θ t)) ∧ L.IsotopicB L' :=
  ⟨L.reparam (fun _ => θ) (fun _ => h.contDiff) (fun _ => h.deriv_pos) (fun _ => h.map_add),
    fun _ => rfl,
    L.isotopic_reparam (fun _ => θ) (fun _ => h.contDiff) (fun _ => h.deriv_pos)
      (fun _ => h.map_add)⟩

/-- Two knots of which the second is the first in a new parameter are isotopic. -/
theorem IsParamChange.isotopic {θ : ℝ → ℝ} (h : IsParamChange θ)
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hL : ∀ t, L' 0 t = L 0 (θ t)) :
    L.IsotopicB L' :=
  Link.isotopic_of_reparam (fun _ => θ) (fun _ => h.contDiff) (fun _ => h.deriv_pos)
    (fun _ => h.map_add) fun i t => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hL t

/-! ### Cut knots -/

/-- The closed curve `j` is *cut* by the sets `A`, `B` with *closing circle* `w`: `j` and `w` lie
in `A` at the parameters with `cos t < 0` and in `B` at those with `cos t > 0`, they agree near
the parameters with `cos t = 0`, and there `j` is neither in `A` nor in `B`. -/
structure IsCutBy (A B : Set (EuclideanSpace ℝ (Fin 3)))
    (j w : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  /-- The curve and the closing circle agree near the crossing parameters. -/
  eventuallyEq : ∀ t, Real.cos t = 0 → j =ᶠ[𝓝 t] w
  /-- The curve lies in `A` on the left half of the parameter circle. -/
  mem_left : ∀ t, Real.cos t < 0 → j t ∈ A
  /-- The curve lies in `B` on the right half of the parameter circle. -/
  mem_right : ∀ t, 0 < Real.cos t → j t ∈ B
  /-- At the crossing parameters the curve is not in `A`. -/
  notMem_left : ∀ t, Real.cos t = 0 → j t ∉ A
  /-- At the crossing parameters the curve is not in `B`. -/
  notMem_right : ∀ t, Real.cos t = 0 → j t ∉ B
  /-- The closing circle lies in `A` on the left half of the parameter circle. -/
  circle_mem_left : ∀ t, Real.cos t < 0 → w t ∈ A
  /-- The closing circle lies in `B` on the right half of the parameter circle. -/
  circle_mem_right : ∀ t, 0 < Real.cos t → w t ∈ B

/-- At a crossing parameter a cut curve and its closing circle take the same value. -/
theorem IsCutBy.eq_of_cos_eq_zero (h : IsCutBy A B j w) {t : ℝ} (ht : Real.cos t = 0) :
    j t = w t :=
  (h.eventuallyEq t ht).eq_of_nhds

/-- A point of a cut curve that lies in `B` has a parameter in the right half. -/
theorem IsCutBy.cos_pos_of_mem_right (h : IsCutBy A B j w) (hAB : Disjoint A B) {t : ℝ}
    (ht : j t ∈ B) : 0 < Real.cos t := by
  rcases lt_trichotomy (Real.cos t) 0 with h0 | h0 | h0
  · exact absurd ht (Set.disjoint_left.1 hAB (h.mem_left t h0))
  · exact absurd ht (h.notMem_right t h0)
  · exact h0

/-- A point of a cut curve that lies in `A` has a parameter in the left half. -/
theorem IsCutBy.cos_neg_of_mem_left (h : IsCutBy A B j w) (hAB : Disjoint A B) {t : ℝ}
    (ht : j t ∈ A) : Real.cos t < 0 := by
  rcases lt_trichotomy (Real.cos t) 0 with h0 | h0 | h0
  · exact h0
  · exact absurd ht (h.notMem_left t h0)
  · exact absurd ht (Set.disjoint_right.1 hAB (h.mem_right t h0))

/-- A point of a cut curve that is not in `B` has a parameter in the closed left half. -/
theorem IsCutBy.cos_nonpos_of_notMem_right (h : IsCutBy A B j w) {t : ℝ} (ht : j t ∉ B) :
    Real.cos t ≤ 0 :=
  not_lt.1 fun h0 => ht (h.mem_right t h0)

/-- The closing circle of a cut curve is cut by the same sets, with the curve as closing
circle. -/
theorem IsCutBy.symm (h : IsCutBy A B j w) : IsCutBy A B w j :=
  ⟨fun t ht => (h.eventuallyEq t ht).symm, h.circle_mem_left, h.circle_mem_right,
    fun t ht => by rw [← h.eq_of_cos_eq_zero ht]; exact h.notMem_left t ht,
    fun t ht => by rw [← h.eq_of_cos_eq_zero ht]; exact h.notMem_right t ht,
    h.mem_left, h.mem_right⟩

/-- Two `2π`-periodic curves that agree near every parameter with `cos t = 0` agree at all
parameters with `|cos t| < η`, for some `η > 0`. -/
theorem exists_pos_forall_abs_cos_lt_eq {X : Type*} {f g : ℝ → X}
    (hf : Function.Periodic f (2 * Real.pi)) (hg : Function.Periodic g (2 * Real.pi))
    (h : ∀ t, Real.cos t = 0 → f =ᶠ[𝓝 t] g) :
    ∃ η : ℝ, 0 < η ∧ ∀ t, |Real.cos t| < η → f t = g t :=
  exists_pos_forall_abs_cos_lt (p := fun t => f t = g t)
    (fun t => by simp only [hf t, hg t]) h

/-! ### Closures -/

/-- The *left closure* of the curve `j` by the curve `w`: it follows `j` at the parameters with
`cos t ≤ 0` and `w` at the others. -/
noncomputable def leftClosure (j w : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => if Real.cos t ≤ 0 then j t else w t

/-- The *right closure* of the curve `j` by the curve `w`: it follows `w` at the parameters with
`cos t ≤ 0` and `j` at the others. -/
noncomputable def rightClosure (j w : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun t => if Real.cos t ≤ 0 then w t else j t

/-- At a parameter with `cos t ≤ 0` the left closure of `j` by `w` takes the value of `j`. -/
theorem leftClosure_of_cos_nonpos (j w : ℝ → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : Real.cos t ≤ 0) : leftClosure j w t = j t :=
  if_pos ht

/-- At a parameter with `0 < cos t` the left closure of `j` by `w` takes the value of `w`. -/
theorem leftClosure_of_cos_pos (j w : ℝ → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : 0 < Real.cos t) : leftClosure j w t = w t :=
  if_neg (not_le.2 ht)

/-- At a parameter with `cos t ≤ 0` the right closure of `j` by `w` takes the value of `w`. -/
theorem rightClosure_of_cos_nonpos (j w : ℝ → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : Real.cos t ≤ 0) : rightClosure j w t = w t :=
  if_pos ht

/-- At a parameter with `0 < cos t` the right closure of `j` by `w` takes the value of `j`. -/
theorem rightClosure_of_cos_pos (j w : ℝ → EuclideanSpace ℝ (Fin 3)) {t : ℝ}
    (ht : 0 < Real.cos t) : rightClosure j w t = j t :=
  if_neg (not_le.2 ht)

/-- The right closure of a cut curve takes the values of the curve where `cos t ≥ 0`. -/
theorem IsCutBy.rightClosure_of_cos_nonneg (h : IsCutBy A B j w) {t : ℝ}
    (ht : 0 ≤ Real.cos t) : rightClosure j w t = j t := by
  rcases ht.lt_or_eq with h0 | h0
  · exact rightClosure_of_cos_pos j w h0
  · rw [rightClosure_of_cos_nonpos j w h0.symm.le, h.eq_of_cos_eq_zero h0.symm]

/-- Near a parameter with `cos t ≤ 0` the left closure of a cut curve is the curve. -/
theorem IsCutBy.leftClosure_eventuallyEq (h : IsCutBy A B j w) {t : ℝ}
    (ht : Real.cos t ≤ 0) : leftClosure j w =ᶠ[𝓝 t] j := by
  rcases ht.lt_or_eq with h0 | h0
  · have hopen : IsOpen {s : ℝ | Real.cos s < 0} := isOpen_lt Real.continuous_cos continuous_const
    filter_upwards [hopen.mem_nhds h0] with s hs
    exact leftClosure_of_cos_nonpos j w (le_of_lt hs)
  · filter_upwards [h.eventuallyEq t h0] with s hs
    rcases le_or_gt (Real.cos s) 0 with h1 | h1
    · exact leftClosure_of_cos_nonpos j w h1
    · rw [leftClosure_of_cos_pos j w h1, hs]

/-- Near a parameter with `cos t ≥ 0` the right closure of a cut curve is the curve. -/
theorem IsCutBy.rightClosure_eventuallyEq (h : IsCutBy A B j w) {t : ℝ}
    (ht : 0 ≤ Real.cos t) : rightClosure j w =ᶠ[𝓝 t] j := by
  rcases ht.lt_or_eq with h0 | h0
  · have hopen : IsOpen {s : ℝ | 0 < Real.cos s} := isOpen_lt continuous_const Real.continuous_cos
    filter_upwards [hopen.mem_nhds h0] with s hs
    exact rightClosure_of_cos_pos j w hs
  · filter_upwards [h.eventuallyEq t h0.symm] with s hs
    rcases le_or_gt (Real.cos s) 0 with h1 | h1
    · rw [rightClosure_of_cos_nonpos j w h1, hs]
    · exact rightClosure_of_cos_pos j w h1

variable {k c c' x y x' y' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The left closure of a knot cut by disjoint sets, by its closing circle, is a knot. -/
theorem IsCutBy.exists_leftClosure (hAB : Disjoint A B)
    (k c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : IsCutBy A B (k 0) (c 0)) :
    ∃ x : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, x 0 t = leftClosure (k 0) (c 0) t := by
  obtain ⟨η, hη, hkc⟩ :=
    exists_pos_forall_abs_cos_lt_eq (k.periodic 0) (c.periodic 0) h.eventuallyEq
  refine exists_link_of_halves k c hη hkc fun s t hs ht heq => ?_
  have hB : k 0 s ∈ B := heq ▸ h.circle_mem_right t ht
  exact absurd (h.cos_pos_of_mem_right hAB hB) (not_lt.2 hs)

/-- The right closure of a knot cut by disjoint sets, by its closing circle, is a knot. -/
theorem IsCutBy.exists_rightClosure (hAB : Disjoint A B)
    (k c : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (h : IsCutBy A B (k 0) (c 0)) :
    ∃ y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, ∀ t, y 0 t = rightClosure (k 0) (c 0) t := by
  obtain ⟨η, hη, hkc⟩ :=
    exists_pos_forall_abs_cos_lt_eq (k.periodic 0) (c.periodic 0) h.eventuallyEq
  refine exists_link_of_halves c k hη (fun t ht => (hkc t ht).symm) fun s t hs ht heq => ?_
  have hB : c 0 s ∈ B := heq ▸ h.mem_right t ht
  exact absurd (h.symm.cos_pos_of_mem_right hAB hB) (not_lt.2 hs)

/-! ### Curves that follow a cut curve -/

/-- The curve `g` *follows `j` on the left* and stays in `B` on the right: `g` takes the values
of `j` at the parameters with `cos t ≤ 0`, agrees with `j` near those with `cos t = 0`, and lies
in `B` at those with `cos t > 0`. -/
structure FollowsLeft (j g : ℝ → EuclideanSpace ℝ (Fin 3))
    (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The two curves agree on the closed left half. -/
  eq : ∀ t, Real.cos t ≤ 0 → g t = j t
  /-- The two curves agree near the crossing parameters. -/
  eventuallyEq : ∀ t, Real.cos t = 0 → g =ᶠ[𝓝 t] j
  /-- On the right half the curve lies in `B`. -/
  mem : ∀ t, 0 < Real.cos t → g t ∈ B

/-- The curve `g` *follows `j` on the right* and stays in `A` on the left: `g` takes the values
of `j` at the parameters with `cos t ≥ 0`, agrees with `j` near those with `cos t = 0`, and lies
in `A` at those with `cos t < 0`. -/
structure FollowsRight (j g : ℝ → EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The two curves agree on the closed right half. -/
  eq : ∀ t, 0 ≤ Real.cos t → g t = j t
  /-- The two curves agree near the crossing parameters. -/
  eventuallyEq : ∀ t, Real.cos t = 0 → g =ᶠ[𝓝 t] j
  /-- On the left half the curve lies in `A`. -/
  mem : ∀ t, Real.cos t < 0 → g t ∈ A

/-- A cut curve follows itself on the left. -/
theorem IsCutBy.followsLeft (h : IsCutBy A B j w) : FollowsLeft j j B :=
  ⟨fun _ _ => rfl, fun _ _ => Filter.EventuallyEq.rfl, h.mem_right⟩

/-- A cut curve follows itself on the right. -/
theorem IsCutBy.followsRight (h : IsCutBy A B j w) : FollowsRight j j A :=
  ⟨fun _ _ => rfl, fun _ _ => Filter.EventuallyEq.rfl, h.mem_left⟩

/-- Following on the left only depends on the values of the follower. -/
theorem FollowsLeft.congr {g' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : FollowsLeft j g B)
    (hg : ∀ t, g' t = g t) : FollowsLeft j g' B := by
  obtain rfl : g' = g := funext hg
  exact h

/-- Following on the right only depends on the values of the follower. -/
theorem FollowsRight.congr {g' : ℝ → EuclideanSpace ℝ (Fin 3)} (h : FollowsRight j g A)
    (hg : ∀ t, g' t = g t) : FollowsRight j g' A := by
  obtain rfl : g' = g := funext hg
  exact h

/-- A curve that follows a cut curve on the left is cut by the same sets, with the same closing
circle. -/
theorem FollowsLeft.isCutBy (hg : FollowsLeft j g B) (h : IsCutBy A B j w) : IsCutBy A B g w :=
  ⟨fun t ht => (hg.eventuallyEq t ht).trans (h.eventuallyEq t ht),
    fun t ht => by rw [hg.eq t ht.le]; exact h.mem_left t ht, hg.mem,
    fun t ht => by rw [hg.eq t ht.le]; exact h.notMem_left t ht,
    fun t ht => by rw [hg.eq t ht.le]; exact h.notMem_right t ht,
    h.circle_mem_left, h.circle_mem_right⟩

/-- A curve that follows a cut curve on the right is cut by the same sets, with the same closing
circle. -/
theorem FollowsRight.isCutBy (hg : FollowsRight j g A) (h : IsCutBy A B j w) :
    IsCutBy A B g w :=
  ⟨fun t ht => (hg.eventuallyEq t ht).trans (h.eventuallyEq t ht), hg.mem,
    fun t ht => by rw [hg.eq t ht.le]; exact h.mem_right t ht,
    fun t ht => by rw [hg.eq t ht.ge]; exact h.notMem_left t ht,
    fun t ht => by rw [hg.eq t ht.ge]; exact h.notMem_right t ht,
    h.circle_mem_left, h.circle_mem_right⟩

/-- A curve that follows `j` on the left has the left closure of `j`. -/
theorem FollowsLeft.leftClosure_eq (hg : FollowsLeft j g B) (w : ℝ → EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : leftClosure g w t = leftClosure j w t := by
  rcases le_or_gt (Real.cos t) 0 with h0 | h0
  · rw [leftClosure_of_cos_nonpos g w h0, leftClosure_of_cos_nonpos j w h0, hg.eq t h0]
  · rw [leftClosure_of_cos_pos g w h0, leftClosure_of_cos_pos j w h0]

/-- A curve that follows `j` on the right has the right closure of `j`. -/
theorem FollowsRight.rightClosure_eq (hg : FollowsRight j g A)
    (w : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : rightClosure g w t = rightClosure j w t := by
  rcases le_or_gt (Real.cos t) 0 with h0 | h0
  · rw [rightClosure_of_cos_nonpos g w h0, rightClosure_of_cos_nonpos j w h0]
  · rw [rightClosure_of_cos_pos g w h0, rightClosure_of_cos_pos j w h0, hg.eq t h0.le]

/-! ### Closures in a new parameter -/

/-- **A right closure follows on the left.**  Let `j` be cut by `A`, `B` and let `j'` be cut by
`A'`, `B'`.  Suppose that `j`, in the parameter `θ`, follows `j'` on the left, and that `A` and
the crossing points of `j` lie in `B'`.  Then the right closure of `j`, in the parameter `θ`,
follows `j'` on the left: the part of `j` that the closure replaces is on the far side. -/
theorem FollowsLeft.comp_rightClosure {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hg : FollowsLeft j' (fun t => j (θ t)) B') (hj : IsCutBy A B j w)
    (hj' : IsCutBy A' B' j' w') (hAB' : Disjoint A' B') (hA : A ⊆ B')
    (hS : ∀ s, Real.cos s = 0 → j s ∈ B') :
    FollowsLeft j' (fun t => rightClosure j w (θ t)) B' := by
  have key : ∀ t, Real.cos t ≤ 0 → 0 < Real.cos (θ t) := by
    intro t ht
    by_contra hcon
    have hmem : j (θ t) ∈ B' := by
      rcases (not_lt.1 hcon).lt_or_eq with h0 | h0
      · exact hA (hj.mem_left _ h0)
      · exact hS _ h0
    have h1 : j' t ∈ B' := by
      have h2 := hg.eq t ht
      rwa [← h2]
    exact absurd (hj'.cos_pos_of_mem_right hAB' h1) (not_lt.2 ht)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [rightClosure_of_cos_pos j w (key t ht)]
    exact hg.eq t ht
  · have hopen : IsOpen {s : ℝ | 0 < Real.cos (θ s)} :=
      isOpen_lt continuous_const (Real.continuous_cos.comp hθ)
    filter_upwards [hopen.mem_nhds (key t ht.le), hg.eventuallyEq t ht] with s hs hs'
    rw [rightClosure_of_cos_pos j w hs]
    exact hs'
  · rcases lt_trichotomy (Real.cos (θ t)) 0 with h0 | h0 | h0
    · rw [rightClosure_of_cos_nonpos j w h0.le]
      exact hA (hj.circle_mem_left _ h0)
    · rw [rightClosure_of_cos_nonpos j w h0.le, ← hj.eq_of_cos_eq_zero h0]
      exact hS _ h0
    · rw [rightClosure_of_cos_pos j w h0]
      exact hg.mem t ht

/-- **A left closure follows on the left.**  Let `j` be cut by `A`, `B` and let `j'` be cut by
`A'`, `B'`.  Suppose that `j`, in the parameter `θ`, follows `j'` on the left, that `A'` lies in
`A`, that `B` lies in `B'`, and that the crossing points of `j'` are not in `B`.  Then the left
closure of `j`, in the parameter `θ`, follows `j'` on the left. -/
theorem FollowsLeft.comp_leftClosure {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hg : FollowsLeft j' (fun t => j (θ t)) B') (hj : IsCutBy A B j w) (hAB : Disjoint A B)
    (hj' : IsCutBy A' B' j' w') (hA : A' ⊆ A) (hB : B ⊆ B')
    (hS : ∀ t, Real.cos t = 0 → j' t ∉ B) :
    FollowsLeft j' (fun t => leftClosure j w (θ t)) B' := by
  have key : ∀ t, Real.cos t ≤ 0 → Real.cos (θ t) ≤ 0 := by
    intro t ht
    have h2 := hg.eq t ht
    rcases ht.lt_or_eq with h0 | h0
    · exact (hj.cos_neg_of_mem_left hAB (h2 ▸ hA (hj'.mem_left t h0))).le
    · exact hj.cos_nonpos_of_notMem_right (h2 ▸ hS t h0)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [leftClosure_of_cos_nonpos j w (key t ht)]
    exact hg.eq t ht
  · have h1 : (fun s => leftClosure j w (θ s)) =ᶠ[𝓝 t] fun s => j (θ s) :=
      (hj.leftClosure_eventuallyEq (key t ht.le)).comp_tendsto hθ.continuousAt
    exact h1.trans (hg.eventuallyEq t ht)
  · rcases le_or_gt (Real.cos (θ t)) 0 with h0 | h0
    · rw [leftClosure_of_cos_nonpos j w h0]
      exact hg.mem t ht
    · rw [leftClosure_of_cos_pos j w h0]
      exact hB (hj.circle_mem_right _ h0)

/-- **A right closure follows on the right.**  Let `j₂` be cut by `A₂`, `B₂` and let `j` be cut
by `A`, `B`.  Suppose that `j₂`, in the parameter `θ`, follows `j` on the right, and that `A₂`
lies in `A`.  Then the right closure of `j₂`, in the parameter `θ`, follows `j` on the right. -/
theorem FollowsRight.comp_rightClosure {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hg : FollowsRight j' (fun t => j (θ t)) A') (hj : IsCutBy A B j w)
    (hj' : IsCutBy A' B' j' w') (hAB' : Disjoint A' B') (hA : A ⊆ A') :
    FollowsRight j' (fun t => rightClosure j w (θ t)) A' := by
  have key : ∀ t, 0 ≤ Real.cos t → 0 ≤ Real.cos (θ t) := by
    intro t ht
    by_contra hcon
    have h2 := hg.eq t ht
    have h1 : j' t ∈ A' := h2 ▸ hA (hj.mem_left _ (not_le.1 hcon))
    exact absurd (hj'.cos_neg_of_mem_left hAB' h1) (not_lt.2 ht)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hj.rightClosure_of_cos_nonneg (key t ht)]
    exact hg.eq t ht
  · have h1 : (fun s => rightClosure j w (θ s)) =ᶠ[𝓝 t] fun s => j (θ s) :=
      (hj.rightClosure_eventuallyEq (key t ht.ge)).comp_tendsto hθ.continuousAt
    exact h1.trans (hg.eventuallyEq t ht)
  · rcases lt_trichotomy (Real.cos (θ t)) 0 with h0 | h0 | h0
    · rw [rightClosure_of_cos_nonpos j w h0.le]
      exact hA (hj.circle_mem_left _ h0)
    · rw [hj.rightClosure_of_cos_nonneg h0.ge]
      exact hg.mem t ht
    · rw [rightClosure_of_cos_pos j w h0]
      exact hg.mem t ht

/-! ### The sum principle -/

/-- The closed curve `w` is a *sum circle* for the sets `A`, `B`: the sum principle holds along
`w`, that is, every knot `k` that is cut by `A`, `B` with closing circle `w` is a connected sum
of its left closure and its right closure by `w`. -/
def IsSumCircle (A B : Set (EuclideanSpace ℝ (Fin 3))) (w : ℝ → EuclideanSpace ℝ (Fin 3)) :
    Prop :=
  ∀ k x y : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, IsCutBy A B (k 0) w →
    (∀ t, x 0 t = leftClosure (k 0) w t) → (∀ t, y 0 t = rightClosure (k 0) w t) →
    IsConnectedSum x y k

/-- **The sum principle for a follower on the left.**  If the knot `g` follows the cut knot `k`
on the left, then `g` is a connected sum of the left closure of `k` and its own right
closure. -/
theorem IsSumCircle.of_followsLeft (hw : IsSumCircle A B w)
    {g : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsCutBy A B (k 0) w)
    (hg : FollowsLeft (k 0) (g 0) B) (hx : ∀ t, x 0 t = leftClosure (k 0) w t)
    (hy : ∀ t, y 0 t = rightClosure (g 0) w t) : IsConnectedSum x y g :=
  hw g x y (hg.isCutBy h) (fun t => by rw [hx t, hg.leftClosure_eq]) hy

/-- **The sum principle for a follower on the right.**  If the knot `g` follows the cut knot `k`
on the right, then `g` is a connected sum of its own left closure and the right closure of
`k`. -/
theorem IsSumCircle.of_followsRight (hw : IsSumCircle A B w)
    {g : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h : IsCutBy A B (k 0) w)
    (hg : FollowsRight (k 0) (g 0) A) (hx : ∀ t, x 0 t = leftClosure (g 0) w t)
    (hy : ∀ t, y 0 t = rightClosure (k 0) w t) : IsConnectedSum x y g :=
  hw g x y (hg.isCutBy h) hx (fun t => by rw [hy t, hg.rightClosure_eq])

end Knot
