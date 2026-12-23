/-
Multiplication by `x` at a marked arc on the Khovanov chains, and the two faces at a crossing.
-/
import Canon.Lemmas.Khovanov.Thin.ResolveVanishing
import Canon.Lemmas.Khovanov.Thin.SquareZero
import Canon.Lemmas.Khovanov.ReducedDiagonal

/-!
# Multiplication by `x` at a marked arc

`KhovanovB.markMul R D p` sends an enhanced state in which the circle through `p` is labelled
`1` to the one in which it is labelled `x`, and the others to zero.  It is a chain map that
lowers the degree by two, squares to zero and has no kernel beyond its image.

The chains supported on the states with a given smoothing at a crossing `c` are exact in a
bidegree as soon as the bracket of the smoothed diagram is, in the shifted bidegree.

## Main results

* `KhovanovB.differential_markMul`, `KhovanovB.exists_markMul_eq`: the properties of the map;
* `KhovanovB.exact_onTrue_of_resolve`, `KhovanovB.exact_onFalse_of_resolve`: the two faces.
-/

namespace KhovanovB

open Diagram

universe u

variable (R : Type u) [CommRing R] (D : PD)

/-- Multiplication by `x` at the arc `p`: the value at an enhanced state whose circle through `p`
is labelled `x` is the value at the same state with the label `1` there, and the other values
vanish. -/
def markMul (p : D.Edge) : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) where
  toFun f y := if y.label (D.circleOf y.state p) = true then
    f ⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩ else 0
  map_add' f g := by
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable {R D} (p : D.Edge)

/-- The values of multiplication by `x`. -/
theorem markMul_apply (f : EnhancedState D → R) (y : EnhancedState D) :
    markMul R D p f y = if y.label (D.circleOf y.state p) = true then
      f ⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩ else 0 :=
  rfl

/-- Multiplication by `x` is the restriction to the reduced complex followed by its inclusion. -/
theorem markMul_eq_markedLift (f : EnhancedState D → R) :
    markMul R D p f = markedLift R D p fun z : ReducedState D p => f z.1 := by
  funext y
  rw [markedLift_reduced_apply, markMul_apply]

/-- Multiplication by `x` is a chain map. -/
theorem differential_markMul (f : EnhancedState D → R) :
    differential R D (markMul R D p f) = markMul R D p (differential R D f) := by
  rw [markMul_eq_markedLift, markMul_eq_markedLift,
    differential_markedLift_reduced R p D.isPlanar, funext (reducedDifferential_restrict R p D.isPlanar f)]

/-- Multiplication by `x` lowers the degree by two. -/
theorem markMul_mem_bracketPiece {f : EnhancedState D → R} {i j : ℤ}
    (hf : f ∈ bracketPiece R D i j) : markMul R D p f ∈ bracketPiece R D i (j - 2) := by
  rw [markMul_eq_markedLift, show j - 2 = j - 1 - 1 by ring]
  exact markedLift_mem_bracketPiece R p (restrict_mem_reducedPiece R p hf)

/-- The kernel of multiplication by `x` consists of the chains supported on the states whose
marked circle is labelled `x`. -/
theorem markMul_eq_zero_iff (f : EnhancedState D → R) :
    markMul R D p f = 0 ↔ ∀ y, y.label (D.circleOf y.state p) = false → f y = 0 := by
  constructor
  · intro h y hy
    have h' := congrFun h ⟨y.state, Function.update y.label (D.circleOf y.state p) true⟩
    rw [markMul_apply, if_pos (Function.update_self ..)] at h'
    simp only [Function.update_idem, ← hy, Function.update_eq_self, Pi.zero_apply] at h'
    exact h'
  · intro h
    funext y
    rw [markMul_apply]
    split_ifs with hy
    · exact h _ (Function.update_self ..)
    · rfl

/-- Multiplication by `x` twice is zero. -/
theorem markMul_markMul (f : EnhancedState D → R) : markMul R D p (markMul R D p f) = 0 :=
  (markMul_eq_zero_iff p _).2 fun y hy => by
    rw [markMul_apply, if_neg (by simp [hy])]

/-- Multiplications by `x` at two arcs commute. -/
theorem markMul_comm (q : D.Edge) (f : EnhancedState D → R) :
    markMul R D p (markMul R D q f) = markMul R D q (markMul R D p f) := by
  funext y
  by_cases h : D.circleOf y.state p = D.circleOf y.state q
  · have h1 : ∀ g : EnhancedState D → R, markMul R D p g y = markMul R D q g y := fun g => by
      simp only [markMul_apply, h]
    rw [h1, ← h1 (markMul R D p f)]
    simp only [markMul_apply, h, Function.update_self]
  · simp only [markMul_apply, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    split_ifs <;> first | rfl | rw [Function.update_comm h]

/-- A chain killed by multiplication by `x` is `x` times a chain of degree two higher with the
same support in the cube, and that chain can be taken to vanish on the states whose marked
circle is labelled `x`. -/
theorem exists_markMul_eq {f : EnhancedState D → R} {i j : ℤ} (hf : f ∈ bracketPiece R D i j)
    (h0 : markMul R D p f = 0) :
    ∃ e ∈ bracketPiece R D i (j + 2), markMul R D p e = f ∧
      ∀ y, e y ≠ 0 → y.label (D.circleOf y.state p) = false ∧
        f ⟨y.state, Function.update y.label (D.circleOf y.state p) true⟩ ≠ 0 := by
  refine ⟨fun y => if y.label (D.circleOf y.state p) = false then
    f ⟨y.state, Function.update y.label (D.circleOf y.state p) true⟩ else 0, ?_, ?_, ?_⟩
  · intro y hy
    dsimp only at hy
    split_ifs at hy with h
    · obtain ⟨h1, h2⟩ := hf _ hy
      obtain ⟨s, ℓ⟩ := y
      have h3 := EnhancedState.qDegree_update D s ℓ (D.circleOf s p)
      have h4 : Function.update ℓ (D.circleOf s p) false = ℓ := by
        rw [← h, Function.update_eq_self]
      rw [h4] at h3
      exact ⟨h1, by dsimp only at h2; omega⟩
    · exact absurd rfl hy
  · funext y
    rw [markMul_apply]
    dsimp only
    split_ifs with hy h
    · rw [Function.update_idem, ← hy, Function.update_eq_self]
    · exact absurd (Function.update_self ..) h
    · exact ((markMul_eq_zero_iff p f).1 h0 y (Bool.eq_false_iff.2 hy)).symm
  · intro y hy
    dsimp only at hy
    split_ifs at hy with h
    · exact ⟨h, hy⟩
    · exact absurd rfl hy

variable (R D)

/-- The chains supported on the enhanced states with the smoothing `e` at `c`. -/
def onFace (c : D.Crossing) (e : Bool) : Submodule R (EnhancedState D → R) where
  carrier := {f | ∀ x, x.state c ≠ e → f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' r f hf x hx := by simp [hf x hx]

/-- The projection of the chains onto the states with the smoothing `e` at `c`. -/
def faceProj (c : D.Crossing) (e : Bool) : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) where
  toFun f y := if y.state c = e then f y else 0
  map_add' f g := by
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' r f := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

variable {R D} (c : D.Crossing)

/-- The values of the projection onto a face. -/
theorem faceProj_apply (e : Bool) (f : EnhancedState D → R) (y : EnhancedState D) :
    faceProj R D c e f y = if y.state c = e then f y else 0 :=
  rfl

/-- The two projections add up to the identity. -/
theorem faceProj_add (f : EnhancedState D → R) :
    faceProj R D c false f + faceProj R D c true f = f := by
  funext y
  simp only [Pi.add_apply, faceProj_apply]
  cases y.state c <;> simp

/-- A projection lands in its face. -/
theorem faceProj_mem (e : Bool) (f : EnhancedState D → R) :
    faceProj R D c e f ∈ onFace R D c e :=
  fun _ hx => if_neg hx

/-- A projection keeps the bidegree. -/
theorem faceProj_mem_bracketPiece (e : Bool) {f : EnhancedState D → R} {i j : ℤ}
    (hf : f ∈ bracketPiece R D i j) : faceProj R D c e f ∈ bracketPiece R D i j := by
  intro y hy
  rw [faceProj_apply] at hy
  split_ifs at hy with h
  · exact hf y hy
  · exact absurd rfl hy

/-- The states with the `B`-smoothing at `c` span a subcomplex. -/
theorem differential_mem_onFace_true {f : EnhancedState D → R} (hf : f ∈ onFace R D c true) :
    differential R D f ∈ onFace R D c true := by
  intro y hy
  rw [differential_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_cases hx : x.state c = true
  · rw [incidence_eq_zero_of_state c hx (Bool.eq_false_iff.2 hy), Int.cast_zero, mul_zero]
  · rw [hf x hx, zero_mul]

/-- Multiplication by `x` keeps the faces. -/
theorem faceProj_markMul (e : Bool) (f : EnhancedState D → R) :
    faceProj R D c e (markMul R D p f) = markMul R D p (faceProj R D c e f) := by
  funext y
  simp only [faceProj_apply, markMul_apply]
  split_ifs <;> rfl

/-- A chain of a face of the cube is the image of its values at the lifts. -/
theorem resolveIncl_comp_lift {e : Bool} {f : EnhancedState D → R} (hf : f ∈ onFace R D c e) :
    resolveIncl R D c e (fun t => f t.lift) = f := by
  funext S
  rw [resolveIncl_apply]
  split_ifs with hS
  · exact congrArg f (S.lift_restrict hS)
  · exact (hf S hS).symm

/-- The subcomplex of the states with the `B`-smoothing at `c` is exact in a bidegree if the
bracket of that smoothing is exact in the bidegree one lower. -/
theorem exact_onTrue_of_resolve {i j : ℤ}
    (h : Subsingleton (bracketHomology R (D.resolve c true) (i - 1) (j - 1)))
    {x : EnhancedState D → R} (hxB : x ∈ onFace R D c true) (hx : x ∈ bracketPiece R D i j)
    (hdx : differential R D x = 0) :
    ∃ y ∈ onFace R D c true, y ∈ bracketPiece R D (i - 1) j ∧ differential R D y = x := by
  set g : EnhancedState (D.resolve c true) → R := fun t => (resolveGauge D c true t.state : R)
  have hgg : ∀ t, g t * g t = 1 := fun t => by
    rw [← Int.cast_mul, resolveGauge_mul_self, Int.cast_one]
  let b : EnhancedState (D.resolve c true) → R := fun t => g t * x t.lift
  have hb' : (fun t => g t * b t) = fun t => x t.lift :=
    funext fun t => by simp only [b, ← mul_assoc, hgg, one_mul]
  have hbP : b ∈ bracketPiece R (D.resolve c true) (i - 1) (j - 1) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hx t.lift (right_ne_zero_of_mul ht)
    rw [t.height_lift, if_pos rfl] at h1
    rw [t.qDegree_lift, if_pos rfl] at h2
    exact ⟨eq_sub_of_add_eq h1, eq_sub_of_add_eq h2⟩
  have hdb : differential R (D.resolve c true) b = 0 := by
    funext t
    have h1 := congrFun hdx t.lift
    rw [← resolveIncl_comp_lift c hxB, ← hb', differential_resolveIncl_lift_gauge] at h1
    simp only [← mul_assoc, g, ← Int.cast_mul, resolveGauge_mul_self, Int.cast_one, one_mul] at h1
    have h2 := congrArg (g t * ·) h1
    simpa [g, ← mul_assoc, ← Int.cast_mul, resolveGauge_mul_self] using h2
  obtain ⟨a, ha, hda⟩ := (subsingleton_bracketHomology_iff R _ _).1 h b hbP hdb
  refine ⟨resolveIncl R D c true (fun t => g t * a t),
    fun S hS => resolveIncl_apply_of_ne R _ hS, ?_, ?_⟩
  · have h' := (resolveIncl_mem_bracketPiece_iff (D := D) (c := c) R (fun t => g t * a t)
      (i - 1 - 1) (j - 1)).2 fun t ht => ha t (right_ne_zero_of_mul ht)
    rwa [if_pos rfl, sub_add_cancel, sub_add_cancel] at h'
  · funext S
    cases hS : S.state c
    · rw [differential_resolveIncl_true_apply R _ hS, hxB S (by rw [hS]; exact Bool.false_ne_true)]
    · rw [← S.lift_restrict hS, differential_resolveIncl_lift_gauge]
      simp only [← mul_assoc, g, ← Int.cast_mul, resolveGauge_mul_self, Int.cast_one, one_mul]
      rw [hda]
      simp only [b, g, ← mul_assoc, ← Int.cast_mul, resolveGauge_mul_self, Int.cast_one, one_mul]

/-- The quotient complex on the states with the `A`-smoothing at `c` is exact in a bidegree if
the bracket of that smoothing is. -/
theorem exact_onFalse_of_resolve {i j : ℤ}
    (h : Subsingleton (bracketHomology R (D.resolve c false) i j))
    {x : EnhancedState D → R} (hxC : x ∈ onFace R D c false) (hx : x ∈ bracketPiece R D i j)
    (hdx : faceProj R D c false (differential R D x) = 0) :
    ∃ y ∈ onFace R D c false, y ∈ bracketPiece R D (i - 1) j ∧
      faceProj R D c false (differential R D y) = x := by
  have hdb : differential R (D.resolve c false) (fun t => x t.lift) = 0 := by
    funext t
    have h1 := congrFun hdx t.lift
    rw [faceProj_apply, if_pos t.lift_state_self, ← resolveIncl_comp_lift c hxC,
      differential_resolveIncl_lift_gauge] at h1
    simpa [resolveGauge] using h1
  obtain ⟨a, ha, hda⟩ := (subsingleton_bracketHomology_iff R _ _).1 h _
    (comp_lift_false_mem R c hx) hdb
  refine ⟨resolveIncl R D c false a, fun S hS => resolveIncl_apply_of_ne R _ hS,
    resolveIncl_false_mem R c ha, ?_⟩
  funext S
  rw [faceProj_apply]
  split_ifs with hS
  · rw [← S.lift_restrict hS, differential_resolveIncl_lift_gauge]
    simp [resolveGauge, hda]
  · exact (hxC S hS).symm

end KhovanovB
