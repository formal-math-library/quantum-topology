/-
The faces of a split cube with a thick edge at an outer crossing, steps in either direction.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedCube

/-!
# Faces of split cubes

The face with a thick edge at the first crossing, or at the last, contracts to the kernel at the
top and the pair without the middle corner, whether the two other crossings step down or up.  The
projection on this small face is one in both cases; the homotopies differ.

* `KhovanovStudies.LasagnaBraid.SplitCube.firstProj`, `SplitCube.lastProj`: the projections.
* `KhovanovStudies.LasagnaBraid.SplitCube.firstHomotopy`, `SplitCube.lastHomotopy`: the homotopies.
* `KhovanovStudies.LasagnaBraid.SplitCube.proj_first`, `SplitCube.proj_last`: the contractions.
-/

open GlFoam GlFoam.BraidCorner FloerLinks.ThirdMove

noncomputable section

namespace KhovanovStudies.LasagnaBraid

variable {R : Type} [CommRing R] {S : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)]

namespace TwoWayCube

variable (K : TwoWayCube R S)

/-- The sum over the corners. -/
theorem sum_corners {A : Type} [AddCommMonoid A] (f : BraidCorner → A) : ∑ x, f x =
    f .abc + (f .ab + (f .ac + (f .bc + (f .a + (f .b + (f .c + (f .none + 0))))))) :=
  rfl

/-- The part of the differential at one crossing, at a corner. -/
theorem edge_apply (i : Fin 3) (up : Bool) (v : ∀ x, S x) (y : BraidCorner) :
    K.edge i up v y = ∑ x, K.edgeEntry i up x y (v x) :=
  crossMap_apply _ _ _

/-- The part of the differential at one crossing along a step down. -/
theorem edge_down {i : Fin 3} {x y : BraidCorner} (v : ∀ x, S x) (h : IsDrop i x y) :
    K.edge i false v y = cornerSign i x • K.down h (v x) := by
  rw [K.edge_apply, Finset.sum_eq_single x (fun t _ ht => ?_) (by simp)]
  · rw [edgeEntry, if_neg Bool.false_ne_true, dif_pos h, LinearMap.smul_apply]
  · rw [edgeEntry, if_neg Bool.false_ne_true, dif_neg, LinearMap.zero_apply]
    refine fun h' => ht (maskEquiv.injective (funext fun j => ?_))
    show t.mask j = x.mask j
    by_cases hj : j = i
    · rw [hj, h'.1, h.1]
    · rw [← h'.2.2 j hj, h.2.2 j hj]

/-- It makes nothing at a corner that no step down reaches. -/
theorem edge_down_eq_zero {i : Fin 3} {y : BraidCorner} (v : ∀ x, S x) (h : y.mask i = 1) :
    K.edge i false v y = 0 := by
  rw [K.edge_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [edgeEntry, if_neg Bool.false_ne_true, dif_neg fun h' => absurd (h.symm.trans h'.2.1) (by decide),
    LinearMap.zero_apply]

/-- The part of the differential at one crossing along a step up. -/
theorem edge_up {i : Fin 3} {x y : BraidCorner} (v : ∀ x, S x) (h : IsDrop i y x) :
    K.edge i true v y = cornerSign i x • K.up h (v x) := by
  rw [K.edge_apply, Finset.sum_eq_single x (fun t _ ht => ?_) (by simp)]
  · rw [edgeEntry, if_pos rfl, dif_pos h, LinearMap.smul_apply]
  · rw [edgeEntry, if_pos rfl, dif_neg, LinearMap.zero_apply]
    refine fun h' => ht (maskEquiv.injective (funext fun j => ?_))
    show t.mask j = x.mask j
    by_cases hj : j = i
    · rw [hj, h'.2.1, h.2.1]
    · rw [h'.2.2 j hj, h.2.2 j hj]

/-- It makes nothing at a corner that no step up reaches. -/
theorem edge_up_eq_zero {i : Fin 3} {y : BraidCorner} (v : ∀ x, S x) (h : y.mask i = 0) :
    K.edge i true v y = 0 := by
  rw [K.edge_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [edgeEntry, if_pos rfl, dif_neg fun h' => absurd (h.symm.trans h'.1) (by decide),
    LinearMap.zero_apply]

/-- The steps down at crossing number 0. -/
theorem edge_zero_down (v : ∀ x, S x) :
    K.edge 0 false v .abc = 0 ∧
    K.edge 0 false v .ab = 0 ∧
    K.edge 0 false v .ac = 0 ∧
    K.edge 0 false v .bc =
      K.down (show IsDrop 0 .abc .bc by decide) (v .abc) ∧
    K.edge 0 false v .a = 0 ∧
    K.edge 0 false v .b =
      K.down (show IsDrop 0 .ab .b by decide) (v .ab) ∧
    K.edge 0 false v .c =
      K.down (show IsDrop 0 .ac .c by decide) (v .ac) ∧
    K.edge 0 false v .none =
      K.down (show IsDrop 0 .a .none by decide) (v .a) :=
  ⟨K.edge_down_eq_zero v (by decide),
    K.edge_down_eq_zero v (by decide),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 0 .abc .bc by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 0 .ab .b by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    (K.edge_down v (show IsDrop 0 .ac .c by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    (K.edge_down v (show IsDrop 0 .a .none by decide)).trans (by simp [cornerSign, BraidCorner.mask])⟩

/-- The steps up at crossing number 0. -/
theorem edge_zero_up (v : ∀ x, S x) :
    K.edge 0 true v .abc =
      K.up (show IsDrop 0 .abc .bc by decide) (v .bc) ∧
    K.edge 0 true v .ab =
      K.up (show IsDrop 0 .ab .b by decide) (v .b) ∧
    K.edge 0 true v .ac =
      K.up (show IsDrop 0 .ac .c by decide) (v .c) ∧
    K.edge 0 true v .bc = 0 ∧
    K.edge 0 true v .a =
      K.up (show IsDrop 0 .a .none by decide) (v .none) ∧
    K.edge 0 true v .b = 0 ∧
    K.edge 0 true v .c = 0 ∧
    K.edge 0 true v .none = 0 :=
  ⟨(K.edge_up v (show IsDrop 0 .abc .bc by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    (K.edge_up v (show IsDrop 0 .ab .b by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    (K.edge_up v (show IsDrop 0 .ac .c by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    (K.edge_up v (show IsDrop 0 .a .none by decide)).trans (by simp [cornerSign, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    K.edge_up_eq_zero v (by decide),
    K.edge_up_eq_zero v (by decide)⟩

/-- The steps down at crossing number 1. -/
theorem edge_one_down (v : ∀ x, S x) :
    K.edge 1 false v .abc = 0 ∧
    K.edge 1 false v .ab = 0 ∧
    K.edge 1 false v .ac =
      -K.down (show IsDrop 1 .abc .ac by decide) (v .abc) ∧
    K.edge 1 false v .bc = 0 ∧
    K.edge 1 false v .a =
      -K.down (show IsDrop 1 .ab .a by decide) (v .ab) ∧
    K.edge 1 false v .b = 0 ∧
    K.edge 1 false v .c =
      K.down (show IsDrop 1 .bc .c by decide) (v .bc) ∧
    K.edge 1 false v .none =
      K.down (show IsDrop 1 .b .none by decide) (v .b) :=
  ⟨K.edge_down_eq_zero v (by decide),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 1 .abc .ac by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 1 .ab .a by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 1 .bc .c by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    (K.edge_down v (show IsDrop 1 .b .none by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask])⟩

/-- The steps up at crossing number 1. -/
theorem edge_one_up (v : ∀ x, S x) :
    K.edge 1 true v .abc =
      -K.up (show IsDrop 1 .abc .ac by decide) (v .ac) ∧
    K.edge 1 true v .ab =
      -K.up (show IsDrop 1 .ab .a by decide) (v .a) ∧
    K.edge 1 true v .ac = 0 ∧
    K.edge 1 true v .bc =
      K.up (show IsDrop 1 .bc .c by decide) (v .c) ∧
    K.edge 1 true v .a = 0 ∧
    K.edge 1 true v .b =
      K.up (show IsDrop 1 .b .none by decide) (v .none) ∧
    K.edge 1 true v .c = 0 ∧
    K.edge 1 true v .none = 0 :=
  ⟨(K.edge_up v (show IsDrop 1 .abc .ac by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    (K.edge_up v (show IsDrop 1 .ab .a by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    (K.edge_up v (show IsDrop 1 .bc .c by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    (K.edge_up v (show IsDrop 1 .b .none by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    K.edge_up_eq_zero v (by decide)⟩

/-- The steps down at crossing number 2. -/
theorem edge_two_down (v : ∀ x, S x) :
    K.edge 2 false v .abc = 0 ∧
    K.edge 2 false v .ab =
      K.down (show IsDrop 2 .abc .ab by decide) (v .abc) ∧
    K.edge 2 false v .ac = 0 ∧
    K.edge 2 false v .bc = 0 ∧
    K.edge 2 false v .a =
      -K.down (show IsDrop 2 .ac .a by decide) (v .ac) ∧
    K.edge 2 false v .b =
      -K.down (show IsDrop 2 .bc .b by decide) (v .bc) ∧
    K.edge 2 false v .c = 0 ∧
    K.edge 2 false v .none =
      K.down (show IsDrop 2 .c .none by decide) (v .c) :=
  ⟨K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 2 .abc .ab by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_down_eq_zero v (by decide),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 2 .ac .a by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    (K.edge_down v (show IsDrop 2 .bc .b by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_down_eq_zero v (by decide),
    (K.edge_down v (show IsDrop 2 .c .none by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask])⟩

/-- The steps up at crossing number 2. -/
theorem edge_two_up (v : ∀ x, S x) :
    K.edge 2 true v .abc =
      K.up (show IsDrop 2 .abc .ab by decide) (v .ab) ∧
    K.edge 2 true v .ab = 0 ∧
    K.edge 2 true v .ac =
      -K.up (show IsDrop 2 .ac .a by decide) (v .a) ∧
    K.edge 2 true v .bc =
      -K.up (show IsDrop 2 .bc .b by decide) (v .b) ∧
    K.edge 2 true v .a = 0 ∧
    K.edge 2 true v .b = 0 ∧
    K.edge 2 true v .c =
      K.up (show IsDrop 2 .c .none by decide) (v .none) ∧
    K.edge 2 true v .none = 0 :=
  ⟨(K.edge_up v (show IsDrop 2 .abc .ab by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    (K.edge_up v (show IsDrop 2 .ac .a by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    (K.edge_up v (show IsDrop 2 .bc .b by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide),
    K.edge_up_eq_zero v (by decide),
    (K.edge_up v (show IsDrop 2 .c .none by decide)).trans (by simp [cornerSign, Fin.prod_univ_three, BraidCorner.mask]),
    K.edge_up_eq_zero v (by decide)⟩

end TwoWayCube

namespace SplitCube

variable (K : SplitCube R S)

/-- The part of the differential at the two crossings other than the first. -/
def firstInner (up : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  K.edge 1 up + K.edge 2 up

/-- The part of the differential at the two crossings other than the last. -/
def lastInner (up : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  K.edge 0 up + K.edge 1 up

/-- The components of the projection on the small face at `a`, one off it. -/
def firstProjEntry : ∀ x y, S x →ₗ[R] S y
  | .abc, .abc => K.topPart
  | .ab, .ab => LinearMap.id
  | .ab, .ac => -(K.sec ∘ₗ K.down (show IsDrop 1 .ab .a by decide))
  | .ac, .ab => -(K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret)
  | .ac, .ac => K.sec ∘ₗ K.down (show IsDrop 1 .ab .a by decide) ∘ₗ
      K.up (show IsDrop 1 .ab .a by decide) ∘ₗ K.ret
  | .none, .none => LinearMap.id
  | .b, .b => LinearMap.id
  | .c, .c => LinearMap.id
  | .bc, .bc => LinearMap.id
  | _, _ => 0

/-- The components of the projection on the small face at `c`, one off it. -/
def lastProjEntry : ∀ x y, S x →ₗ[R] S y
  | .abc, .abc => K.topPart
  | .bc, .bc => LinearMap.id
  | .bc, .ac => -(K.sec ∘ₗ K.turnBack ∘ₗ K.down (show IsDrop 1 .bc .c by decide))
  | .ac, .bc => -(K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret)
  | .ac, .ac => K.sec ∘ₗ K.turnBack ∘ₗ K.down (show IsDrop 1 .bc .c by decide) ∘ₗ
      K.up (show IsDrop 1 .bc .c by decide) ∘ₗ K.turn ∘ₗ K.ret
  | .none, .none => LinearMap.id
  | .a, .a => LinearMap.id
  | .b, .b => LinearMap.id
  | .ab, .ab => LinearMap.id
  | _, _ => 0

/-- The projection on the small face at `a`. -/
def firstProj : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  crossMap K.firstProjEntry

/-- The projection on the small face at `c`. -/
def lastProj : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  crossMap K.lastProjEntry

/-- The components of the homotopy of the face at `a`. -/
def firstHomotopyEntry : Bool → ∀ x y, S x →ₗ[R] S y
  | false, .ac, .abc => -(K.up (show IsDrop 1 .abc .ac by decide) ∘ₗ K.sec ∘ₗ K.ret)
  | false, .a, .ac => K.sec
  | true, .abc, .ac => -(K.sec ∘ₗ K.ret ∘ₗ K.down (show IsDrop 1 .abc .ac by decide))
  | true, .ac, .a => K.ret
  | _, _, _ => 0

/-- The components of the homotopy of the face at `c`. -/
def lastHomotopyEntry : Bool → ∀ x y, S x →ₗ[R] S y
  | false, .ac, .abc => -(K.up (show IsDrop 1 .abc .ac by decide) ∘ₗ K.sec ∘ₗ K.ret)
  | false, .c, .ac => -(K.sec ∘ₗ K.turnBack)
  | true, .abc, .ac => -(K.sec ∘ₗ K.ret ∘ₗ K.down (show IsDrop 1 .abc .ac by decide))
  | true, .ac, .c => -(K.turn ∘ₗ K.ret)
  | _, _, _ => 0

/-- The homotopy of the face at `a`. -/
def firstHomotopy (up : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  crossMap (K.firstHomotopyEntry up)

/-- The homotopy of the face at `c`. -/
def lastHomotopy (up : Bool) : (∀ x, S x) →ₗ[R] ∀ x, S x :=
  crossMap (K.lastHomotopyEntry up)

/-- Down at `b` after the detour over `a`. -/
theorem down_up_sec (p : S .a) : K.down (show IsDrop 2 .abc .ab by decide)
    (K.up (show IsDrop 1 .abc .ac by decide) (K.sec p)) =
      K.up (show IsDrop 1 .ab .a by decide) p := by
  rw [K.down_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide)
    (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide) (by decide), K.down_sec]

/-- The detour after the retraction of the step up at `b`. -/
theorem ret_down_up (x : S .ab) : K.ret (K.down (show IsDrop 1 .abc .ac by decide)
    (K.up (show IsDrop 2 .abc .ab by decide) x)) =
      K.down (show IsDrop 1 .ab .a by decide) x := by
  rw [K.down_up (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide)
    (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide) (by decide), K.ret_up]

/-- The step down at `a` and the retraction tell vectors apart. -/
theorem eq_zero_last (v : S .ac) (h : K.down (show IsDrop 0 .ac .c by decide) v = 0)
    (h' : K.ret v = 0) : v = 0 := by
  have e : v = K.sec (K.down (show IsDrop 2 .ac .a by decide) v) :=
    sub_eq_zero.1 (K.eq_zero _ (by simp [map_sub, K.down_sec]) (by simp [map_sub, K.ret_sec, h']))
  rw [e] at h ⊢
  rw [show K.down (show IsDrop 2 .ac .a by decide) v = 0 from
    (K.turnBack_turn_apply _).symm.trans (by rw [turn, LinearMap.comp_apply, h, map_zero]),
    map_zero]

/-- Down at `a` after the section at `c`. -/
theorem down_sec_turnBack (r : S .c) :
    K.down (show IsDrop 0 .ac .c by decide) (K.sec (K.turnBack r)) = r :=
  K.turn_turnBack_apply r

/-- Down at `a` after the detour over `b`. -/
theorem down_up_sec_last (p : S .a) : K.down (show IsDrop 0 .abc .bc by decide)
    (K.up (show IsDrop 1 .abc .ac by decide) (K.sec p)) =
      K.up (show IsDrop 1 .bc .c by decide) (K.turn p) := by
  rw [K.down_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide)
    (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide) (by decide)]
  rfl

/-- The detour after the step up at `a`. -/
theorem ret_down_up_last (x : S .bc) : K.ret (K.down (show IsDrop 1 .abc .ac by decide)
    (K.up (show IsDrop 0 .abc .bc by decide) x)) =
      K.turnBack (K.down (show IsDrop 1 .bc .c by decide) x) := by
  rw [K.down_up (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide)
    (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide) (by decide)]
  rfl

/-- A vector of the middle corner is the sum of its two parts. -/
theorem middle_eq (v : S .ac) : K.sec (K.down (show IsDrop 2 .ac .a by decide)
      (v - K.up (show IsDrop 2 .ac .a by decide) (K.ret v))) +
    K.up (show IsDrop 2 .ac .a by decide) (K.ret v) = v := by
  refine sub_eq_zero.1 (K.eq_zero _ ?_ ?_)
  · simp [map_sub, K.down_sec]
  · simp [map_sub, K.ret_sec, K.ret_up]

/-- The middle corner under its two homotopies, the steps running down. -/
theorem middle_down (v : S .ac) :
    v + K.down (show IsDrop 1 .abc .ac by decide)
        (K.up (show IsDrop 1 .abc .ac by decide) (K.sec (K.ret v))) -
      K.sec (K.down (show IsDrop 2 .ac .a by decide) v) =
    K.sec (K.down (show IsDrop 1 .ab .a by decide)
      (K.up (show IsDrop 1 .ab .a by decide) (K.ret v))) := by
  refine sub_eq_zero.1 (K.eq_zero _ ?_ ?_)
  · simp [map_sub, K.down_sec, K.down_down (show IsDrop 1 .abc .ac by decide)
      (show IsDrop 2 .ac .a by decide) (show IsDrop 2 .abc .ab by decide)
      (show IsDrop 1 .ab .a by decide) (by decide), K.down_up_sec]
  · simp [map_sub, K.ret_sec, K.detour]

/-- The middle corner under its two homotopies, the steps running up. -/
theorem middle_up (v : S .ac) :
    v - K.up (show IsDrop 2 .ac .a by decide) (K.ret v) +
      K.sec (K.ret (K.down (show IsDrop 1 .abc .ac by decide)
        (K.up (show IsDrop 1 .abc .ac by decide) v))) =
    K.sec (K.down (show IsDrop 1 .ab .a by decide)
      (K.up (show IsDrop 1 .ab .a by decide) (K.ret v))) := by
  refine sub_eq_zero.1 (K.eq_zero _ ?_ ?_)
  · conv_lhs => rw [← K.middle_eq v]
    simp [map_sub, K.down_sec, K.ret_sec, K.ret_up, K.detour, K.ret_down_up,
      K.up_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 2 .ac .a by decide)
        (show IsDrop 2 .abc .ab by decide) (show IsDrop 1 .ab .a by decide) (by decide)]
    abel
  · simp [map_sub, K.ret_sec, K.ret_up]

/-- The middle corner in the face at `c`, the steps running down. -/
theorem middle_down_last (v : S .ac) :
    v + K.down (show IsDrop 1 .abc .ac by decide)
        (K.up (show IsDrop 1 .abc .ac by decide) (K.sec (K.ret v))) -
      K.sec (K.turnBack (K.down (show IsDrop 0 .ac .c by decide) v)) =
    K.sec (K.turnBack (K.down (show IsDrop 1 .bc .c by decide)
      (K.up (show IsDrop 1 .bc .c by decide) (K.turn (K.ret v))))) := by
  refine sub_eq_zero.1 (K.eq_zero_last _ ?_ ?_)
  · simp [map_sub, K.down_sec_turnBack, ← K.down_down (show IsDrop 0 .abc .bc by decide)
      (show IsDrop 1 .bc .c by decide) (show IsDrop 1 .abc .ac by decide)
      (show IsDrop 0 .ac .c by decide) (by decide), K.down_up_sec_last]
  · simp [map_sub, K.ret_sec, K.detour]

/-- The middle corner in the face at `c`, the steps running up. -/
theorem middle_up_last (v : S .ac) :
    v - K.up (show IsDrop 0 .ac .c by decide) (K.turn (K.ret v)) +
      K.sec (K.ret (K.down (show IsDrop 1 .abc .ac by decide)
        (K.up (show IsDrop 1 .abc .ac by decide) v))) =
    K.sec (K.turnBack (K.down (show IsDrop 1 .bc .c by decide)
      (K.up (show IsDrop 1 .bc .c by decide) (K.turn (K.ret v))))) := by
  have hret : ∀ r, K.ret (K.up (show IsDrop 0 .ac .c by decide) r) = K.turnBack r := fun _ => rfl
  obtain ⟨p, hp⟩ : ∃ p, v = K.sec p + K.up (show IsDrop 0 .ac .c by decide) (K.turn (K.ret v)) :=
    ⟨K.down (show IsDrop 2 .ac .a by decide)
      (v - K.up (show IsDrop 0 .ac .c by decide) (K.turn (K.ret v))), sub_eq_zero.1
        (K.eq_zero _ (by simp [map_sub, K.down_sec]) (by simp [map_sub, K.ret_sec, hret]))⟩
  refine sub_eq_zero.1 (K.eq_zero_last _ ?_ ?_)
  · conv_lhs => rw [hp]
    simp [K.ret_sec, hret, K.detour, K.ret_down_up_last,
      K.up_up (show IsDrop 1 .abc .ac by decide) (show IsDrop 0 .ac .c by decide)
        (show IsDrop 0 .abc .bc by decide) (show IsDrop 1 .bc .c by decide) (by decide)]
  · simp [map_sub, K.ret_sec, hret]

set_option maxHeartbeats 1000000 in
-- all corners of the face are checked
/-- **The face at `a` contracts to its small part.** -/
theorem proj_first (up : Bool) (v : ∀ x, S x) : K.firstProj v =
    v + K.firstInner up (K.firstHomotopy up v) + K.firstHomotopy up (K.firstInner up v) := by
  funext y
  cases up <;> cases y <;>
    simp [firstProj, firstHomotopy, firstInner, crossMap_apply, TwoWayCube.sum_corners,
      firstProjEntry, firstHomotopyEntry, K.edge_one_down, K.edge_two_down, K.edge_one_up,
      K.edge_two_up, topPart, K.down_sec, K.ret_up]
  case false.ab => exact (K.down_up_sec _).symm
  case false.ac => rw [← K.middle_down]; abel
  case true.ac => rw [K.ret_down_up, ← K.middle_up]; abel

set_option maxHeartbeats 1000000 in
-- all corners of the face are checked
/-- **The face at `c` contracts to its small part.** -/
theorem proj_last (up : Bool) (v : ∀ x, S x) : K.lastProj v =
    v + K.lastInner up (K.lastHomotopy up v) + K.lastHomotopy up (K.lastInner up v) := by
  funext y
  cases up <;> cases y <;>
    simp [lastProj, lastHomotopy, lastInner, crossMap_apply, TwoWayCube.sum_corners,
      lastProjEntry, lastHomotopyEntry, K.edge_zero_down, K.edge_one_down, K.edge_zero_up,
      K.edge_one_up, topPart, K.down_sec_turnBack]
  case false.bc => rw [K.down_up_sec_last]; abel
  case false.ac => rw [← K.middle_down_last]; abel
  case true.ac => rw [K.ret_down_up_last, ← K.middle_up_last]; abel
  case true.bc => abel
  case true.c =>
    rw [show ∀ r, K.ret (K.up (show IsDrop 0 .ac .c by decide) r) = K.turnBack r from
      fun _ => rfl, K.turn_turnBack_apply, add_neg_cancel]

end SplitCube

end KhovanovStudies.LasagnaBraid

end
