/-
Modulo 2 the reduced Khovanov complex does not depend on the marked point.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.Subquotient
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Khovanov.MarkedCircle
import Canon.Lemmas.Khovanov.RelabelSum

/-!
# Moving the marked point modulo 2

Let `D` be a planar diagram and `R` a commutative ring in which `2 = 0`.  On the chains of the
Khovanov complex of `D` let `ν` send an enhanced state to the sum of the enhanced states obtained
from it by relabelling one circle from `x` to `1` (`KhovanovB.relabelSum`), and for an arc `p` let
`X_p` relabel the circle through `p` from `1` to `x` and kill the states in which it is labelled
`x`.  Then `ν` is a chain map with `ν ∘ ν = 0`, and `ν ∘ X_p + X_p ∘ ν` is the identity.  Hence
the Khovanov complex is the direct sum of the image of `X_p`, the subcomplex by which the reduced
complex at `p` is the quotient, and the kernel of `ν`, which does not depend on `p`: the reduced
complex at `p` is isomorphic to the kernel of `ν`.

The reduced complex at `p` is free on the enhanced states whose circle through `p` is labelled
`1`.  This file lies beneath its definition: the differential of the reduced complex and its
chains of a given height and degree enter as a linear map and as submodules with their
descriptions in coordinates.

## Main results

* `KhovanovB.differential_relabelSum`: `ν` commutes with the differential;
* `KhovanovB.moveMarked`: the isomorphism from the reduced complex at `p` to that at `q`, the
  composite of `X_p`, of `ν` and of the restriction to the states whose circle through `q` is
  labelled `1`;
* `KhovanovB.nonempty_subquotient_marked_linearEquiv_of_two_eq_zero`: the homology of the reduced
  complex in each height and degree does not depend on the marked arc.
-/

namespace KhovanovB

open Diagram

section

variable (R : Type*) [CommRing R] (D : PD)

/-- A sum over the enhanced states, as a sum over the states and the labellings. -/
theorem EnhancedState.sum_eq_sum_sigma {M : Type*} [AddCommMonoid M] (F : EnhancedState D → M) :
    ∑ y, F y = ∑ s : D.State, ∑ ℓ : D.Circle s → Bool, F ⟨s, ℓ⟩ := by
  rw [← (EnhancedState.equivSigma D).symm.sum_comp F, Fintype.sum_sigma]
  rfl

/-- Relabelling a circle from `1` to `x` lowers the degree by two. -/
theorem EnhancedState.qDegree_update (s : D.State) (ℓ : D.Circle s → Bool) (b : D.Circle s) :
    EnhancedState.qDegree (⟨s, Function.update ℓ b true⟩ : EnhancedState D) =
      EnhancedState.qDegree (⟨s, Function.update ℓ b false⟩ : EnhancedState D) - 2 := by
  classical
  have key : ∀ v : Bool, ∑ k, (if Function.update ℓ b v k then (-1 : ℤ) else 1) =
      (∑ k ∈ Finset.univ \ {b}, if ℓ k then (-1 : ℤ) else 1) + if v then -1 else 1 := by
    intro v
    have h1 : ∀ k, (if Function.update ℓ b v k then (-1 : ℤ) else 1) =
        Function.update (fun k => if ℓ k then (-1 : ℤ) else 1) b (if v then -1 else 1) k := by
      intro k
      by_cases hk : k = b
      · subst hk
        simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
    simp only [h1]
    rw [Finset.sum_update_of_mem (Finset.mem_univ b)]
    ring
  unfold EnhancedState.qDegree EnhancedState.height
  simp only
  rw [← sum_labelDegree, ← sum_labelDegree, key true, key false]
  simp only [if_true, Bool.false_eq_true, if_false]
  ring

/-- The sum of the relabellings from `x` to `1` on the chains of the Khovanov complex: the
coefficient of an enhanced state `z` in the image of a chain is the sum of the coefficients in
the chain of the enhanced states obtained from `z` by relabelling one circle from `1` to `x`. -/
def relabelSum : (EnhancedState D → R) →ₗ[R] (EnhancedState D → R) where
  toFun f := fun z => ∑ b : D.Circle z.state,
    if z.label b then 0 else f ⟨z.state, Function.update z.label b true⟩
  map_add' f g := by
    funext z
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : z.label b = true <;> simp [h]
  map_smul' r f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : z.label b = true <;> simp [h]

theorem relabelSum_apply (f : EnhancedState D → R) (z : EnhancedState D) :
    relabelSum R D f z = ∑ b : D.Circle z.state,
      if z.label b then 0 else f ⟨z.state, Function.update z.label b true⟩ :=
  rfl

/-- Multiplication by `x` at the marked point, from the reduced complex to the Khovanov complex:
a chain of the reduced complex marked at `p` is carried to the chain supported on the enhanced
states whose circle through `p` is labelled `x`, by relabelling this circle. -/
def markedLift (p : D.Edge) :
    ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      (EnhancedState D → R) where
  toFun g := fun y => if y.label (D.circleOf y.state p) then
      g ⟨⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩, Function.update_self ..⟩
    else 0
  map_add' f g := by
    funext y
    by_cases h : y.label (D.circleOf y.state p) = true <;> simp [h]
  map_smul' r f := by
    funext y
    by_cases h : y.label (D.circleOf y.state p) = true <;> simp [h]

theorem markedLift_apply (p : D.Edge)
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R)
    (y : EnhancedState D) :
    markedLift R D p g y = if y.label (D.circleOf y.state p) then
      g ⟨⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩, Function.update_self ..⟩
    else 0 :=
  rfl

/-- Moving the marked point from the arc `p` to the arc `q`: multiplication by `x` at `p`, then
the sum of the relabellings from `x` to `1`, then the restriction to the enhanced states whose
circle through `q` is labelled `1`. -/
def moveMarked (p q : D.Edge) :
    ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R) where
  toFun g := fun z => relabelSum R D (markedLift R D p g) z.1
  map_add' g g' := by
    funext z
    simp only [map_add]
    rfl
  map_smul' r g := by
    funext z
    simp only [map_smul]
    rfl

theorem moveMarked_apply (p q : D.Edge)
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R)
    (z : {x : EnhancedState D // x.label (D.circleOf x.state q) = false}) :
    moveMarked R D p q g z = relabelSum R D (markedLift R D p g) z.1 :=
  rfl

end

section

variable {R : Type*} [CommRing R] {D : PD}

/-- In a ring in which `2 = 0`, a double sum of a symmetric function that vanishes on the
diagonal is zero. -/
theorem sum_sum_eq_zero_of_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (h2 : (2 : R) = 0)
    (T : ι → ι → R) (hs : ∀ a b, T a b = T b a) (hd : ∀ a, T a a = 0) :
    ∑ a, ∑ b, T a b = 0 := by
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun x _ => x.swap) ?_ ?_ (fun _ _ => Finset.mem_univ _)
    (fun x _ => Prod.swap_swap x)
  · intro x _
    show T x.1 x.2 + T x.2 x.1 = 0
    rw [hs x.2 x.1, ← two_mul, h2, zero_mul]
  · intro x _ hx heq
    apply hx
    have h : x.2 = x.1 := congrArg Prod.fst heq
    show T x.1 x.2 = 0
    rw [h]
    exact hd _

/-- For a planar diagram and a ring in which `2 = 0`: the sum of the incidence numbers to `z`
from the enhanced states obtained from `x` by relabelling one circle from `x` to `1` is the sum
of the incidence numbers from `x` to the enhanced states from which `z` is obtained by
relabelling one circle from `x` to `1`. -/
theorem sum_incidence_update (h2 : (2 : R) = 0) (hD : D.IsPlanar) (x z : EnhancedState D) :
    ∑ a : D.Circle x.state, (if x.label a then
        (incidence D ⟨x.state, Function.update x.label a false⟩ z : R) else 0) =
      ∑ b : D.Circle z.state, (if z.label b then 0 else
        (incidence D x ⟨z.state, Function.update z.label b true⟩ : R)) := by
  simp only [incidence_eq_planarCube hD]
  exact CubeCommutes.sum_cubeIncidence_update h2 D.circleOf (fun c => D.edgeOf (c, 0))
    (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (CubeCommutes.mergeOrSplit_of_forall D.circleOf _ _
      fun s c hs => hD.circleOf_merge_or_split s c hs)
    (EnhancedState.equivSigma D x) (EnhancedState.equivSigma D z)

/-- **The relabelling is a chain map modulo 2.**  For a planar diagram and a ring in which
`2 = 0`, the sum of the relabellings from `x` to `1` commutes with the Khovanov differential. -/
theorem differential_relabelSum (h2 : (2 : R) = 0) (hD : D.IsPlanar) (f : EnhancedState D → R) :
    differential R D (relabelSum R D f) = relabelSum R D (differential R D f) := by
  classical
  funext z
  rw [differential_apply, relabelSum_apply]
  simp only [differential_apply]
  have rhs : (∑ b : D.Circle z.state, if z.label b = true then (0 : R) else
        ∑ x, f x * (incidence D x ⟨z.state, Function.update z.label b true⟩ : R)) =
      ∑ x, f x * ∑ b : D.Circle z.state, (if z.label b = true then 0 else
        (incidence D x ⟨z.state, Function.update z.label b true⟩ : R)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases h : z.label b = true <;> simp [h]
  have lhs : (∑ y, relabelSum R D f y * (incidence D y z : R)) =
      ∑ x, f x * ∑ a : D.Circle x.state, (if x.label a = true then
        (incidence D ⟨x.state, Function.update x.label a false⟩ z : R) else 0) := by
    rw [EnhancedState.sum_eq_sum_sigma, EnhancedState.sum_eq_sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [relabelSum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (D.Circle s → Bool)))
        (t := (Finset.univ : Finset (D.Circle s))),
      Finset.sum_comm (s := (Finset.univ : Finset (D.Circle s → Bool)))
        (t := (Finset.univ : Finset (D.Circle s)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h := CubeCommutes.sum_update_false_eq_sum_update_true a
      (fun ℓ₁ ℓ₂ : D.Circle s → Bool => f ⟨s, ℓ₁⟩ * (incidence D ⟨s, ℓ₂⟩ z : R))
    refine Eq.trans ?_ (h.symm.trans ?_)
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : ℓ a = true <;> simp [h]
    · refine Finset.sum_congr rfl fun ℓ _ => ?_
      by_cases h : ℓ a = true <;> simp [h]
  rw [lhs, rhs]
  exact Finset.sum_congr rfl fun x _ => by rw [sum_incidence_update h2 hD x z]

/-- In a ring in which `2 = 0`, the sum of the relabellings from `x` to `1` squares to zero. -/
theorem relabelSum_relabelSum (h2 : (2 : R) = 0) (f : EnhancedState D → R) :
    relabelSum R D (relabelSum R D f) = 0 := by
  classical
  funext z
  obtain ⟨s, ℓ⟩ := z
  simp only [relabelSum_apply, Pi.zero_apply]
  set T : D.Circle s → D.Circle s → R := fun b b' =>
    if ℓ b = false ∧ ℓ b' = false ∧ b ≠ b' then
      f ⟨s, Function.update (Function.update ℓ b true) b' true⟩ else 0 with hT
  have h1 : ∀ b, (if ℓ b = true then (0 : R) else
      ∑ b', if Function.update ℓ b true b' = true then 0 else
        f ⟨s, Function.update (Function.update ℓ b true) b' true⟩) = ∑ b', T b b' := by
    intro b
    by_cases hb : ℓ b = true
    · rw [if_pos hb]
      symm
      refine Finset.sum_eq_zero fun b' _ => ?_
      simp [hT, hb]
    · rw [if_neg hb]
      refine Finset.sum_congr rfl fun b' _ => ?_
      have hb' : ℓ b = false := by simpa using hb
      by_cases hbb : b' = b
      · subst hbb
        simp [hT]
      · rw [Function.update_of_ne hbb]
        by_cases h3 : ℓ b' = true
        · simp [hT, h3]
        · have h3' : ℓ b' = false := by simpa using h3
          simp [hT, hb', h3', Ne.symm hbb]
  simp only [h1]
  refine sum_sum_eq_zero_of_symm h2 T (fun b b' => ?_) (fun b => by simp [hT])
  by_cases h : b = b'
  · subst h
    rfl
  · simp only [hT]
    rw [Function.update_comm h true true ℓ]
    have e : (ℓ b = false ∧ ℓ b' = false ∧ b ≠ b') ↔ (ℓ b' = false ∧ ℓ b = false ∧ b' ≠ b) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, Ne.symm h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h2, h1, Ne.symm h3⟩
    simp only [e]

/-- In a ring in which `2 = 0`, multiplication by `x` at the marked point and the sum of the
relabellings from `x` to `1` anticommute up to the identity. -/
theorem markedLift_relabelSum_add (h2 : (2 : R) = 0) (q : D.Edge) (f : EnhancedState D → R) :
    markedLift R D q (fun z => relabelSum R D f z.1) +
      relabelSum R D (markedLift R D q fun z => f z.1) = f := by
  classical
  funext y
  obtain ⟨s, ℓ⟩ := y
  have e1 : markedLift R D q (fun z => relabelSum R D f z.1) ⟨s, ℓ⟩ =
      if ℓ (D.circleOf s q) = true then ∑ b : D.Circle s,
        (if Function.update ℓ (D.circleOf s q) false b = true then 0 else
          f ⟨s, Function.update (Function.update ℓ (D.circleOf s q) false) b true⟩) else 0 :=
    rfl
  have e2 : relabelSum R D (markedLift R D q fun z => f z.1) ⟨s, ℓ⟩ =
      ∑ b : D.Circle s, if ℓ b = true then 0 else
        (if Function.update ℓ b true (D.circleOf s q) = true then
          f ⟨s, Function.update (Function.update ℓ b true) (D.circleOf s q) false⟩ else 0) :=
    rfl
  rw [Pi.add_apply, e1, e2]
  by_cases hQ : ℓ (D.circleOf s q) = true
  · rw [if_pos hQ, ← Finset.sum_add_distrib, Finset.sum_eq_single (D.circleOf s q)]
    · rw [Function.update_self, if_neg Bool.false_ne_true, if_pos hQ, add_zero,
        Function.update_idem]
      have h : Function.update ℓ (D.circleOf s q) true = ℓ := by
        rw [← hQ, Function.update_eq_self]
      rw [h]
    · intro b _ hb
      rw [Function.update_of_ne hb]
      by_cases h3 : ℓ b = true
      · rw [if_pos h3, if_pos h3, add_zero]
      · rw [if_neg h3, if_neg h3, Function.update_of_ne (Ne.symm hb), if_pos hQ,
          Function.update_comm hb true false ℓ, ← two_mul, h2, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hQ' : ℓ (D.circleOf s q) = false := by simpa using hQ
    rw [if_neg hQ, zero_add, Finset.sum_eq_single (D.circleOf s q)]
    · rw [if_neg hQ, Function.update_self, if_pos rfl, Function.update_idem]
      have h : Function.update ℓ (D.circleOf s q) false = ℓ := by
        rw [← hQ', Function.update_eq_self]
      rw [h]
    · intro b _ hb
      by_cases h3 : ℓ b = true
      · rw [if_pos h3]
      · rw [if_neg h3, Function.update_of_ne (Ne.symm hb), if_neg hQ]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Multiplication by `x` at the marked point, then the sum of the relabellings from `x` to `1`,
then the restriction to the enhanced states whose marked circle is labelled `1`: the identity of
the reduced complex. -/
theorem relabelSum_markedLift_val (p : D.Edge)
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) :
    (fun z : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} =>
      relabelSum R D (markedLift R D p g) z.1) = g := by
  classical
  funext y
  obtain ⟨⟨s, ℓ⟩, hy⟩ := y
  change ℓ (D.circleOf s p) = false at hy
  have e : relabelSum R D (markedLift R D p g) ⟨s, ℓ⟩ = ∑ b : D.Circle s, if ℓ b = true then 0 else
        (if Function.update ℓ b true (D.circleOf s p) = true then
          g ⟨⟨s, Function.update (Function.update ℓ b true) (D.circleOf s p) false⟩,
            Function.update_self ..⟩ else 0) :=
    rfl
  show relabelSum R D (markedLift R D p g) ⟨s, ℓ⟩ = _
  rw [e, Finset.sum_eq_single (D.circleOf s p)]
  · rw [if_neg (by rw [hy]; exact Bool.false_ne_true), Function.update_self, if_pos rfl]
    congr 1
    apply Subtype.ext
    show (⟨s, _⟩ : EnhancedState D) = ⟨s, ℓ⟩
    have h : Function.update ℓ (D.circleOf s p) false = ℓ := by
      rw [← hy, Function.update_eq_self]
    rw [Function.update_idem, h]
  · intro b _ hb
    by_cases h3 : ℓ b = true
    · rw [if_pos h3]
    · rw [if_neg h3, Function.update_of_ne (Ne.symm hb), hy, if_neg Bool.false_ne_true]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For a planar diagram the Khovanov differential has no component from an enhanced state whose
circle through the arc `p` is labelled `x` to one whose circle through `p` is labelled `1`. -/
theorem incidence_marked_eq_zero (hD : D.IsPlanar) (p : D.Edge) (x y : EnhancedState D)
    (hx : x.label (D.circleOf x.state p) = true)
    (hy : y.label (D.circleOf y.state p) = false) : incidence D x y = 0 := by
  rw [incidence_eq_planarCube hD]
  exact PlanarCube.incidence_eq_zero_of_marked hD p _ _ hx hy

/-- For a planar diagram, the incidence number of two enhanced states whose circles through the
arc `p` are labelled `x` is not changed when both of these circles are relabelled `1`. -/
theorem incidence_eq_update_marked (hD : D.IsPlanar) (p : D.Edge) (x y : EnhancedState D)
    (hx : x.label (D.circleOf x.state p) = true) (hy : y.label (D.circleOf y.state p) = true) :
    incidence D x y = incidence D ⟨x.state, Function.update x.label (D.circleOf x.state p) false⟩
      ⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩ := by
  obtain ⟨s, ℓ⟩ := x
  obtain ⟨t, m⟩ := y
  have h1 : Function.update (Function.update ℓ (D.circleOf s p) false) (D.circleOf s p) true =
      ℓ := by
    rw [Function.update_idem, ← hx, Function.update_eq_self]
  have h2 : Function.update (Function.update m (D.circleOf t p) false) (D.circleOf t p) true =
      m := by
    rw [Function.update_idem, ← hy, Function.update_eq_self]
  have key := PlanarCube.incidence_update_marked hD p
    ⟨s, Function.update ℓ (D.circleOf s p) false⟩ ⟨t, Function.update m (D.circleOf t p) false⟩
    (Function.update_self ..) (Function.update_self ..)
  simp only [h1, h2] at key
  rw [incidence_eq_planarCube hD, incidence_eq_planarCube hD]
  exact key

/-- For a planar diagram the restriction of chains to the enhanced states whose circle through
the arc `p` is labelled `1` is a chain map from the Khovanov complex to the reduced complex: to
the functions on these states with the linear map `d` whose matrix consists of the incidence
numbers between them. -/
theorem differential_comp_val (hD : D.IsPlanar) (p : D.Edge)
    (d : ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (hd : ∀ g y, d g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R)) (f : EnhancedState D → R) :
    d (fun z => f z.1) = fun z => differential R D f z.1 := by
  classical
  funext y
  have h1 : differential R D f y.1
      = ∑ x : EnhancedState D, f x * ((incidence D x y.1 : ℤ) : R) := rfl
  rw [h1, hd,
    ← Fintype.sum_subtype_add_sum_subtype
      (fun x : EnhancedState D => x.label (D.circleOf x.state p) = false)
      (fun x => f x * ((incidence D x y.1 : ℤ) : R))]
  have h2 : ∑ x : {x : EnhancedState D // ¬ x.label (D.circleOf x.state p) = false},
      f x.1 * ((incidence D x.1 y.1 : ℤ) : R) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    have hx : x.1.label (D.circleOf x.1.state p) = true := by simpa using x.2
    rw [incidence_marked_eq_zero hD p x.1 y.1 hx y.2, Int.cast_zero, mul_zero]
  rw [h2, add_zero]

/-- For a planar diagram multiplication by `x` at the marked point is a chain map from the
reduced complex to the Khovanov complex. -/
theorem differential_markedLift (hD : D.IsPlanar) (p : D.Edge)
    (d : ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (hd : ∀ g y, d g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R))
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) :
    differential R D (markedLift R D p g) = markedLift R D p (d g) := by
  classical
  funext y
  rw [differential_apply]
  by_cases hy : y.label (D.circleOf y.state p) = true
  · have e : markedLift R D p (d g) y =
        ∑ x' : {x : EnhancedState D // x.label (D.circleOf x.state p) = false},
          g x' * ((incidence D x'.1
            ⟨y.state, Function.update y.label (D.circleOf y.state p) false⟩ : ℤ) : R) := by
      rw [markedLift_apply, if_pos hy, hd]
    rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : EnhancedState D => x.label (D.circleOf x.state p) = true)]
    have hz : ∑ x ∈ Finset.univ.filter
        (fun x : EnhancedState D => ¬ x.label (D.circleOf x.state p) = true),
        markedLift R D p g x * (incidence D x y : R) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_filter] at hx
      rw [markedLift_apply, if_neg hx.2, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_nbij'
      (fun x => ⟨⟨x.state, Function.update x.label (D.circleOf x.state p) false⟩,
        Function.update_self ..⟩)
      (fun x' => ⟨x'.1.state, Function.update x'.1.label (D.circleOf x'.1.state p) true⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_univ _
    · intro x' _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Function.update_self ..⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      obtain ⟨s, ℓ⟩ := x
      have h : Function.update ℓ (D.circleOf s p) true = ℓ := by
        rw [← hx.2, Function.update_eq_self]
      show (⟨s, Function.update (Function.update ℓ (D.circleOf s p) false) (D.circleOf s p)
        true⟩ : EnhancedState D) = ⟨s, ℓ⟩
      rw [Function.update_idem, h]
    · intro x' _
      obtain ⟨⟨s, ℓ⟩, hx'⟩ := x'
      change ℓ (D.circleOf s p) = false at hx'
      have h : Function.update ℓ (D.circleOf s p) false = ℓ := by
        rw [← hx', Function.update_eq_self]
      apply Subtype.ext
      show (⟨s, Function.update (Function.update ℓ (D.circleOf s p) true) (D.circleOf s p)
        false⟩ : EnhancedState D) = ⟨s, ℓ⟩
      rw [Function.update_idem, h]
    · intro x hx
      rw [Finset.mem_filter] at hx
      rw [markedLift_apply, if_pos hx.2, incidence_eq_update_marked hD p x y hx.2 hy]
  · rw [markedLift_apply, if_neg hy]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.label (D.circleOf x.state p) = true
    · have hy' : y.label (D.circleOf y.state p) = false := by simpa using hy
      rw [incidence_marked_eq_zero hD p x y hx hy', Int.cast_zero, mul_zero]
    · rw [markedLift_apply, if_neg hx, zero_mul]

/-- In a ring in which `2 = 0`, moving the marked point from `p` to `q` and back is the
identity. -/
theorem moveMarked_moveMarked (h2 : (2 : R) = 0) (p q : D.Edge)
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) :
    moveMarked R D q p (moveMarked R D p q g) = g := by
  have h3 := markedLift_relabelSum_add h2 q (relabelSum R D (markedLift R D p g))
  have h0 : markedLift R D q
      (fun z : {x : EnhancedState D // x.label (D.circleOf x.state q) = false} =>
        (0 : EnhancedState D → R) z.1) = 0 :=
    map_zero _
  rw [relabelSum_relabelSum h2, h0, zero_add] at h3
  show (fun z : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} =>
    relabelSum R D (markedLift R D q
      fun w : {x : EnhancedState D // x.label (D.circleOf x.state q) = false} =>
        relabelSum R D (markedLift R D p g) w.1) z.1) = g
  rw [h3]
  exact relabelSum_markedLift_val p g

/-- For a planar diagram and a ring in which `2 = 0`, moving the marked point is a chain map of
the reduced complexes: of the functions on the enhanced states whose circle through `p`, or
through `q`, is labelled `1`, with the linear maps whose matrices consist of the incidence numbers
between these states. -/
theorem moveMarked_comm (h2 : (2 : R) = 0) (hD : D.IsPlanar) (p q : D.Edge)
    (dp : ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (hdp : ∀ g y, dp g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R))
    (dq : ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R))
    (hdq : ∀ g y, dq g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R))
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) :
    dq (moveMarked R D p q g) = moveMarked R D p q (dp g) := by
  show dq (fun z => relabelSum R D (markedLift R D p g) z.1) =
    fun z : {x : EnhancedState D // x.label (D.circleOf x.state q) = false} =>
      relabelSum R D (markedLift R D p (dp g)) z.1
  rw [differential_comp_val hD q dq hdq, differential_relabelSum h2 hD,
    differential_markedLift hD p dp hdp]

/-- Moving the marked point preserves the height and the degree in the reduced complex, the
degree of the enhanced state lowered by one. -/
theorem moveMarked_ne_zero (p q : D.Edge) (i j : ℤ)
    (g : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R)
    (hg : ∀ x, g x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j)
    (z : {x : EnhancedState D // x.label (D.circleOf x.state q) = false})
    (hz : moveMarked R D p q g z ≠ 0) : z.1.height = i ∧ z.1.qDegree - 1 = j := by
  classical
  obtain ⟨⟨s, ℓ⟩, hzq⟩ := z
  have e : moveMarked R D p q g ⟨⟨s, ℓ⟩, hzq⟩ = ∑ b : D.Circle s, if ℓ b = true then 0 else
      (if Function.update ℓ b true (D.circleOf s p) = true then
        g ⟨⟨s, Function.update (Function.update ℓ b true) (D.circleOf s p) false⟩,
          Function.update_self ..⟩ else 0) :=
    rfl
  rw [e] at hz
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  by_cases h1 : ℓ b = true
  · rw [if_pos h1] at hb
    exact absurd rfl hb
  rw [if_neg h1] at hb
  by_cases h3 : Function.update ℓ b true (D.circleOf s p) = true
  swap
  · rw [if_neg h3] at hb
    exact absurd rfl hb
  rw [if_pos h3] at hb
  obtain ⟨hh, hd⟩ := hg _ hb
  refine ⟨hh, ?_⟩
  have h1' : ℓ b = false := by simpa using h1
  have q1 := EnhancedState.qDegree_update D s (Function.update ℓ b true) (D.circleOf s p)
  have q2 := EnhancedState.qDegree_update D s ℓ b
  have e1 : Function.update (Function.update ℓ b true) (D.circleOf s p) true =
      Function.update ℓ b true := Function.update_eq_self_iff.2 h3.symm
  have e2 : Function.update ℓ b false = ℓ := Function.update_eq_self_iff.2 h1'.symm
  rw [e1] at q1
  rw [e2] at q2
  show EnhancedState.qDegree (⟨s, ℓ⟩ : EnhancedState D) - 1 = j
  have hd' : EnhancedState.qDegree (⟨s, Function.update (Function.update ℓ b true)
      (D.circleOf s p) false⟩ : EnhancedState D) - 1 = j := hd
  omega

/-- In a ring in which `2 = 0`, moving the marked point carries the chains of height `i` and
degree `j` of the reduced complex at `p` onto those of the reduced complex at `q`. -/
theorem map_moveMarked (h2 : (2 : R) = 0) (p q : D.Edge) (i j : ℤ)
    (A : Submodule R ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (A' : Submodule R ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R))
    (hA : ∀ f, f ∈ A ↔ ∀ x, f x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j)
    (hA' : ∀ f, f ∈ A' ↔ ∀ x, f x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j) :
    A.map (moveMarked R D p q) = A' := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact (hA' _).2 (moveMarked_ne_zero p q i j g ((hA g).1 hg))
  · intro g hg
    exact ⟨moveMarked R D q p g, (hA _).2 (moveMarked_ne_zero q p i j g ((hA' g).1 hg)),
      moveMarked_moveMarked h2 q p g⟩

/-- **Modulo 2 the reduced Khovanov homology does not depend on the marked point.**  Let `D` be
a planar diagram with arcs `p` and `q` and `R` a commutative ring in which `2 = 0`.  On the
functions on the enhanced states whose circle through `p` is labelled `1` let `dp` be the linear
map whose matrix consists of the incidence numbers between these states, and let `A` and `B` be
the submodules of the functions supported on the states of height `i` and `i'` whose degree,
lowered by one, is `j`; likewise `dq`, `A'` and `B'` for `q`.  Then the cycles of `dp` in `A`
modulo the boundaries of `B` form the same module as the cycles of `dq` in `A'` modulo the
boundaries of `B'`. -/
theorem nonempty_subquotient_marked_linearEquiv_of_two_eq_zero (h2 : (2 : R) = 0)
    (hD : D.IsPlanar) (p q : D.Edge)
    (dp : ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (hdp : ∀ g y, dp g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R))
    (dq : ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R) →ₗ[R]
      ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R))
    (hdq : ∀ g y, dq g y = ∑ x, g x * ((incidence D x.1 y.1 : ℤ) : R)) (i i' j : ℤ)
    (A B : Submodule R ({x : EnhancedState D // x.label (D.circleOf x.state p) = false} → R))
    (A' B' : Submodule R ({x : EnhancedState D // x.label (D.circleOf x.state q) = false} → R))
    (hA : ∀ f, f ∈ A ↔ ∀ x, f x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j)
    (hB : ∀ f, f ∈ B ↔ ∀ x, f x ≠ 0 → x.1.height = i' ∧ x.1.qDegree - 1 = j)
    (hA' : ∀ f, f ∈ A' ↔ ∀ x, f x ≠ 0 → x.1.height = i ∧ x.1.qDegree - 1 = j)
    (hB' : ∀ f, f ∈ B' ↔ ∀ x, f x ≠ 0 → x.1.height = i' ∧ x.1.qDegree - 1 = j) :
    Nonempty (Submodule.subquotient (LinearMap.ker dp ⊓ A) (B.map dp) ≃ₗ[R]
      Submodule.subquotient (LinearMap.ker dq ⊓ A') (B'.map dq)) := by
  have key := Submodule.nonempty_subquotient_linearEquiv_of_injective dq dp (moveMarked R D p q)
    (Function.LeftInverse.injective (moveMarked_moveMarked h2 p q))
    (moveMarked_comm h2 hD p q dp hdp dq hdq) A B
  rw [map_moveMarked h2 p q i j A A' hA hA', map_moveMarked h2 p q i' j B B' hB hB'] at key
  exact key

end

end KhovanovB
