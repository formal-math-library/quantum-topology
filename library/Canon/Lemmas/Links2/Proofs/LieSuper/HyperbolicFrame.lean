import Canon.Lemmas.LieSuper.Kac.OspFrame
import Canon.Lemmas.Links2.Proofs.LieSuper.OspWedge
import Canon.Published2.Orthosymplectic.Frame
import Canon.Published2.SuperLinear.Coordinates
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Hyperbolic frames in coordinates

The proofs on the orthosymplectic Lie superalgebras work with matrices: on the coordinate space with
basis vectors of given degrees, for the bilinear form with a given Gram matrix.  There their
homogeneous vectors, hyperbolic frames, torus elements and root vectors are the official ones.

## Main results

* `Published2.Links.Orthosymplectic.homVec_eq`: homogeneous vectors.
* `Published2.Links.Orthosymplectic.ofHypFrame`: hyperbolic frames.
* `Published2.Links.Orthosymplectic.toLin'_D`, `Published2.Links.Orthosymplectic.toLin'_E`: torus
  elements and root vectors.
-/

open Matrix Published2.Orthosymplectic Published2.SuperLinear

noncomputable section

namespace Published2.Links.Orthosymplectic

variable {K : Type*} [Field K] {ι : Type*} {ε : ι → ZMod 2}

/-- **Homogeneous vectors agree.**  The vectors of degree `i` in the sense of the proofs are the
official part of degree `i` of the coordinate space. -/
theorem homVec_eq (ε : ι → ZMod 2) (i : ZMod 2) :
    LieSuper.homVec (K := K) ε i = coordinatePart K ε i :=
  rfl

variable [Fintype ι] [DecidableEq ι] {G : Matrix ι ι K} {r : ℕ}

/-- The values of the form with Gram matrix `G`. -/
theorem toBilin'_eq (u v : ι → K) : Matrix.toBilin' G u v = LieSuper.formPair G u v :=
  Matrix.toBilin'_apply' G u v

/-- A hyperbolic frame of the proofs as an official one.  The proofs number the vectors by all
natural numbers; the vectors with a number from `r` on are not part of the official frame of
rank `r`. -/
def ofHypFrame (F : LieSuper.HypFrame ε G r) :
    HyperbolicFrame (coordinateSpace K ε) (Matrix.toBilin' G) r where
  degree l := F.par l
  p l := F.P l
  q l := F.Q l
  p_mem l := F.P_mem l
  q_mem l := F.Q_mem l
  form_p_p l m := (toBilin'_eq _ _).trans (F.formPair_P_P l m)
  form_q_q l m := (toBilin'_eq _ _).trans (F.formPair_Q_Q l m)
  form_q_p l m := (toBilin'_eq _ _).trans ((F.formPair_Q_P l m).trans (by simp [Fin.ext_iff]))

/-- **Hyperbolic frames agree.**  Every official hyperbolic frame of the coordinate space comes from
one of the proofs. -/
theorem surjective_ofHypFrame :
    Function.Surjective (ofHypFrame (ε := ε) (G := G) (r := r)) := by
  rintro ⟨d, p, q, hp, hq, hpp, hqq, hqp⟩
  refine ⟨{
    P := fun l => if h : l < r then p ⟨l, h⟩ else 0
    Q := fun l => if h : l < r then q ⟨l, h⟩ else 0
    par := fun l => if h : l < r then d ⟨l, h⟩ else 0
    P_mem := fun l => ?_
    Q_mem := fun l => ?_
    formPair_P_P := fun i j => ?_
    formPair_Q_Q := fun i j => ?_
    formPair_Q_P := fun i j => ?_ }, ?_⟩
  · split_ifs with h
    exacts [hp _, zero_mem _]
  · split_ifs with h
    exacts [hq _, zero_mem _]
  · rw [← toBilin'_eq]
    split_ifs
    exacts [hpp _ _, map_zero _, LinearMap.map_zero₂ _ _, map_zero _]
  · rw [← toBilin'_eq]
    split_ifs
    exacts [hqq _ _, map_zero _, LinearMap.map_zero₂ _ _, map_zero _]
  · rw [← toBilin'_eq]
    by_cases hi : i < r
    · by_cases hj : j < r
      · rw [dif_pos hi, dif_pos hj, hqp]
        simp [hi]
      · rw [dif_neg hj, map_zero, if_neg]
        rintro ⟨rfl, -⟩
        exact hj hi
    · rw [dif_neg hi, LinearMap.map_zero₂, if_neg fun h => hi h.2]
  · simp [ofHypFrame]

/-- **Torus elements agree**: the matrix `P l ∧ Q l` of the proofs is that of the official torus
element, for `l < r`. -/
theorem toLin'_D (F : LieSuper.HypFrame ε G r) (l : Fin r) :
    Matrix.toLin' (F.D l) = (ofHypFrame F).torusElement l :=
  Links.LieSuper.toLin'_wedge G _ _ _ _

/-- **Root vectors agree**: the matrix `P l ∧ Q (l + 1)` of the proofs, for the simple root
`x l - x (l + 1)`, is that of the official root vector, for `l + 1 < r`. -/
theorem toLin'_E (F : LieSuper.HypFrame ε G r) (l : ℕ) (h : l + 1 < r) :
    Matrix.toLin' (F.E l) = (ofHypFrame F).rootVector ⟨l, by omega⟩ ⟨l + 1, h⟩ :=
  Links.LieSuper.toLin'_wedge G _ _ _ _

end Published2.Links.Orthosymplectic
