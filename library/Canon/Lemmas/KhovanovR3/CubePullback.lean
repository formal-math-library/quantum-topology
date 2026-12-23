/-
A cube of circles read through a bijection of its crossings.
-/
import Canon.Lemmas.Khovanov.CubeDegree
import Canon.Lemmas.Khovanov.BigonCube

/-!
# Relabelling the crossings of a cube of circles

A cube of circles on the crossings `ι'` (see `Canon.Lemmas.Khovanov.BigonCube`) can be read on
another set `ι` of crossings through a bijection `e : ι ≃ ι'`: the state `s` of the new cube is
the state `s ∘ e.symm` of the old one, with the same points and circles, and the marked points at
the crossing `c` are those at `e c`.  The generators of the two cubes correspond, incidence
functions, the property that every edge merges two circles or splits one, and the degrees are
carried along.

## Main definitions and results

* `KhovanovR3.pullCirc`, `KhovanovR3.pullCircle`: the circles of the relabelled cube.
* `KhovanovR3.push`: the bijection from the generators of the relabelled cube to the generators
  of the original one.
* `KhovanovR3.isCubeIncidence_pull`: an incidence function of the original cube gives one of the
  relabelled cube, with the signs read through the bijection.
* `KhovanovR3.mergeOrSplit_pull`: every edge of the relabelled cube merges or splits.
* `KhovanovR3.height_push`, `KhovanovR3.labelSum_push`, `KhovanovR3.qDegree_push`: the bijection
  of generators preserves the number of crossings resolved by `1`, the sums of weights of the
  labels, and the degree.
-/

namespace KhovanovR3

open Function ReidemeisterII KhovanovB KhovanovB.CubeCommutes

variable {Λ : Type*} [CommRing Λ]

section General

variable {ι ι' X' : Type*} (e : ι ≃ ι')

/-- The circles of the relabelled cube: those of the state `s ∘ e.symm` of the original cube. -/
abbrev pullCirc (Circ' : (ι' → Bool) → Type*) (s : ι → Bool) : Type _ :=
  Circ' (s ∘ e.symm)

/-- The circle through a point in a state of the relabelled cube. -/
abbrev pullCircle {Circ' : (ι' → Bool) → Type*} (circ' : ∀ s, X' → Circ' s) (s : ι → Bool) :
    X' → pullCirc e Circ' s :=
  circ' (s ∘ e.symm)

/-- The states of the relabelled cube are the states of the original cube. -/
def pushState : (ι → Bool) ≃ (ι' → Bool) where
  toFun s := s ∘ e.symm
  invFun s' := s' ∘ e
  left_inv s := by
    funext c
    simp
  right_inv s' := by
    funext c
    simp

/-- The generators of the relabelled cube are the generators of the original cube: the state `s`
becomes `s ∘ e.symm` and the labels of the circles are kept. -/
def push (Circ' : (ι' → Bool) → Type*) : Gen (pullCirc e Circ') ≃ Gen Circ' :=
  Equiv.sigmaCongrLeft (β := fun s' => Circ' s' → Bool) (pushState e)

variable {Circ' : (ι' → Bool) → Type*}

/-- The state of the image of a generator of the relabelled cube. -/
theorem push_fst (x : Gen (pullCirc e Circ')) : (push e Circ' x).1 = x.1 ∘ e.symm :=
  rfl

variable {circ' : ∀ s, X' → Circ' s} {p' q' : ι' → X'}

/-- Every circle of a state of the relabelled cube passes through a point, if this holds in the
original cube. -/
theorem surjective_pullCircle (hsurj : ∀ s', Surjective (circ' s')) (s : ι → Bool) :
    Surjective (pullCircle e circ' s) :=
  hsurj (s ∘ e.symm)

variable [DecidableEq ι] [DecidableEq ι']

/-- Changing a state at a crossing, read through a bijection of the crossings. -/
theorem update_comp_equiv_symm (s : ι → Bool) (c : ι) (b : Bool) :
    update s c b ∘ e.symm = update (s ∘ e.symm) (e c) b :=
  update_comp_equiv s e.symm c b

/-- Two states of the relabelled cube differ along an edge at `c` when the corresponding states
of the original cube differ along an edge at `e c`. -/
theorem eq_update_of_comp_symm {s t : ι → Bool} {c : ι} {b : Bool}
    (h : t ∘ e.symm = update (s ∘ e.symm) (e c) b) : t = update s c b := by
  rw [← update_comp_equiv_symm] at h
  funext k
  have := congrFun h (e k)
  simpa using this

/-- **Every edge of the relabelled cube merges or splits**, if every edge of the original cube
does. -/
theorem mergeOrSplit_pull
    (hMS : ∀ (s' : ι' → Bool) (c' : ι'), s' c' = false →
      MergeOrSplit (circ' s') (circ' (update s' c' true)) (p' c') (q' c'))
    (s : ι → Bool) (c : ι) (hc : s c = false) :
    MergeOrSplit (pullCircle e circ' s) (pullCircle e circ' (update s c true)) ((p' ∘ e) c)
      ((q' ∘ e) c) := by
  have h := hMS (s ∘ e.symm) (e c) (by rw [comp_apply, Equiv.symm_apply_apply, hc])
  rw [← update_comp_equiv_symm] at h
  exact h

/-- **An incidence function of the relabelled cube.**  An incidence function of the original
cube, evaluated on the corresponding generators, is an incidence function of the relabelled cube
for the same structure constants and the signs read through the bijection of the crossings. -/
theorem isCubeIncidence_pull {m Δ : Bool → Bool → Bool → Λ} {sgn' : (ι' → Bool) → ι' → Λ}
    {inc' : Gen Circ' → Gen Circ' → Λ} (hI : IsCubeIncidence circ' p' q' m Δ sgn' inc') :
    IsCubeIncidence (pullCircle e circ') (p' ∘ e) (q' ∘ e) m Δ
      (fun s c => sgn' (s ∘ e.symm) (e c))
      (fun x y => inc' (push e Circ' x) (push e Circ' y)) where
  support := fun x y h => by
    obtain ⟨c', hc', hy⟩ := hI.support _ _ h
    refine ⟨e.symm c', hc', eq_update_of_comp_symm e ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hy
  of_not_agree := fun x y c hc hy hag => by
    refine hI.of_not_agree _ _ (e c) ?_ ?_ hag
    · show x.1 (e.symm (e c)) = false
      rw [Equiv.symm_apply_apply, hc]
    · show y.1 ∘ e.symm = update (x.1 ∘ e.symm) (e c) true
      rw [hy, update_comp_equiv_symm]
  split := fun x y c hc hy hag hpq => by
    refine hI.split _ _ (e c) ?_ ?_ hag hpq
    · show x.1 (e.symm (e c)) = false
      rw [Equiv.symm_apply_apply, hc]
    · show y.1 ∘ e.symm = update (x.1 ∘ e.symm) (e c) true
      rw [hy, update_comp_equiv_symm]
  merge := fun x y c hc hy hag hpq => by
    refine hI.merge _ _ (e c) ?_ ?_ hag hpq
    · show x.1 (e.symm (e c)) = false
      rw [Equiv.symm_apply_apply, hc]
    · show y.1 ∘ e.symm = update (x.1 ∘ e.symm) (e c) true
      rw [hy, update_comp_equiv_symm]

end General

section Degree

variable {n n' : ℕ} (e : Fin n ≃ Fin n') {Circ' : (Fin n' → Bool) → Type*}

/-- The bijection of generators preserves the number of crossings resolved by `1`. -/
theorem height_push (x : Gen (pullCirc e Circ')) :
    CubeDegree.height (push e Circ' x) = CubeDegree.height x := by
  unfold CubeDegree.height
  congr 1
  refine (Finset.card_bij (fun k _ => e k) ?_ ?_ ?_).symm
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [push_fst, comp_apply, Equiv.symm_apply_apply]
    exact hk
  · intro k _ k' _ h
    exact e.injective h
  · intro k' hk'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
    refine ⟨e.symm k', ?_, e.apply_symm_apply k'⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hk'

variable [∀ s, Fintype (Circ' s)]

/-- The bijection of generators preserves the sums of weights of the labels. -/
theorem labelSum_push (w : Bool → ℤ) (x : Gen (pullCirc e Circ')) :
    CubeDegree.labelSum w (push e Circ' x) = CubeDegree.labelSum w x :=
  rfl

/-- The bijection of generators preserves the degree. -/
theorem qDegree_push (x : Gen (pullCirc e Circ')) :
    CubeDegree.qDegree (push e Circ' x) = CubeDegree.qDegree x := by
  unfold CubeDegree.qDegree
  rw [labelSum_push, height_push]

end Degree

end KhovanovR3
