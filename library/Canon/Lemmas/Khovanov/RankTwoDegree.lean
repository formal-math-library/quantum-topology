/-
The degrees in the cube of resolutions of a graded rank two Frobenius system.
-/
import Canon.Lemmas.Homology.GradedMatrixHomotopy
import Canon.Lemmas.Khovanov.CubeDegree
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith

/-!
# Degrees in the cube of a graded rank two Frobenius system

Give the label `false` (the element `1`) the weight `1` and the label `true` (the element `X`)
the weight `-1`, so that `CubeDegree.qDegree` is the sum of the weights plus the height.  When
the structure constants of a multiplication and a comultiplication over a graded ring are
homogeneous of the change of weight, the incidence matrix of a cube of circles is homogeneous:
it raises the height by one and the entry at `x`, `y` has degree `qDegree y - qDegree x`.  So
the generator of `x` gets the degree `-qDegree x`, which puts `1` in degree `-1` and `X` in
degree `1` and lowers by the height, as in `V = A{-1}` and `V^{⊗ k}{-|v|}`.

## Main results

* `KhovanovB.RankTwo.isHomogeneous_incidence`: the incidence matrix is homogeneous.
* `KhovanovB.RankTwo.mulTable_mem`, `KhovanovB.RankTwo.comulTable_mem`: the tables of
  `K[X]/(X² - h X - t)` have these degrees when `h` and `t` have degrees two and four.
-/

universe u w

namespace KhovanovB

namespace RankTwo

open CubeCommutes CubeDegree

variable {K : Type u} [CommRing K] {σ : Type w} [SetLike σ K] [AddSubgroupClass σ K]
  (𝒜 : ℤ → σ) [GradedRing 𝒜]

/-- **The incidence matrix of a graded cube is homogeneous.**  If the structure constants `m`
and `Δ` are homogeneous of the change of the weights of the labels plus one, the signed sum over
the edges of the cube is homogeneous of height one for the height and minus the degree of the
enhanced states. -/
theorem isHomogeneous_incidence {n : ℕ} {X : Type*} [Fintype X] {Circ : (Fin n → Bool) → Type*}
    [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)] (circleOf : ∀ s, X → Circ s)
    (p q : Fin n → X) (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (m Δ : Bool → Bool → Bool → K)
    (hm : ∀ u v w, m u v w ∈
      𝒜 ((if w then -1 else 1) - (if u then -1 else 1) - (if v then -1 else 1) + 1))
    (hΔ : ∀ u v w, Δ u v w ∈
      𝒜 ((if v then -1 else 1) + (if w then -1 else 1) - (if u then -1 else 1) + 1))
    (sgn : (Fin n → Bool) → Fin n → ℤ)
    (inc : (Σ s : Fin n → Bool, Circ s → Bool) → (Σ s : Fin n → Bool, Circ s → Bool) → K)
    (hinc : ∀ x y, inc x y = ∑ c : Fin n,
      if x.1 c = false ∧ y.1 = Function.update x.1 c true ∧
          ∀ z : X, circleOf x.1 z ≠ circleOf x.1 (p c) → circleOf x.1 z ≠ circleOf x.1 (q c) →
            y.2 (circleOf y.1 z) = x.2 (circleOf x.1 z) then
        (sgn x.1 c : K) *
          (if circleOf x.1 (p c) = circleOf x.1 (q c) then
            Δ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c)))
          else
            m (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
      else 0) :
    GradedMatrix.IsHomogeneous 𝒜 (fun x => (height x, -qDegree x))
      (fun x => (height x, -qDegree x)) 1 (Matrix.of inc) := by
  intro x y
  constructor
  · show inc x y ∈ 𝒜 (-qDegree x - -qDegree y)
    rw [hinc, neg_sub_neg]
    refine sum_mem fun c _ => ?_
    split_ifs with hcond hpq
    · obtain ⟨hc, hy, hoff⟩ := hcond
      have hr := (hMS x.1 y.1 c hc hy).split hpq
      have hsum := Refines.sum_label hr (hsurj y.1) (hsurj x.1)
        (fun C => if y.2 C then (-1 : ℤ) else 1) (fun C => if x.2 C then (-1 : ℤ) else 1)
        fun z hz1 hz2 => by
          have hz : circleOf x.1 z ≠ circleOf x.1 (p c) := by
            intro hz
            rcases (hr.coarse_eq_iff z).1 hz with h1 | h1
            · exact hz1 h1
            · exact hz2 h1
          rw [hoff z hz (hpq ▸ hz)]
      have hh := height_of_update hc hy
      have h1 := SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (sgn x.1 c))
        (hΔ (x.2 (circleOf x.1 (p c))) (y.2 (circleOf y.1 (p c))) (y.2 (circleOf y.1 (q c))))
      convert h1 using 2
      simp only [qDegree, labelSum, hh]
      linarith [hsum]
    · obtain ⟨hc, hy, hoff⟩ := hcond
      have hr := (hMS x.1 y.1 c hc hy).merge hpq
      have hsum := Refines.sum_label hr (hsurj x.1) (hsurj y.1)
        (fun C => if x.2 C then (-1 : ℤ) else 1) (fun C => if y.2 C then (-1 : ℤ) else 1)
        fun z hz1 hz2 => by rw [hoff z hz1 hz2]
      have hh := height_of_update hc hy
      have h1 := SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (sgn x.1 c))
        (hm (x.2 (circleOf x.1 (p c))) (x.2 (circleOf x.1 (q c))) (y.2 (circleOf y.1 (p c))))
      convert h1 using 2
      simp only [qDegree, labelSum, hh]
      linarith [hsum]
    · exact zero_mem _
  · intro hne
    rw [Matrix.of_apply, hinc] at hne
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hc with hcond
    · exact height_of_update hcond.1 hcond.2.1
    · exact height_of_update hcond.1 hcond.2.1
    · exact absurd rfl hc

/-- The multiplication table of `K[X]/(X² - h X - t)` is homogeneous of the change of weight plus
one when `h` has degree two and `t` degree four. -/
theorem mulTable_mem {h t : K} (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (u v w : Bool) :
    (if u && v then (if w then h else t) else if w = (u || v) then 1 else 0) ∈
      𝒜 ((if w then -1 else 1) - (if u then -1 else 1) - (if v then -1 else 1) + 1) := by
  cases u <;> cases v <;> cases w <;>
    simp [hh, ht, SetLike.one_mem_graded, ZeroMemClass.zero_mem]

/-- The table of `Δ 1 = 1 ⊗ X + X ⊗ 1 - h 1 ⊗ 1`, `Δ X = X ⊗ X + t 1 ⊗ 1` is homogeneous of the
change of weight plus one when `h` has degree two and `t` degree four. -/
theorem comulTable_mem {h t : K} (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4) (u v w : Bool) :
    (if u then (if v && w then 1 else if !v && !w then t else 0)
      else if v != w then 1 else if !v && !w then -h else 0) ∈
      𝒜 ((if v then -1 else 1) + (if w then -1 else 1) - (if u then -1 else 1) + 1) := by
  cases u <;> cases v <;> cases w <;>
    simp [hh, ht, SetLike.one_mem_graded, ZeroMemClass.zero_mem]

end RankTwo

end KhovanovB
