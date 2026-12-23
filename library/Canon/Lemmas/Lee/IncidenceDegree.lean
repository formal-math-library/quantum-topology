/-
Degrees of the entries of Lee's differential.
-/
import Canon.Lemmas.Khovanov.Incidence
import Canon.Lemmas.Lee.Canonical

/-!
# Degrees of the entries of Lee's differential

## Main results

* `KhovanovB.degree_of_leeIncidence_ne_zero`
* `KhovanovB.leeIncidence_eq_incidence`
* `KhovanovB.leeCanonicalCycle_height`
-/

namespace KhovanovB

open Diagram Module

variable {D : PD}

/-- Lee's matrix of incidence agrees with Khovanov's between states of the same degree, and its
other entries raise the degree by four. -/
theorem leeIncidence_eq_incidence (hD : D.IsPlanar) (x y : EnhancedState D)
    (h : y.qDegree ≠ x.qDegree + 4) : leeIncidence D x y = incidence D x y := by
  let m : Bool → Bool → Bool → ℤ := fun a b c => leeMulCoeff a b c - mulCoeff a b c
  let Δ : Bool → Bool → Bool → ℤ := fun a b c => leeComulCoeff a b c - comulCoeff a b c
  have hlin : cubeIncidence m Δ D x y = leeIncidence D x y - incidence D x y := by
    unfold leeIncidence incidence cubeIncidence
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub]
    congr 1
    unfold edgeIncidence
    split_ifs <;> simp [m, Δ]
  have hzero : cubeIncidence m Δ D x y = 0 := by
    by_contra hne
    rw [cubeIncidence_eq_of_isPlanar hD] at hne
    obtain ⟨c, hc, hy, hcase⟩ := CubeDegree.labelSum_of_cubeIncidence_ne_zero D.circleOf _ _
      D.circleOf_surjective (mergeOrSplit_of_isPlanar hD) m Δ
      (fun b => if b then (-1 : ℤ) else 1) hne
    have hh := CubeDegree.height_of_update hc hy
    refine h ?_
    rw [qDegree_eq_cube, qDegree_eq_cube]
    unfold CubeDegree.qDegree
    have key : ∀ a b c : Bool, (m a b c ≠ 0 → (a, b, c) = (true, true, false)) ∧
        (Δ a b c ≠ 0 → (a, b, c) = (true, false, false)) := by
      simp only [m, Δ]
      decide
    rcases hcase with ⟨hne', hsum⟩ | ⟨hne', hsum⟩
    · obtain ⟨h1, h2, h3⟩ := by simpa using (key _ _ _).1 hne'
      rw [h1, h2, h3] at hsum
      simp only [if_true, Bool.false_eq_true, if_false] at hsum
      omega
    · obtain ⟨h1, h2, h3⟩ := by simpa using (key _ _ _).2 hne'
      rw [h1, h2, h3] at hsum
      simp only [if_true, Bool.false_eq_true, if_false] at hsum
      omega
  rw [hzero] at hlin
  omega

/-- A nonzero entry of Lee's differential of a planar diagram raises the height by one and keeps
the degree or raises it by four. -/
theorem degree_of_leeIncidence_ne_zero (hD : D.IsPlanar) {x y : EnhancedState D}
    (h : leeIncidence D x y ≠ 0) :
    y.height = x.height + 1 ∧ (y.qDegree = x.qDegree ∨ y.qDegree = x.qDegree + 4) := by
  unfold leeIncidence at h
  rw [cubeIncidence_eq_of_isPlanar hD] at h
  have key := CubeDegree.qDegree_of_cubeIncidence_ne_zero D.circleOf _ _ D.circleOf_surjective
    (mergeOrSplit_of_isPlanar hD) leeMulCoeff leeComulCoeff (by decide) (by decide) h
  rw [qDegree_eq_cube, qDegree_eq_cube, height_eq_cube, height_eq_cube]
  exact key

/-- The idempotent of a colouring is supported on the labellings of its state. -/
theorem leeCanonicalCycle_height (x y : EnhancedState D) (h : leeCanonicalCycle x y ≠ 0) :
    y.height = x.height := by
  by_contra hne
  apply h
  unfold leeCanonicalCycle LeeCube.canonicalCycle LeeCube.charInv
  refine Matrix.blockDiagonal'_apply_ne _ _ _ fun hs => hne ?_
  unfold EnhancedState.height
  exact congrArg (fun s : D.State => ((Finset.univ.filter fun c => s c = true).card : ℤ)) hs.symm

end KhovanovB
