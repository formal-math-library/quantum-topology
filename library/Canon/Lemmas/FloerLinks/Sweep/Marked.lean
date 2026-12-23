/-
The degree of a state at one crossing and maps that do not lower it.
-/
import Canon.LinkPoly.FoamEvaluation.ColouredInvariant
import Canon.Lemmas.FloerLinks.Sweep.Filtered

/-!
# Filtrations by the crossings of a diagram

The homological degree of a state is the sum of its degrees at the crossings.  So an endomorphism
of a diagram by components that lowers none of these and keeps the degree is diagonal, and one
that lowers the degree is zero.  In particular a map that is homotopic to zero by such a homotopy
is zero, as the homotopy is.

* `FloerLinks.Sweep.crossingDegree`: the degree of a state at one crossing.
* `FloerLinks.Sweep.eq_zero_of_ne`: maps of degree zero are diagonal.
* `FloerLinks.Sweep.eq_zero_of_lt`: maps of negative degree vanish.
* `FloerLinks.Sweep.sum_crossingDegree_inner`: crossings made in a move have total degree
  zero.
-/

open GlFoam

namespace FloerLinks.Sweep

variable {D : DrawnDiagram}

/-- The degree of a state at the crossing `c`. -/
noncomputable def crossingDegree (D : DrawnDiagram) (c : Fin D.numCrossings) (r : D.State) : ℤ :=
  -(D.crossingSign c * (r c : ℕ))

/-- The degree of a state is the sum of its degrees at the crossings. -/
theorem stateDegree_eq_sum (r : D.State) : D.stateDegree r = ∑ c, crossingDegree D c r := by
  simp [DrawnDiagram.stateDegree, crossingDegree, Finset.sum_neg_distrib]

/-- States with the same degree at every crossing are equal. -/
theorem eq_of_crossingDegree {r r' : D.State}
    (h : ∀ c, crossingDegree D c r = crossingDegree D c r') : r = r' :=
  funext fun c => Fin.ext <| by
    have hc := h c
    simp only [crossingDegree, DrawnDiagram.crossingSign] at hc
    split_ifs at hc <;> omega

variable {R : Type*} [CommRing R] {A : D.State → Type*} [∀ r, AddCommGroup (A r)]
  [∀ r, Module R (A r)] {f : ∀ r r', A r →ₗ[R] A r'}

/-- **Negative degree.**  A map that lowers the degree of a state and that at no crossing is zero. -/
theorem eq_zero_of_lt (hf : ∀ c, IsMonotone (crossingDegree D c) (crossingDegree D c) f)
    {r r' : D.State} (h : D.stateDegree r' < D.stateDegree r) : f r r' = 0 := by
  by_contra hne
  refine h.not_ge ?_
  rw [stateDegree_eq_sum, stateDegree_eq_sum]
  exact Finset.sum_le_sum fun c _ => (hf c).le hne

/-- **Degree zero.**  A map that keeps the degree and lowers that at no crossing is diagonal. -/
theorem eq_zero_of_ne (hf : ∀ c, IsMonotone (crossingDegree D c) (crossingDegree D c) f)
    {r r' : D.State} (h : D.stateDegree r' = D.stateDegree r) (hr : r ≠ r') : f r r' = 0 := by
  by_contra hne
  rw [stateDegree_eq_sum, stateDegree_eq_sum, eq_comm,
    Finset.sum_eq_sum_iff_of_le fun c _ => (hf c).le hne] at h
  exact hr (eq_of_crossingDegree fun c => h c (Finset.mem_univ c))

/-- When two states of one degree agree in degree at the first `m` crossings and one diagram has no
others, those others of the second have total degree zero. -/
theorem sum_crossingDegree_inner {D' : DrawnDiagram} {r : D.State} {r' : D'.State}
    (hd : D'.stateDegree r' = D.stateDegree r) (ι : Fin D.numCrossings → Fin D'.numCrossings)
    (hι : Function.Injective ι)
    (hsame : ∀ c, crossingDegree D' (ι c) r' = crossingDegree D c r) :
    ∑ c ∈ Finset.univ.filter (· ∉ Set.range ι), crossingDegree D' c r' = 0 := by
  classical
  have himage : ∑ c ∈ Finset.univ.filter (· ∈ Set.range ι), crossingDegree D' c r' =
      ∑ c, crossingDegree D c r := by
    rw [show Finset.univ.filter (· ∈ Set.range ι) = Finset.univ.image ι by ext x; simp,
      Finset.sum_image fun a _ b _ h => hι h]
    exact Finset.sum_congr rfl fun c _ => hsame c
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ Set.range ι)
    fun c => crossingDegree D' c r'
  rw [himage, ← stateDegree_eq_sum, ← stateDegree_eq_sum, hd] at hsplit
  linarith

end FloerLinks.Sweep
