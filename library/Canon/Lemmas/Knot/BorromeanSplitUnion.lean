/-
The Borromean rings together with a distant round circle: a split link of four components in
the 3-sphere.
-/
import Canon.Knot.JSJDecomposition
import Canon.Lemmas.Knot.BorromeanRings
import Canon.Lemmas.Knot.HyperbolicNonSplit
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.UnitUnlink

/-!
# A split link with a hyperbolic split component

The Borromean rings `Knot.borromeanRings` lie in the part of the 3-sphere where the last
coordinate is at most `1 / 3` in absolute value.  The unit circle of the plane `z = 0` of `ℝ³`
with centre `(3, 0, 0)`, carried to the sphere by the inverse stereographic projection, lies
where the last coordinate is at least `3 / 5`.  So the two are disjoint and the round 2-sphere
`x₃ = 1 / 2` separates them: together they form a split link of four components, whose split
components are the three rings and the circle.

## Main definitions and results

* `Knot.Link.union`: the union of two links of a manifold with disjoint images.
* `Knot.farCircle`: the distant circle, a knot in the 3-sphere.
* `Knot.borromeanUnknot`: the link of the three rings and the circle.
* `Knot.isSplitComponent_borromeanUnknot_iff`: its split components are the set of the three
  rings and the circle.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace Knot

namespace Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {m n : ℕ}

/-- The union of two links of a manifold with disjoint images: the components of `L₁`, numbered
first, followed by the components of `L₂`. For two links of a normed space it is the link
`Knot.Link.append` of `Canon.Lemmas.Knot.LinkUnion`, with the same components. -/
def union (L₁ : Link I M m) (L₂ : Link I M n) (h : ∀ i j s t, L₁ i s ≠ L₂ j t) :
    Link I M (m + n) where
  isManifold := L₁.isManifold
  t2Space := L₁.t2Space
  toFun k := Fin.addCases (fun i => L₁ i) (fun j => L₂ j) k
  contMDiff' k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using L₁.contMDiff i
    · simpa using L₂.contMDiff j
  periodic' k := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa using L₁.periodic i
    · simpa using L₂.periodic j
  mfderiv_ne_zero' k t := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.addCases_left]
      exact L₁.mfderiv_ne_zero i t
    · rw [Fin.addCases_right]
      exact L₂.mfderiv_ne_zero j t
  injective' k l s t := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;>
      refine Fin.addCases (fun i' => ?_) (fun j' => ?_) l
    · intro e
      simp only [Fin.addCases_left] at e
      obtain ⟨rfl, hk⟩ := L₁.injective e
      exact ⟨rfl, hk⟩
    · intro e
      simp only [Fin.addCases_left, Fin.addCases_right] at e
      exact absurd e (h i j' s t)
    · intro e
      simp only [Fin.addCases_left, Fin.addCases_right] at e
      exact absurd e.symm (h i' j t s)
    · intro e
      simp only [Fin.addCases_right] at e
      obtain ⟨rfl, hk⟩ := L₂.injective e
      exact ⟨rfl, hk⟩

/-- The first components of a union are the components of the first link. -/
@[simp] theorem union_castAdd (L₁ : Link I M m) (L₂ : Link I M n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (i : Fin m) (t : ℝ) :
    L₁.union L₂ h (Fin.castAdd n i) t = L₁ i t := by
  change Fin.addCases (fun i => L₁ i) (fun j => L₂ j) (Fin.castAdd n i) t = L₁ i t
  rw [Fin.addCases_left]

/-- The last components of a union are the components of the second link. -/
@[simp] theorem union_natAdd (L₁ : Link I M m) (L₂ : Link I M n)
    (h : ∀ i j s t, L₁ i s ≠ L₂ j t) (j : Fin n) (t : ℝ) :
    L₁.union L₂ h (Fin.natAdd m j) t = L₂ j t := by
  change Fin.addCases (fun i => L₁ i) (fun j => L₂ j) (Fin.natAdd m j) t = L₂ j t
  rw [Fin.addCases_right]

end Link

open Link

/-- The unit circle of the plane `z = 0` of `ℝ³` with centre `(3, 0, 0)`, seen in the 3-sphere:
the second circle of the unlink of two unit circles, a knot. -/
def farCircle : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  (Knot.unlink 2).toSphere.component 1

/-- The last coordinate of a point of the Borromean rings has square at most `1 / 9`. -/
theorem borromeanRings_apply_three_sq_le (i : Fin 3) (s : ℝ) :
    ((borromeanRings i s : EuclideanSpace ℝ (Fin 4)) 3) ^ 2 ≤ 1 / 9 := by
  have h : (borromeanRings i s : EuclideanSpace ℝ (Fin 4)) 3 = borromeanHeight s := by
    change borromeanCurve i s 3 = borromeanHeight s
    fin_cases i
    · exact (borromeanCurve_zero_apply s).2.2.2
    · exact (borromeanCurve_one_apply s).2.2.2
    · exact (borromeanCurve_two_apply s).2.2.2
  rw [h]
  exact borromeanHeight_sq_le s

/-- The last coordinate of a point of the distant circle is at least `3 / 5`. -/
theorem three_fifths_le_farCircle_apply_three (j : Fin 1) (t : ℝ) :
    3 / 5 ≤ (farCircle j t : EuclideanSpace ℝ (Fin 4)) 3 := by
  have hx : (Knot.unlink 2) 1 t = unlinkCurve 1 t := rfl
  have hn : ‖(Knot.unlink 2) 1 t‖ ^ 2 = 10 + 6 * Real.cos t := by
    rw [hx, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h := Real.sin_sq_add_cos_sq t
    simp [unlinkCurve]
    nlinarith
  have h3 : (farCircle j t : EuclideanSpace ℝ (Fin 4)) 3 =
      (‖(Knot.unlink 2) 1 t‖ ^ 2 - 1) / (‖(Knot.unlink 2) 1 t‖ ^ 2 + 1) := by
    change ((Knot.unlink 2).toSphere 1 t : EuclideanSpace ℝ (Fin 4)) 3 = _
    rw [coe_toSphere_apply]
    rfl
  have hc := Real.neg_one_le_cos t
  rw [h3, hn, le_div_iff₀ (by linarith)]
  linarith

/-- The distant circle does not meet the Borromean rings. -/
theorem borromeanRings_ne_farCircle (i : Fin 3) (j : Fin 1) (s t : ℝ) :
    borromeanRings i s ≠ farCircle j t := by
  intro h
  have h1 := borromeanRings_apply_three_sq_le i s
  have h2 := three_fifths_le_farCircle_apply_three j t
  rw [h] at h1
  nlinarith

/-- The Borromean rings together with the distant circle: a link of four components in the
3-sphere, the three rings numbered first. -/
def borromeanUnknot : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (3 + 1) :=
  borromeanRings.union farCircle borromeanRings_ne_farCircle

/-- The first three components are the Borromean rings. -/
@[simp] theorem borromeanUnknot_castAdd (i : Fin 3) (t : ℝ) :
    borromeanUnknot (Fin.castAdd 1 i) t = borromeanRings i t :=
  union_castAdd borromeanRings farCircle borromeanRings_ne_farCircle i t

/-- The last component is the distant circle. -/
@[simp] theorem borromeanUnknot_natAdd (j : Fin 1) (t : ℝ) :
    borromeanUnknot (Fin.natAdd 3 j) t = farCircle j t :=
  union_natAdd borromeanRings farCircle borromeanRings_ne_farCircle j t

/-- The last component, as a knot, is the distant circle. -/
theorem component_borromeanUnknot_natAdd :
    borromeanUnknot.component (Fin.natAdd 3 0) = farCircle :=
  Link.ext fun j t => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact borromeanUnknot_natAdd 0 t

/-- The points of the link that lie on the first three components are the points of the
Borromean rings. -/
theorem biUnion_range_castAdd_borromeanUnknot :
    (⋃ k ∈ range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)), range (borromeanUnknot k)) =
      borromeanRings.carrier := by
  ext y
  simp only [mem_iUnion, mem_range, exists_prop, Link.mem_carrier]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, t, ht⟩
    exact ⟨i, t, by rwa [borromeanUnknot_castAdd] at ht⟩
  · rintro ⟨i, t, ht⟩
    exact ⟨_, ⟨i, rfl⟩, t, by rwa [borromeanUnknot_castAdd]⟩

/-- The number of a ring is not the number of the distant circle. -/
theorem castAdd_ne_natAdd_zero (k : Fin 3) : Fin.castAdd 1 k ≠ Fin.natAdd 3 (0 : Fin 1) := by
  intro h
  have h' : (k : ℕ) = 3 := by simpa using congrArg Fin.val h
  exact absurd h' (Nat.ne_of_lt k.2)

/-- A set of components that contains the distant circle and one of the rings is split: the
round sphere `x₃ = 1 / 2` separates the circle from the rings. -/
theorem isSplitOn_borromeanUnknot {s : Set (Fin (3 + 1))} {i : Fin 3}
    (hi : Fin.castAdd 1 i ∈ s) (h3 : Fin.natAdd 3 (0 : Fin 1) ∈ s) :
    borromeanUnknot.IsSplitOn s := by
  have hne := castAdd_ne_natAdd_zero
  refine ⟨Homeomorph.refl _, EuclideanSpace.single 3 (1 : ℝ), 1 / 2,
    range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)), ⟨_, hi, i, rfl⟩,
    ⟨_, h3, fun ⟨k, hk⟩ => hne k hk⟩, ?_, ?_⟩
  · rintro _ ⟨-, k, rfl⟩ t
    have h := borromeanRings_apply_three_sq_le k t
    rw [Homeomorph.refl_apply, borromeanUnknot_castAdd, EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul, id]
    nlinarith
  · intro k
    refine Fin.addCases (fun k' => ?_) (fun j => ?_) k
    · rintro ⟨-, hk⟩
      exact absurd ⟨k', rfl⟩ hk
    · rintro - t
      have h := three_fifths_le_farCircle_apply_three j t
      rw [Homeomorph.refl_apply, borromeanUnknot_natAdd, EuclideanSpace.inner_single_left]
      simp only [map_one, one_mul, id]
      linarith

/-- The three rings are not split inside the link of four components: the Borromean rings are a
non-split link. -/
theorem not_isSplitOn_borromeanUnknot_range_castAdd :
    ¬ borromeanUnknot.IsSplitOn (range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1))) := by
  rintro ⟨h, v, c, a, ⟨_, ⟨i, rfl⟩, hia⟩, ⟨_, ⟨j, rfl⟩, hja⟩, h1, h2⟩
  refine not_isSplitOn_univ_borromeanRings
    ⟨h, v, c, Fin.castAdd 1 ⁻¹' a, ⟨i, mem_univ _, hia⟩, ⟨j, mem_univ _, hja⟩,
      fun k hk t => ?_, fun k hk t => ?_⟩
  · have := h1 (Fin.castAdd 1 k) ⟨⟨k, rfl⟩, hk.2⟩ t
    rwa [borromeanUnknot_castAdd] at this
  · have := h2 (Fin.castAdd 1 k) ⟨⟨k, rfl⟩, hk.2⟩ t
    rwa [borromeanUnknot_castAdd] at this

/-- **The split components of the Borromean rings with a distant circle** are the set of the
three rings and the circle alone. -/
theorem isSplitComponent_borromeanUnknot_iff (s : Set (Fin (3 + 1))) :
    borromeanUnknot.IsSplitComponent s ↔
      s = range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)) ∨ s = {Fin.natAdd 3 (0 : Fin 1)} := by
  have hne := castAdd_ne_natAdd_zero
  have hB := not_isSplitOn_borromeanUnknot_range_castAdd
  have hU : ¬ borromeanUnknot.IsSplitOn {Fin.natAdd 3 (0 : Fin 1)} := by
    rintro ⟨h, v, c, a, ⟨i, hi⟩, ⟨j, hj⟩, -, -⟩
    obtain rfl : i = j := (mem_singleton_iff.1 hi.1).trans (mem_singleton_iff.1 hj.1).symm
    exact hj.2 hi.2
  have key : ∀ t : Set (Fin (3 + 1)), ¬ borromeanUnknot.IsSplitOn t →
      t ⊆ range (Fin.castAdd 1 : Fin 3 → Fin (3 + 1)) ∨ t ⊆ {Fin.natAdd 3 (0 : Fin 1)} := by
    intro t ht
    by_cases h3 : Fin.natAdd 3 (0 : Fin 1) ∈ t
    · refine Or.inr fun k => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · intro hk
        exact absurd (isSplitOn_borromeanUnknot hk h3) ht
      · intro _
        rw [Subsingleton.elim j 0]
        exact mem_singleton _
    · refine Or.inl fun k => ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · intro _
        exact ⟨i, rfl⟩
      · intro hk
        rw [Subsingleton.elim j 0] at hk
        exact absurd hk h3
  constructor
  · intro hs
    obtain ⟨hp, hmax⟩ := hs
    rcases key s hp with h | h
    · exact Or.inl (subset_antisymm h (hmax hB h))
    · exact Or.inr (subset_antisymm h (hmax hU h))
  · rintro (rfl | rfl)
    · refine ⟨hB, fun t ht hle => ?_⟩
      rcases key t ht with h | h
      · exact h
      · exact absurd (mem_singleton_iff.1 (h (hle ⟨0, rfl⟩))) (hne 0)
    · refine ⟨hU, fun t ht hle => ?_⟩
      rcases key t ht with h | h
      · obtain ⟨k, hk⟩ := h (hle (mem_singleton _))
        exact absurd hk (hne k)
      · exact h

end Knot
