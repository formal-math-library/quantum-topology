import Canon.Lemmas.GarsideBaxter.Polyhedron.Covering
import Mathlib.Algebra.Group.Action.Faithful
import Mathlib.Algebra.Order.Group.Int

/-!
# The flag complex of a set of simple elements in a group

For a set `I` of simple elements in a group, the flag complex has as faces the finite sets of
group elements any two of which differ by a simple element, on one side or the other. When a
degree is additive and positive on the simple elements other than `1`, these are the chains
`g, g x₁, g x₁ x₂, …` all of whose blocks are simple: the cover of an interval complex.

* `GarsideBaxter.Polyhedron.flag`: the complex.
* `GarsideBaxter.Polyhedron.exists_least_of_mem_flag`: a face has a least vertex.
-/

open Set

namespace GarsideBaxter.Polyhedron

variable {G : Type*} [Group G]

/-- The flag complex of a set `I` of simple elements: the finite sets of group elements any two
of which differ by an element of `I`, on one side or the other. -/
def flag (I : Set G) : PreAbstractSimplicialComplex G where
  faces := {σ | σ.Nonempty ∧ ∀ a ∈ σ, ∀ b ∈ σ, a⁻¹ * b ∈ I ∨ b⁻¹ * a ∈ I}
  isRelLowerSet_faces := fun _ ⟨hne, h⟩ =>
    ⟨hne, fun _ hsub hne' => ⟨hne', fun a ha b hb => h a (hsub ha) b (hsub hb)⟩⟩

/-- More simple elements give more faces. -/
theorem flag_mono {I J : Set G} (h : I ⊆ J) : flag I ≤ flag J :=
  fun _ ⟨hne, hσ⟩ => ⟨hne, fun a ha b hb => (hσ a ha b hb).imp (@h _) (@h _)⟩

/-- The flag complex contains the points. -/
theorem singleton_mem_flag {I : Set G} (h1 : (1 : G) ∈ I) (g : G) : {g} ∈ (flag I).faces :=
  ⟨Finset.singleton_nonempty g, fun a ha b hb => by
    rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb, inv_mul_cancel]
    exact .inl h1⟩

variable {I : Set G} {deg : G →* Multiplicative ℤ}

/-- The degree of a quotient is the difference of the degrees. -/
theorem toAdd_deg_inv_mul (deg : G →* Multiplicative ℤ) (a b : G) :
    (deg (a⁻¹ * b)).toAdd = (deg b).toAdd - (deg a).toAdd := by
  simp [neg_add_eq_sub]

/-- On a face, the order of the degrees tells on which side a quotient is simple. -/
theorem inv_mul_mem_of_deg_le (h1 : (1 : G) ∈ I) (hdeg : ∀ x ∈ I, x ≠ 1 → 0 < (deg x).toAdd)
    {σ : Finset G} (hσ : σ ∈ (flag I).faces) {a b : G} (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : (deg a).toAdd ≤ (deg b).toAdd) : a⁻¹ * b ∈ I := by
  rcases hσ.2 a ha b hb with h | h
  · exact h
  · by_cases hba : b⁻¹ * a = 1
    · rw [show a⁻¹ * b = 1 by rw [← inv_eq_one.2 hba, mul_inv_rev, inv_inv]]
      exact h1
    · have := hdeg _ h hba
      rw [toAdd_deg_inv_mul] at this
      omega

/-- Two vertices of a face of equal degree are equal. -/
theorem eq_of_deg_eq (hdeg : ∀ x ∈ I, x ≠ 1 → 0 < (deg x).toAdd)
    {σ : Finset G} (hσ : σ ∈ (flag I).faces) {a b : G} (ha : a ∈ σ) (hb : b ∈ σ)
    (hab : deg a = deg b) : a = b := by
  by_contra hne
  rcases hσ.2 a ha b hb with h | h
  · have := hdeg _ h (mt inv_mul_eq_one.1 hne)
    simp [hab] at this
  · have := hdeg _ h (mt inv_mul_eq_one.1 (Ne.symm hne))
    simp [hab] at this

/-- A face has a least vertex: from it all the vertices are reached by simple elements. -/
theorem exists_least_of_mem_flag (h1 : (1 : G) ∈ I)
    (hdeg : ∀ x ∈ I, x ≠ 1 → 0 < (deg x).toAdd) {σ : Finset G} (hσ : σ ∈ (flag I).faces) :
    ∃ g ∈ σ, ∀ b ∈ σ, g⁻¹ * b ∈ I := by
  obtain ⟨g, hg, hmin⟩ := σ.exists_min_image (fun a => (deg a).toAdd) hσ.1
  exact ⟨g, hg, fun b hb => inv_mul_mem_of_deg_le h1 hdeg hσ hg hb (hmin b hb)⟩

end GarsideBaxter.Polyhedron
