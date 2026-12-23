import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.FurtherNotions.StuRelations

/-!
# Chord diagrams on strands are the closed Jacobi diagrams modulo STU

A closed Jacobi diagram on a skeleton may have trivalent vertices off the skeleton, and the space of
such diagrams is taken modulo the STU relations, with its part of degree `n` spanned by the diagrams
with `2 * n` vertices. For a skeleton of finitely many intervals this space is the algebra of chord
diagrams on strands modulo the four-term relations, degree by degree.

## Main results

* `FurtherNotions.Stu.exists_chordAlgebra_equiv_space`: the isomorphism, with its value on every chord
  diagram and on the part of every degree.
-/

noncomputable section

namespace FurtherNotions.Stu

open Jacobi StrandChord FiniteTypeFoundations Finsupp

/-- The space of closed Jacobi diagrams on a skeleton modulo the STU relations. The component `s`
of the skeleton is an oriented circle when `circle s` is true and an oriented interval otherwise;
every component of a diagram meets the skeleton. -/
def Space (k : Type*) [CommRing k] {S : Type} (circle : S → Bool) : Type _ :=
  (TangleDiagram S →₀ k) ⧸ Submodule.span k (stuRelators k circle)
deriving AddCommGroup, Module k

namespace Space

variable (k : Type*) [CommRing k] {S : Type} (circle : S → Bool)

/-- The class of a diagram modulo the STU relations. -/
def of (D : TangleDiagram S) : Space k circle :=
  (Submodule.span k (stuRelators k circle)).mkQ (single D 1)

/-- The part of degree `n`: the span of the diagrams of degree `n`, with or without trivalent
vertices. -/
def degreePart (n : ℕ) : Submodule k (Space k circle) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, D.degree = n ∧ x = of k circle D}

/-- The space of diagrams modulo STU is the space of diagrams modulo AS, IHX and STU. -/
def equivTangleSpace : Space k circle ≃ₗ[k] TangleSpace k (skeletonKinds circle) :=
  Submodule.quotEquivOfEq _ _ (span_stuRelators k circle)

/-- The comparison carries the part of degree `n` modulo STU onto the part of degree `n` modulo AS,
IHX and STU. -/
theorem map_degreePart_equivTangleSpace (n : ℕ) :
    (degreePart k circle n).map (equivTangleSpace k circle).toLinearMap =
      TangleSpace.degreePart k (skeletonKinds circle) n := by
  rw [degreePart, Submodule.map_span, TangleSpace.degreePart]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    exact ⟨D, hD, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact ⟨_, ⟨D, hD, rfl⟩, rfl⟩

end Space

/-- **Chord diagrams on strands modulo the four-term relations are the closed Jacobi diagrams on
intervals modulo the STU relations, degree by degree.** A chord diagram goes to the diagram with the
same legs and chords and without trivalent vertices. -/
theorem exists_chordAlgebra_equiv_space (k : Type*) [CommRing k] (X : Type) [Fintype X]
    [DecidableEq X] : ∃ e : ChordAlgebra k X ≃ₗ[k] Space k fun _ : X => false,
      (∀ D, e (ChordAlgebra.of k X D) = Space.of k _ (chordTangle D)) ∧
      ∀ n, (ChordAlgebra.degreePart k X n).map e.toLinearMap = Space.degreePart k _ n := by
  let c := LinearEquiv.ofBijective (chordsToJacobi k fun _ : X => false)
    (StrandResolution.chordsToJacobi_bijective k)
  let t := Space.equivTangleSpace k fun _ : X => false
  refine ⟨c.trans t.symm, fun D => ?_, fun n => ?_⟩
  · exact t.symm_apply_eq.mpr (chordsToJacobi_of k (fun _ => false) D)
  · have h : (ChordAlgebra.degreePart k X n).map c.toLinearMap =
        TangleSpace.degreePart k (skeletonKinds fun _ : X => false) n :=
      StrandResolution.map_degreePart_chordsToJacobi k n
    rw [← Space.map_degreePart_equivTangleSpace] at h
    ext x
    rw [Submodule.mem_map_equiv]
    have key := SetLike.ext_iff.mp h (t x)
    rw [Submodule.mem_map_equiv, Submodule.mem_map_equiv] at key
    exact key.trans (by rw [LinearEquiv.symm_apply_apply])

end FurtherNotions.Stu
