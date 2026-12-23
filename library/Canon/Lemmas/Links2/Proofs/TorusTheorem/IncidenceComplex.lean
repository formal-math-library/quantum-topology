import Canon.Lemmas.TorusTheorem.Homology.Cycles
import Canon.Published2.LefschetzComplex.InfiniteChains
import Canon.Published2.LefschetzComplex.Quotient

/-!
# Incidence systems

The incidence systems of the proofs on the torus theorem record the cells of a triangulation with a
free action of a group and the signed faces of the cells. The cells and their faces form an official
Lefschetz complex over the rational numbers, on which the group acts by automorphisms. The boundary
maps of the incidence system are those of this complex, for all incidence systems.

## Main definitions

* `Published2.Links.Incidence.complex C`: the Lefschetz complex of the incidence system `C`.

## Main results

* `Published2.Links.Incidence.boundary_complex`: the boundary of finite chains.
* `Published2.Links.Incidence.infiniteBoundary_complex`: the boundary of infinite chains.
* `Published2.Links.Incidence.augmentation_complex`: the augmentation.
* `Published2.Links.Incidence.boundary_quotient_complex`: the boundary of chains of orbits.
-/

open TorusTheorem (Incidence)

noncomputable section

namespace Published2.Links.Incidence

variable {G W : Type} [Group G] [MulAction G W] (C : Incidence G W)

/-- The Lefschetz complex of an incidence system: the cells and their signed faces. -/
@[reducible]
def complex : LefschetzComplex ℚ where
  Cell := C.Cell
  incidence := C.face
  sum_incidence n a c := by
    have h := DFunLike.congr_fun (C.face_face n a) c
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply] using h

/-- **The boundary of finite chains** of an incidence system is the official boundary. -/
theorem boundary_complex (k : ℕ) : (complex C).boundary k = C.d k :=
  rfl

/-- **The augmentation** of an incidence system is the official augmentation. -/
theorem augmentation_complex : (complex C).augmentation = C.aug :=
  rfl

/-- A cell of an incidence system is a face of finitely many cells of the next dimension. -/
theorem isOfLocallyFiniteType_complex : (complex C).IsOfLocallyFiniteType := fun k y =>
  (C.coface k y).finite_toSet.subset fun x hx => (C.mem_coface k y x).2 hx

/-- **The boundary of infinite chains** of an incidence system is the official boundary of infinite
chains. -/
theorem infiniteBoundary_complex (k : ℕ) (f : C.Cell (k + 1) → ℚ) :
    LefschetzComplex.infiniteBoundary (isOfLocallyFiniteType_complex C) k f = C.dhat k f := by
  funext y
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  rw [Set.Finite.mem_toFinset]
  exact (C.mem_coface k y x).symm

/-- Every subgroup acts by automorphisms. -/
theorem isCellular_complex (H : Subgroup G) : (complex C).IsCellular H := fun k h x y =>
  TorusTheorem.Incidence.face_smul_apply k (h : G) x y

/-- **The boundary of the chains of orbits** of a subgroup is the official boundary of the quotient
complex. -/
theorem boundary_quotient_complex (H : Subgroup G) (k : ℕ) :
    (LefschetzComplex.quotient (isCellular_complex C H)).boundary k = C.dorb H k := by
  refine Finsupp.lhom_ext fun o r => (LefschetzComplex.boundary_single _ k o r).trans
    (Eq.trans (congrArg (r • ·) ?_) (Finsupp.linearCombination_single ℚ r o).symm)
  exact congrArg ((LefschetzComplex.quotient (isCellular_complex C H)).incidence k)
    (Quotient.out_eq o).symm

end Published2.Links.Incidence

end
