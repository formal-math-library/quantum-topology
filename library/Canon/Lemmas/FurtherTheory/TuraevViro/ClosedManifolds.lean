import Canon.Lemmas.FurtherTheory.DefectTQFT.ClosedTriangulation
import Canon.Lemmas.FurtherTheory.TuraevViro.GradedVectorSpaces

/-!
# The state sum of a closed manifold for graded vector spaces

For the vector spaces graded by a finite group, with the associator twisted by a 3-cocycle, the
state sum of a triangulated closed manifold is its Dijkgraaf–Witten state sum.

* `FurtherTheory.stateSumIn_eq_of_isEmpty`: on a closed manifold the bases do not matter.
* `FurtherTheory.relativeStateSum_eq_dijkgraafWitten`
-/

open CategoryTheory MonoidalCategory DefectTQFT TensorCat groupCohomology
open FurtherTheory.StateSumBases FurtherTheory.GradedLines FurtherTheory.BordismStateSum
open scoped Matrix

universe u v u₁

noncomputable section

namespace FurtherTheory

variable {X Y : BordismB.ClosedOrientedManifold 2} [IsEmpty X.carrier] [IsEmpty Y.carrier]
  {W : BordismB X Y} {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  (t : BordismTriangulation W τ₁ τ₂)

section Bases

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C]
  {n : ℕ} {S : Fin n → {Y : C // IsSimpleObject k Y}}

open Classical in
/-- The changes of bases on a surface without points are trivial. -/
theorem baseChange_of_isEmpty (τ : OrderedTriangulation X) (b b' : TriangleBases k C) (Q) :
    (baseChange b b' Q : Matrix (Colouring k S
      τ.toTriangulation.complex.toPreAbstractSimplicialComplex fun _ => Finset.univ) _ k) = 1 := by
  have := subsingleton_colouring (S := S) (numVertices_eq_zero τ)
    τ.toTriangulation.complex.toPreAbstractSimplicialComplex
  ext c d
  obtain rfl := Subsingleton.elim c d
  rw [Matrix.one_apply_eq, baseChange, if_pos rfl]
  exact finprod_eq_one_of_forall_eq_one fun t => (Fin.cast (numVertices_eq_zero τ) t.1.1).elim0

/-- The state sum of a closed manifold is the same in all bases. -/
theorem stateSumIn_eq_of_isEmpty (b b' : TriangleBases k C) :
    stateSumIn S b' Finset.univ t.toTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) (t.toTriangulation.signedOrderings fun s => -t.sign s)
        τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        t.outVertex =
      stateSumIn S b Finset.univ t.toTriangulation.complex.toPreAbstractSimplicialComplex
        (fun _ => Finset.univ) (t.toTriangulation.signedOrderings fun s => -t.sign s)
        τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        t.outVertex := by
  classical
  rw [stateSumIn_eq_mul b b' Finset.univ (isOrientedWithEnds (t := t)), baseChange_of_isEmpty,
    baseChange_of_isEmpty, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

end Bases

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α) {n : ℕ}
  (f : Fin n ≃ G)

/-- **Dijkgraaf–Witten theory.**  The state sum of a closed manifold for graded vector spaces. -/
theorem relativeStateSum_eq_dijkgraafWitten (o : t.toTriangulation.Orientation 3)
    (ho : o.sign = t.sign) (c₂ c₁) :
    relativeStateSum ℂ (family (invertedCocycle α hα) f) Finset.univ
        t.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        (t.toTriangulation.signedOrderings fun s => -t.sign s)
        τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ) t.inVertex
        τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex (fun _ => Finset.univ)
        t.outVertex c₂ c₁ =
      t.toTriangulation.dijkgraafWitten o α := by
  obtain ⟨b, hb⟩ := exists_isStandard (invertedCocycle α hα) f
  have he {Z : BordismB.ClosedOrientedManifold 2} [IsEmpty Z.carrier]
      (τ : OrderedTriangulation Z) : Subsingleton (τ.toTriangulation.FlatColouring G) :=
    ⟨fun c c' => TriangulationB.FlatColouring.ext' fun s =>
      isEmptyElim (s.toSingular stdSimplex.barycenter)⟩
  have h1 := he τ₁
  have h2 := he τ₂
  rw [relativeStateSum_eq_stateSumIn, stateSumIn_eq_of_isEmpty t b]
  refine (basisCoordinates_matrix_eq hb t c₂ c₁).trans (congrArg₂ (· * ·)
    (by rw [numVertices_eq_zero τ₂, Nat.sub_zero]) (finsum_eq_of_bijective _
      (Equiv.subtypeUnivEquiv fun c => ⟨h1.elim _ _, h2.elim _ _⟩).bijective fun c => ?_))
  rw [colouringPhase, ← finprod_eq_prod_of_fintype, ho]
  rfl

end FurtherTheory

end
