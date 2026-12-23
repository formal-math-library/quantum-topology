import Canon.Lemmas.TensorCat.GroupTheoretical.CenterOfRep
import Canon.Published.TwistedDouble.CentralRep

/-!
# Representations as central objects of twisted graded vector spaces, in two versions

A multiplicative family of square matrices `N g` gives an object of the Drinfeld centre of
`Vec_G^ω` that is supported in degree `1`. So does a representation `π` on a space with a finite
basis. The two objects are equal when `N g` is the transposed matrix of `π g⁻¹`; every family `N`
and every representation on a standard space occurs in exactly one such pair.

## Main definitions

* `Published.Links.CentralRep.dualMat`: the transposed matrices of the inverses.
* `Published.Links.CentralRep.dualMatEquiv`: every multiplicative family of matrices is of this
  form.

## Main results

* `Published.Links.CentralRep.repHalfBraiding_eq`: the half-braidings are equal.
* `Published.Links.CentralRep.centerOfMat_eq`: the central objects are equal.
-/

universe u v w

open CategoryTheory MonoidalCategory TensorCat groupCohomology Module

noncomputable section

namespace Published.Links.CentralRep

open Published.TwistedDouble

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {ω : mulCocycles₃ G kˣ}
  {V : Type w} [AddCommGroup V] [Module k V] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The transposed matrix of `π g⁻¹` in the basis `b`: the matrices of the dual representation. -/
def dualMat (π : Representation k G V) (b : Basis ι k V) : G →* Matrix ι ι k where
  toFun g := repMatrix π b g⁻¹
  map_one' := by rw [inv_one, repMatrix_one]
  map_mul' g h := by rw [mul_inv_rev, repMatrix_mul]

/-- The representations on a standard space correspond to the multiplicative families of
matrices. -/
def dualMatEquiv : Representation k G (ι → k) ≃ (G →* Matrix ι ι k) where
  toFun π := dualMat π (Pi.basisFun k ι)
  invFun N :=
    { toFun g := Matrix.toLin' (N g⁻¹).transpose
      map_one' := by
        rw [inv_one, map_one, Matrix.transpose_one, Matrix.toLin'_one]
        rfl
      map_mul' g h := by
        rw [mul_inv_rev, map_mul, Matrix.transpose_mul, Matrix.toLin'_mul]
        rfl }
  left_inv π := MonoidHom.ext fun g => by
    change Matrix.toLin' (repMatrix π (Pi.basisFun k ι) g⁻¹⁻¹).transpose = π g
    rw [inv_inv, repMatrix, Matrix.transpose_transpose, LinearMap.toMatrix_eq_toMatrix',
      Matrix.toLin'_toMatrix']
  right_inv N := MonoidHom.ext fun g => by
    change (LinearMap.toMatrix (Pi.basisFun k ι) (Pi.basisFun k ι)
      (Matrix.toLin' (N g⁻¹⁻¹).transpose)).transpose = N g
    rw [inv_inv, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin',
      Matrix.transpose_transpose]

/-- A half-braiding is determined by its isomorphisms. -/
theorem halfBraiding_ext {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    {β β' : HalfBraiding X} (h : β.β = β'.β) : β = β' := by
  obtain ⟨β, _, _⟩ := β
  obtain ⟨β', _, _⟩ := β'
  obtain rfl : β = β' := h
  rfl

/-- **The half-braiding of a representation.** The half-braiding `TensorCat.VecG.repHalfBraiding` of
the family of matrices `dualMat π b` is the half-braiding `Published.TwistedDouble.repHalfBraiding`
of the representation `π` with the basis `b`. -/
theorem repHalfBraiding_eq (π : Representation k G V) (b : Basis ι k V) :
    VecG.repHalfBraiding (dualMat π b) = repHalfBraiding ω π b :=
  halfBraiding_ext (funext fun _ => Iso.ext (VecG.hom_ext fun _ _ => rfl))

/-- **The central object of a representation.** The object `TensorCat.VecG.centerOfMat` of a
multiplicative family `N` of matrices is the object `Published.TwistedDouble.centralRep` of the
representation that belongs to `N`, in which `g` acts by the transposed matrix of `N g⁻¹`. -/
theorem centerOfMat_eq (N : G →* Matrix ι ι k) :
    VecG.centerOfMat N = centralRep ω (dualMatEquiv.symm N) (Pi.basisFun k ι) := by
  rw [centralRep, ← repHalfBraiding_eq]
  exact congrArg VecG.centerOfMat (dualMatEquiv.apply_symm_apply N).symm

/-- The object `Published.TwistedDouble.centralRep` of a representation `π` with a basis `b` is the
object `TensorCat.VecG.centerOfMat` of the family of matrices `dualMat π b`. -/
theorem centralRep_eq (π : Representation k G V) (b : Basis ι k V) :
    centralRep ω π b = VecG.centerOfMat (dualMat π b) := by
  rw [centralRep, ← repHalfBraiding_eq]
  rfl

end Published.Links.CentralRep
