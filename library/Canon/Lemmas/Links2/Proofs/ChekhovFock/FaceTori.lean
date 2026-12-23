/-
The map of the quantum torus of a surface to the quantum tori of pieces, and to those of triangles.
-/
import Canon.Lemmas.Links2.Proofs.QuantumTorus.BasedBasis
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Canon.Published2.QuantumTorus.CuttingMap
import Canon.QuantumTrace.CuttingTrace

/-!
# The quantum torus of a surface inside the tensor product over its pieces

For a surface cut into pieces the proofs map the quantum torus of the edges to the tensor product of
the quantum tori of the pieces, by pulling back the exponents along the maps from the edges of the
pieces to those of the surface. This is the official map `Published2.QuantumTorus.cuttingMap` for
these pullbacks. If the pieces are the triangles of an ideal triangulation it is also the official
map of the Chekhov–Fock algebra to the tensor product over the triangles.

## Main definitions

* `Published2.Links.ChekhovFock.edgeMatrix`: the matrix of the edge form of a labelling of
  triangles.
* `Published2.Links.ChekhovFock.basedEquiv`: the official Chekhov–Fock algebra as the quantum torus
  of this matrix.

## Main results

* `Published2.Links.QuantumTorus.map_cuttingMap`: the map to the tensor product over pieces.
* `Published2.Links.ChekhovFock.map_toFaceTori`: the map to the tensor product over triangles.
-/

open Published2.Links.QuantumTorus
open scoped TensorProduct

noncomputable section

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R] {ι n : Type*} [Fintype ι] [Fintype n] {κ : n → Type*}
  [∀ k, Fintype (κ k)]

/-- **The official map of a quantum torus to the tensor product of the quantum tori of pieces is
that of the proofs**, along the isomorphisms that keep the monomials: for all integer matrices `L`
and `L' k` and all maps `π k` of index sets, which pull an exponent `a` back to `a ∘ π k`. -/
theorem map_cuttingMap (u : Rˣ) (L : Matrix ι ι ℤ) (L' : ∀ k, Matrix (κ k) (κ k) ℤ)
    (π : ∀ k, κ k → ι) (x : Skein.BasedQuantumTorus R u (matrixForm L)) :
    PiTensorProduct.map (fun k => (basedTorusEquiv u (L' k)).toLinearMap)
        (Published2.QuantumTorus.cuttingMap u (matrixForm L) (fun k => matrixForm (L' k))
          (fun k => (LinearMap.funLeft ℤ ℤ (π k)).toAddMonoidHom) x) =
      Canon.BasedQuantumTorus.gluingMapPi u L u L' π (basedTorusEquiv u L x) := by
  have h : PiTensorProduct.map (fun k => (basedTorusEquiv u (L' k)).toLinearMap) ∘ₗ
        Published2.QuantumTorus.cuttingMap u (matrixForm L) (fun k => matrixForm (L' k))
          (fun k => (LinearMap.funLeft ℤ ℤ (π k)).toAddMonoidHom) =
      Canon.BasedQuantumTorus.gluingMapPi u L u L' π ∘ₗ (basedTorusEquiv u L).toLinearMap := by
    refine (Published2.QuantumTorus.monomialBasis u (matrixForm L)).ext fun a => ?_
    have ha : basedTorusEquiv u L (Published2.QuantumTorus.monomialBasis u (matrixForm L) a) =
        Canon.BasedQuantumTorus.monomial u L a := by
      rw [← Canon.BasedQuantumTorus.basis_apply, ← map_monomialBasis]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Published2.QuantumTorus.cuttingMap,
      Module.Basis.constr_basis, PiTensorProduct.map_tprod, AlgEquiv.toLinearMap_apply, ha,
      Canon.BasedQuantumTorus.gluingMapPi_monomial]
    exact congrArg _ (funext fun k => basedTorusEquiv_X u (L' k) _)
  exact LinearMap.congr_fun h x

/-- With different units for the surface and the pieces, a case that the proofs do not use, the map
of the proofs is the one with the unit of the pieces, after the exchange of the monomials. -/
theorem gluingMapPi_eq_comp (u u' : Rˣ) (L : Matrix ι ι ℤ) (L' : ∀ k, Matrix (κ k) (κ k) ℤ)
    (π : ∀ k, κ k → ι) :
    Canon.BasedQuantumTorus.gluingMapPi u L u' L' π =
      Canon.BasedQuantumTorus.gluingMapPi u' L u' L' π ∘ₗ
        ((Canon.BasedQuantumTorus.basis u L).equiv (Canon.BasedQuantumTorus.basis u' L)
          (Equiv.refl _)).toLinearMap := by
  refine (Canon.BasedQuantumTorus.basis u L).ext fun a => ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Module.Basis.equiv_apply]
  simp

end Published2.Links.QuantumTorus

namespace Published2.Links.ChekhovFock

variable {E F : Type*} [Fintype E] [Fintype F] {R : Type*} [CommRing R]

/-- The matrix of the edge form of a labelling of the sides of triangles by edges. -/
def edgeMatrix (side : F → Fin 3 → E) : Matrix E E ℤ :=
  (exists_matrixForm_eq (Surface.edgeForm side)).choose

/-- The form of the matrix is the edge form. -/
theorem matrixForm_edgeMatrix (side : F → Fin 3 → E) :
    matrixForm (edgeMatrix side) = Surface.edgeForm side :=
  (exists_matrixForm_eq (Surface.edgeForm side)).choose_spec

/-- The official Chekhov–Fock algebra of a labelling is the quantum torus that the proofs attach to
the matrix of the edge form. -/
def basedEquiv (w : Rˣ) (side : F → Fin 3 → E) :
    Skein.ChekhovFock R w side ≃ₐ[R] Canon.BasedQuantumTorus w (edgeMatrix side) :=
  equivOfBasis (Canon.BasedQuantumTorus.basis w (edgeMatrix side))
    (fun a b => by
      have h : Surface.edgeForm side a b = a ⬝ᵥ (edgeMatrix side).mulVec b := by
        rw [← matrixForm_apply, matrixForm_edgeMatrix]
      simp only [h, Canon.BasedQuantumTorus.basis_apply,
        Canon.BasedQuantumTorus.monomial_mul_monomial])
    (by simp)

/-- The official monomials are those of the proofs. -/
theorem basedEquiv_monomial (w : Rˣ) (side : F → Fin 3 → E) (k : E → ℤ) :
    basedEquiv w side (Skein.ChekhovFock.monomial w side k) =
      Canon.BasedQuantumTorus.monomial w (edgeMatrix side) k := by
  rw [Skein.ChekhovFock.monomial_eq_e]
  exact (equivOfBasis_e _ _ _ k).trans (Canon.BasedQuantumTorus.basis_apply w _ k)

/-- **The official map of the Chekhov–Fock algebra of an ideal triangulation to the tensor product
of the quantum tori of its triangles is that of the proofs**, for the pieces that are the triangles:
the side of the triangle `f` that carries the edge `e` of `τ` lies on the edge `lam.side f _` of the
triangulation. -/
theorem map_toFaceTori {S D : Type*} [TopologicalSpace S] [TopologicalSpace D] (w : Rˣ)
    (lam : Surface.IdealTriangulation S F E) (τ : Surface.IdealTriangulation D Unit (Fin 3))
    (x : Skein.ChekhovFock R w lam.side) :
    PiTensorProduct.map (fun _ : F => (basedEquiv w τ.side).toLinearMap)
        (Skein.ChekhovFock.toFaceTori w lam τ x) =
      Canon.BasedQuantumTorus.gluingMapPi w (edgeMatrix lam.side) w (fun _ : F => edgeMatrix τ.side)
        (fun f e => lam.side f (Function.invFun (τ.side ()) e)) (basedEquiv w lam.side x) := by
  have h : PiTensorProduct.map (fun _ : F => (basedEquiv w τ.side).toLinearMap) ∘ₗ
        (Skein.ChekhovFock.toFaceTori w lam τ).toLinearMap =
      Canon.BasedQuantumTorus.gluingMapPi w (edgeMatrix lam.side) w (fun _ : F => edgeMatrix τ.side)
        (fun f e => lam.side f (Function.invFun (τ.side ()) e)) ∘ₗ
          (basedEquiv w lam.side).toLinearMap :=
    Skein.QuantumTorus.linearMap_ext fun k => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgEquiv.toLinearMap_apply,
        ← Skein.ChekhovFock.monomial_eq_e]
      rw [basedEquiv_monomial, Canon.BasedQuantumTorus.gluingMapPi_monomial,
        Skein.ChekhovFock.toFaceTori, Skein.ChekhovFock.faceSplit_monomial,
        PiTensorProduct.map_tprod]
      simp only [AlgEquiv.toLinearMap_apply, basedEquiv_monomial]
      rfl
  exact LinearMap.congr_fun h x

end Published2.Links.ChekhovFock
