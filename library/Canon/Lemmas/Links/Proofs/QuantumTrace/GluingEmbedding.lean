import Canon.Lemmas.Links.Proofs.QuantumTrace.GluedPieces
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.FaceTensor
import Canon.Other.Proofs.Skein.QuantumTrace.GluingEmbedding
import Canon.QuantumTrace.GluingHom

/-!
# Chekhov–Fock algebras of a surface glued from two pieces

When a triangulated surface is glued from two pieces, its Chekhov–Fock algebra embeds in the tensor
product of those of the pieces. The library has this map twice: as
`Surface.IdealTriangulation.Gluing.chekhovFockHom`, for a gluing of ideal triangulations, and as
`Canon.BasedQuantumTorus.gluingMapTensor`, a linear map between quantum tori of matrices that is
defined for any two maps of index sets. The second is the first one for the skew adjacency matrices
and the maps of edges of a gluing.

## Main results

* `Published.Links.GluingEmbedding.torusEquiv`: the quantum torus of a skew adjacency matrix is the
  Chekhov–Fock algebra.
* `Published.Links.GluingEmbedding.chekhovFockHom_eq`: the two maps agree for a gluing of ideal
  triangulations.
* `Published.Links.GluingEmbedding.exists_gluing_chekhovFockHom_eq`: they agree for a marked surface
  that is cut into two pieces.
-/

open scoped TensorProduct Matrix
open Surface
open Canon (IsRotation)
open Canon.BasedQuantumTorus (gluingMapTensor)

noncomputable section

namespace Published.Links.GluingEmbedding

variable {R : Type*} [CommRing R]

section Torus

variable {F E : Type*} [Fintype F] [Fintype E] {side : F → Fin 3 → E} {L : Matrix E E ℤ}

/-- If `L` is the matrix of the edge form of a labelling of the sides of triangles, the quantum
torus of `L` is the Chekhov–Fock algebra of the labelling: monomials go to monomials. -/
def torusEquiv (hL : ∀ a b, edgeForm side a b = a ⬝ᵥ L *ᵥ b) (w : Rˣ) :
    Canon.BasedQuantumTorus w L ≃ₐ[R] Skein.ChekhovFock R w side :=
  AlgEquiv.ofAlgHom
    (Canon.BasedQuantumTorus.lift (Skein.QuantumTorus.e w (edgeForm side))
      Skein.QuantumTorus.e_zero fun a b => by rw [Skein.QuantumTorus.e_mul_e, hL])
    (Skein.QuantumTorus.lift (Canon.BasedQuantumTorus.monomial w L)
      (fun a b => by rw [Canon.BasedQuantumTorus.monomial_mul_monomial, hL])
      (Canon.BasedQuantumTorus.monomial_zero w L))
    (Skein.QuantumTorus.algHom_ext fun a =>
      (congrArg (Canon.BasedQuantumTorus.lift _ _ _) (Skein.QuantumTorus.lift_e _ _ _ a)).trans
        (Canon.BasedQuantumTorus.lift_monomial _ _ _ a))
    (Canon.BasedQuantumTorus.algHom_ext fun a =>
      (congrArg (Skein.QuantumTorus.lift _ _ _)
        (Canon.BasedQuantumTorus.lift_monomial _ _ _ a)).trans (Skein.QuantumTorus.lift_e _ _ _ a))

/-- The isomorphism takes the monomials to the basis vectors. -/
theorem torusEquiv_monomial_eq_e (hL : ∀ a b, edgeForm side a b = a ⬝ᵥ L *ᵥ b) (w : Rˣ)
    (a : E → ℤ) : torusEquiv hL w (Canon.BasedQuantumTorus.monomial w L a) =
      Skein.QuantumTorus.e w (edgeForm side) a :=
  Canon.BasedQuantumTorus.lift_monomial _ _ _ a

/-- The isomorphism takes the monomials to the Weyl ordered monomials. -/
theorem torusEquiv_monomial (hL : ∀ a b, edgeForm side a b = a ⬝ᵥ L *ᵥ b) (w : Rˣ) (a : E → ℤ) :
    torusEquiv hL w (Canon.BasedQuantumTorus.monomial w L a) =
      Skein.ChekhovFock.monomial w side a :=
  (torusEquiv_monomial_eq_e hL w a).trans (Skein.ChekhovFock.monomial_eq_e w side a).symm

/-- The skew adjacency matrix of gluing data is the matrix of the edge form, from whatever corners
the sides of the faces are read. -/
theorem edgeForm_eq (A : Canon.TriangleGluing E F) (h : ∀ f, IsRotation (side f) (A.side f))
    (a b : E → ℤ) : edgeForm side a b = a ⬝ᵥ A.skewAdjacency *ᵥ b := by
  rw [A.dotProduct_skewAdjacency_mulVec]
  exact Finset.sum_congr rfl fun f _ => (h f).sum_eq fun x y => a x * b y - a y * b x

/-- The skew adjacency matrix of gluing data is the matrix of the edge form. -/
theorem edgeForm_side (A : Canon.TriangleGluing E F) (a b : E → ℤ) :
    edgeForm A.side a b = a ⬝ᵥ A.skewAdjacency *ᵥ b :=
  edgeForm_eq A (fun f => ⟨0, fun n => congrArg (A.side f) (add_zero n).symm⟩) a b

end Torus

section Gluing

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w} [Fintype E₁]
  [Fintype E₂] [Fintype E] {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {L : Matrix E E ℤ} {L₁ : Matrix E₁ E₁ ℤ} {L₂ : Matrix E₂ E₂ ℤ}

/-- **The gluing maps of Chekhov–Fock algebras agree.** Let a triangulated surface be glued from two
triangulated surfaces, and let `L`, `L₁` and `L₂` be the matrices of the edge forms. Then
`Canon.BasedQuantumTorus.gluingMapTensor`, for these matrices and the maps of edges of the gluing,
is the algebra map `Surface.IdealTriangulation.Gluing.chekhovFockHom`, when the quantum tori of the
matrices are identified with the Chekhov–Fock algebras by `torusEquiv`. -/
theorem chekhovFockHom_eq (G : T₁.Gluing T₂ T) (w : Rˣ)
    (hL : ∀ a b, edgeForm T.side a b = a ⬝ᵥ L *ᵥ b)
    (hL₁ : ∀ a b, edgeForm T₁.side a b = a ⬝ᵥ L₁ *ᵥ b)
    (hL₂ : ∀ a b, edgeForm T₂.side a b = a ⬝ᵥ L₂ *ᵥ b) (x : Canon.BasedQuantumTorus w L) :
    TensorProduct.map (torusEquiv hL₁ w).toLinearMap (torusEquiv hL₂ w).toLinearMap
        (gluingMapTensor w L w L₁ w L₂ G.edgeMap₁ G.edgeMap₂ x) =
      G.chekhovFockHom w (torusEquiv hL w x) := by
  have key : TensorProduct.map (torusEquiv hL₁ w).toLinearMap (torusEquiv hL₂ w).toLinearMap ∘ₗ
        gluingMapTensor w L w L₁ w L₂ G.edgeMap₁ G.edgeMap₂ =
      (G.chekhovFockHom w).toLinearMap ∘ₗ (torusEquiv hL w).toLinearMap := by
    refine (Canon.BasedQuantumTorus.basis w L).ext fun a => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Canon.BasedQuantumTorus.basis_apply,
      Canon.BasedQuantumTorus.gluingMapTensor_monomial, TensorProduct.map_tmul]
    exact (congrArg₂ (· ⊗ₜ[R] ·) (torusEquiv_monomial_eq_e hL₁ w _)
      (torusEquiv_monomial_eq_e hL₂ w _)).trans
        ((congrArg (G.chekhovFockHom w) (torusEquiv_monomial_eq_e hL w a)).trans
          (Skein.QuantumTorus.mapTensor_e _ _ _ a)).symm
  exact LinearMap.congr_fun key x

end Gluing

section Pieces

open GluedPieces

variable {S : Canon.MarkedSurface} {T : Canon.IdealTriangulation S} {G : Canon.SurfaceGluing S}
  {Tp : ∀ k, Canon.IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- **The gluing maps agree for marked surfaces.** Let a connected triangulated marked surface be
cut along one arc into two triangulated pieces. Then there is a gluing `Γ` of ideal triangulations
with the same faces, edges and maps of edges, such that `Canon.BasedQuantumTorus.gluingMapTensor`,
for the skew adjacency matrices and the maps of edges of the pieces, is
`Surface.IdealTriangulation.Gluing.chekhovFockHom` of `Γ`. -/
theorem exists_gluing_chekhovFockHom_eq [ConnectedSpace S.carrier]
    (hG : ∀ k, Nonempty (G.piece k).carrier) (hc : G.numCuts = 1) (h : G.IsCompatible T Tp π)
    {k₁ k₂ : Fin G.numPieces} (hne : k₁ ≠ k₂) (hk : ∀ k, k = k₁ ∨ k = k₂) :
    ∃ (A : Canon.TriangleGluing (Fin T.numEdges) (Fin T.numFaces))
      (hA : ∀ f, IsRotation (A.side f) (T.gluing.side f))
      (Γ : (realization (Tp k₁).gluing).Gluing (realization (Tp k₂).gluing) (realization A)),
      Γ.edgeMap₁ = π k₁ ∧ Γ.edgeMap₂ = π k₂ ∧
      ∀ (w : Rˣ) (x : T.gluing.ChekhovFockAlgebra w),
        TensorProduct.map
            (torusEquiv (edgeForm_side (Tp k₁).gluing) w).toLinearMap
            (torusEquiv (edgeForm_side (Tp k₂).gluing) w).toLinearMap
            (gluingMapTensor w T.gluing.skewAdjacency w (Tp k₁).gluing.skewAdjacency w
              (Tp k₂).gluing.skewAdjacency (π k₁) (π k₂) x) =
          Γ.chekhovFockHom w (torusEquiv (edgeForm_eq T.gluing hA) w x) := by
  obtain ⟨A, hA, Γ, h₁, h₂⟩ := exists_gluing hG hc h hne hk
  refine ⟨A, hA, Γ, h₁, h₂, fun w x => ?_⟩
  rw [← h₁, ← h₂]
  exact chekhovFockHom_eq Γ w _ _ _ x

end Pieces

end Published.Links.GluingEmbedding
