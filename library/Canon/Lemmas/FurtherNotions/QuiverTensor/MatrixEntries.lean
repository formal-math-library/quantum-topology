/-
The entries of a matrix over an algebra in Rep_q(G).
-/
import Canon.Lemmas.FurtherNotions.QuiverTensor.GeneratedAlgebra
import Canon.Lemmas.FurtherNotions.QuiverTensor.MatrixCoordinates

/-!
# The entries of a matrix over an algebra in `Rep_q(G)`

* `FurtherNotions.QuiverTensor.carrierMap`: the homomorphism under a map of algebras.
* `FurtherNotions.QuiverTensor.HasEntryMatrix.exists_entry`: the entries of a matrix are values of its
  map of entries.
-/

open CategoryTheory MonoidalCategory BraidedCategory MonObj TensorProduct QuantumGroup
open QuantumGroup.QuiverFrobenius SourceTargetQuiver

noncomputable section

namespace FurtherNotions.QuiverTensor

open ModuliAlgebra

universe u

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}
  {X Y Z M : LocallyFiniteLusztigRep G k q} [MonObj X] [MonObj M]

/-- The homomorphism of algebras under a map of algebras in `Rep_q(G)`. -/
def carrierMap (f : X ⟶ M) [IsMonHom f] : Carrier X →ₐ[k] Carrier M :=
  AlgHom.ofLinearMap (lin f) (LinearMap.congr_fun (congrArg lin (IsMonHom.one_hom f)) (1 : k))
    fun a b => LinearMap.congr_fun (congrArg lin (IsMonHom.mul_hom f))
      (a ⊗ₜ[k] b : X.obj.V ⊗[k] X.obj.V)

/-- The matrix of a map under a map of algebras. -/
theorem HasEntryMatrix.map {ι κ : Type*} [Fintype κ] {b : ι → Y.obj.V} {c : κ → Z.obj.V}
    {P : Matrix ι κ (Carrier X)} {T : Y ⟶ X ⊗ Z} (hT : HasEntryMatrix b c P T) (f : X ⟶ M)
    [IsMonHom f] : HasEntryMatrix b c (P.map (carrierMap f)) (T ≫ f ▷ Z) := fun i =>
  (congrArg (lin (f ▷ Z)) (hT i)).trans (map_sum (lin (f ▷ Z)) _ _)

/-- A functional on an object with a dual is the pairing with an element of the dual. -/
theorem exists_evaluation_eq (U Y : LocallyFiniteLusztigRep G k q) [ExactPairing U Y]
    (f : Y.obj.V →ₗ[k] k) :
    ∃ u : U.obj.V, ∀ y, lin (ε_ U Y) (y ⊗ₜ[k] u : Y.obj.V ⊗[k] U.obj.V) = f y := by
  let t : U.obj.V ⊗[k] Y.obj.V := lin (η_ U Y) (1 : k)
  refine ⟨TensorProduct.rid k _ (f.lTensor U.obj.V t), fun y => ?_⟩
  let e : Y.obj.V ⊗[k] U.obj.V →ₗ[k] k := lin (ε_ U Y)
  let e' : Y.obj.V ⊗[k] (U.obj.V ⊗[k] Y.obj.V) →ₗ[k] Y.obj.V :=
    lin ((α_ Y U Y).inv ≫ ε_ U Y ▷ Y ≫ (λ_ Y).hom)
  have h : e' (y ⊗ₜ[k] t) = y := by
    have h1 : Y ◁ η_ U Y ≫ (α_ Y U Y).inv ≫ ε_ U Y ▷ Y ≫ (λ_ Y).hom = (ρ_ Y).hom := by
      rw [ExactPairing.coevaluation_evaluation_assoc, Iso.inv_hom_id, Category.comp_id]
    exact (LinearMap.congr_fun (congrArg lin h1) (y ⊗ₜ[k] (1 : k) : Y.obj.V ⊗[k] k)).trans
      (one_smul k y)
  have key : e ∘ₗ TensorProduct.mk k _ _ y ∘ₗ (TensorProduct.rid k U.obj.V).toLinearMap ∘ₗ
      f.lTensor U.obj.V = f ∘ₗ e' ∘ₗ TensorProduct.mk k _ _ y := TensorProduct.ext' fun u z => by
    have h2 : e' (y ⊗ₜ[k] (u ⊗ₜ[k] z)) = e (y ⊗ₜ[k] u) • z := rfl
    simp [h2, mul_comm]
  exact (LinearMap.congr_fun key t).trans (congrArg f h)

omit [MonObj X] [MonObj M] in
/-- A linear map that carries one matrix to another carries the entries to the entries. -/
theorem HasEntryMatrix.map_entry {ι κ : Type*} [Fintype κ] {b : Module.Basis ι k Y.obj.V}
    {c : κ → Z.obj.V} {P : Matrix ι κ (Carrier X)} {T : Y ⟶ X ⊗ Z} (hT : HasEntryMatrix b c P T)
    (φ : X.obj.V →ₗ[k] M.obj.V) {S : Y ⟶ M ⊗ Z} (hS : HasEntryMatrix b c (P.map φ) S)
    (U : LocallyFiniteLusztigRep G k q) [ExactPairing U Z] (v) :
    φ (lin (matrixEntryMap U T) v) = lin (matrixEntryMap U S) v := by
  have h : φ.rTensor Z.obj.V ∘ₗ (lin T : Y.obj.V →ₗ[k] X.obj.V ⊗[k] Z.obj.V) = lin S :=
    b.ext fun i => (congrArg (φ.rTensor Z.obj.V) (hT i)).trans
      ((map_sum (φ.rTensor Z.obj.V) _ _).trans (hS i).symm)
  let e (N : LocallyFiniteLusztigRep G k q) :
      (N.obj.V ⊗[k] Z.obj.V) ⊗[k] U.obj.V →ₗ[k] N.obj.V :=
    lin ((α_ N Z U).hom ≫ N ◁ ε_ U Z ≫ (ρ_ N).hom)
  have he : φ ∘ₗ e X = e M ∘ₗ (φ.rTensor Z.obj.V).rTensor U.obj.V :=
    TensorProduct.ext_threefold fun x z u =>
      map_smul φ (show k from lin (ε_ U Z) (z ⊗ₜ[k] u : Z.obj.V ⊗[k] U.obj.V)) x
  have h' : φ ∘ₗ (lin (matrixEntryMap U T) : Y.obj.V ⊗[k] U.obj.V →ₗ[k] X.obj.V) =
      lin (matrixEntryMap U S) := TensorProduct.ext' fun y u =>
    (LinearMap.congr_fun he (lin T y ⊗ₜ[k] u)).trans
      (congrArg (fun t => e M (t ⊗ₜ[k] u)) (LinearMap.congr_fun h y))
  exact LinearMap.congr_fun h' v

omit [MonObj X] in
/-- The entries of a matrix are values of its map of entries. -/
theorem HasEntryMatrix.exists_entry {ι κ : Type*} [Fintype κ] {b : ι → Y.obj.V}
    {c : Module.Basis κ k Z.obj.V} {P : Matrix ι κ (Carrier X)} {T : Y ⟶ X ⊗ Z}
    (hT : HasEntryMatrix b c P T) (U : LocallyFiniteLusztigRep G k q) [ExactPairing U Z] (i j) :
    ∃ v, lin (matrixEntryMap U T) v = P i j := by
  obtain ⟨u, hu⟩ := exists_evaluation_eq U Z (c.coord j)
  refine ⟨(b i ⊗ₜ[k] u : Y.obj.V ⊗[k] U.obj.V), ?_⟩
  let e : (X.obj.V ⊗[k] Z.obj.V) ⊗[k] U.obj.V →ₗ[k] X.obj.V :=
    lin ((α_ X Z U).hom ≫ X ◁ ε_ U Z ≫ (ρ_ X).hom)
  have he : ∀ x z, e ((x ⊗ₜ[k] z) ⊗ₜ[k] u) = c.coord j z • x := fun x z =>
    congrArg (fun a : k => a • x) (hu z)
  refine (congrArg (fun t => e (t ⊗ₜ[k] u)) (hT i)).trans ?_
  classical
  simp [TensorProduct.sum_tmul, he, Finsupp.single_apply]

end FurtherNotions.QuiverTensor
