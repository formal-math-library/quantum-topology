/-
The map from the graph algebra to the coend algebra.
-/
import Canon.Lemmas.FockRosly.GraphVertices
import Canon.Lemmas.FockRosly.ModelEntries

/-!
# The map from the graph algebra to the coend algebra

The entries of the coend algebra of the vertices of a ciliated graph satisfy the relations of the
graph algebra, which gives a homomorphism of algebras.

* `modelHom`: the homomorphism, with `modelHom_freeEntry`.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics

open Combinatorics.CiliatedGraph (EntrySpace EntryModule freeEntry freeProduct GraphRel
  RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H} [DecidableEq S]
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- The coend algebra of the vertices of a ciliated graph. -/
abbrev GraphModel (hS : Γ.IsOrientation S) : Type 1 :=
  Model (Λ := Λ) (B := B) (α := α) (vertexList hS)

/-- The map of the free algebra on the entries. -/
def freeModelHom (hS : Γ.IsOrientation S) :
    TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S) →ₐ[ℂ⟦X⟧]
      GraphModel (Λ := Λ) (B := B) (α := α) hS :=
  letI : DecidableEq (↥S × HadicWeightRep Λ B α) := Classical.decEq _
  TensorAlgebra.lift ℂ⟦X⟧ <|
    DirectSum.toModule ℂ⟦X⟧ _ _ fun p => entry (covers_vertexList hS) p.1 p.2

theorem freeModelHom_freeEntry (hS : Γ.IsOrientation S) (e : S) (W : HadicWeightRep Λ B α)
    (z : EntrySpace W) :
    freeModelHom hS (freeEntry S e W z) = entry (covers_vertexList hS) e W z := by
  let _ : DecidableEq (↥S × HadicWeightRep Λ B α) := Classical.decEq _
  simp only [freeModelHom, freeEntry, LinearMap.comp_apply, TensorAlgebra.lift_ι_apply]
  exact DirectSum.toModule_lof ℂ⟦X⟧ _ _

theorem freeModelHom_freeProduct (hS : Γ.IsOrientation S) (e f : S)
    (W W' : HadicWeightRep Λ B α) (z : EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W') :
    freeModelHom hS (freeProduct S e f W W' z) =
      entryMul (covers_vertexList hS) e f W W' z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [freeProduct, entryMul, freeModelHom_freeEntry]
  | add a b ha hb => simp [map_add, ha, hb]

/-- The relations of the graph algebra hold in the coend algebra. -/
theorem freeModelHom_rel (hS : Γ.IsOrientation S)
    ⦃x y : TensorAlgebra ℂ⟦X⟧ (EntryModule (Λ := Λ) (B := B) (α := α) S)⦄
    (h : GraphRel Γ S x y) : freeModelHom hS x = freeModelHom hS y := by
  have hLL := covers_vertexList hS
  rcases h with ⟨e, W, W', g, φ, v, rfl, rfl⟩ | ⟨e, φ, v, rfl, rfl⟩ |
    ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩ | ⟨e, f, hef, W, W', z, z', rfl, rfl⟩
  · rw [freeModelHom_freeEntry, freeModelHom_freeEntry]
    exact entry_natural hLL e g φ v
  · rw [freeModelHom_freeEntry, AlgHom.commutes]
    exact entry_trivial hLL e φ v
  · rw [freeModelHom_freeProduct, freeModelHom_freeEntry, ← crossingsOp_vertexList W W' hS e e]
    exact entry_mul_self hLL e W W' φ v ψ w
  · rw [freeModelHom_freeProduct, freeModelHom_freeProduct,
      ← crossingsOp_vertexList W W' hS e f, ← crossingsOp_vertexList W' W hS f e]
    exact LinearMap.congr_fun (entry_exchange hLL hef W W') (z ⊗ₜ[ℂ⟦X⟧] z')

/-- The map from the graph algebra to the coend algebra of its vertices. -/
def modelHom (hS : Γ.IsOrientation S) :
    RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S →ₐ[ℂ⟦X⟧]
      GraphModel (Λ := Λ) (B := B) (α := α) hS :=
  RingQuot.liftAlgHom ℂ⟦X⟧ ⟨freeModelHom hS, freeModelHom_rel hS⟩

theorem modelHom_freeEntry (hS : Γ.IsOrientation S) (e : S) (W : HadicWeightRep Λ B α)
    (z : EntrySpace W) :
    modelHom hS (RelationAlgebra.mk Γ S (freeEntry S e W z)) =
      entry (covers_vertexList hS) e W z := by
  refine Eq.trans ?_ (freeModelHom_freeEntry hS e W z)
  exact RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

end FockRoslyModel
