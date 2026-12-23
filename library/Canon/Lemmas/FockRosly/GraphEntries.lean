/-
The entries of the holonomies in the algebra of the relations of a ciliated graph.
-/
import Canon.FockRosly.GraphAlgebra

/-!
# The entries of holonomies

The matrix entries of the holonomies of the edges, in the algebra that they present, with the four
kinds of relations as equations.

## Main definitions

* `FockRoslyModel.gaEntry`: the entries of an edge in a representation.
* `FockRoslyModel.gaMul`: the products of two entries.
-/

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.HadicWeightRep
  TensorProduct Combinatorics

open Combinatorics.CiliatedGraph (EntrySpace freeEntry freeProduct GraphRel RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type*} [Finite V] [Finite H] (Γ : CiliatedGraph V H) (S : Set H)
  {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]

/-- The entries in the graph algebra. -/
def gaEntry (e : S) (W : HadicWeightRep Λ B α) :
    EntrySpace W →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeEntry S e W

/-- The products of two entries in the graph algebra. -/
def gaMul (e f : S) (W W' : HadicWeightRep Λ B α) :
    EntrySpace W ⊗[ℂ⟦X⟧] EntrySpace W' →ₗ[ℂ⟦X⟧] RelationAlgebra (Λ := Λ) (B := B) (α := α) Γ S :=
  (RelationAlgebra.mk Γ S).toLinearMap ∘ₗ freeProduct S e f W W'

theorem gaMul_tmul (e f : S) (W W' : HadicWeightRep Λ B α) (a : EntrySpace W)
    (b : EntrySpace W') :
    gaMul Γ S e f W W' (a ⊗ₜ[ℂ⟦X⟧] b) = gaEntry Γ S e W a * gaEntry Γ S f W' b := by
  simp [gaMul, gaEntry, freeProduct]

theorem gaEntry_natural (e : S) {W W' : HadicWeightRep Λ B α} (g : W ⟶ W')
    (φ : Module.Dual ℂ⟦X⟧ W'.M) (v : W.M) :
    gaEntry Γ S e W (LinearMap.dualMap g.hom φ ⊗ₜ[ℂ⟦X⟧] v) =
      gaEntry Γ S e W' (φ ⊗ₜ[ℂ⟦X⟧] g.hom v) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧ (Or.inl ⟨e, W, W', g, φ, v, rfl, rfl⟩)

theorem gaEntry_trivial (e : S) (φ : Module.Dual ℂ⟦X⟧ (trivial Λ B α).M)
    (v : (trivial Λ B α).M) :
    gaEntry Γ S e (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v) = algebraMap ℂ⟦X⟧ _ (φ v) :=
  (RingQuot.mkAlgHom_rel ℂ⟦X⟧ (s := GraphRel (Λ := Λ) (B := B) (α := α) Γ S)
    (x := freeEntry S e (trivial Λ B α) (φ ⊗ₜ[ℂ⟦X⟧] v)) (y := algebraMap ℂ⟦X⟧ _ (φ v))
    (Or.inr (Or.inl ⟨e, φ, v, rfl, rfl⟩))).trans
    ((RelationAlgebra.mk (Λ := Λ) (B := B) (α := α) Γ S).commutes _)

theorem gaMul_self (e : S) (W W' : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
    (ψ : Module.Dual ℂ⟦X⟧ W'.M) (w : W'.M) :
    gaMul Γ S e e W W' (Γ.reorder e.1 e.1 W W' ((φ ⊗ₜ[ℂ⟦X⟧] v) ⊗ₜ[ℂ⟦X⟧] (ψ ⊗ₜ[ℂ⟦X⟧] w))) =
      gaEntry Γ S e (W ⊗ W') (TensorProduct.dualDistrib ℂ⟦X⟧ W.M W'.M (φ ⊗ₜ[ℂ⟦X⟧] ψ) ⊗ₜ[ℂ⟦X⟧]
        (v ⊗ₜ[ℂ⟦X⟧] w)) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧
    (Or.inr (Or.inr (Or.inl ⟨e, W, W', φ, v, ψ, w, rfl, rfl⟩)))

theorem gaMul_exchange {e f : S} (hef : e ≠ f) (W W' : HadicWeightRep Λ B α) (z : EntrySpace W)
    (z' : EntrySpace W') :
    gaMul Γ S e f W W' (Γ.reorder e.1 f.1 W W' (z ⊗ₜ[ℂ⟦X⟧] z')) =
      gaMul Γ S f e W' W (Γ.reorder f.1 e.1 W' W (z' ⊗ₜ[ℂ⟦X⟧] z)) :=
  RingQuot.mkAlgHom_rel ℂ⟦X⟧
    (Or.inr (Or.inr (Or.inr ⟨e, f, hef, W, W', z, z', rfl, rfl⟩)))

end FockRoslyModel
