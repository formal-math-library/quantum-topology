/-
The completed graph algebra quantises the Fock–Rosly bracket, given the classical limits.
-/
import Canon.Lemmas.FockRosly.Commutator
import Canon.Lemmas.Hadic.CompletionQuantization

/-!
# The quantization from the classical limits

* `reductionHom_surjective`: the reduction is onto when the entries of the group and the inverse
  determinant are matrix coefficients.
* `exists_quantization`: the Poisson bracket and the quantization.
-/

noncomputable section

open PowerSeries CategoryTheory QuantumGroup QuantumGroup.HadicWeightRep TensorProduct
  Combinatorics LinearAlgebraicGroup

open Combinatorics.CiliatedGraph (freeEntry RelationAlgebra)

namespace FockRoslyModel

variable {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}
  {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)]
  {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}

/-- The function on the group is a matrix coefficient of a representation. -/
def IsCoefficient (D : ClassicalData Λ B α G) (f : G → ℂ) : Prop :=
  ∃ (W : HadicWeightRep Λ B α) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M),
    ∀ g, constantCoeff (φ (D.lift g W v)) = f g

section Fintype

variable [DecidableEq S] [Fintype S] (D : ClassicalData Λ B α G) (hS : Γ.IsOrientation S)

theorem reductionHom_algebraMap (c : ℂ⟦X⟧) :
    reductionHom D hS (algebraMap ℂ⟦X⟧ _ c) = algebraMap ℂ _ (constantCoeff c) :=
  Subtype.ext (funext fun g => by
    rw [reductionHom_apply, AlgHom.commutes, Red.toComplex_algebraMap]
    rfl)

/-- The reduction is onto. -/
theorem reductionHom_surjective
    (hentry : ∀ i j, IsCoefficient D fun g : G => ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (hdet : IsCoefficient D fun g : G => ((g : GL n ℂ) : Matrix n n ℂ).det⁻¹) :
    Function.Surjective (reductionHom D hS) := by
  let R : Subalgebra ℂ ((S → G) → ℂ) :=
    { carrier := {F | ∃ s, (reductionHom D hS s).1 = F}
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a + b, by rw [map_add]; rfl⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a * b, by rw [map_mul]; rfl⟩
      algebraMap_mem' := fun c => ⟨algebraMap ℂ⟦X⟧ _ (C c), by
        rw [reductionHom_algebraMap, constantCoeff_C]
        rfl⟩ }
  have key : ∀ e : S, ∀ f ∈ regularFunctions n ℂ, (fun g : S → G => f (g e : GL n ℂ)) ∈ R := by
    intro e f hf
    have hcoef : ∀ {f' : G → ℂ}, IsCoefficient D f' → (fun g : S → G => f' (g e)) ∈ R := by
      rintro f' ⟨W, φ, v, h⟩
      exact ⟨RelationAlgebra.mk Γ S (freeEntry S e W (φ ⊗ₜ[ℂ⟦X⟧] v)),
        funext fun g => (reductionHom_freeEntry D hS g e W φ v).trans (h (g e))⟩
    refine Algebra.adjoin_induction (p := fun f' _ => (fun g : S → G => f' (g e : GL n ℂ)) ∈ R)
      ?_ (fun c => R.algebraMap_mem c) (fun a b _ _ ha hb => R.add_mem ha hb)
      (fun a b _ _ ha hb => R.mul_mem ha hb) hf
    rintro f' (⟨⟨i, j⟩, rfl⟩ | rfl)
    · exact hcoef (hentry i j)
    · exact hcoef hdet
  have hle : powerRegularFunctions G S ≤ R := Algebra.adjoin_le (by
    rintro _ ⟨⟨e, f⟩, rfl⟩
    exact key e f.1 f.2)
  intro F
  obtain ⟨s, hs⟩ := hle F.2
  exact ⟨s, Subtype.ext hs⟩

end Fintype

attribute [local instance] LieRing.ofAssociativeRing in
/-- The completed graph algebra quantises the Fock–Rosly bracket, given the classical limits, the
braiding to first order and an r-matrix with invariant symmetric part. -/
theorem exists_quantization (D : ClassicalData Λ B α G) (hS : Γ.IsOrientation S)
    {dr : ∀ W, lieAlgebra G →ₗ[ℂ] Module.End ℂ (D.V W)} {r : lieAlgebra G ⊗[ℂ] lieAlgebra G}
    (hD : D.IsFirstOrder dr r)
    (hinv : ∀ (h : G) (W W' : HadicWeightRep Λ B α) (φ : (dual W).M) (v : W.M)
      (ψ : (dual W').M) (w : W'.M),
        pairDeriv D dr true true h h φ v ψ w (r + TensorProduct.comm ℂ _ _ r) =
          pairDeriv D dr false false h h φ v ψ w (r + TensorProduct.comm ℂ _ _ r))
    (hr : LieAlgebra.IsClassicalYangBaxter ℂ r ∧
      ∀ x : lieAlgebra G, ⁅x, r + TensorProduct.comm ℂ _ _ r⁆ = 0)
    (hentry : ∀ i j, ∃ (W : HadicWeightRep Λ B α) (φ : (dual W).M) (v : W.M),
      (∀ g : G, constantCoeff ((show Module.Dual ℂ⟦X⟧ W.M from φ) (D.lift g W v)) =
          ((g : GL n ℂ) : Matrix n n ℂ) i j) ∧
        ∀ (b : Bool) (g : G),
          endDeriv D dr b g (show Module.Dual ℂ⟦X⟧ W.M from φ) v =
            CiliatedGraph.endField G b ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (hdet : IsCoefficient D fun g : G => ((g : GL n ℂ) : Matrix n n ℂ).det⁻¹) :
    ∃ P : PoissonAlgebra ℂ (powerRegularFunctions G S), Γ.IsFockRoslyBracket G S r P ∧
      ∃ Q : PoissonAlgebra.Quantization P (Hadic.completion ℂ (RelationAlgebra
          (Λ := Λ) (B := B) (α := α) Γ S)),
        ∀ (W : HadicWeightRep Λ B α) (edge : S) (φ : Module.Dual ℂ⟦X⟧ W.M) (v : W.M)
          (g : S → G),
          (Q.reduction (Γ.completedEntry S edge W φ v)).1 g =
            constantCoeff (φ (D.lift (g edge) W v)) := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨P, Q, hQ, hP⟩ := Hadic.exists_quantization_completion_of_mem (k := ℂ)
    (reductionHom D hS) (reductionHom_algebraMap D hS)
    (reductionHom_surjective D hS
      (fun i j => by obtain ⟨W, φ, v, h, -⟩ := hentry i j; exact ⟨W, _, v, h⟩) hdet)
    (reductionHom_eq_zero_iff D hS) (mem_powIdeal_of_X_smul_eq_zero D hS)
  refine ⟨P, ⟨hS, hr, fun e f i j k l g => ?_⟩, Q, fun W edge φ v g => ?_⟩
  · obtain ⟨W, φ, v, hv, hdv⟩ := hentry i j
    obtain ⟨W', ψ, w, hw, hdw⟩ := hentry k l
    obtain ⟨c, hc, hval⟩ := exists_commutator hS hD hinv g e f φ v ψ w
    have he : reductionHom D hS (gaEntry Γ S e W (φ ⊗ₜ[ℂ⟦X⟧] v)) = entryFun G e i j :=
      Subtype.ext (funext fun g' =>
        (reductionHom_freeEntry D hS g' e W (show Module.Dual ℂ⟦X⟧ W.M from φ) v).trans (hv (g' e)))
    have hf : reductionHom D hS (gaEntry Γ S f W' (ψ ⊗ₜ[ℂ⟦X⟧] w)) = entryFun G f k l :=
      Subtype.ext (funext fun g' =>
        (reductionHom_freeEntry D hS g' f W' (show Module.Dual ℂ⟦X⟧ W'.M from ψ) w).trans
          (hw (g' f)))
    rw [← he, ← hf, hP _ _ _ hc, hval]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [pairDeriv, hdv, hdw]
  · exact (congrArg (fun F => F.1 g) (hQ _)).trans (reductionHom_freeEntry D hS g edge W φ v)

end FockRoslyModel
