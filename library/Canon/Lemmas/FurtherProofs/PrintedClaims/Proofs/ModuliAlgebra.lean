/-
The truncated moduli algebra of a closed surface, with the span of the quantum characters as it
is without further conditions.
-/
import Canon.AGS.Representation.Proofs
import Canon.Lemmas.FurtherProofs.Refutations.FusionAlgebraCopy

/-!
# The truncated moduli algebra of a closed surface

Read without further conditions, the claim that the quantum characters of the loop around the
cilium span a copy of the fusion algebra does not hold,
`FurtherProofs.not_moduliAlgebra_with_faithful_copy`.  Here is the whole claim with this clause in its
place: the quantum characters obey the fusion rules, and the dimension of their span is the
number of simple objects that occur in the `g`-th tensor power of the coend.  Their highest weights
lie in the root lattice, `FurtherProofs.ModuliAlgebra.hom_tensorPow_eq_zero`.

## Main results

* `FurtherProofs.moduliAlgebra_closedSurface`: the claim.
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.AGS FurtherTheory.AGS

namespace FurtherProofs

universe w v u

/-- The category side of the theorem. -/
theorem moduliAlgebra_closedSurface_of_isModular {k : Type w} [Field k] [IsAlgClosed k]
    {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] [TensorCat.IsFusion k D] [HasFiniteBiproducts D]
    [Finite (TensorCat.SimpleClass D)] {θ : 𝟭 D ≅ 𝟭 D} (h : TensorCat.IsModular k θ)
    (F : BraidedCategory.CoendAlgebra D) :
    ∃ _ : ∀ X : D, (tensorLeft X).IsLeftAdjoint,
      ∀ κ : 𝟭 D ≅ 𝟭 D, κ ≪≫ κ = θ.symm → ∀ g : ℕ,
        ∃ M : Monodromy (graphAlgebra F g).X,
          IsBoundaryMonodromy κ F g 0 M ∧
          (∀ (a : TensorCat.SimpleClass D) x,
            invariantMul (quantumCharacter κ M a.out) x =
              invariantMul x (quantumCharacter κ M a.out)) ∧
          (∀ a b : TensorCat.SimpleClass D,
            invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
              ∑ᶠ c : TensorCat.SimpleClass D,
                (TensorCat.fusionCoeff k a.out b.out c.out : k) •
                  quantumCharacter κ M c.out) ∧
          Module.finrank k (Submodule.span k (Set.range fun a : TensorCat.SimpleClass D =>
            quantumCharacter κ M a.out)) = Nat.card {a : TensorCat.SimpleClass D //
              Nontrivial (a.out ⟶ GluingPattern.tensorPow F.X g)} ∧
          (∀ a : TensorCat.SimpleClass D,
            invariantMul (quantumCharacter κ M a.out) (flatnessProjection k κ M) =
              TensorCat.ribbonScalarDim k θ a.out • flatnessProjection k κ M) ∧
          IsModuliAlgebra k κ F g Fin.elim0
            (Module.End k (ReshetikhinTuraev.stateSpace k D g)) ∧
          (Module.finrank k (ReshetikhinTuraev.stateSpace k D g) : k) =
            TensorCat.premodularDim k θ ^ ((g : ℤ) - 1) *
              ∑ᶠ a : TensorCat.SimpleClass D,
                TensorCat.ribbonScalarDim k θ a.out ^ (2 - 2 * (g : ℤ)) := by
  obtain ⟨hadj, h'⟩ := moduliAlgebra_iso_end_stateSpace_of_isModular h F
  refine ⟨hadj, fun κ hκ g => ?_⟩
  obtain ⟨M, hM, hcen, hmul, hrest⟩ := h' κ hκ g
  have := Fintype.ofFinite (TensorCat.SimpleClass D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  refine ⟨M, hM, hcen, hmul, (ModuliAlgebra.finrank_span_quantumCharacter h hκ hM).trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)), hrest⟩
  exact ⟨fun ⟨K, hK⟩ => hK, fun hK => ⟨Fin.elim0, hK⟩⟩

/-- **The truncated moduli algebra of a closed surface is a full matrix algebra**, with the span of
the quantum characters.  The statement is that of `AGS.moduliAlgebra_iso_end_stateSpace` and one
clause more: the dimension of the span of the quantum characters of the loop around the cilium is
the number of classes of simple objects that occur in the `g`-th tensor power of the coend. -/
theorem moduliAlgebra_closedSurface {I : Type} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ) (hk : 1 ≤ k) (s : ℂˣ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
      (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
    (w₀ : List I) (hw : C.IsLongestWord w₀) :
    haveI : Fact C.IsFiniteType := ⟨hC.1⟩
    ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M → Tilting.isTilting C (s ^ C.index) Mᘁ))
      (_ : (Tilting.isTilting C (s ^ C.index)).IsMonoidal)
      (_ : BraidedCategory (Tilting.isTilting C (s ^ C.index)).FullSubcategory)
      (θ : 𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory ≅
        𝟭 (Tilting.isTilting C (s ^ C.index)).FullSubcategory),
      (∀ (X Y : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (t : (X.obj ⊗ Y.obj).V),
        (β_ X Y).hom.hom t = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w₀ t) ∧
      (∀ (X : (Tilting.isTilting C (s ^ C.index)).FullSubcategory) (v : X.obj.V),
        (θ.hom.app X).hom v = RestrictedUq.twist C s X.obj.ρ w₀ v) ∧
      let N := TensorIdeal.negligible ℂ (Tilting.isTilting C (s ^ C.index)).FullSubcategory
      let θQ := TensorIdeal.Quotient.natIsoId N θ
      ∃ (_ : TensorCat.IsFusion ℂ N.Quotient) (_ : HasFiniteBiproducts N.Quotient)
        (_ : Finite (TensorCat.SimpleClass N.Quotient)),
      TensorCat.IsModular ℂ θQ ∧
      (∃ e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient,
        ∀ x : C.levelWeights k,
          ∃ T : (Tilting.isTilting C (s ^ C.index)).FullSubcategory,
            Tilting.IsIndecomposableTilting C (s ^ C.index) (x : I → ℤ) T.obj ∧
              Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T)) ∧
      (∃ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm) ∧
      Nonempty (BraidedCategory.CoendAlgebra N.Quotient) ∧
      ∀ F : BraidedCategory.CoendAlgebra N.Quotient,
        ∃ _ : ∀ X : N.Quotient, (tensorLeft X).IsLeftAdjoint,
          ∀ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm → ∀ g : ℕ,
            ∃ M : Monodromy (graphAlgebra F g).X,
              IsBoundaryMonodromy κ F g 0 M ∧
              (∀ (a : TensorCat.SimpleClass N.Quotient) x,
                invariantMul (quantumCharacter κ M a.out) x =
                  invariantMul x (quantumCharacter κ M a.out)) ∧
              (∀ a b : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (quantumCharacter κ M b.out) =
                  ∑ᶠ c : TensorCat.SimpleClass N.Quotient,
                    (TensorCat.fusionCoeff ℂ a.out b.out c.out : ℂ) •
                      quantumCharacter κ M c.out) ∧
              Module.finrank ℂ (Submodule.span ℂ
                (Set.range fun a : TensorCat.SimpleClass N.Quotient =>
                  quantumCharacter κ M a.out)) =
                  Nat.card {a : TensorCat.SimpleClass N.Quotient //
                    Nontrivial (a.out ⟶ GluingPattern.tensorPow F.X g)} ∧
              (∀ a : TensorCat.SimpleClass N.Quotient,
                invariantMul (quantumCharacter κ M a.out) (flatnessProjection ℂ κ M) =
                  TensorCat.ribbonScalarDim ℂ θQ a.out • flatnessProjection ℂ κ M) ∧
              IsModuliAlgebra ℂ κ F g Fin.elim0
                (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g)) ∧
              (Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g) : ℂ) =
                TensorCat.premodularDim ℂ θQ ^ ((g : ℤ) - 1) *
                  ∑ᶠ a : TensorCat.SimpleClass N.Quotient,
                    TensorCat.ribbonScalarDim ℂ θQ a.out ^ (2 - 2 * (g : ℤ)) := by
  have : Fact C.IsFiniteType := ⟨hC.1⟩
  obtain ⟨hD, hM, br, θ, hβ, hθ, hfus, hbip, hfin, hmod, he⟩ :=
    exists_modular_levelCategory C hC k hk s hs w₀ hw
  exact ⟨hD, hM, br, θ, hβ, hθ, hfus, hbip, hfin, hmod, he, exists_sqrt_natIso ℂ _,
    nonempty_coendAlgebra_of_isFusion ℂ, fun F => moduliAlgebra_closedSurface_of_isModular hmod F⟩

end FurtherProofs
