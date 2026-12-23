/-
The quantum characters of a closed surface do not span a copy of the fusion algebra.
-/
import Canon.AGS.ModuliAlgebra
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.FurtherProofs.ModuliAlgebra.CharacterSpan
import Canon.Lemmas.FurtherProofs.ModuliAlgebra.RootLattice
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.TypeALevelWeights
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.RestrictedBraiding
import Canon.ReshetikhinTuraev.StateSpace
import Canon.RootSystem.LacingNumber
import Canon.TensorCat.NegligibleIdeal
import Canon.TensorCat.QuotientPivotal

/-!
# The quantum characters of a closed surface do not span a copy of the fusion algebra

One clause of the claim on the truncated moduli algebra of a closed surface, read without further
conditions, says that the quantum characters `c(a)` of the loop around the cilium span a copy of
the fusion algebra in the invariant part of the loop algebra.  They do multiply by the fusion
rules, but our reading of this clause without further conditions fails in Lean.

**The witness** is `sl₂` at any level `k ≥ 1`, in any genus `g`.  The loop algebra of the closed
surface acts faithfully on the `g`-th tensor power of `⊕ V_b* ⊗ V_b`, and `c(a)` acts on the
summands isomorphic to `V_x` by the number `S_{ax} / S_{0x}`.  The centre `±1` of `SL₂` acts
trivially on `V_b* ⊗ V_b`, so only even `x` occur.  For these the columns `a` and `k - a` of the
S-matrix agree up to sign, and so do `c(a)` and `c(k - a)`.  Hence the dimension of the span is less
than the number `k + 1` of labels.  In the same way our reading of the clause fails in Lean
for every simple Lie algebra with a weight of level `k` outside the root lattice.

The clause is true for surfaces with a marked point,
`FurtherProofs.ModuliAlgebra.linearIndependent_quantumCharacter`, and the other clauses of the
claim are true for all closed surfaces, `AGS.moduliAlgebra_iso_end_stateSpace_proved`.

## Main results

* `FurtherProofs.finrank_span_quantumCharacter_le`: the dimension of the span is at most the
  number of weights of level `k` in the root lattice.
* `FurtherProofs.not_moduliAlgebra_with_faithful_copy`: **the claim, as we read and formalise it without further conditions,
  fails in Lean.**
-/

open QuantumGroup CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open _root_.AGS FurtherTheory.AGS

namespace FurtherProofs

open ModuliAlgebra

/-- **The span of the quantum characters is too small**: its dimension is at most the number of
weights of level `k` in the root lattice. -/
theorem finrank_span_quantumCharacter_le {I : Type} [Fintype I] {C : CartanDatum I} {k : ℕ} {ζ : ℂˣ}
    [(Tilting.isTilting C ζ).IsMonoidal] [BraidedCategory (Tilting.isTilting C ζ).FullSubcategory]
    (N : TensorIdeal ℂ (Tilting.isTilting C ζ).FullSubcategory) [RightRigidCategory N.Quotient]
    [IsFusion ℂ N.Quotient] [HasFiniteBiproducts N.Quotient]
    [Finite (TensorCat.SimpleClass N.Quotient)] {θ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient}
    (h : IsModular ℂ θ) (hκ : κ ≪≫ κ = θ.symm)
    (e : C.levelWeights k ≃ TensorCat.SimpleClass N.Quotient)
    (he : ∀ x : C.levelWeights k, ∃ T : (Tilting.isTilting C ζ).FullSubcategory,
      Tilting.IsIndecomposableTilting C ζ (x : I → ℤ) T.obj ∧
        Nonempty ((e x).out ≅ N.quotientMonoidalFunctor.1.obj T))
    [∀ X : N.Quotient, (tensorLeft X).IsLeftAdjoint] {F : BraidedCategory.CoendAlgebra N.Quotient}
    {g : ℕ} {M : Monodromy (graphAlgebra F g).X} (hM : IsBoundaryMonodromy κ F g 0 M) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun a : TensorCat.SimpleClass N.Quotient =>
      quantumCharacter κ M a.out)) ≤
      Nat.card {x : C.levelWeights k //
        (x : I → ℤ) ∈ AddSubgroup.closure (Set.range C.simpleRoot)} := by
  have := Fintype.ofFinite (TensorCat.SimpleClass N.Quotient)
  have : Finite (C.levelWeights k) := Finite.of_equiv _ e.symm
  rw [finrank_span_quantumCharacter h hκ hM]
  refine Nat.card_le_card_of_injective
    (fun x => ⟨e.symm x.1, ?_⟩) fun x y hxy => Subtype.ext (e.symm.injective ?_)
  · by_contra hx
    obtain ⟨K, hK⟩ := x.2
    obtain ⟨f, hf⟩ := exists_ne (0 : x.1.out ⟶ labelSpace F g K)
    obtain ⟨T, hT, ⟨i⟩⟩ := he (e.symm x.1)
    rw [e.apply_symm_apply] at i
    refine hf ((cancel_epi i.inv).1 ?_)
    exact (hom_tensorPow_eq_zero N F hx hT g (i.inv ≫ f)).trans comp_zero.symm
  · exact congrArg Subtype.val hxy

/-- For `sl₂` the weight `1` has every level `k ≥ 1` and lies outside the root lattice. -/
theorem card_levelWeights_rootLattice_lt {k : ℕ} (hk : 1 ≤ k) :
    Nat.card {x : (CartanDatum.typeA 1).levelWeights k // (x : Fin 1 → ℤ) ∈
      AddSubgroup.closure (Set.range (CartanDatum.typeA 1).simpleRoot)} <
        Nat.card ((CartanDatum.typeA 1).levelWeights k) := by
  have : Finite ((CartanDatum.typeA 1).levelWeights k) :=
    CartanDatum.finite_levelWeights _ (CartanDatum.IsFiniteType.exists_isGreatest_roots
      QuantumInvariant.isSimple_typeA_one.1 QuantumInvariant.isSimple_typeA_one.2.1) k
  have hmem : (fun _ => 1 : Fin 1 → ℤ) ∈ (CartanDatum.typeA 1).levelWeights k :=
    (CartanDatum.mem_levelWeights_typeA_iff le_rfl).2 ⟨fun _ => zero_le_one, by simpa using hk⟩
  have heven : ∀ x ∈ AddSubgroup.closure (Set.range (CartanDatum.typeA 1).simpleRoot),
      Even (x 0) := fun x hx => by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact Fin.cases ⟨1, rfl⟩ (fun i => i.elim0) i
    | zero => exact Even.zero
    | add x y _ _ hx hy => exact hx.add hy
    | neg x _ hx => exact hx.neg
  exact Finite.card_subtype_lt (x := ⟨_, hmem⟩) fun h => by simpa using heven _ h

/-- **The claim, as we read and formalise it without further conditions, fails in Lean.**  Our formal
reading has a counterexample: Lean shows that it does not hold that, for every
simple Lie algebra and every level `k ≥ 1`, in the modular category of the quantum group at that
level and for every genus `g`, the quantum characters `c(a)` of the loop around the cilium are
central invariant elements that span a copy of the fusion algebra, and the element `χ⁰`, on which
they act by the dimensions, cuts out an algebra isomorphic to the endomorphisms of the
Reshetikhin–Turaev space.  It fails already without the sphere, `g = 0`.  Of the copy only the
dimension is used, the number of weights of level `k`. -/
theorem not_moduliAlgebra_with_faithful_copy :
    ¬ ∀ {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (hC : C.IsSimple) (k : ℕ)
      (_ : 1 ≤ k) (s : ℂˣ) (_ : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
        (C.lacingNumber * (k + C.dualCoxeterNumber) * C.index)))
      (w₀ : List I) (_ : C.IsLongestWord w₀),
      haveI : Fact C.IsFiniteType := ⟨hC.1⟩
      ∃ (_ : Fact (∀ M, Tilting.isTilting C (s ^ C.index) M →
          Tilting.isTilting C (s ^ C.index) Mᘁ))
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
            ∀ κ : 𝟭 N.Quotient ≅ 𝟭 N.Quotient, κ ≪≫ κ = θQ.symm → ∀ g : ℕ, 1 ≤ g →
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
                    quantumCharacter κ M a.out)) = Nat.card (C.levelWeights k) ∧
                (∀ a : TensorCat.SimpleClass N.Quotient,
                  invariantMul (quantumCharacter κ M a.out) (flatnessProjection ℂ κ M) =
                    TensorCat.ribbonScalarDim ℂ θQ a.out • flatnessProjection ℂ κ M) ∧
                IsModuliAlgebra ℂ κ F g Fin.elim0
                  (Module.End ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g)) ∧
                (Module.finrank ℂ (ReshetikhinTuraev.stateSpace ℂ N.Quotient g) : ℂ) =
                  TensorCat.premodularDim ℂ θQ ^ ((g : ℤ) - 1) *
                    ∑ᶠ a : TensorCat.SimpleClass N.Quotient,
                      TensorCat.ribbonScalarDim ℂ θQ a.out ^ (2 - 2 * (g : ℤ)) := by
  intro H
  obtain ⟨w₀, hw⟩ := QuantumInvariant.isSimple_typeA_one.1.exists_isLongestWord
  obtain ⟨_, _, _, θ, -, -, _, _, _, hmod, ⟨e, he⟩, ⟨κ, hκ⟩, ⟨F⟩, hF⟩ :=
    H (CartanDatum.typeA 1) QuantumInvariant.isSimple_typeA_one 1 le_rfl
      (Units.mk0 _ (Complex.exp_ne_zero _)) rfl w₀ hw
  obtain ⟨_, hF⟩ := hF F
  obtain ⟨M, hM, -, -, hdim, -⟩ := hF κ hκ 1 le_rfl
  exact ((finrank_span_quantumCharacter_le _ hmod hκ e he hM).trans_lt
    (card_levelWeights_rootLattice_lt le_rfl)).ne hdim

end FurtherProofs

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
