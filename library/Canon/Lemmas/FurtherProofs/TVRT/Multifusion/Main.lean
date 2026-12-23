/-
A bimodule category over a multifusion category that fixes every module category is regular.
-/
import Canon.Lemmas.FurtherProofs.TVRT.Multifusion.Comparison
import Canon.Lemmas.FieldTheoryResults.Spherical.Gadget.Main
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.LinearAlgebra.StdBasis

/-!
# Bimodule categories fixing all module categories

Over a semisimple tensor category on an algebraically closed field, let a bimodule category be free
of rank one on both sides and let composition with it send every module category to an equivalent
one. The gadget at the sum `G` of the simple objects is one of these module categories, and so the
bimodule category is regular. The unit object need not be simple: its endomorphisms act by scalars
on the morphisms into a simple object, which gives a basis of the morphisms `G ⊗ G ⟶ G` adapted to
them.

* `FurtherProofs.TVRT.Multifusion.exists_adapted_basis`: the basis.
* `FurtherProofs.TVRT.Multifusion.nonempty_equivalence_regular_of_fixes_modules`: the statement.
-/

namespace FurtherProofs.TVRT.Multifusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable FieldTheoryResults.Spherical.Gadget

universe w

noncomputable section

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

/-- The sum of a finite family with all simple objects splits a semisimple tensor category. -/
theorem splits_biproduct_simples [IsSemisimple C.carrier] [HasFiniteBiproducts C.carrier] {n : ℕ}
    {S : Fin n → C.carrier} (hS : ∀ X : C.carrier, Simple X → ∃ i, Nonempty (X ≅ S i)) :
    Splits (⨁ S) := fun x => by
  obtain ⟨m, T, b, hT, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k x
  choose σ hσ using fun q => hS (T q) (hT q)
  refine ⟨Fin m, inferInstance, fun q => e.hom ≫ b.π q ≫ (hσ q).some.hom ≫ biproduct.ι S (σ q),
    fun q => biproduct.π S (σ q) ≫ (hσ q).some.inv ≫ b.ι q ≫ e.inv, ?_⟩
  have h := congrArg (fun t => e.hom ≫ t ≫ e.inv) (IsBilimit.total hb)
  simpa [Preadditive.comp_sum, Preadditive.sum_comp] using h

/-- The morphisms into a sum of simple objects have a basis on whose members the endomorphisms of
the unit object act by scalars. -/
theorem exists_adapted_basis [IsAlgClosed k] [HasFiniteBiproducts C.carrier] {n : ℕ}
    {S : Fin n → C.carrier} (hS : ∀ i, Simple (S i)) (x : C.carrier) :
    ∃ (r : ℕ) (b : Module.Basis (Fin r) k (x ⟶ ⨁ S)),
      ∀ e j, ∃ a : k, b j ≫ leftScalar e (⨁ S) = a • b j := by
  classical
  have := C.isFiniteAbelian.finite_hom
  have := IsLocallyFinite.hasKernels k C.carrier
  let Φ : (∀ i, x ⟶ S i) ≃ₗ[k] (x ⟶ ⨁ S) :=
    { toFun := fun v => biproduct.lift v
      invFun := fun g i => g ≫ biproduct.π S i
      map_add' := fun v v' => by ext; simp
      map_smul' := fun a v => by ext; simp
      left_inv := fun v => by ext; simp
      right_inv := fun g => by ext; simp }
  let β := (Pi.basis fun i => Module.finBasis k (x ⟶ S i)).map Φ
  refine ⟨_, β.reindex (Fintype.equivFin _), fun e j => ?_⟩
  rw [Module.Basis.reindex_apply]
  obtain ⟨i, q⟩ := (Fintype.equivFin _).symm j
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id k (leftScalar e (S i))
  refine ⟨a, biproduct.hom_ext _ _ fun l => ?_⟩
  have hβ : β ⟨i, q⟩ = biproduct.lift (Pi.single i (Module.finBasis k (x ⟶ S i) q)) := by
    simp [β, Φ, Pi.basis_apply]
  rw [Category.assoc, ← leftScalar_naturality, hβ, Linear.smul_comp, biproduct.lift_π_assoc,
    biproduct.lift_π]
  rcases eq_or_ne l i with rfl | hl
  · rw [Pi.single_eq_same, ← ha, Linear.comp_smul, Category.comp_id]
  · rw [Pi.single_eq_of_ne hl, zero_comp, smul_zero]

/-- A bimodule category over a semisimple tensor category that is free of rank one on both sides and
whose composite with every module category is equivalent to that module category is equivalent to
the regular one. -/
theorem nonempty_equivalence_regular_of_fixes_modules [IsAlgClosed k] [IsSemisimple C.carrier]
    (Z : FinBimodCat k C C)
    (hR : ∃ z : Z.carrier, (MonoidalRightAction.actionLeft C.carrier z).IsEquivalence)
    (hL : ∃ z : Z.carrier, (MonoidalLeftAction.actionRight C.carrier z).IsEquivalence)
    (h : ∀ M : FinBimodCat k (FinTensorCat.vect k) C, ∃ P, Nonempty (Composite M Z P) ∧
      Nonempty (Bicategory.Equivalence P M)) :
    Nonempty (Bicategory.Equivalence (regular C) Z) := by
  obtain ⟨g, hg⟩ := hR
  obtain ⟨m, hm⟩ := hL
  have : (MonoidalRightAction.actionLeft C.carrier m).IsEquivalence :=
    isEquivalence_actionLeft_of_free g m
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  obtain ⟨n, S, hS, hS'⟩ := C.isFiniteAbelian.finite_simples
  have hG : Splits (⨁ S) := splits_biproduct_simples hS'
  obtain ⟨r, b, hb⟩ := exists_adapted_basis hS ((⨁ S) ⊗ ⨁ S)
  obtain ⟨P, ⟨c⟩, ⟨e⟩⟩ := h (bimodule (basisWithSum b) hG.detects)
  exact nonempty_equivalence_regular_of_composite b hG hb
    (c.postcomp e.hom (isEquivalence_of_equivalence e)) m

end

end FurtherProofs.TVRT.Multifusion
