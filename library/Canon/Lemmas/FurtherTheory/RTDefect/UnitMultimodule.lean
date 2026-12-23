/-
Multimodules over algebras whose units are isomorphisms.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Multimodule

/-!
# Multimodules over trivial algebras

An algebra whose unit is an isomorphism acts on every object in exactly one way.

* `FurtherTheory.RTDefect.unitMod`: this action.
* `FurtherTheory.RTDefect.CyclicMultimodule.ofUnits`: cyclic multimodules over such algebras.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat

noncomputable section

universe u v w t

namespace FurtherTheory.RTDefect

variable {k : Type u} [CommRing k] {B : LinearRibbonCat.{v, w} k}

/-- Over an algebra whose unit is an isomorphism every morphism is one of modules. -/
theorem smul_comp_of_isIso_one {A : B.Obj} [MonObj A] [IsIso η[A]] {M N : B.Obj} {a : A ⊗ M ⟶ M}
    {b : A ⊗ N ⟶ N} (ha : η[A] ▷ M ≫ a = (λ_ M).hom) (hb : η[A] ▷ N ≫ b = (λ_ N).hom)
    (f : M ⟶ N) : a ≫ f = A ◁ f ≫ b := by
  rw [← cancel_epi (η[A] ▷ M), reassoc_of% ha, ← whisker_exchange_assoc, hb, leftUnitor_naturality]

/-- The action of an algebra whose unit is an isomorphism. -/
@[instance_reducible]
def unitMod (A : B.Obj) [MonObj A] [IsIso η[A]] (M : B.Obj) : ModObj A M :=
  have h : η[A] ▷ M ≫ inv η[A] ▷ M ≫ (λ_ M).hom = (λ_ M).hom := by
    rw [← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  { smul := inv η[A] ▷ M ≫ (λ_ M).hom
    one_smul := h
    mul_smul := by
      change μ[A] ▷ M ≫ inv η[A] ▷ M ≫ (λ_ M).hom =
        (α_ A A M).hom ≫ A ◁ (inv η[A] ▷ M ≫ (λ_ M).hom) ≫ inv η[A] ▷ M ≫ (λ_ M).hom
      rw [← cancel_epi ((η[A] ▷ A) ▷ M), ← comp_whiskerRight_assoc, MonObj.one_mul,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, h]
      monoidal }

/-- Such an action commutes with every other one up to the braiding. -/
theorem braidCommute_of_isIso_one {X A M : B.Obj} [MonObj A] [IsIso η[A]] (a : X ⊗ M ⟶ M)
    {b : A ⊗ M ⟶ M} (hb : η[A] ▷ M ≫ b = (λ_ M).hom) : BraidCommute a b := by
  rw [BraidCommute, ← cancel_epi (η[A] ▷ (X ⊗ M)), ← whisker_exchange_assoc, hb,
    leftUnitor_naturality, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hb,
    braiding_tensorUnit_left]
  monoidal

/-- A turn leaves such an action as it is. -/
theorem turnedAction_of_isIso_one {A M : B.Obj} [MonObj A] [IsIso η[A]] {a : A ⊗ M ⟶ M}
    (ha : η[A] ▷ M ≫ a = (λ_ M).hom) : turnedAction B a = a := by
  rw [turnedAction_eq_conj, smul_comp_of_isIso_one ha ha]
  dsimp only [Functor.id_obj]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id_app]
  simp

variable {L : Type t} {alg : L → Mon B.Obj} {n : ℕ} {list : Fin n → L × ℤˣ}

/-- If the unit of an algebra is an isomorphism, so is that of its opposite. -/
theorem isIso_one_signedAlgebra (a : L) (s : ℤˣ) (h : IsIso η[(alg a).X]) :
    IsIso η[(signedAlgebra B alg (a, s)).X] := by
  have key : ∀ A : Mon B.Obj, A = alg a ∨ A = Mon.braidedOpposite (alg a) → IsIso η[A.X] := by
    rintro _ (rfl | rfl) <;> exact h
  exact key _ (by unfold signedAlgebra; split <;> simp)

namespace CyclicMultimodule

/-- A cyclic multimodule over algebras whose units are isomorphisms is an object with automorphisms
for the rotations that leave the list as it is. -/
def ofUnits (h : ∀ i, IsIso η[(signedAlgebra B alg (list i)).X]) (M : B.Obj)
    (rot : ∀ p ≤ n, (∀ i, list ((finRotate n ^ p) i) = list i) → (M ≅ M))
    (zero : ∀ hp h, rot 0 hp h = Iso.refl M)
    (add : ∀ p q hp hq hpq h h' h'', rot (p + q) hpq h'' = rot p hp h ≪≫ rot q hq h')
    (full : ∀ hp h, rot n hp h = B.twist.app M) : CyclicMultimodule B alg list where
  obj := M
  act i a hi :=
    have : IsIso η[(signedAlgebra B alg a).X] := hi ▸ h i
    unitMod _ M
  act_comm i j _ :=
    have := h j
    braidCommute_of_isIso_one _ (unitMod _ M).one_smul
  rotation := rot
  rotation_zero := zero
  rotation_add := add
  rotation_full := full
  rotation_act p hp hl i := by
    have := h i
    have hu := (unitMod (signedAlgebra B alg (list i)).X M).one_smul
    refine (smul_comp_of_isIso_one hu hu (rot p hp hl).hom).trans (congrArg _ ?_)
    exact (Function.iterate_fixed (turnedAction_of_isIso_one hu) _).symm

end CyclicMultimodule

end FurtherTheory.RTDefect

end
