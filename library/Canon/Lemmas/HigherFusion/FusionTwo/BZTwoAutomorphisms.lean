/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.FusionTwo.Classification.BZTwo
import Canon.Lemmas.ComplementaryLemmas.SuperVectorAutomorphism
import Canon.Lemmas.HigherCat.Equivariant

/-!
# The 2-group of super vector spaces

The braided automorphisms of the category of super vector spaces are all isomorphic to the identity,
and the monoidal automorphisms of the identity are a group of two elements.  So they form the
simplicial group `Bℤ/2`.

## Main results

* `HigherFusion.BZTwo.exists_equiv_automorphisms`
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite TensorCat

namespace HigherFusion

/-- **`Bℤ/2` is the 2-group of braided automorphisms of super vector spaces**, over an algebraically
closed field in which `2 ≠ 0`.  It has one vertex, and every braided linear functor from super
vector spaces to themselves is isomorphic to the identity by a monoidal isomorphism.  Its edges are
the monoidal automorphisms of the identity: both the product of edges and their composition in
`Bℤ/2` are the composition of automorphisms. -/
theorem BZTwo.exists_equiv_automorphisms (k : Type u) [Field k] [IsAlgClosed k] (h2 : (2 : k) ≠ 0) :
    (∀ x y : BZTwo.{u}.X _⦋0⦌, x = y) ∧
    (∀ (F : (SuperVec k).1 ⥤ (SuperVec k).1) [F.Braided] [F.Additive] [F.Linear k],
      ∃ τ : F ≅ 𝟭 _, NatTrans.IsMonoidal τ.hom) ∧
    ∃ e : BZTwo.{u}.X _⦋1⦌ ≃ {τ : 𝟭 (SuperVec k).1 ≅ 𝟭 _ // NatTrans.IsMonoidal τ.hom},
      (∀ x y, (e (HigherCat.mulApp BZTwo.X x y)).1 = (e x).1 ≪≫ (e y).1) ∧
      ∀ σ : BZTwo.{u}.X _⦋2⦌, (e (BZTwo.X.δ 1 σ)).1 = (e (BZTwo.X.δ 2 σ)).1 ≪≫
        (e (BZTwo.X.δ 0 σ)).1 := by
  -- `ℤ/2` has two elements
  have h1 : (.up (.ofAdd 1) : Parity.{u}) ≠ 1 := fun h => absurd (congrArg ULift.down h) (by decide)
  have hz (z : Parity.{u}) : z = 1 ∨ z = .up (.ofAdd 1) := by
    have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (this z.down).imp (congrArg ULift.up) (congrArg ULift.up)
  have h11 : (.up (.ofAdd 1) * .up (.ofAdd 1) : Parity.{u}) = 1 := ULift.ext _ _ (by decide)
  refine ⟨fun x y => ComposableArrows.ext₀ (Subsingleton.elim (α := PUnit) _ _),
    fun F => ComplementaryLemmas.SuperVectorAutomorphism.exists_iso_id k h2 F, ?_⟩
  -- so they are the monoidal automorphisms of the identity
  classical
  obtain ⟨τ, hτ, hττ, h⟩ := ComplementaryLemmas.SuperVectorAutomorphism.exists_parity k h2
  let f (z : Parity.{u}) : {τ : 𝟭 (SuperVec k).1 ≅ 𝟭 _ // NatTrans.IsMonoidal τ.hom} :=
    if z = 1 then ⟨.refl _, (h _).2 (.inl rfl)⟩ else ⟨τ, (h _).2 (.inr rfl)⟩
  have hf1 : (f 1).1 = .refl _ := congrArg Subtype.val (if_pos rfl)
  have hfτ : (f (.up (.ofAdd 1))).1 = τ := congrArg Subtype.val (if_neg h1)
  have hf (a b : Parity.{u}) : (f (a * b)).1 = (f a).1 ≪≫ (f b).1 := by
    rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl <;>
      simp only [one_mul, mul_one, h11, hf1, hfτ, hττ, Iso.refl_trans, Iso.trans_refl]
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab => ?_, fun t => ((h _).1 t.2).elim (fun e => ⟨1, Subtype.ext ?_⟩)
      fun e => ⟨.up (.ofAdd 1), Subtype.ext ?_⟩⟩
    · have hab := congrArg Subtype.val hab
      rcases hz a with rfl | rfl <;> rcases hz b with rfl | rfl
      · rfl
      · exact absurd (hfτ.symm.trans (hab.symm.trans hf1)) hτ
      · exact absurd (hfτ.symm.trans (hab.trans hf1)) hτ
      · rfl
    · exact hf1.trans e.symm
    · exact hfτ.trans e.symm
  let label (e : BZTwo.{u}.X _⦋1⦌) : Parity.{u} := ComposableArrows.hom e
  have hlabel : Function.Bijective label :=
    ⟨fun x y hxy => ComposableArrows.ext₁ rfl rfl (by simpa [label] using hxy), fun z =>
      ⟨.mk₁ (show SingleObj.star Parity.{u} ⟶ SingleObj.star Parity.{u} from z), rfl⟩⟩
  refine ⟨.ofBijective (f ∘ label) (hbij.comp hlabel), fun x y => hf (label x) (label y),
    fun σ => ?_⟩
  have key : label (BZTwo.X.δ 1 σ) = label (BZTwo.X.δ 2 σ) * label (BZTwo.X.δ 0 σ) :=
    (σ.map_comp (homOfLE (by decide : (0 : Fin 3) ≤ 1))
      (homOfLE (by decide : (1 : Fin 3) ≤ 2))).trans (mul_comm (G := Parity.{u}) _ _)
  exact (congrArg (fun z => (f z).1) key).trans (hf _ _)

end HigherFusion
