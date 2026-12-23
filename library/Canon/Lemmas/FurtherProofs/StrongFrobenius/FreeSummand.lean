/-
Simple bimodules that are free as right modules.
-/
import Canon.Lemmas.Bimod.ExactModule
import Canon.Lemmas.Bimod.FPdimCat
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.NilpotentSubcategory

/-!
# Simple bimodules that are free as right modules

Let `A` and `B` be separable algebras of a fusion category, where `A` is a sum of invertible objects
`S i` and `B` is connected.  The free right `B`-modules `S i ⊗ B` are simple, so that every retract
of the right module `A ⊗ B` is free (`exists_obj_iso_of_retract`).  In particular some simple
`A`-`B`-bimodule is free as a right module (`exists_simple_free_right`).
-/

universe w v u v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace FurtherProofs.StrongFrobenius

section Retract

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [HasFiniteBiproducts C] {R : Type u₂} [Category.{v₂} R] [Preadditive R] [Linear k R]
  [IsLocallyFinite k R] [IsSemisimple R]

include k in
/-- Let `F` be an additive functor to a semisimple category that sends objects `S i` to simple
objects.  Then every retract of the value of `F` at the sum of the `S i` is a value of `F`. -/
theorem exists_obj_iso_of_retract (F : C ⥤ R) [F.Additive] {n : ℕ} {S : Fin n → C} {b : Bicone S}
    (hb : b.IsBilimit) (hS : ∀ i, Simple (F.obj (S i))) {P : R} (r : Retract P (F.obj b.pt)) :
    ∃ W : C, Nonempty (F.obj W ≅ P) := by
  have hbi : HasFiniteBiproducts R := IsLocallyFinite.hasFiniteBiproducts k R
  obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨e⟩⟩ := exists_bicone_simple k P
  have h : ∀ j : Fin m, ∃ i : Fin n, Nonempty (F.obj (S i) ≅ T j) := by
    intro j
    have := hT j
    by_contra hall
    push Not at hall
    let _ := IsLocallyFinite.toAbelian k R
    let f : T j ⟶ F.obj b.pt := b'.ι j ≫ e.inv ≫ r.i
    have h0 : ∀ i : Fin n, f ≫ F.map (b.π i) = 0 := by
      intro i
      by_contra hf
      have := hS i
      have : IsIso (f ≫ F.map (b.π i)) := isIso_of_hom_simple hf
      exact (hall i).elim' (asIso (f ≫ F.map (b.π i))).symm
    have h1 : f = 0 := by
      rw [← Category.comp_id f, ← F.map_id, ← IsBilimit.total hb, F.map_sum, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [F.map_comp, reassoc_of% h0 i, zero_comp]
    have h2 : f ≫ r.r ≫ e.hom ≫ b'.π j = 𝟙 (T j) := by
      simp [f]
    rw [h1, zero_comp] at h2
    exact id_nonzero (T j) h2.symm
  choose i hi using h
  refine ⟨⨁ fun j => S (i j), ⟨?_⟩⟩
  exact F.mapBiproduct _ ≪≫ biproduct.mapIso (fun j => (hi j).some) ≪≫
    (biproduct.uniqueUpToIso T hb').symm ≪≫ e.symm

end Retract

section Right

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A B : Mon C)

/-- The right module under a bimodule, as a bimodule over the trivial algebra on the left. -/
@[simps]
def forgetLeft : Bimod A B ⥤ Bimod (Mon.trivial C) B where
  obj P :=
    { X := P.X
      actLeft := (λ_ P.X).hom
      actRight := P.actRight
      one_actLeft := by
        change 𝟙 (𝟙_ C) ▷ P.X ≫ (λ_ P.X).hom = _
        rw [id_whiskerRight, Category.id_comp]
      left_assoc := by
        change (λ_ (𝟙_ C)).hom ▷ P.X ≫ (λ_ P.X).hom =
          (α_ (𝟙_ C) (𝟙_ C) P.X).hom ≫ 𝟙_ C ◁ (λ_ P.X).hom ≫ (λ_ P.X).hom
        monoidal
      middle_assoc := by
        change (λ_ P.X).hom ▷ B.X ≫ P.actRight =
          (α_ (𝟙_ C) P.X B.X).hom ≫ 𝟙_ C ◁ P.actRight ≫ (λ_ P.X).hom
        rw [leftUnitor_naturality]
        monoidal }
  map f :=
    { hom := f.hom
      left_act_hom := (leftUnitor_naturality f.hom).symm
      right_act_hom := f.right_act_hom }

/-- The right module under the free bimodule on the unit object is free on `A`. -/
def forgetLeftFreeIso :
    (forgetLeft A B).obj (Bimod.free A B (𝟙_ C)) ≅ Bimod.free (Mon.trivial C) B A.X :=
  Bimod.isoOfIso (show A.X ⊗ (𝟙_ C ⊗ B.X) ≅ 𝟙_ C ⊗ (A.X ⊗ B.X) from
    whiskerLeftIso A.X (λ_ B.X) ≪≫ (λ_ (A.X ⊗ B.X)).symm)
    (by
      change (λ_ (A.X ⊗ (𝟙_ C ⊗ B.X))).hom ≫ A.X ◁ (λ_ B.X).hom ≫ (λ_ (A.X ⊗ B.X)).inv =
        𝟙_ C ◁ (A.X ◁ (λ_ B.X).hom ≫ (λ_ (A.X ⊗ B.X)).inv) ≫
          (α_ (𝟙_ C) (𝟙_ C) (A.X ⊗ B.X)).inv ≫ (λ_ (𝟙_ C)).hom ▷ (A.X ⊗ B.X)
      monoidal)
    (by
      change ((α_ A.X (𝟙_ C ⊗ B.X) B.X).hom ≫
          A.X ◁ ((α_ (𝟙_ C) B.X B.X).hom ≫ 𝟙_ C ◁ μ[B.X])) ≫
            A.X ◁ (λ_ B.X).hom ≫ (λ_ (A.X ⊗ B.X)).inv =
        (A.X ◁ (λ_ B.X).hom ≫ (λ_ (A.X ⊗ B.X)).inv) ▷ B.X ≫
          (α_ (𝟙_ C) (A.X ⊗ B.X) B.X).hom ≫ 𝟙_ C ◁ ((α_ A.X B.X B.X).hom ≫ A.X ◁ μ[B.X])
      monoidal)

variable {A B}

/-- An isomorphism from a free right module to the right module under a bimodule `P`, read as an
isomorphism `W ⊗ B ≅ P` of the underlying objects that respects the right actions. -/
theorem exists_iso_of_forgetLeft_iso {P : Bimod A B} {W : C}
    (e : Bimod.free (Mon.trivial C) B W ≅ (forgetLeft A B).obj P) :
    ∃ θ : W ⊗ B.X ≅ P.X, θ.hom ▷ B.X ≫ P.actRight = (α_ W B.X B.X).hom ≫ W ◁ μ[B.X] ≫ θ.hom := by
  let f : 𝟙_ C ⊗ (W ⊗ B.X) ≅ P.X := (Bimod.forget (A := Mon.trivial C) (B := B)).mapIso e
  have hf : ((α_ (𝟙_ C) (W ⊗ B.X) B.X).hom ≫ 𝟙_ C ◁ ((α_ W B.X B.X).hom ≫ W ◁ μ[B.X])) ≫ f.hom =
      f.hom ▷ B.X ≫ P.actRight := e.hom.right_act_hom
  refine ⟨(λ_ (W ⊗ B.X)).symm ≪≫ f, ?_⟩
  change ((λ_ (W ⊗ B.X)).inv ≫ f.hom) ▷ B.X ≫ P.actRight =
    (α_ W B.X B.X).hom ≫ W ◁ μ[B.X] ≫ (λ_ (W ⊗ B.X)).inv ≫ f.hom
  rw [comp_whiskerRight, Category.assoc, ← hf]
  monoidal

end Right

section Simple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A B : Mon C}

/-- The free right module `S ⊗ B` on an invertible object over a connected separable algebra is
simple. -/
theorem simple_free_of_isInvertible (hB : IsSeparableAlgebra B.X)
    (hB1 : Module.finrank k (𝟙_ C ⟶ B.X) = 1) {S : C} (hS : IsInvertible S) :
    Simple (Bimod.free (Mon.trivial C) B S) := by
  have hss : IsSemisimple (Bimod (Mon.trivial C) B) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hB
  have hfa : IsFiniteAbelian k (Bimod (Mon.trivial C) B) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hB
  refine simple_of_finrank_end_eq_one k _ ?_
  obtain ⟨S', _, _, _⟩ := hS
  rw [Bimod.finrank_free_hom]
  calc Module.finrank k (S ⟶ 𝟙_ C ⊗ (S ⊗ B.X))
      = Module.finrank k (S ⊗ 𝟙_ C ⟶ S ⊗ B.X) :=
        (Linear.homCongr k (ρ_ S).symm (λ_ (S ⊗ B.X))).finrank_eq
    _ = 1 := by rw [finrank_tensorLeft_hom k S S', hB1]

/-- Let `A` and `B` be separable algebras of a fusion category, where `A` is a non-zero sum of
invertible objects and `B` is connected.  Some simple `A`-`B`-bimodule is free as a right
module. -/
theorem exists_simple_free_right (hA : IsSeparableAlgebra A.X) (hB : IsSeparableAlgebra B.X)
    (hB1 : Module.finrank k (𝟙_ C ⟶ B.X) = 1) {n : ℕ} {S : Fin n → C} {b : Bicone S}
    (hb : b.IsBilimit) (e : A.X ≅ b.pt) (hS : ∀ i, IsInvertible (S i)) (hA0 : ¬ IsZero A.X) :
    ∃ (P : Bimod A B) (W : C) (θ : W ⊗ B.X ≅ P.X), Simple P ∧
      θ.hom ▷ B.X ≫ P.actRight = (α_ W B.X B.X).hom ≫ W ◁ μ[B.X] ≫ θ.hom := by
  have hss : IsSemisimple (Bimod (Mon.trivial C) B) :=
    Bimod.isSemisimple_of_isSeparableAlgebra k isSeparableAlgebra_trivial hB
  have hfa : IsFiniteAbelian k (Bimod (Mon.trivial C) B) :=
    Bimod.isFiniteAbelian_of_isSeparableAlgebra k isSeparableAlgebra_trivial hB
  have hss' : IsSemisimple (Bimod A B) := Bimod.isSemisimple_of_isSeparableAlgebra k hA hB
  have hfa' : IsFiniteAbelian k (Bimod A B) := Bimod.isFiniteAbelian_of_isSeparableAlgebra k hA hB
  have hbi : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
  have hB0 : ¬ IsZero B.X := by
    intro h
    have : Subsingleton (𝟙_ C ⟶ B.X) := ⟨fun f g => h.eq_of_tgt f g⟩
    rw [Module.finrank_zero_of_subsingleton] at hB1
    exact zero_ne_one hB1
  -- a simple summand of the free bimodule on the unit object
  obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨e'⟩⟩ := exists_bicone_simple k (Bimod.free A B (𝟙_ C))
  have hm : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    have h1 : 𝟙 b'.pt = 0 := hb'.isLimit.hom_ext fun ⟨i⟩ => i.elim0
    have h2 : IsZero (Bimod.free A B (𝟙_ C)) := IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 h1) e'
    have h3 : IsZero (A.X ⊗ (𝟙_ C ⊗ B.X)) :=
      (Bimod.forget (A := A) (B := B)).map_isZero h2
    exact TensorCat.not_isZero_tensor_of_isFusion k hA0 (fun h => hB0 (h.of_iso (λ_ B.X).symm)) h3
  let r : Retract (T ⟨0, hm⟩) (Bimod.free A B (𝟙_ C)) :=
    { i := b'.ι _ ≫ e'.inv
      r := e'.hom ≫ b'.π _
      retract := by simp }
  let r' : Retract ((forgetLeft A B).obj (T ⟨0, hm⟩))
      ((Bimod.freeFunctor (Mon.trivial C) B).obj b.pt) :=
    (r.map (forgetLeft A B)).trans
      (Retract.ofIso (forgetLeftFreeIso A B ≪≫ (Bimod.freeFunctor (Mon.trivial C) B).mapIso e))
  obtain ⟨W, ⟨f⟩⟩ := exists_obj_iso_of_retract k (Bimod.freeFunctor (Mon.trivial C) B) hb
    (fun i => simple_free_of_isInvertible k hB hB1 (hS i)) r'
  obtain ⟨θ, hθ⟩ := exists_iso_of_forgetLeft_iso f
  exact ⟨T ⟨0, hm⟩, W, θ, hT _, hθ⟩

end Simple

end FurtherProofs.StrongFrobenius
