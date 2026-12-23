/-
The direct sum of the objects `E (X*, X)` over the simple objects `X` as a coend, in the form that
the definition of the canonical algebra uses.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.MonoidalExtension
import Canon.Lemmas.TensorCat.CanonicalAlgebra.Comm
import Canon.TensorCat.Deligne

/-!
# The coend of the objects `E (V*, V)`

Let `B` be a split semisimple braided category with finitely many simple objects `X i`, and let `E`
be a bilinear monoidal functor on `B × B`. The direct sum of the objects `E (X i*, X i)` is the
coend of the objects `E (V*, V)`, and an algebra.

* `TensorCat.CanonicalAlgebra.existsUnique_iota_comp`: the universal property.
* `TensorCat.CanonicalAlgebra.mulIota_eq`: the product, through the braiding of the duals.
* `TensorCat.IsDeligneProduct.isBilinear`: the external product of a Deligne product is bilinear.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Pivotal TensorProduct

universe w v v₁ v₂ u₁ u₂ w'

namespace TensorCat

/-- The external product of a Deligne product is bilinear. -/
theorem IsDeligneProduct.isBilinear {k : Type w} [Field k] {B : Type u₁} [Category.{v} B]
    [Preadditive B] [Linear k B] {P : Type u₂} [Category.{v} P] [Preadditive P] [Linear k P]
    {T : B × B ⥤ P} (hT : IsDeligneProduct k T) : CanonicalAlgebra.IsBilinear T k where
  map_add_left a a' b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv _ _ _ _
    rw [← he, ← he, ← he, add_tmul, map_add]
  map_add_right a b b' := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv _ _ _ _
    rw [← he, ← he, ← he, tmul_add, map_add]
  map_smul_left c a b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv _ _ _ _
    rw [← he, ← he, ← smul_tmul', map_smul]
  map_smul_right c a b := by
    obtain ⟨e, he⟩ := hT.exists_homEquiv _ _ _ _
    rw [← he, ← he, tmul_smul, map_smul]

namespace CanonicalAlgebra

section Bilinear

variable {k : Type w} {B : Type u₁} [Category.{v} B] [Preadditive B]

/-- A functor of pairs that is linear in each variable extends to tensors of morphisms. -/
theorem IsBilinear.isBilinear_pairs [Field k] [Linear k B] {P : Type u₂} [Category.{v} P]
    [Preadditive P] [Linear k P] {E : B × B ⥤ P} (hE : IsBilinear E k) :
    FurtherTheory.RTDefect.IsBilinear k E := fun _ _ _ _ =>
  ⟨lift (LinearMap.mk₂ k (fun f g => E.map (Prod.mkHom f g)) hE.map_add_left hE.map_smul_left
    hE.map_add_right hE.map_smul_right), fun _ _ => rfl⟩

/-- The tensor product of a linear monoidal category is bilinear. -/
theorem isBilinear_tensor (k : Type w) [Semiring k] (B : Type u₁) [Category.{v} B] [Preadditive B]
    [Linear k B] [MonoidalCategory B] [MonoidalPreadditive B] [MonoidalLinear k B] :
    IsBilinear (tensor B) k where
  map_add_left f f' g := by simp [MonoidalCategory.tensorHom_def]
  map_add_right f g g' := by simp [MonoidalCategory.tensorHom_def]
  map_smul_left c f g := by simp [MonoidalCategory.tensorHom_def]
  map_smul_right c f g := by simp [MonoidalCategory.tensorHom_def]

end Bilinear

section Decomposition

variable {P : Type u₂} [Category.{v₂} P] [Preadditive P] {α β : Type*} [Fintype α] [Fintype β]
  {Y Z : P} {U : α → P} {W : β → P} {p : ∀ a, Y ⟶ U a} {q : ∀ a, U a ⟶ Y} {p' : ∀ b, Z ⟶ W b}
  {q' : ∀ b, W b ⟶ Z}

/-- A map out of a finite direct sum is determined by its restrictions to the summands. -/
theorem hom_ext_of_sum (h : ∑ a, p a ≫ q a = 𝟙 Y) {M : P} {f g : Y ⟶ M}
    (hfg : ∀ a, q a ≫ f = q a ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h]
  simp only [Preadditive.sum_comp, Category.assoc, hfg]

/-- The tensor product of two finite direct sums is the direct sum of the tensor products. -/
theorem sum_tensorHom_comp [MonoidalCategory P] [MonoidalPreadditive P]
    (h : ∑ a, p a ≫ q a = 𝟙 Y) (h' : ∑ b, p' b ≫ q' b = 𝟙 Z) :
    ∑ x : α × β, (p x.1 ⊗ₘ p' x.2) ≫ (q x.1 ⊗ₘ q' x.2) = 𝟙 (Y ⊗ Z) := by
  simp only [tensorHom_comp_tensorHom, Fintype.sum_prod_type, ← tensor_sum, ← sum_tensor, h, h',
    id_tensorHom_id]

end Decomposition

section Monoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {Q : Type*} [Category Q] [MonoidalCategory Q]
  {D : Type*} [Category D] [MonoidalCategory D] {S : C ⥤ Q} [S.Monoidal] {E : C ⥤ D} [E.Monoidal]
  {Φ : Q ⥤ D} [Φ.Monoidal]

/-- Two objects are multiplied in the same way before and after a monoidal functor. -/
theorem tensorHom_inv_comp (e : S ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom] (a b c : C) (φ : a ⊗ b ⟶ c)
    {X : Q} (l : S.obj c ⟶ X) :
    (e.inv.app a ⊗ₘ e.inv.app b) ≫ Functor.LaxMonoidal.μ Φ (S.obj a) (S.obj b) ≫
        Φ.map (Functor.LaxMonoidal.μ S a b ≫ S.map φ ≫ l) =
      Functor.LaxMonoidal.μ E a b ≫ E.map φ ≫ e.inv.app c ≫ Φ.map l := by
  have h := NatTrans.IsMonoidal.tensor (τ := e.inv) a b
  have h' := e.inv.naturality φ
  rw [reassoc_of% h', reassoc_of% h]
  simp

/-- The unit is the same before and after a monoidal functor. -/
theorem ε_comp_map (e : S ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom] {X : Q} (l : S.obj (𝟙_ C) ⟶ X) :
    Functor.LaxMonoidal.ε Φ ≫ Φ.map (Functor.LaxMonoidal.ε S ≫ l) =
      Functor.LaxMonoidal.ε E ≫ e.inv.app (𝟙_ C) ≫ Φ.map l := by
  have h := NatTrans.IsMonoidal.unit (τ := e.inv)
  rw [reassoc_of% h]
  simp

end Monoidal

variable {k : Type w} [Semiring k]
  {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B] [Preadditive B]
  [MonoidalPreadditive B] [Linear k B] [MonoidalLinear k B]
  {P : Type u₂} [Category.{v₂} P] [Preadditive P] [Linear k P]
  {E : B × B ⥤ P} {ι : Type w'} {X : ι → B} (X' : ι → B) [∀ i, ExactPairing (X i) (X' i)]
  [HasBiproduct (summand E X X')]
  (hE : IsBilinear E k) (h : CenterInduction.IsSplitSemisimple k X)
include hE

/-- The universal property of the coend: every dinatural family factors through the canonical maps
by a unique map. -/
theorem existsUnique_iota_comp [Fintype ι] {M : P}
    {g : ∀ (V : B) [HasRightDual V], E.obj (Vᘁ, V) ⟶ M}
    (hg : ∀ (V W : B) [HasRightDual V] [HasRightDual W] (f : V ⟶ W),
      E.map (Prod.mkHom (rightAdjointMate f) (𝟙 V)) ≫ g V =
        E.map (Prod.mkHom (𝟙 (Wᘁ : B)) f) ≫ g W) :
    ∃! u : coendObj E X X' ⟶ M, ∀ (V : B) [HasRightDual V],
      iota E X' h V (Vᘁ : B) ≫ u = g V := by
  have hd (V V' : B) [ExactPairing V V'] := map_iota_desc X' (𝟭 P) hE h
    (fun Z Z' _ => @g Z ⟨Z'⟩) (fun Z Z' W W' _ _ f => @hg Z W ⟨Z'⟩ ⟨W'⟩ f) V V'
  refine ⟨∑ i, prj E X X' i ≫ @g (X i) ⟨X' i⟩, fun V _ => hd V (Vᘁ : B), fun f hf => ?_⟩
  refine map_coendObj_hom_ext X' (𝟭 P) fun a => ?_
  have h₂ : iota E X' h (X a) (X' a) ≫ f = @g (X a) ⟨X' a⟩ := @hf (X a) ⟨X' a⟩
  rw [← iota_family X' hE h a]
  exact h₂.trans (hd (X a) (X' a)).symm

variable [BraidedCategory B] [MonoidalCategory P] [E.Monoidal]

/-- The product of two canonical maps through the braiding of the duals: the braiding of the objects
is its transpose. -/
theorem mulIota_eq (Z Z' W W' : B) [ExactPairing Z Z'] [ExactPairing W W'] :
    mulIota E X' h Z Z' W W' = Functor.LaxMonoidal.μ E (Z', Z) (W', W) ≫
      E.map (Prod.mkHom (β_ Z' W').hom (𝟙 (Z ⊗ W))) ≫ iota E X' h (Z ⊗ W) (W' ⊗ Z') := by
  have hd := iota_dinatural X' hE h (Z ⊗ W) (W' ⊗ Z') (W ⊗ Z) (Z' ⊗ W') (β_ Z W).hom
  rw [rightMate_braiding_hom] at hd
  exact congrArg (Functor.LaxMonoidal.μ E (Z', Z) (W', W) ≫ ·) hd.symm

end CanonicalAlgebra

end TensorCat
