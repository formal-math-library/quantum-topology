import Canon.Lemmas.Links.TensorCategory.CanonicalAlgebra

/-!
# The canonical algebra as a direct sum over the simple objects

Let `A` be a braided fusion category with simple objects `X i`, and let `E` be a bilinear monoidal
functor on `A × A`. The direct sum `TensorCat.CanonicalAlgebra.coendObj` of the objects
`E (X i*, X i)` is an algebra, with the multiplication `TensorCat.CanonicalAlgebra.mul` and the unit
`TensorCat.CanonicalAlgebra.one`.

The functor `E` is the composite of the external product `T` and of a monoidal functor `Φ` on the
Deligne product `A ⊠ A` (`FurtherTheory.RTDefect.exists_monoidal_extension`). The direct sum is the
image under `Φ` of the canonical algebra `Published.TensorCategory.CanonicalAlgebra` of `A`. For
`E = T` the functor `Φ` is the identity, and the direct sum is the canonical algebra itself.

## Main results

* `Published.Links.CanonicalAlgebra.existsUnique_iso`: the direct sum is isomorphic to the image of
  every canonical algebra, in exactly one way.
* `Published.Links.CanonicalAlgebra.one_comp`, `Published.Links.CanonicalAlgebra.mul_comp`,
  `Published.Links.CanonicalAlgebra.mulIota_comp`: the isomorphism respects the unit, the product,
  and the product of two canonical maps.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TensorCat.CanonicalAlgebra
open scoped MonObj

universe v

namespace Published.Links.CanonicalAlgebra

variable {k : Type*} [Field k] [IsAlgClosed k] {A : Type*} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [BraidedCategory A] [TensorCat.IsFusion k A]
  [MonoidalPreadditive A] [MonoidalLinear k A]
  {P : Type*} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [MonoidalPreadditive P] [MonoidalLinear k P] {T : A × A ⥤ P} [T.Monoidal]
  (F : TensorCategory.CanonicalAlgebra k T)
  {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] {E : A × A ⥤ D} [E.Monoidal]
  {J : Type*} [Fintype J] {X : J → A} (X' : J → A) [∀ j, ExactPairing (X j) (X' j)]
  [HasBiproduct (summand E X X')] (hE : IsBilinear E k)
  (h : CenterInduction.IsSplitSemisimple k X)
  {Φ : P ⥤ D} [Φ.Monoidal] [Φ.Additive] (e : T ⋙ Φ ≅ E) [NatTrans.IsMonoidal e.hom]

/-- **The two canonical algebras agree.** The direct sum over the simple objects, with the algebra
structure `TensorCat.CanonicalAlgebra.monObj`, is isomorphic to the image of every canonical algebra
`F` in the sense of `Published.TensorCategory.CanonicalAlgebra`, by exactly one isomorphism of
algebras that respects the canonical maps. -/
theorem existsUnique_iso :
    ∃! i : @Mon.mk D _ _ (coendObj E X X') (monObj E X' hE h) ≅ Φ.mapMon.obj F.toMon,
      ∀ (V : A) [HasRightDual V],
        iota E X' h V (Vᘁ : A) ≫ i.hom.hom = e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V) :=
  F.existsUnique_iso_image X' hE h e

variable {F} {i : coendObj E X X' ⟶ Φ.obj F.X} (hi : ∀ (V : A) [HasRightDual V],
  iota E X' h V (Vᘁ : A) ≫ i = e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V))
include hE hi

/-- The comparison map with the image of a canonical algebra is the underlying map of an isomorphism
of algebras. -/
theorem exists_iso_hom_eq :
    ∃ i' : @Mon.mk D _ _ (coendObj E X X') (monObj E X' hE h) ≅ Φ.mapMon.obj F.toMon,
      i'.hom.hom = i := by
  obtain ⟨i', hi', -⟩ := existsUnique_iso F X' hE h e
  refine ⟨i', map_coendObj_hom_ext X' (𝟭 D) fun j => ?_⟩
  change inj E X X' j ≫ i'.hom.hom = inj E X X' j ≫ i
  rw [← iota_family X' hE h j]
  exact (@hi' (X j) ⟨X' j⟩).trans (@hi (X j) ⟨X' j⟩).symm

/-- **The units agree.** Under the isomorphism of the direct sum over the simple objects with the
image of a canonical algebra `Published.TensorCategory.CanonicalAlgebra`, the morphism
`TensorCat.CanonicalAlgebra.one` is the unit of the latter. -/
theorem one_comp : one E X' h ≫ i = Functor.LaxMonoidal.ε Φ ≫ Φ.map η[F.X] := by
  obtain ⟨i', rfl⟩ := exists_iso_hom_eq X' hE h e hi
  exact i'.hom.isMonHom_hom.one_hom

/-- **The multiplications agree.** Under the isomorphism of the direct sum over the simple objects
with the image of a canonical algebra `Published.TensorCategory.CanonicalAlgebra`, the morphism
`TensorCat.CanonicalAlgebra.mul` is the multiplication of the latter. -/
theorem mul_comp :
    mul E X' h ≫ i = (i ⊗ₘ i) ≫ Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] := by
  obtain ⟨i', rfl⟩ := exists_iso_hom_eq X' hE h e hi
  exact i'.hom.isMonHom_hom.mul_hom

/-- **The products of canonical maps agree.** Under the isomorphism of the direct sum over the
simple objects with the image of a canonical algebra `Published.TensorCategory.CanonicalAlgebra`,
the morphism `TensorCat.CanonicalAlgebra.mulIota` of two objects is the product of their canonical
maps in the latter. -/
theorem mulIota_comp (V W : A) [HasRightDual V] [HasRightDual W] :
    mulIota E X' h V (Vᘁ : A) W (Wᘁ : A) ≫ i =
      ((e.inv.app (Vᘁ, V) ≫ Φ.map (F.ι V)) ⊗ₘ (e.inv.app (Wᘁ, W) ≫ Φ.map (F.ι W))) ≫
        Functor.LaxMonoidal.μ Φ F.X F.X ≫ Φ.map μ[F.X] := by
  rw [← iota_tensorHom_iota_mul X' hE h, Category.assoc, mul_comp X' hE h e hi,
    tensorHom_comp_tensorHom_assoc, hi, hi]

end Published.Links.CanonicalAlgebra
