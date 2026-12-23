import Canon.Lemmas.FurtherTheorems.RelativeProduct.TensorAdjoint
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom

/-!
# The gluing algebra of a symmetric fusion category

Let `E` be a symmetric fusion category over `ℂ` with braided full embeddings `ι : E ⥤ M` and
`κ : E ⥤ N`, and let `T : M × N ⥤ P` exhibit `P` as the Deligne product.  As `E` is symmetric, `ι`
is also braided for the reverse braiding of `M`, so the library's canonical algebra of `E`, the
object `⨁ₓ T (ι x*, κ x)`, is an algebra of `P`.  It is the gluing algebra of `E`:

* `FurtherTheorems.RelativeProduct.toRev_braided`: the embedding for the reverse braiding.
* `FurtherTheorems.RelativeProduct.glue ι κ T`: the canonical algebra.
* `FurtherTheorems.RelativeProduct.isCondensable_glue`, `isGluingAlgebra_glue`: it is condensable and a
  gluing algebra.
* `FurtherTheorems.RelativeProduct.exists_glue_iso`: every gluing algebra is isomorphic to it.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe v₁ v u₁ u₂ u₃ u₄

namespace FurtherTheorems.RelativeProduct

open TensorCat TensorCat.CanonicalAlgebra Published3

section Braided

variable {E : Type u₁} [Category.{v₁} E] [MonoidalCategory E] [SymmetricCategory E]
  {M : Type u₂} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided functor from a symmetric category is also braided for the reverse braiding of its
target. -/
instance toRev_braided (ι : E ⥤ M) [ι.Braided] : (RevBraided.toRev ι).Braided where
  braided X Y := by
    rw [SymmetricCategory.braiding_swap_eq_inv_braiding]
    exact RevBraided.μ_toRev_comp_map_braiding_inv ι X Y

end Braided

section Closure

variable {E : Type u₁} [Category.{v₁} E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P]

/-- Every morphism between values of the functor `(x, y) ↦ T (ι x, κ y)` is a sum of values. -/
theorem mem_closure_of_isDeligneProduct (ι : E ⥤ M) [ι.Full] (κ : E ⥤ N) [κ.Full] {T : M × N ⥤ P}
    (hT : IsDeligneProduct ℂ T) {x x' y y' : E}
    (g : (ι.prod κ ⋙ T).obj (x, y) ⟶ (ι.prod κ ⋙ T).obj (x', y')) :
    g ∈ AddSubgroup.closure {g | ∃ a b, emap (ι.prod κ ⋙ T) a b = g} := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj x) (ι.obj x') (κ.obj y) (κ.obj y')
  obtain ⟨t, rfl⟩ := e.surjective g
  induction t using TensorProduct.induction_on with
  | zero => exact (map_zero e).symm ▸ zero_mem _
  | tmul a b =>
    obtain ⟨a, rfl⟩ := ι.map_surjective a
    obtain ⟨b, rfl⟩ := κ.map_surjective b
    exact AddSubgroup.subset_closure ⟨a, b, (he _ _).symm⟩
  | add s t hs ht => exact (map_add e s t).symm ▸ add_mem hs ht

/-- On the morphisms between two pairs the functor `(x, y) ↦ T (ι x, κ y)` is an isomorphism from
the tensor product of the morphism spaces. -/
theorem exists_homEquiv_prod {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E]
    (ι : E ⥤ M) [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful] (κ : E ⥤ N) [κ.Additive]
    [κ.Linear ℂ] [κ.Full] [κ.Faithful] {T : M × N ⥤ P} (hT : IsDeligneProduct ℂ T) (X X' Y Y' : E) :
    ∃ e : ((X ⟶ X') ⊗[ℂ] (Y ⟶ Y')) ≃ₗ[ℂ]
        ((ι.prod κ ⋙ T).obj (X, Y) ⟶ (ι.prod κ ⋙ T).obj (X', Y')),
      ∀ f g, e (f ⊗ₜ g) = (ι.prod κ ⋙ T).map (Prod.mkHom f g) := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj X) (ι.obj X') (κ.obj Y) (κ.obj Y')
  exact ⟨(congr (.ofBijective (ι.mapLinearMap ℂ) ⟨ι.map_injective, ι.map_surjective⟩)
    (.ofBijective (κ.mapLinearMap ℂ) ⟨κ.map_injective, κ.map_surjective⟩)).trans e,
    fun f g => he (ι.map f) (κ.map g)⟩

end Closure

section Glue

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ]
  (T : M × N ⥤ P) [T.Monoidal]

instance : (RevBraided.toRev ι).Linear ℂ :=
  inferInstanceAs (ι.Linear ℂ)

/-- The functor `T`, with the braiding of `M` reversed twice. -/
def revRev : RevBraided (RevBraided M) × N ⥤ P :=
  T

instance : (revRev T).Monoidal :=
  inferInstanceAs T.Monoidal

instance [h : Fact (IsDeligneProduct ℂ T)] : Fact (IsDeligneProduct ℂ (revRev T)) :=
  h

/-- The canonical algebra `⨁ₓ T (ι x*, κ x)` of `E` in the Deligne product of `M` and `N`. -/
noncomputable abbrev glue : P :=
  canonicalAlgebra (RevBraided.toRev ι) κ (revRev T)

variable [hT : Fact (IsDeligneProduct ℂ T)] [κ.Full]

/-- The canonical algebra is condensable. -/
theorem isCondensable_glue [BraidedCategory P] [MonoidalLinear ℂ P] [IsFusion ℂ M] [IsFusion ℂ N]
    (hb : IsProdBraided T) : IsCondensable ℂ (glue ι κ T) := by
  have : Fact (IsProdBraided (revRev T)) := ⟨hb⟩
  exact canonicalAlgebra.isCondensable _ κ (revRev T)

end Glue

variable {E : Type u₁} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [SymmetricCategory E] [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RightRigidCategory E]
  [IsFusion ℂ E]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [BraidedCategory N]
  {P : Type u₄} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [MonoidalPreadditive P] [HasFiniteBiproducts P] [IsFusion ℂ P]
  (ι : E ⥤ M) [ι.Braided] [ι.Additive] [ι.Linear ℂ] [ι.Full] [ι.Faithful]
  (κ : E ⥤ N) [κ.Braided] [κ.Additive] [κ.Linear ℂ] [κ.Full] [κ.Faithful]
  (T : M × N ⥤ P) [T.Monoidal] [hT : Fact (IsDeligneProduct ℂ T)]

/-- The canonical algebra is a gluing algebra. -/
theorem isGluingAlgebra_glue : IsGluingAlgebra (ι.prod κ ⋙ T) (glue ι κ T) := by
  let _ := CanonicalAlgebra.fintypeSimpleClass E
  refine (isGluingAlgebra_iff _ (exists_homEquiv_prod ι κ hT.out) _).2 (IsPairingAlgebra.coendObj
    (E := pairFunctor (RevBraided.toRev ι) κ (revRev T)) (fun c : SimpleClass E => (c.out)ᘁ)
    (isBilinear_pairFunctor (RevBraided.toRev ι) κ (show IsDeligneProduct ℂ (revRev T) from hT.out))
    (isSplitSemisimple_out ℂ inferInstance)
    (mem_closure_of_isDeligneProduct ι κ hT.out) fun {x x' y y'} a b h => ?_)
  obtain ⟨e, he⟩ := hT.out.exists_homEquiv (ι.obj x) (ι.obj x') (κ.obj y) (κ.obj y')
  exact ((map_eq_zero_iff_of_tmul e he _ _).1 h).imp (ι.map_eq_zero_iff.1) (κ.map_eq_zero_iff.1)

/-- **The gluing algebra is the canonical algebra.**  Every gluing algebra of `E` in the Deligne
product of `M` and `N` is isomorphic, as an algebra, to `⨁ₓ T (ι x*, κ x)`. -/
theorem exists_glue_iso {A : P} [MonObj A] (hA : IsGluingAlgebra (ι.prod κ ⋙ T) A) :
    ∃ i : glue ι κ T ≅ A, IsMonHom i.hom := by
  have h := (isGluingAlgebra_iff _ (exists_homEquiv_prod ι κ hT.out) _).1
    (isGluingAlgebra_glue ι κ T)
  exact IsPairingAlgebra.exists_iso (exists_homEquiv_prod ι κ hT.out) h
    ((isGluingAlgebra_iff _ (exists_homEquiv_prod ι κ hT.out) _).1 hA)

end FurtherTheorems.RelativeProduct
