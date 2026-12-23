/-
A finite tensor category that is Morita trivial and has a simple unit has one simple object.
-/
import Canon.Lemmas.Export.Category.DeligneSimplePairs
import Canon.Lemmas.TensorCat.Dual.VectRelativeDeligne

/-!
# Morita trivial finite tensor categories with simple unit

Over an algebraically closed field let a finite tensor category `A`, as a bimodule category over
itself, be the composite of a bimodule category from `A` to vector spaces and one from vector
spaces to `A`.  Then `A` is the Deligne tensor product of the two, and a simple object of `A` is
isomorphic to the unit as soon as the unit is simple.

* `TensorCat.FinBimodCat.Composite.nonempty_iso_unit`: the simple objects are units.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

namespace TensorCat

variable {k : Type w} [Field k]

section Factors

variable {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

/-- A nonzero morphism between objects of a Deligne tensor product gives nonzero morphisms between
the factors. -/
theorem IsDeligneTensorProduct.exists_hom_ne_zero {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {m m' : M} {n n' : N} {f : (T.obj m).obj n ⟶ (T.obj m').obj n'} (hf : f ≠ 0) :
    (∃ g : m ⟶ m', g ≠ 0) ∧ ∃ h : n ⟶ n', h ≠ 0 := by
  obtain ⟨e, -⟩ := hT.exists_linearEquiv_hom m m' n n'
  have ht : e.symm f ≠ 0 := fun h => hf (e.symm.map_eq_zero_iff.1 h)
  constructor
  · by_contra! h
    refine ht ?_
    induction e.symm f using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [h a, TensorProduct.zero_tmul]
    | add a b ha hb => rw [ha, hb, add_zero]
  · by_contra! h
    refine ht ?_
    induction e.symm f using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [h b, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]

end Factors

/-- Over an algebraically closed field, when a finite tensor category with simple unit is the
composite of bimodule categories to and from vector spaces, each of its simple objects is isomorphic
to the unit. -/
theorem FinBimodCat.Composite.nonempty_iso_unit [IsAlgClosed k] {A : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A (FinTensorCat.vect k)} {N : FinBimodCat k (FinTensorCat.vect k) A}
    (c : Composite M N (regular A)) [Simple (𝟙_ A.carrier)] (X : A.carrier) [Simple X] :
    Nonempty (X ≅ 𝟙_ A.carrier) := by
  have hT := c.isDeligneTensorProduct_vect
  have h1 : Simple (C := (regular A).carrier) (𝟙_ A.carrier) := ‹Simple (𝟙_ A.carrier)›
  have hX : Simple (C := (regular A).carrier) X := ‹Simple X›
  obtain ⟨m₀, n₀, _, _, ⟨i₀⟩⟩ := hT.exists_simple_iso (𝟙_ A.carrier : (regular A).carrier)
  obtain ⟨m, n, _, _, ⟨i⟩⟩ := hT.exists_simple_iso (X : (regular A).carrier)
  -- tensoring with `X` on the left moves the first factor of the unit, on the right the second
  let u : A.carrier := (c.functor.functor.obj m₀).obj n₀
  let j : 𝟙_ A.carrier ≅ u := i₀.symm
  let a₀ : X ≅ X ⊗ u := (ρ_ X).symm ≪≫ whiskerLeftIso X j
  let b₀ : X ≅ u ⊗ X := (λ_ X).symm ≪≫ whiskerRightIso j X
  let a : (c.functor.functor.obj m).obj n ≅ (c.functor.functor.obj (X ⊙ₗ m₀)).obj n₀ :=
    i ≪≫ a₀ ≪≫ Functor.LeftLinear.μₗIso (c.functor.functor.flip.obj n₀) X m₀
  let b : (c.functor.functor.obj m).obj n ≅ (c.functor.functor.obj m₀).obj (n₀ ⊙ᵣ X) :=
    i ≪≫ b₀ ≪≫ Functor.RightLinear.μᵣIso (c.functor.functor.obj m₀) n₀ X
  have hs := hT.simple_obj_obj m n
  have ha : a.hom ≠ 0 := fun h => id_nonzero ((c.functor.functor.obj m).obj n)
    (by rw [← a.hom_inv_id, h, zero_comp])
  have hb : b.hom ≠ 0 := fun h => id_nonzero ((c.functor.functor.obj m).obj n)
    (by rw [← b.hom_inv_id, h, zero_comp])
  obtain ⟨g, hg⟩ := (hT.exists_hom_ne_zero ha).2
  obtain ⟨f, hf⟩ := (hT.exists_hom_ne_zero hb).1
  obtain ⟨r⟩ := (Export.nonempty_obj_iso_iff hT).2
    ⟨Export.nonempty_iso_of_simple_hom_ne_zero (k := k) hf,
      Export.nonempty_iso_of_simple_hom_ne_zero (k := k) hg⟩
  exact ⟨i.symm ≪≫ r ≪≫ i₀⟩

end TensorCat
