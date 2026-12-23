import Canon.CategoryTheory.GradedVecCategories
import Canon.Lemmas.Links3.FusionCategory.Members
import Canon.Published3.FusionCategory.DaggerCategory
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fusion category of complex F-symbols and families of Hilbert spaces

An object of the fusion category of a system of complex F-symbols is a finite family of labels. For
each label it has a Hilbert space whose orthonormal basis is the set of the members with this label.
This gives an equivalence with the category of families of finite-dimensional Hilbert spaces, which
preserves the adjoints.
-/

universe u

noncomputable section

open CategoryTheory gradedVecCategories

namespace Published3.FSymbolSystem

variable {S : Type u} [Fintype S] [DecidableEq S] {T : FSymbolSystem ℂ S}

/-- The block of a matrix at a label, as a matrix that acts on column vectors. -/
def block {X Y : T.MatrixCat} (f : X ⟶ Y) (a : S) : Matrix (Members Y a) (Members X a) ℂ :=
  fun j i => f.1 i.1 j.1

/-- The blocks of an identity matrix are identity matrices. -/
theorem block_id (X : T.MatrixCat) (a : S) : block (𝟙 X) a = 1 := by
  ext j i
  rw [Matrix.one_apply, if_congr eq_comm rfl rfl, ← (memberDecomp X).coeff_ι_π a i j]
  exact (entry_memberDecomp (𝟙 X) a i j).symm.trans (congrArg (fun f =>
    FSymbol.Realization.coeff _ a ((memberDecomp X).ι a i ≫ f)) (Category.id_comp _))

/-- The blocks of a product of matrices are the products of the blocks. -/
theorem block_comp {X Y Z : T.MatrixCat} (f : X ⟶ Y) (g : Y ⟶ Z) (a : S) :
    block (f ≫ g) a = block g a * block f a := by
  ext l i
  rw [Matrix.mul_apply]
  refine (entry_memberDecomp (f ≫ g) a i l).symm.trans
    (((memberDecomp X).entry_comp (memberDecomp Y) (memberDecomp Z) f g a i l).trans ?_)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_memberDecomp, entry_memberDecomp, mul_comm]
  rfl

/-- The Hilbert spaces of an object. -/
def hilbFamily (X : T.MatrixCat) : HilbFamily.{u, u} S :=
  ⟨fun a => EuclideanSpace ℂ (Members X a), fun a => inferInstanceAs (NormedAddCommGroup
    (EuclideanSpace ℂ (Members X a))), fun a => inferInstanceAs (InnerProductSpace ℂ
    (EuclideanSpace ℂ (Members X a))), fun a => inferInstanceAs (FiniteDimensional ℂ
    (EuclideanSpace ℂ (Members X a))), Set.toFinite _⟩

/-- The functor that sends an object to its Hilbert spaces. -/
def toHilbFamily (T : FSymbolSystem ℂ S) : T.MatrixCat ⥤ HilbFamily.{u, u} S where
  obj := hilbFamily
  map f := fun a => (block f a).toEuclideanLin
  map_id X := funext fun a => by
    rw [block_id]
    exact Matrix.toLpLin_one _
  map_comp f g := funext fun a => by
    rw [block_comp]
    exact Matrix.toLpLin_mul_same _ _ _

open Classical in
/-- A matrix with given blocks. -/
theorem exists_block_eq {X Y : T.MatrixCat} (M : ∀ a, Matrix (Members Y a) (Members X a) ℂ) :
    ∃ f : X ⟶ Y, ∀ a, block f a = M a := by
  let f : X.1 → Y.1 → ℂ := fun i j =>
    if h : ∃ a, X.2.2 i = some a ∧ Y.2.2 j = some a then
      M h.choose ⟨j, h.choose_spec.2⟩ ⟨i, h.choose_spec.1⟩ else 0
  refine ⟨⟨f, fun i j hij => dif_neg ?_⟩, fun a => ?_⟩
  · rintro ⟨a, h1, h2⟩
    exact hij ⟨h1.trans h2.symm, by rw [h1]; exact Option.some_ne_none a⟩
  · ext ⟨j, hj⟩ ⟨i, hi⟩
    have h : ∃ a, X.2.2 i = some a ∧ Y.2.2 j = some a := ⟨a, hi, hj⟩
    have key : ∀ b (hb : X.2.2 i = some b ∧ Y.2.2 j = some b),
        M b ⟨j, hb.2⟩ ⟨i, hb.1⟩ = M a ⟨j, hj⟩ ⟨i, hi⟩ := by
      intro b hb
      obtain rfl := Option.some.inj (hi.symm.trans hb.1)
      rfl
    exact (dif_pos h).trans (key _ h.choose_spec)

instance : (toHilbFamily T).Faithful where
  map_injective {X Y f g} h := by
    refine FusionMat.hom_ext fun i j => ?_
    by_cases hij : X.2.2 i = Y.2.2 j ∧ X.2.2 i ≠ none
    · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 hij.2
      have h1 : block f a = block g a := Matrix.toEuclideanLin.injective (congrFun h a)
      exact congrFun (congrFun h1 ⟨j, hij.1.symm.trans ha⟩) ⟨i, ha⟩
    · exact (FusionMat.val_eq_zero f hij).trans (FusionMat.val_eq_zero g hij).symm

instance : (toHilbFamily T).Full where
  map_surjective {X Y} g := by
    obtain ⟨f, hf⟩ := exists_block_eq (X := X) (Y := Y) fun a => Matrix.toEuclideanLin.symm (g a)
    exact ⟨f, funext fun a => (congrArg _ (hf a)).trans (LinearEquiv.apply_symm_apply _ _)⟩

instance : (toHilbFamily T).EssSurj where
  mem_essImage Z := by
    let X : T.MatrixCat :=
      ⟨Σ a, Fin (Module.finrank ℂ (Z.space a)), inferInstance, fun i => some i.1⟩
    have e : ∀ a, Nonempty (EuclideanSpace ℂ (Members X a) ≃ₗ[ℂ] Z.space a) := by
      intro a
      refine FiniteDimensional.nonempty_linearEquiv_of_finrank_eq ?_
      rw [finrank_euclideanSpace, ← Fintype.card_fin (Module.finrank ℂ (Z.space a))]
      let t₀ : Fin (Module.finrank ℂ (Z.space a)) → Members X a := fun t => ⟨⟨a, t⟩, rfl⟩
      refine (Fintype.card_of_bijective (f := t₀) ⟨?_, ?_⟩).symm
      · exact fun t t' h => eq_of_heq (Sigma.mk.inj (congrArg Subtype.val h)).2
      · rintro ⟨⟨b, t⟩, h⟩
        obtain rfl := Option.some.inj h
        exact ⟨t, rfl⟩
    let f : (toHilbFamily T).obj X ⟶ Z := fun a => (e a).some.toLinearMap
    let g : Z ⟶ (toHilbFamily T).obj X := fun a => (e a).some.symm.toLinearMap
    exact ⟨X, ⟨⟨f, g, funext fun a => LinearMap.ext fun x => (e a).some.symm_apply_apply x,
      funext fun a => LinearMap.ext fun x => (e a).some.apply_symm_apply x⟩⟩⟩

/-- The functor to the families of Hilbert spaces is an equivalence. -/
instance : (toHilbFamily T).IsEquivalence where

/-- The functor to the families of Hilbert spaces preserves the adjoints. -/
theorem toHilbFamily_map_dagger {X Y : T.MatrixCat} (f : X ⟶ Y) :
    (toHilbFamily T).map (T.daggerCategory.dagger f) =
      TensorCat.DaggerCategory.dagger ((toHilbFamily T).map f) :=
  funext fun a => Matrix.toEuclideanLin_conjTranspose_eq_adjoint (block f a)

end Published3.FSymbolSystem
