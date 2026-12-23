import Canon.Lemmas.CategoryTheory.KaroubiExtension
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Monoidal
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Semisimplification
import Canon.TemperleyLieb.Fusion

/-!
# The semisimplification of the Temperley–Lieb category

The official category `CategoryTheory.Quotient (TemperleyLiebB.karoubiNegligibleRel R δ)` is the
idempotent completion of the Temperley–Lieb category divided by its negligible morphisms. The
semisimplification of the proofs has finite direct sums besides: the official category is a full
subcategory of it, closed under tensor products, and every object is a direct summand of a finite
direct sum of official objects. This holds over every commutative ring and for every loop value.

## Main results

* `ofQuotient`: the fully faithful linear functor from the official category.
* `exists_retract_ofQuotient`: the objects of the semisimplification.
* `imageFunctorIso`: the functor of the proofs from the idempotent completion is the official
  projection.
* `ofQuotientTensorIso`: the tensor products.
-/

noncomputable section

namespace Published2.Links.TemperleyLieb

open CategoryTheory CategoryTheory.Idempotents MonoidalCategory Canon

universe u

variable {R : Type u} [CommRing R] (δ : R)

/-- The functor from the official Temperley–Lieb category to the one of the proofs that keeps the
number of points and the arcs. -/
def ofOfficial : TemperleyLiebB.TLCat R δ ⥤ TLCat δ where
  obj n := TLCat.of δ n
  map {n m} f := (homEquiv δ n m).symm f
  map_id n := (LinearEquiv.symm_apply_eq _).2 (homEquiv_id n).symm
  map_comp _ _ := (LinearEquiv.symm_apply_eq _).2 <|
    ((homEquiv_comp _ _).trans (congrArg₂ _ (LinearEquiv.apply_symm_apply _ _)
      (LinearEquiv.apply_symm_apply _ _))).symm

instance : (ofOfficial δ).Additive where
  map_add {n m f g} := map_add (homEquiv δ n m).symm f g

instance : (ofOfficial δ).Linear R where
  map_smul {n m} f r := map_smul (homEquiv δ n m).symm r f

/-- The functor to the official Temperley–Lieb category and back is the identity. -/
def toOfficialCompIso : toOfficial δ ⋙ ofOfficial δ ≅ 𝟭 (TLCat δ) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {X Y} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (homEquiv δ X.n Y.n).symm_apply_apply f

instance : (ofOfficial δ).Full where
  map_surjective {n m} := (homEquiv δ n m).symm.surjective

instance : (ofOfficial δ).Faithful where
  map_injective {n m} := (homEquiv δ n m).symm.injective

/-- The functor from the official idempotent completion to the semisimplification of the proofs. -/
def ofKaroubi : Karoubi (TemperleyLiebB.TLCat R δ) ⥤ TL.Semisimplification δ :=
  (functorExtension₂ _ _).obj (ofOfficial δ) ⋙ TL.imageFunctor δ

instance : (ofKaroubi δ).Additive where
  map_add {P Q f g} := by
    have h : ((functorExtension₂ _ _).obj (ofOfficial δ)).map (f + g) =
        ((functorExtension₂ _ _).obj (ofOfficial δ)).map f +
          ((functorExtension₂ _ _).obj (ofOfficial δ)).map g :=
      Karoubi.hom_ext _ _ ((ofOfficial δ).map_add (f := f.f) (g := g.f))
    exact (congrArg (TL.imageFunctor δ).map h).trans (Functor.map_add _)

instance : (ofKaroubi δ).Linear R where
  map_smul {P Q} f r := by
    have h : ((functorExtension₂ _ _).obj (ofOfficial δ)).map (r • f) =
        r • ((functorExtension₂ _ _).obj (ofOfficial δ)).map f :=
      Karoubi.hom_ext _ _ ((ofOfficial δ).map_smul r f.f)
    exact (congrArg (TL.imageFunctor δ).map h).trans ((TL.imageFunctor δ).map_smul r _)

instance : (ofKaroubi δ).Full :=
  haveI := functorExtension₂_obj_full (ofOfficial δ)
  inferInstanceAs ((functorExtension₂ _ _).obj (ofOfficial δ) ⋙ TL.imageFunctor δ).Full

/-- Two morphisms of the official idempotent completion have the same image in the
semisimplification exactly when the official relation identifies them. -/
theorem ofKaroubi_map_eq_iff {P Q : Karoubi (TemperleyLiebB.TLCat R δ)} (f g : P ⟶ Q) :
    (ofKaroubi δ).map f = (ofKaroubi δ).map g ↔ TemperleyLiebB.karoubiNegligibleRel R δ f g := by
  rw [← sub_eq_zero, ← Functor.map_sub]
  refine (TL.imageFunctor_map_eq_zero_iff _).trans ((isNegligible_iff _).trans ?_)
  exact iff_of_eq (congrArg _ (((homEquiv δ P.X Q.X).apply_symm_apply (f - g).f).trans
    (map_sub (Karoubi.inclusionHom P Q) f g)))

/-- The official quotient of the idempotent completion by its negligible morphisms as a subcategory
of the semisimplification of the proofs. -/
def ofQuotient :
    CategoryTheory.Quotient (TemperleyLiebB.karoubiNegligibleRel R δ) ⥤ TL.Semisimplification δ :=
  CategoryTheory.Quotient.lift _ (ofKaroubi δ) fun _ _ f g h => (ofKaroubi_map_eq_iff δ f g).2 h

instance : (ofQuotient δ).Faithful where
  map_injective {X Y} f g h := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as) (Y := Y.as) g
    exact CategoryTheory.Quotient.sound _ ((ofKaroubi_map_eq_iff δ f g).1 h)

instance : (ofQuotient δ).Full where
  map_surjective {X Y} f := by
    obtain ⟨f, rfl⟩ := (ofKaroubi δ).map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨(CategoryTheory.Quotient.functor _).map f, rfl⟩

instance : (ofQuotient δ).Additive where
  map_add {X Y f g} := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as) (Y := Y.as) f
    obtain ⟨g, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as) (Y := Y.as) g
    exact (ofKaroubi δ).map_add (f := f) (g := g)

instance : (ofQuotient δ).Linear R where
  map_smul {X Y} f r := by
    obtain ⟨f, rfl⟩ := (CategoryTheory.Quotient.functor _).map_surjective (X := X.as) (Y := Y.as) f
    exact (ofKaroubi δ).map_smul r f

/-- The functor of the proofs from the idempotent completion of the Temperley–Lieb category to the
semisimplification is the projection onto the official quotient. -/
def imageFunctorIso :
    (functorExtension₂ _ _).obj (toOfficial δ) ⋙
        CategoryTheory.Quotient.functor (TemperleyLiebB.karoubiNegligibleRel R δ) ⋙ ofQuotient δ ≅
      TL.imageFunctor δ :=
  Functor.isoWhiskerRight ((functorExtension₂ _ _).mapIso (toOfficialCompIso δ)) (TL.imageFunctor δ)

/-- Every object of the semisimplification of the proofs is a direct summand of a finite direct sum
of official objects: its identity is a finite sum of maps through such objects. -/
theorem exists_retract_ofQuotient (Y : TL.Semisimplification δ) :
    ∃ (ι : Type) (_ : Fintype ι)
      (X : ι → CategoryTheory.Quotient (TemperleyLiebB.karoubiNegligibleRel R δ))
      (p : ∀ i, Y ⟶ (ofQuotient δ).obj (X i)) (q : ∀ i, (ofQuotient δ).obj (X i) ⟶ Y),
      ∑ i, p i ≫ q i = 𝟙 Y := by
  let S := TL.semisimplificationFunctor δ
  obtain ⟨P, rfl⟩ : ∃ P, S.obj P = Y := ⟨Y.as, rfl⟩
  let M := P.X
  let b := M.isoBiproductEmbedding
  let g (i : M.ι) := (Mat_.embedding (TLCat δ)).obj (M.X i)
  let e (i : M.ι) := ((functorExtension₂CompWhiskeringLeftToKaroubiIso _ _).app
    (Mat_.embedding (TLCat δ))).app (M.X i)
  let d (i : M.ι) := (imageFunctorIso δ).app ((toKaroubi _).obj (M.X i))
  refine ⟨M.ι, inferInstance, fun i => (CategoryTheory.Quotient.functor _).obj
    (((functorExtension₂ _ _).obj (toOfficial δ)).obj ((toKaroubi _).obj (M.X i))),
    fun i => S.map (P.decompId_i ≫ (toKaroubi _).map (b.hom ≫ Limits.biproduct.π g i) ≫
      (e i).inv) ≫ (d i).inv,
    fun i => (d i).hom ≫ S.map ((e i).hom ≫
      (toKaroubi _).map (Limits.biproduct.ι g i ≫ b.inv) ≫ P.decompId_p), ?_⟩
  have h (i : M.ι) : (P.decompId_i ≫ (toKaroubi _).map (b.hom ≫ Limits.biproduct.π g i) ≫
      (e i).inv) ≫ (e i).hom ≫ (toKaroubi _).map (Limits.biproduct.ι g i ≫ b.inv) ≫
        P.decompId_p = P.decompId_i ≫ (toKaroubi _).map (b.hom ≫
          (Limits.biproduct.π g i ≫ Limits.biproduct.ι g i) ≫ b.inv) ≫ P.decompId_p := by
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Functor.map_comp]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (?_ : ∑ i, S.map (P.decompId_i ≫
    (toKaroubi _).map (b.hom ≫ (Limits.biproduct.π g i ≫ Limits.biproduct.ι g i) ≫ b.inv) ≫
      P.decompId_p) = _)
  · rw [← h, S.map_comp]
    exact (Category.assoc _ _ _).trans (congrArg _ (Iso.inv_hom_id_assoc _ _))
  · rw [← Functor.map_sum, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum,
      ← Preadditive.comp_sum, ← Preadditive.sum_comp, Limits.biproduct.total, Category.id_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact (congrArg S.map ((congrArg _ (Category.id_comp _)).trans P.decompId.symm)).trans
      (S.map_id P)

/-- The idempotent completions have the same tensor product of objects: idempotents are put side by
side. -/
theorem karoubiTensor_eq (P Q : Karoubi (TemperleyLiebB.TLCat R δ)) :
    ((functorExtension₂ _ _).obj (ofOfficial δ)).obj P ⊗
        ((functorExtension₂ _ _).obj (ofOfficial δ)).obj Q =
      ((functorExtension₂ _ _).obj (ofOfficial δ)).obj (TemperleyLiebB.karoubiTensor P Q) := by
  refine Karoubi.ext rfl ?_
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine (TL.tensorHom_eq _ _).trans ((LinearEquiv.eq_symm_apply _).2 ?_)
  exact (homEquiv_tensorHomBilin _ _).trans (congrArg₂ (fun f g => TemperleyLiebB.tensorHom f g)
    (LinearEquiv.apply_symm_apply _ P.p) (LinearEquiv.apply_symm_apply _ Q.p))

/-- The tensor product of two official objects in the semisimplification is the official one. -/
def ofQuotientTensorIso (P Q : Karoubi (TemperleyLiebB.TLCat R δ)) :
    (ofQuotient δ).obj ((CategoryTheory.Quotient.functor _).obj P) ⊗
        (ofQuotient δ).obj ((CategoryTheory.Quotient.functor _).obj Q) ≅
      (ofQuotient δ).obj ((CategoryTheory.Quotient.functor _).obj
        (TemperleyLiebB.karoubiTensor P Q)) :=
  TL.tensorIso _ _ ≪≫ (TL.imageFunctor δ).mapIso (eqToIso (karoubiTensor_eq δ P Q))

end Published2.Links.TemperleyLieb
