import Canon.HigherCat.RowsAmbient
import Canon.Lemmas.HigherCat.AlgUpleImage
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Constant rows and their ambient space

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` gives the family of rows that is
constant at `q`.  The `Γ`-object of all maps into the powers of these rows is the `Γ`-object of
all maps into the powers of `q`, extended by further directions in which it is constant.

## Main definitions and results

* `HigherCat.constRows m q`: the rows constant at `q`.
* `HigherCat.extendRows a m`: the functor extending an uple space by `m` further directions
  in which it is constant.
* `HigherCat.rowsAmbientConstIso`: the ambient space of constant rows.
* `HigherCat.exists_iso_of_range_eq`: functors to uple spaces with injective maps to the same
  functor and the same images are isomorphic.
* `HigherCat.compositeAlg_eq_inf_fullSubcomplex`, `HigherCat.algLevel_eq_range_core`: the
  composite algebras of `q`, and their chains of maps, described through the images of
  composite algebras under the identity of the total space.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace HigherCat

open InfinityCat

variable {n m : ℕ} {V : SSet.{u}}

/-- The family of rows, indexed by the multi-indices of length `m`, that is constant at
`q : V ⟶ N(Fin_*)`. -/
def constRows (m : ℕ) (q : V ⟶ NFin.{u}) :
    (Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj V ⟶ (Functor.const _).obj NFin.{u} :=
  (Functor.const _).map q

/-- The functor extending an `a`-uple simplicial space by `m` further directions in which it
is constant: its space at a multi-index of length `a + m` is the space at the first `a`
entries. -/
def extendRows (a m : ℕ) : NUpleSimplicialSpace.{u} a ⥤ NUpleSimplicialSpace.{u} (a + m) :=
  (Functor.whiskeringLeft _ _ _).obj (takeFunctor a m).op

/-- With no further direction, extending an uple space changes nothing. -/
theorem extendRows_zero (a : ℕ) : extendRows.{u} a 0 = 𝟭 (NUpleSimplicialSpace.{u} a) :=
  rfl

/-- The maps in a value of the uncurried functor of rows constant at one value are the maps in
that value of the functor whiskered on both sides. -/
private theorem uncurry_flip_const_map {A B C D J L P N S : Type*} [Category A] [Category B]
    [Category C] [Category D] [Category J] [Category L] [Category P] [Category N] [Category S]
    (X : S ⥤ B ⥤ C) (V : S) (F : A ⥤ B) (H : C ⥤ D) (K : D ⥤ J ⥤ L) (Q : N ⥤ P) (T : N ⥤ J)
    (a : A) {i i' : N} (g : i ⟶ i') :
    ((((Functor.const P).obj V ⋙ X ⋙ (Functor.whiskeringLeft A B C).obj F ⋙
      (Functor.whiskeringRight A C (J ⥤ L)).obj (H ⋙ K)).flip ⋙ Functor.uncurry ⋙
        (Functor.whiskeringLeft _ _ _).obj (Functor.prod' Q T)).obj a).map g =
      ((F ⋙ X.obj V ⋙ H ⋙ K).obj a).map (T.map g) := by
  simp

/-- The `Γ`-object of all maps into the simplicial sets containing the powers of the rows
constant at `V` is the `Γ`-object of all maps into the simplicial sets containing the powers
of `V`, extended by `m` directions in which it is constant. -/
noncomputable def rowsAmbientConstIso (V : SSet.{u}) (n m : ℕ) :
    rowsAmbient ((Functor.const (Fin m → SimplexCategory)ᵒᵖ).obj V) n ≅
      gammaAmbient V n ⋙ extendRows (n + 1) m :=
  NatIso.ofComponents
    (fun k => NatIso.ofComponents (fun K => Iso.refl _) (fun {K K'} g => by
      refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
      exact uncurry_flip_const_map MonoidalClosed.internalHom.flip V gammaUnder.{u}.rightOp
        (tensorRight (NDelta.{u} n)) (algAmbient n) (dropFunctor (n + 1) m).op
        (takeFunctor (n + 1) m).op k g))
    (fun {k k'} f => by
      ext K : 2
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The components of the comparison of the `Γ`-objects of all maps are identities. -/
theorem rowsAmbientConstIso_hom_app_app (V : SSet.{u}) (n m : ℕ) (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    ((rowsAmbientConstIso V n m).hom.app k).app K = 𝟙 _ :=
  rfl

/-- The components of the inverse comparison of the `Γ`-objects of all maps are identities. -/
theorem rowsAmbientConstIso_inv_app_app (V : SSet.{u}) (n m : ℕ) (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    ((rowsAmbientConstIso V n m).inv.app k).app K = 𝟙 _ :=
  rfl

/-- Two functors to uple simplicial spaces that have natural, levelwise injective maps to the
same functor with the same image at every level are naturally isomorphic, by an isomorphism
compatible with the two maps. -/
theorem exists_iso_of_range_eq {J : Type*} [Category J] {d : ℕ}
    {Y Y' A : J ⥤ NUpleSimplicialSpace.{u} d} (ι : Y ⟶ A) (ι' : Y' ⟶ A)
    (hm : ∀ k K, Mono ((ι.app k).app K)) (hm' : ∀ k K, Mono ((ι'.app k).app K))
    (hr : ∀ k K, Subcomplex.range ((ι.app k).app K) = Subcomplex.range ((ι'.app k).app K)) :
    ∃ e : Y ≅ Y', e.hom ≫ ι' = ι := by
  let φ : ∀ (k : J) (K : (Fin d → SimplexCategory)ᵒᵖ), (Y.obj k).obj K ≅ (Y'.obj k).obj K :=
    fun k K =>
      haveI := hm k K
      haveI := hm' k K
      asIso (Subcomplex.toRange ((ι.app k).app K)) ≪≫ Subcomplex.eqToIso (hr k K) ≪≫
        (asIso (Subcomplex.toRange ((ι'.app k).app K))).symm
  have hφ : ∀ k K, (φ k K).hom ≫ (ι'.app k).app K = (ι.app k).app K := by
    intro k K
    have := hm k K
    have := hm' k K
    have h1 : inv (Subcomplex.toRange ((ι'.app k).app K)) ≫ (ι'.app k).app K =
        (Subcomplex.range ((ι'.app k).app K)).ι := by
      rw [IsIso.inv_comp_eq, Subcomplex.toRange_ι]
    simp only [φ, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Subcomplex.eqToIso_hom,
      Category.assoc, h1, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]
  have hK : ∀ (k : J) (K K' : (Fin d → SimplexCategory)ᵒᵖ) (f : K ⟶ K'),
      (Y.obj k).map f ≫ (φ k K').hom = (φ k K).hom ≫ (Y'.obj k).map f := by
    intro k K K' f
    have := hm' k K'
    rw [← cancel_mono ((ι'.app k).app K')]
    calc ((Y.obj k).map f ≫ (φ k K').hom) ≫ (ι'.app k).app K'
        = (Y.obj k).map f ≫ (ι.app k).app K' := by rw [Category.assoc, hφ]
      _ = (ι.app k).app K ≫ (A.obj k).map f := (ι.app k).naturality f
      _ = ((φ k K).hom ≫ (ι'.app k).app K) ≫ (A.obj k).map f := by rw [hφ]
      _ = (φ k K).hom ≫ (Y'.obj k).map f ≫ (ι'.app k).app K' := by
        rw [Category.assoc]
        exact congrArg (fun t => (φ k K).hom ≫ t) ((ι'.app k).naturality f).symm
      _ = _ := (Category.assoc _ _ _).symm
  refine ⟨NatIso.ofComponents (fun k => NatIso.ofComponents (fun K => φ k K) (hK k _ _)) ?_, ?_⟩
  · intro k k' f
    ext K : 2
    have := hm' k' K
    rw [← cancel_mono ((ι'.app k').app K)]
    calc ((Y.map f).app K ≫ (φ k' K).hom) ≫ (ι'.app k').app K
        = (Y.map f).app K ≫ (ι.app k').app K := by rw [Category.assoc, hφ]
      _ = (ι.app k).app K ≫ (A.map f).app K := congrArg (fun t => t.app K) (ι.naturality f)
      _ = ((φ k K).hom ≫ (ι'.app k).app K) ≫ (A.map f).app K := by rw [hφ]
      _ = (φ k K).hom ≫ (Y'.map f).app K ≫ (ι'.app k').app K := by
        rw [Category.assoc]
        exact congrArg (fun t => (φ k K).hom ≫ t.app K) (ι'.naturality f).symm
      _ = _ := (Category.assoc _ _ _).symm
  · ext k K : 4
    exact hφ k K

/-- Inside a simplicial subset `A`, the full simplicial subset on the vertices whose image
under a monomorphism `f` is the image of a vertex of `A` with the property `P` is the full
simplicial subset on the vertices with the property `P`. -/
theorem inf_fullSubcomplex_preimage_image {X Z : SSet.{u}} (A : X.Subcomplex)
    (P : Set (X _⦋0⦌)) (f : X ⟶ Z) [Mono f] :
    A ⊓ fullSubcomplex X ((((A ⊓ fullSubcomplex X P).image f).preimage f).obj (op ⦋0⦌)) =
      A ⊓ fullSubcomplex X P := by
  have hinj : ∀ Δ, Function.Injective (f.app Δ) := fun Δ =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance Δ)
  ext Δ x
  constructor
  · rintro ⟨hA, hfull⟩
    refine ⟨hA, fun v => ?_⟩
    obtain ⟨a, ha, hax⟩ := hfull v
    rw [← hinj _ hax]
    exact (vertex_mem_fullSubcomplex_iff a).1 ha.2
  · rintro ⟨hA, hP⟩
    exact ⟨hA, fun v => ⟨X.map v.op x, ⟨A.map v.op hA,
      (vertex_mem_fullSubcomplex_iff _).2 (hP v)⟩, rfl⟩⟩

/-- The composite algebras of shape `I` in the `k`-th power of `q` are the algebras each of
whose vertices is the image, under the identity of the total space, of a composite
algebra. -/
theorem compositeAlg_eq_inf_fullSubcomplex (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) :
    DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
      fullSubcomplex _
        ((((compositeAlg (deltaPower.proj q n k) I).image
          ((ihom (NDelta.over.{u} I)).map ((deltaPower q n k).ι ≫
            (ihom (gammaUnder.{u}.obj (op k))).map (𝟙 V) ▷ NDelta.{u} n))).preimage
          ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)).obj (op ⦋0⦌)) =
      compositeAlg (deltaPower.proj q n k) I := by
  have h' : (deltaPower q n k).ι ≫
      (ihom (gammaUnder.{u}.obj (op k))).map (𝟙 V) ▷ NDelta.{u} n = (deltaPower q n k).ι := by
    rw [CategoryTheory.Functor.map_id, id_whiskerRight, Category.comp_id]
  have : Mono ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι) := mono_ihom_map _ _
  rw [h']
  exact inf_fullSubcomplex_preimage_image _ _ _

/-- The space of chains of `j` composable maps of composite algebras of shape `I` in the
`k`-th power of `q` is the image of the level `j` of the classifying diagram of the
simplicial set of algebras each of whose vertices is the image, under the identity of the
total space, of a composite algebra. -/
theorem algLevel_eq_range_core (q : V ⟶ NFin.{u}) (n : ℕ) (k : SegalGamma)
    (I : Fin n → SimplexCategory) (j : SimplexCategory) :
    Subcomplex.range
      ((core ((ihom (stdSimplex.{u}.obj j)).obj
          ((DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
            fullSubcomplex _
              ((((compositeAlg (deltaPower.proj q n k) I).image
                ((ihom (NDelta.over.{u} I)).map ((deltaPower q n k).ι ≫
                  (ihom (gammaUnder.{u}.obj (op k))).map (𝟙 V) ▷ NDelta.{u} n))).preimage
                ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)).obj (op ⦋0⦌)) :
            ((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})).Subcomplex) :
              SSet.{u}))).ι ≫
        (ihom (stdSimplex.{u}.obj j)).map
          (DeltaAlg (NDelta.overProj.{u} I) (deltaPower.proj q n k) ⊓
            fullSubcomplex _
              ((((compositeAlg (deltaPower.proj q n k) I).image
                ((ihom (NDelta.over.{u} I)).map ((deltaPower q n k).ι ≫
                  (ihom (gammaUnder.{u}.obj (op k))).map (𝟙 V) ▷ NDelta.{u} n))).preimage
                ((ihom (NDelta.over.{u} I)).map (deltaPower q n k).ι)).obj (op ⦋0⦌)) :
            ((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})).Subcomplex).ι) =
      algLevel (deltaPower.proj q n k) I j :=
  congrArg (fun A : ((ihom (NDelta.over.{u} I)).obj (deltaPower q n k : SSet.{u})).Subcomplex =>
    Subcomplex.range ((core ((ihom (stdSimplex.{u}.obj j)).obj (A : SSet.{u}))).ι ≫
      (ihom (stdSimplex.{u}.obj j)).map A.ι)) (compositeAlg_eq_inf_fullSubcomplex q n k I)

end HigherCat
