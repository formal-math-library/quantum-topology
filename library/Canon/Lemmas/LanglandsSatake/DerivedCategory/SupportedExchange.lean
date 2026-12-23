import Canon.Lemmas.LanglandsSatake.Convolution.DerivedSupportedSections
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor

/-!
# Derived sections with support commute with exact families of functors

Let `E c` be exact functors from modules on `T` to modules on `T'`, natural in `c`, that send
modules vanishing off `Z` to modules vanishing off `Z'`. Where `E c` sends the derived direct
image from the complement of `Z` to an object receiving nothing from the complexes vanishing off
`Z'`, the map `E c (RΓ_Z N) ⟶ E c N` is the universal one, so `E c (RΓ_Z N) ≅ RΓ_Z' (E c N)`
compatibly with the maps to `E c N`, naturally in `c` and `N`. Boxing with a module on a second
factor is the example.

## Main results

* `LanglandsSatake.supportOutside_mapDerivedCategory`
* `LanglandsSatake.exists_iso_derivedSupportedSections`: natural uniqueness of `RΓ_Z`.
* `LanglandsSatake.exists_supportedExchange`: the exchange.
* `LanglandsSatake.nonempty_homology_supportedExchange`: the exchange on cohomology.
-/

noncomputable section

universe w w' w₀ w₀' v₁ v₂ u u₁ u₂

open CategoryTheory Limits Pretriangulated TopologicalSpace ClassicalLanglands

namespace LanglandsSatake

variable {T T' : TopCat.{u}} {Z : Closeds T} {Z' : Closeds T'}
  {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {R' : Sheaf (Opens.grothendieckTopology T') RingCat.{u}}
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} R')]
  [HasDerivedCategory.{w₀} (SheafOfModules.{u} (restrictSheafRing Z.compl R))]
  [HasDerivedCategory.{w₀'} (SheafOfModules.{u} (restrictSheafRing Z'.compl R'))]

omit [HasDerivedCategory.{w} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w₀} (SheafOfModules.{u} (restrictSheafRing Z.compl R))] in
/-- **Natural uniqueness of `RΓ_Z`.** A functor over another with values vanishing off the closed
set and universal maps is its derived sections with support. -/
theorem exists_iso_derivedSupportedSections {I : Type u₁} [Category.{v₁} I]
    {A Q : I ⥤ DerivedCategory (SheafOfModules.{u} R')} (a : A ⟶ Q)
    (hA : ∀ i, supportOutside Z'.compl R' (A.obj i))
    (ha : ∀ i B, supportOutside Z'.compl R' B →
      Function.Bijective fun f : B ⟶ A.obj i => f ≫ a.app i) :
    ∃ e : A ≅ Q ⋙ derivedSupportedSections Z' R',
      e.hom ≫ Functor.whiskerLeft Q (derivedSupportedSectionsι Z' R') = a := by
  let Γ := derivedSupportedSections Z' R'
  let ι := derivedSupportedSectionsι Z' R'
  have hΓ := fun i => supportOutside_derivedSupportedSections Z' R' (Q.obj i)
  choose u hu using fun i =>
    (bijective_comp_derivedSupportedSectionsι (hA i) (Q.obj i)).2 (a.app i)
  choose v hv using fun i => (ha i _ (hΓ i)).2 (ι.app (Q.obj i))
  dsimp only at hu hv
  refine ⟨NatIso.ofComponents (fun i => ⟨u i, v i, (ha i _ (hA i)).1 ?_,
    (bijective_comp_derivedSupportedSectionsι (hΓ i) (Q.obj i)).1 ?_⟩) fun {i j} g => ?_,
    NatTrans.ext (funext hu)⟩
  · simp only [Category.assoc, Category.id_comp]
    erw [hv i, hu i]
  · simp only [Category.assoc]
    erw [hu i, hv i]
    exact (Category.id_comp _).symm
  · refine (bijective_comp_derivedSupportedSectionsι (hA i) (Q.obj j)).1 ?_
    dsimp only [Functor.comp_map]
    rw [Category.assoc, hu j, Category.assoc]
    erw [ι.naturality (Q.map g), a.naturality g, ← Category.assoc, hu i]
    rfl

variable {C : Type u₂} [Category.{v₂} C]
  (E : C ⥤ SheafOfModules.{u} R ⥤ SheafOfModules.{u} R') [∀ c, (E.obj c).Additive]
  [∀ c, PreservesFiniteLimits (E.obj c)] [∀ c, PreservesFiniteColimits (E.obj c)]
  (hE : ∀ c (M : SheafOfModules.{u} R), IsZero ((restrictModules Z.compl R).obj M) →
    IsZero ((restrictModules Z'.compl R').obj ((E.obj c).obj M)))

include hE in
/-- An exact functor keeping the modules vanishing outside the closed sets keeps such
complexes. -/
theorem supportOutside_mapDerivedCategory (c : C) {K : DerivedCategory (SheafOfModules.{u} R)}
    (hK : supportOutside Z.compl R K) :
    supportOutside Z'.compl R' ((E.obj c).mapDerivedCategory.obj K) :=
  isZero_of_isZero_homology fun i =>
    ((restrictModules Z'.compl R').mapDerivedHomologyIso i |>.app _).isZero_iff.2
      (((restrictModules Z'.compl R').mapIso ((E.obj c).mapDerivedHomologyIso i |>.app K)).isZero_iff.2
        (hE c _ (((restrictModules Z.compl R).mapDerivedHomologyIso i |>.app K).isZero_iff.1
          ((DerivedCategory.homologyFunctor _ i).map_isZero hK))))

variable {J : DerivedCategory (SheafOfModules.{u} (restrictSheafRing Z.compl R)) ⥤
    DerivedCategory (SheafOfModules.{u} R)}
  (adj : (restrictModules Z.compl R).mapDerivedCategory ⊣ J) [IsIso adj.counit]
  {I : Type u₁} [Category.{v₁} I] (c : I ⥤ C) (N : I ⥤ DerivedCategory (SheafOfModules.{u} R))
  (hcome : ∀ i B, supportOutside Z'.compl R' B → Subsingleton (B ⟶
    (E.obj (c.obj i)).mapDerivedCategory.obj
      (J.obj ((restrictModules Z.compl R).mapDerivedCategory.obj (N.obj i)))))

include hE adj hcome in
/-- **Derived sections with support commute with the family**, compatibly with the maps to the
whole. -/
theorem exists_supportedExchange :
    ∃ e : c.prod' (N ⋙ derivedSupportedSections Z R) ⋙ Functor.uncurry.obj (derivedBifunctor E) ≅
        (c.prod' N ⋙ Functor.uncurry.obj (derivedBifunctor E)) ⋙
          derivedSupportedSections Z' R',
      ∀ i, e.hom.app i ≫ (derivedSupportedSectionsι Z' R').app _ =
        (E.obj (c.obj i)).mapDerivedCategory.map
          ((derivedSupportedSectionsι Z R).app (N.obj i)) := by
  let F := Functor.uncurry.obj (derivedBifunctor E)
  let a : c.prod' (N ⋙ derivedSupportedSections Z R) ⋙ F ⟶ c.prod' N ⋙ F :=
    Functor.whiskerRight (NatTrans.prod' (𝟙 c)
      (Functor.whiskerLeft N (derivedSupportedSectionsι Z R) ≫ (Functor.rightUnitor N).hom)) F
  have ha : ∀ i, a.app i = (E.obj (c.obj i)).mapDerivedCategory.map
      ((derivedSupportedSectionsι Z R).app (N.obj i)) := fun i => by
    simp [a, F]
    rfl
  obtain ⟨e, he⟩ := exists_iso_derivedSupportedSections a (fun i =>
    supportOutside_mapDerivedCategory E hE _ (supportOutside_derivedSupportedSections Z R _))
    fun i B hB => by
      obtain ⟨δ, hT⟩ := exists_distTriang_derivedSupportedSections adj (N.obj i)
      rw [ha i]
      exact bijective_comp_mor₁_of_subsingleton _
        ((E.obj (c.obj i)).mapDerivedCategory.map_distinguished _ hT) (hcome i B hB)
        (hcome i _ (((shiftFunctor _ (1 : ℤ)).map_isZero hB).of_iso
          (((restrictModules Z'.compl R').mapDerivedCategory.commShiftIso (1 : ℤ)).app B)))
  exact ⟨e, fun i => (congr_app he i).trans (ha i)⟩

include hE adj hcome in
/-- The cohomology of the sections with support of the images is the image of that of the
sections with support. -/
theorem nonempty_homology_supportedExchange (n : ℤ) :
    Nonempty ((c.prod' N ⋙ Functor.uncurry.obj (derivedBifunctor E)) ⋙
        derivedSupportedSections Z' R' ⋙ DerivedCategory.homologyFunctor _ n ≅
      c.prod' (N ⋙ derivedSupportedSections Z R ⋙ DerivedCategory.homologyFunctor _ n) ⋙
        Functor.uncurry.obj E) := by
  obtain ⟨e, -⟩ := exists_supportedExchange E hE adj c N hcome
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedBifunctorHomologyIso E n) ≪≫ Iso.refl _⟩

end LanglandsSatake

end
