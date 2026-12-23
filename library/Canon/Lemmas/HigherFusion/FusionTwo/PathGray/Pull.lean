import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.Push
import Canon.Lemmas.HigherFusion.FusionTwo.StrictIdentified
import Canon.Lemmas.TensorCat.CentralizerFunctor

/-!
# Identifications along strict equivalences

Let `Φ : D' ⟶ D` be a strict functor of linear Gray categories that is an equivalence on the
2-categories of morphisms and surjective on their objects, and `K` a section of it on the
endomorphisms of the units.  A central functor to `D` gives one to `D'`, with the half-braidings
over those past the images of objects.  So `D'` is an identified multifusion 2-category when `D` is.

## Main definitions

* `FurtherNotions.PathGray.pullCentral`: the central functor to `D'`.
* `FurtherNotions.PathGray.pullObject`: the identified multifusion 2-category on `D'`.
* `FurtherNotions.PathGray.pullObjectHom`: its compatible equivalence to the given one.
-/

universe w u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory HigherFusion LinearTwoCat TensorCat

namespace FurtherNotions.PathGray

open FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k]

section Functor

variable {B C : LinearTwoCat.{w, u} k} {f : B → C} (F : LinearTwoFun B C f)

/-- The image of a left whiskering. -/
theorem mapCell_whiskerLeft {a b c : B} (p : a ⟶ b) {q q' : b ⟶ c} (θ : q ⟶ q') :
    mapCell F (cell (p ◁ θ)) = lwhisker (mapArr F (arr p)) (mapCell F (cell θ)) :=
  (cell_map_whiskerLeft F p θ).trans (cell_whiskerLeft_eq _ _)

/-- The image of a right whiskering. -/
theorem mapCell_whiskerRight {a b c : B} {p p' : a ⟶ b} (η : p ⟶ p') (q : b ⟶ c) :
    mapCell F (cell (η ▷ q)) = rwhisker (mapCell F (cell η)) (mapArr F (arr q)) :=
  (cell_map_whiskerRight F η q).trans (cell_whiskerRight_eq _ _)

end Functor

/-- Equal functors have equal values at a 2-morphism. -/
theorem cell_congr_functor {A B : Type*} [Category* A] [Bicategory B] {a b : B} {F G : A ⥤ (a ⟶ b)}
    (h : F = G) {x y : A} (θ : x ⟶ y) : cell (F.map θ) = cell (G.map θ) := by
  subst h; rfl

section Central

variable {ι : Type} {D D' : LinearGrayCat.{w, u} k ι} {i j l : ι}
  (Φ : LinearGrayCat.Functor D' D)
  (hΦ : ∀ i j (x y : D'.hom i j), ((Φ.fn i j).map x y).IsEquivalence)
  (K : ∀ i, D.EndUnit i ⥤ D'.EndUnit i) (hK : ∀ i, K i ⋙ Φ.endMap i = 𝟭 _)

include hK in
/-- The image of a value of the section. -/
theorem mapArr_section (z : D.EndUnit i) : mapArr (Φ.fn i i) (arr ((K i).obj z)) = arr z :=
  (arr_endMap Φ _).symm.trans (congrArg (fun G => arr (G.obj z)) (hK i))

include hK in
/-- The image of a value of the section at a 2-morphism. -/
theorem mapCell_section {z z' : D.EndUnit i} (θ : z ⟶ z') :
    mapCell (Φ.fn i i) (cell ((K i).map θ)) = cell θ :=
  (cell_endMap Φ _).symm.trans (cell_congr_functor (hK i) θ)

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] (J : D.CentralFunctor E)

/-- The half-braiding over the half-braiding past the image of an object. -/
noncomputable def pullBraiding (e : E) (x : D'.hom i j) :
    (D'.actRight x).obj ((K i).obj ((J.fn i).obj e)) ≅
      (D'.actLeft x).obj ((K j).obj ((J.fn j).obj e)) :=
  have := hΦ i j x x
  ((Φ.fn i j).map x x).preimageIso (castIso (J.halfBraiding e (Φ.obj i j x))
    (by simp [LinearGrayCat.Functor.mapArr_rightArr, mapArr_section Φ K hK])
    (by simp [LinearGrayCat.Functor.mapArr_leftArr, mapArr_section Φ K hK]))

@[simp]
theorem cell_pullBraiding (e : E) (x : D'.hom i j) :
    mapCell (Φ.fn i j) (cell (pullBraiding Φ hΦ K hK J e x).hom) =
      cell (J.halfBraiding e (Φ.obj i j x)).hom := by
  have := hΦ i j x x
  rw [← cell_map]
  simp [pullBraiding]

variable [∀ i, (K i).Braided] (hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i)))

/-- The section on values of a functor, as an isomorphism. -/
def sectionIso {C : Type*} [Category* C] (F : C ⥤ D.EndUnit i) :
    (F ⋙ K i) ⋙ Φ.endMap i ≅ F :=
  CategoryTheory.Functor.associator F _ _ ≪≫
    CategoryTheory.Functor.isoWhiskerLeft F (eqToIso (hK i)) ≪≫
      CategoryTheory.Functor.rightUnitor F

omit [∀ i, (K i).Braided] in
theorem sectionIso_app {C : Type*} [Category* C] (F : C ⥤ D.EndUnit i) (c : C) :
    (sectionIso Φ K hK F).hom.app c = eqToHom (Functor.congr_obj (hK i) (F.obj c)) := by
  simp [sectionIso, eqToHom_app]

omit [∀ i, (K i).Braided] in
/-- The section on values of functors is natural. -/
theorem sectionIso_naturality {C : Type*} [Category* C] {F G : C ⥤ D.EndUnit i} (α : F ⟶ G)
    (c : C) : (Φ.endMap i).map ((K i).map (α.app c)) ≫ (sectionIso Φ K hK G).hom.app c =
      (sectionIso Φ K hK F).hom.app c ≫ α.app c := by
  simpa [sectionIso] using (eqToHom (hK i)).naturality (α.app c)

omit [∀ i, (K i).Braided] in
theorem cell_sectionIso {C : Type*} [Category* C] (F : C ⥤ D.EndUnit i) (c : C) :
    cell ((sectionIso Φ K hK F).hom.app c) = idCell (arr (F.obj c)) := by
  have h := congrArg (fun G => idCell (arr (G.obj (F.obj c)))) (hK i)
  simpa [sectionIso, eqToHom_app] using h

include hm in
theorem isMonoidal_sectionIso {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ D.EndUnit i)
    [F.LaxMonoidal] : NatTrans.IsMonoidal (sectionIso Φ K hK F).hom := by
  have := hm i
  dsimp [sectionIso]
  infer_instance

include hK hm in
/-- The tensor cells of the section lie over identities. -/
theorem mapCell_μ (z z' : D.EndUnit i) :
    mapCell (Φ.fn i i) (cell (Functor.LaxMonoidal.μ (K i) z z')) = idCell (arr (z ≫ z')) := by
  have h := (hm i).tensor z z'
  rw [Functor.LaxMonoidal.comp_μ, LinearGrayCat.Functor.endMap_μ,
    MonoidalCategory.tensorHom_def] at h
  simp only [eqToHom_app] at h
  have h' := congrArg cell h
  simpa [mapArr_section Φ K hK] using h'

include hK hm in
/-- The tensor cells of a pulled back functor lie over those of the functor. -/
theorem mapCell_comp_μ (i : ι) (e e' : E) :
    mapCell (Φ.fn i i) (cell (Functor.LaxMonoidal.μ (J.fn i ⋙ K i) e e')) =
      cell (Functor.LaxMonoidal.μ (J.fn i) e e') := by
  rw [Functor.LaxMonoidal.comp_μ, ← cell_map, Functor.map_comp, cell_comp_eq, cell_map, cell_map,
    mapCell_μ Φ K hK hm, mapCell_section Φ K hK]
  exact id_vcomp rfl

variable (hl : ∀ i, (K i).Additive ∧ (K i).Linear k)

/-- A central functor to `D`, as one to `D'`. -/
noncomputable def pullCentral : D'.CentralFunctor E where
  fn i := J.fn i ⋙ K i
  linear i := by
    obtain ⟨_, _⟩ := J.linear i
    obtain ⟨_, _⟩ := hl i
    exact ⟨inferInstance, inferInstance⟩
  halfBraiding e _ _ x := pullBraiding Φ hΦ K hK J e x
  natural e {i j x y} f := by
    have := hΦ i j x y
    refine ((Φ.fn i j).map x y).map_injective (eq_of_cell ?_)
    have h := congrArg cell (J.natural e (((Φ.fn i j).map x y).obj f))
    rw [Functor.map_comp, Functor.map_comp, cell_comp_eq, cell_comp_eq, cell_map_whiskerRight,
      cell_map_whiskerLeft]
    simpa [mapCell_cross, mapCell_crossInv, mapArr_section Φ K hK] using h
  tensor e {i j l} x y := by
    have := hΦ i l (D'.tensor x y) (D'.tensor x y)
    refine ((Φ.fn i l).map _ _).map_injective (eq_of_cell ?_)
    have h := congrArg cell (J.tensor e (Φ.obj i j x) (Φ.obj j l y))
    simp [mapCell_leftCell, mapCell_rightCell, eqToHom_map] at h ⊢
    exact (congrArg (fun z => cell (J.halfBraiding e z).hom) (Φ.obj_tensor x y)).trans h
  natural_hom {e e'} a {i j} x := by
    have := hΦ i j x x
    refine ((Φ.fn i j).map _ _).map_injective (eq_of_cell ?_)
    have h := congrArg cell (J.natural_hom a (Φ.obj i j x))
    simpa [mapCell_leftCell, mapCell_rightCell, mapCell_section Φ K hK] using h
  monoidal e e' {i j} x := by
    have := hΦ i j x x
    refine ((Φ.fn i j).map _ _).map_injective (eq_of_cell ?_)
    have h := congrArg cell (J.monoidal e e' (Φ.obj i j x))
    simp at h
    simp [-cell_whiskerRight_eq, -cell_whiskerLeft_eq, -Functor.LaxMonoidal.comp_μ,
      mapCell_whiskerLeft, mapCell_whiskerRight, mapCell_leftCell, mapCell_rightCell,
      mapCell_comp_μ Φ K hK J hm, eqToHom_map, LinearGrayCat.Functor.mapArr_leftArr,
      LinearGrayCat.Functor.mapArr_rightArr, mapArr_section Φ K hK]
    exact h

/-- A strict functor with section `K` is compatible with the central functors when it carries the
half-braidings to those past the images of objects. -/
def sectionCompat (Ψ : LinearGrayCat.Functor D' D) (hK' : ∀ i, K i ⋙ Ψ.endMap i = 𝟭 _)
    (hm' : ∀ i, NatTrans.IsMonoidal (eqToHom (hK' i)))
    (hb : ∀ (e : E) {i j : ι} (x : D'.hom i j), mapCell (Ψ.fn i j)
      (cell (pullBraiding Φ hΦ K hK J e x).hom) = cell (J.halfBraiding e (Ψ.obj i j x)).hom) :
    LinearGrayCat.CentralFunctor.Compat Ψ (pullCentral Φ hΦ K hK J hm hl) J where
  iso i := sectionIso Ψ K hK' (J.fn i)
  isMonoidal i := isMonoidal_sectionIso Ψ K hK' hm' (J.fn i)
  halfBraiding e i j x := by
    apply eq_of_cell
    have h₁ := (congrArg (leftCell D (Ψ.obj i j x)) (cell_sectionIso Ψ K hK' (J.fn j) e)).trans
      (leftCell_id D _ _)
    have h₂ := (congrArg (rightCell D (Ψ.obj i j x)) (cell_sectionIso Ψ K hK' (J.fn i) e)).trans
      (rightCell_id D _ _)
    simp
    refine (congrArg₂ vcomp (hb e x) h₁).trans ((vcomp_id _ _).trans ?_)
    exact ((congrArg (vcomp · _) h₂).trans (id_vcomp (arr_actRight _ _ _))).symm

end Central

/-- A braided equivalence carries a functor onto the Müger centre to one onto the Müger centre. -/
theorem essImage_comp_eq_mugerCenter {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory B] [BraidedCategory B] [MonoidalCategory C] [BraidedCategory C] {F : A ⥤ B}
    (h : F.essImage = mugerCenter B) (K : B ⥤ C) [K.Braided] [K.IsEquivalence] :
    (F ⋙ K).essImage = mugerCenter C := by
  ext c
  constructor
  · rintro ⟨a, ⟨i⟩⟩
    exact (mugerCenter C).prop_of_iso i (mugerCenter_map_of_essSurj K (h ▸ F.obj_mem_essImage a))
  · intro hc
    obtain ⟨a, ⟨i⟩⟩ : F.essImage (K.objPreimage c) :=
      h ▸ mugerCenter_of_map K ((mugerCenter C).prop_of_iso (K.objObjPreimageIso c).symm hc)
    exact ⟨a, ⟨K.mapIso i ≪≫ K.objObjPreimageIso c⟩⟩

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  (X : StrictIdentified.{w, u} (k := k) π) {D' : LinearGrayCat.{w, u} k (Fin 1)}
  (Φ : LinearGrayCat.Functor D' X.toCentralCat.toGrayCat)
  (hΦ : ∀ i j, (Φ.fn i j).IsEquivalence) (hs : ∀ i j, Function.Surjective (Φ.obj i j))
  (K : ∀ i, X.toCentralCat.toGrayCat.EndUnit i ⥤ D'.EndUnit i) [∀ i, (K i).Braided]
  (hl : ∀ i, (K i).Additive ∧ (K i).Linear k) (hK : ∀ i, K i ⋙ Φ.endMap i = 𝟭 _)
  (hm : ∀ i, NatTrans.IsMonoidal (eqToHom (hK i)))

/-- The linear Gray monoid `D'` with the central functor over that of `X`. -/
noncomputable abbrev pullCat : CentralCat.{w, u} k (Fin 1) E :=
  ⟨D', pullCentral Φ (fun i j => (hΦ i j).1) K hK X.toCentralCat.central hm hl⟩

omit [∀ i, (K i).Braided] in
include hΦ hK in
/-- The section is an equivalence. -/
theorem isEquivalence_section (i : Fin 1) : (K i).IsEquivalence :=
  have := isEquivalence_endMap Φ (fun i j => (hΦ i j).1) i
  have : (K i ⋙ Φ.endMap i).IsEquivalence := hK i ▸ inferInstance
  Functor.isEquivalence_of_comp_right (K i) (Φ.endMap i)

/-- A linear Gray monoid with a strict equivalence to an identified multifusion 2-category, as
another one. -/
noncomputable def pullObject : StrictIdentified.{w, u} (k := k) π :=
  have := isEquivalence_section X Φ hΦ K hK 0
  ⟨pullCat X Φ hΦ K hl hK hm,
  { isMultifusion := Φ.isMultifusion (hΦ 0 0) X.identification.isMultifusion
    isEquivalence_lift := isEquivalence_lift_of_compat Φ (fun i j => (hΦ i j).1) hs
      (sectionCompat Φ (fun i j => (hΦ i j).1) K hK _ hm hl Φ hK hm
        (fun e _ _ x => cell_pullBraiding Φ (fun i j => (hΦ i j).1) K hK _ e x))
      X.identification.isEquivalence_lift
    centre := X.identification.centre ⋙ K 0
    centre_linear := by
      obtain ⟨_, _, _, _⟩ := X.identification.centre_linear
      obtain ⟨_, _⟩ := hl 0
      exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
    essImage_centre := essImage_comp_eq_mugerCenter X.identification.essImage_centre (K 0)
    square := CategoryTheory.Functor.isoWhiskerRight X.identification.square (K 0) ≪≫
      CategoryTheory.Functor.associator π X.identification.centre (K 0)
    square_isMonoidal :=
      have := X.identification.square_isMonoidal
      have : NatTrans.IsMonoidal
        (CategoryTheory.Functor.isoWhiskerRight X.identification.square (K 0) ≪≫
          CategoryTheory.Functor.associator π X.identification.centre (K 0)).hom := by
        dsimp
        infer_instance
      this }⟩

/-- The square of the identification lies over that of `X`. -/
theorem pullObject_square (e : E) :
    (pullObject X Φ hΦ hs K hl hK hm).identification.square.hom.app e =
      (K 0).map (X.identification.square.hom.app e) :=
  Category.comp_id _

/-- A strict equivalence with section `K` that carries the half-braidings to those past the images
of objects, as a compatible monoidal equivalence. -/
noncomputable def pullObjectHom (Ψ : LinearGrayCat.Functor D' X.toCentralCat.toGrayCat)
    (hΨ : (Ψ.fn 0 0).IsEquivalence) (hK' : ∀ i, K i ⋙ Ψ.endMap i = 𝟭 _)
    (hm' : ∀ i, NatTrans.IsMonoidal (eqToHom (hK' i)))
    (hb : ∀ (e : E) {i j : Fin 1} (x : D'.hom i j), mapCell (Ψ.fn i j)
      (cell (pullBraiding Φ (fun i j => (hΦ i j).1) K hK X.toCentralCat.central e x).hom) =
        cell (X.toCentralCat.central.halfBraiding e (Ψ.obj i j x)).hom) :
    pullObject X Φ hΦ hs K hl hK hm ⟶ X where
  toHom := ⟨Ψ, sectionCompat Φ (fun i j => (hΦ i j).1) K hK _ hm hl Ψ hK' hm' hb⟩
  isEquivalence := hΨ
  centreIso := sectionIso Ψ K hK' X.identification.centre
  isMonoidal := isMonoidal_sectionIso Ψ K hK' hm' X.identification.centre
  square e := (congrArg (fun t => (Ψ.endMap 0).map t ≫ _)
    (pullObject_square X Φ hΦ hs K hl hK hm e)).trans
      (sectionIso_naturality Ψ K hK' X.identification.square.hom e)

end FurtherNotions.PathGray
