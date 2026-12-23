import Canon.Lemmas.DerivedGeometry.DGModule.CylinderFactor
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.TensorFunctorComparison
import Canon.Lemmas.DerivedGeometry.DGModule.TensorSlotMaps
import Canon.Lemmas.FurtherTheory.InfinityCat.StrictSpans
import Canon.Lemmas.InfinityCat.CoherentCoproductPreservation
import Canon.Lemmas.InfinityCat.TensorColimitsComm

/-!
# Modules over a semifree algebra have small colimits, which tensor products preserve

Along mapping cylinders every span of semifree modules is replaced by one of inclusions of cells,
whose pushout is strict, and tensoring with fixed modules carries it to such a pushout again.  With
the direct sums this gives all small colimits of modules, preserved by the tensor product in each
variable.  The ground ring is any algebra over the rational numbers.

## Main results

* `FurtherTheory.SheafColimits.invertsEdge_moduleHom`: quasi-isomorphisms become invertible.
* `FurtherTheory.SheafColimits.hasColimitsOfShape_moduleCategory`: small colimits.
* `FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj`: tensor products.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory Limits SSet InfinityCat DerivedGeometry
open HomotopicalAlgebra SSet.modelCategoryQuillen DGModule
open CoherentNerve FoundationalLemmas.SigmaInfinity FurtherTheory.StrictSpans

noncomputable section

namespace FurtherTheory.SheafColimits

attribute [local instance 2000] Preorder.smallCategory

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- A quasi-isomorphism of semifree modules is invertible in the coherent nerve. -/
theorem invertsEdge_moduleHom {M N : (semifreeModules R).Obj}
    {f : SemifreeModule.toDGModule (M : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (N : SemifreeModule R.1.obj)}
    (hf : quasiIsomorphisms R.1.obj f) :
    InvertsEdge (ofNerve (semifreeModules R).Obj)
      (ComposableArrows.mk₁ (moduleHom (M := M) (N := N) f)) := by
  obtain ⟨g, ⟨H₁, a₁, b₁⟩, H₂, a₂, b₂⟩ := exists_interval_inverse hf
  have face : ∀ {P : (semifreeModules R).Obj} (r : (sHom P P) _⦋1⦌) (i : Fin 2)
      (p : SemifreeModule.toDGModule (P : SemifreeModule R.1.obj) ⟶
        SemifreeModule.toDGModule (P : SemifreeModule R.1.obj)),
      mapAdjoint r ≫ levelModuleMap (P : SemifreeModule R.1.obj) (SimplexCategory.δ i).op =
        p ≫ constantsMap _ (op ⦋0⦌) →
      (sHom P P).δ i r = homEquiv' P P (moduleHom p) := fun r i p hp =>
    mapAdjoint_bijective.1 ((mapAdjoint_map _ r).trans (hp.trans (mapAdjoint_homEquiv' p).symm))
  obtain ⟨s, rfl⟩ := mapAdjoint_bijective.2 H₁
  obtain ⟨t, rfl⟩ := mapAdjoint_bijective.2 H₂
  obtain ⟨e, he, ⟨I⟩⟩ := CoherentNerve.exists_invStruct_of_homotopies (moduleHom f) (moduleHom g)
    s ((face s 1 (𝟙 _) (a₁.trans (Category.id_comp _).symm)).trans (congrArg _ (moduleHom_id M)))
    ((face s 0 (f ≫ g) b₁).trans (congrArg _ (moduleHom_comp f g)))
    t ((face t 1 (𝟙 _) (a₂.trans (Category.id_comp _).symm)).trans (congrArg _ (moduleHom_id N)))
    ((face t 0 (g ≫ f) b₂).trans (congrArg _ (moduleHom_comp g f)))
  exact isInvertibleEdge_of_edge_eq he ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- Composition with a strict map, on simplices of maps. -/
theorem toMapSimplex_sPrecomp {A B : (semifreeModules R).Obj}
    (g : SemifreeModule.toDGModule (A : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (B : SemifreeModule R.1.obj)) {T : (semifreeModules R).Obj}
    {d : SimplexCategoryᵒᵖ} (F : (sHom B T).obj d) :
    toMapSimplex (sComp (constSimplex (moduleHom g) d) F) = levelHom g d ≫ toMapSimplex F :=
  (toMapSimplex_sComp _ _).trans
    (congrArg (· ≫ toMapSimplex F) (toMapSimplex_constSimplex_moduleHom g))

/-- A commutative square of modules is a pushout square of the coherent nerve if maps out of its
corners form a pullback at every level and restriction along the two legs is a fibration. -/
theorem isPushoutSquare_of_levelHom (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj)
    {a : SemifreeModule.toDGModule (S.obj (0, 0) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S.obj (0, 1) : SemifreeModule R.1.obj)}
    {b : SemifreeModule.toDGModule (S.obj (0, 0) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S.obj (1, 0) : SemifreeModule R.1.obj)}
    {p : SemifreeModule.toDGModule (S.obj (0, 1) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S.obj (1, 1) : SemifreeModule R.1.obj)}
    {q : SemifreeModule.toDGModule (S.obj (1, 0) : SemifreeModule R.1.obj) ⟶
      SemifreeModule.toDGModule (S.obj (1, 1) : SemifreeModule R.1.obj)}
    (ha : cornerMap S (0, 0) (0, 1) = moduleHom a) (hb : cornerMap S (0, 0) (1, 0) = moduleHom b)
    (hp : cornerMap S (0, 1) (1, 1) = moduleHom p) (hq : cornerMap S (1, 0) (1, 1) = moduleHom q)
    (hfa : ∀ T, Fibration (sPrecomp (moduleHom a) T))
    (hfb : ∀ T, Fibration (sPrecomp (moduleHom b) T))
    (huniv : ∀ (T : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ)
      (x : LevelHom (S.obj (0, 1)) T d) (y : LevelHom (S.obj (1, 0)) T d),
      levelHom a d ≫ x = levelHom b d ≫ y →
        ∃! z : LevelHom (S.obj (1, 1)) T d, levelHom p d ≫ z = x ∧ levelHom q d ≫ z = y) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (strictSquare S))
      ((unitSquareTriangle 1 0).map (strictSquare S)) := by
  have : ∀ y, Fibration (sPrecomp (cornerMap S (0, 0) (0, 1)) y) := fun y => ha ▸ hfa y
  have : ∀ y, Fibration (sPrecomp (cornerMap S (0, 0) (1, 0)) y) := fun y => hb ▸ hfb y
  refine isPushoutSquare_strictSquare_of_strictPushout S fun T d x y hxy => ?_
  rw [ha, hb] at hxy
  obtain ⟨z, ⟨hz₁, hz₂⟩, hu⟩ := huniv T d (toMapSimplex x) (toMapSimplex y)
    ((toMapSimplex_sPrecomp a x).symm.trans ((congrArg toMapSimplex hxy).trans
      (toMapSimplex_sPrecomp b y)))
  obtain ⟨F, rfl⟩ := toMapSimplex_surjective z
  rw [hp, hq]
  refine ⟨F, ⟨toMapSimplex_injective ((toMapSimplex_sPrecomp p F).trans hz₁),
    toMapSimplex_injective ((toMapSimplex_sPrecomp q F).trans hz₂)⟩, fun G hG =>
      toMapSimplex_injective (hu _ ⟨?_, ?_⟩)⟩
  · exact (toMapSimplex_sPrecomp p G).symm.trans (congrArg toMapSimplex hG.1)
  · exact (toMapSimplex_sPrecomp q G).symm.trans (congrArg toMapSimplex hG.2)

variable [Algebra ℚ k]

/-- Restriction along an inclusion of cells is a fibration. -/
theorem fibration_sPrecomp_mapBasis {L K : (semifreeModules R).Obj}
    {h : SemifreeModule.basis (L : SemifreeModule R.1.obj) →
      SemifreeModule.basis (K : SemifreeModule R.1.obj)} (hinj : Function.Injective h)
    (hdeg : ∀ i, SemifreeModule.degree (K : SemifreeModule R.1.obj) (h i) =
      SemifreeModule.degree (L : SemifreeModule R.1.obj) i)
    (hδ : ∀ i, SemifreeModule.differential (K : SemifreeModule R.1.obj) (h i) =
      Finsupp.mapDomain h (SemifreeModule.differential (L : SemifreeModule R.1.obj) i))
    (T : (semifreeModules R).Obj) :
    Fibration (sPrecomp (moduleHom (M := L) (N := K) (SemifreeModule.mapBasis h hdeg hδ)) T) := by
  have hF := fibration_precompMap_mapBasis (N := T) h hdeg hδ hinj
  rw [fibration_iff] at hF ⊢
  refine ((HomotopicalAlgebra.fibrations SSet.{u}).arrow_mk_iso_iff
    (Arrow.isoMk (mapSpaceIso K T) (mapSpaceIso L T) ?_)).2 hF
  ext d F
  exact (toMapSimplex_sPrecomp _ F).symm

variable (R) in
omit [Algebra ℚ k] in
/-- The module without generators is terminal. -/
theorem nonempty_isTerminal_semifreeModules : ∃ Z : (semifreeModules R).Obj,
    Nonempty (IsTerminal Z) := by
  let Z : (semifreeModules R).Obj := SemifreeModule.sigma (J := PEmpty.{u + 1}) fun j => j.elim
  refine ⟨Z, ⟨IsTerminal.ofUniqueHom (fun X => moduleHom 0) fun X m => ?_⟩⟩
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 m
  have : Subsingleton (SemifreeModule.toDGModule (Z : SemifreeModule R.1.obj)).carrier :=
    inferInstanceAs (Subsingleton ((Σ j : PEmpty.{u + 1}, _) →₀ _))
  exact congrArg moduleHom (DGModule.hom_ext fun x => Subsingleton.elim _ _)

omit [Algebra ℚ k] in
/-- A simplicial functor carries the square of a commutative square to that of its image. -/
theorem strictSquare_mapOfEnriched
    (G : EnrichedFunctor SSet.{u} (semifreeModules R).Obj (semifreeModules R).Obj)
    (S : Fin 2 × Fin 2 ⥤ (semifreeModules R).Obj) :
    strictSquare S ≫ mapOfEnriched G = strictSquare (S ⋙ underlying G) := by
  ext d x
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched G) d)
    ((squareVertices x).monotone.functor ⋙ S)

variable {n : ℕ} (i : Fin n) (M : {j : Fin n // j ≠ i} → (semifreeModules R).Obj)

/-- Tensoring with fixed modules preserves the colimits of spans, which exist. -/
theorem hasPreservedColimit_tensorSlot_span
    (σ : pushout intervalZero.{u + 1} intervalZero.{u + 1} ⟶
      SimplicialNerve (semifreeModules R).Obj) :
    HasPreservedColimit (mapOfEnriched (tensorSlot i M)) σ := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨Z, ⟨hZ⟩⟩ := nonempty_isTerminal_semifreeModules R
  refine hasPreservedColimit_of_legs hZ (fun {L N N'} g f => ?_) σ
  obtain ⟨g, rfl⟩ := (moduleHom_bijective _ _).2 g
  obtain ⟨f, rfl⟩ := (moduleHom_bijective _ _).2 f
  obtain ⟨K, h, hinj, hdeg, hδ, r, hg, hr⟩ := SemifreeModule.exists_cylinder g
  obtain ⟨K', h', hinj', hdeg', hδ', r', hf, hr'⟩ := SemifreeModule.exists_cylinder f
  let A : (semifreeModules R).Obj := K
  let A' : (semifreeModules R).Obj := K'
  let a := SemifreeModule.mapBasis h' hdeg' hδ'
  let D : (semifreeModules R).Obj := SemifreeModule.cellPushout h hinj hdeg hδ a
  have w : moduleHom (M := L) (N := A') a ≫
      moduleHom (M := A') (N := D) (SemifreeModule.cellPushoutInl h hinj hdeg hδ a) =
        moduleHom (M := L) (N := A) (SemifreeModule.mapBasis h hdeg hδ) ≫
          moduleHom (M := A) (N := D) (SemifreeModule.cellPushoutInr h hinj hdeg hδ a) :=
    (moduleHom_comp _ _).symm.trans ((congrArg moduleHom
      (SemifreeModule.cellPushout_w h hinj hdeg hδ a)).trans (moduleHom_comp _ _))
  refine ⟨A, A', D, _, _, _, _, w, moduleHom r, moduleHom r',
    (moduleHom_comp _ _).symm.trans (congrArg moduleHom hg),
    (moduleHom_comp _ _).symm.trans (congrArg moduleHom hf), invertsEdge_moduleHom hr,
    invertsEdge_moduleHom hr', ?_, ?_⟩
  · exact isPushoutSquare_of_levelHom _ (squareOfMaps_left _ _ _ _ w _)
      (squareOfMaps_top _ _ _ _ w _) (squareOfMaps_bottom _ _ _ _ w _)
      (squareOfMaps_right _ _ _ _ w _) (fibration_sPrecomp_mapBasis hinj' hdeg' hδ')
      (fibration_sPrecomp_mapBasis hinj hdeg hδ)
      fun T d x y e => existsUnique_levelHom_cellPushout h hinj hdeg hδ a x y e
  · rw [strictSquare_mapOfEnriched]
    obtain ⟨hinj₁, hdeg₁, hδ₁, hl⟩ := exists_tensorSlot_map_mapBasis (i := i) (M := M)
      (L := L) (K := A) h hinj hdeg hδ
    obtain ⟨hinj₂, hdeg₂, hδ₂, hl'⟩ := exists_tensorSlot_map_mapBasis (i := i) (M := M)
      (L := L) (K := A') h' hinj' hdeg' hδ'
    obtain ⟨m', hm'⟩ := (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
      (moduleHom (M := A') (N := D) (SemifreeModule.cellPushoutInl h hinj hdeg hδ a)))
    obtain ⟨c', hc'⟩ := (moduleHom_bijective _ _).2 ((underlying (tensorSlot i M)).map
      (moduleHom (M := A) (N := D) (SemifreeModule.cellPushoutInr h hinj hdeg hδ a)))
    have w' := congrArg (underlying (tensorSlot i M)).map w
    simp only [Functor.map_comp, ← hm', ← hc', a, hl, hl'] at w'
    have hG : ∀ {x y : (semifreeModules R).Obj} {e e' : x ⟶ y}, e = e' →
        (underlying (tensorSlot i M)).map e = (underlying (tensorSlot i M)).map e' := congrArg _
    refine isPushoutSquare_of_levelHom _ ((hG (squareOfMaps_left _ _ _ _ w _)).trans hl')
      ((hG (squareOfMaps_top _ _ _ _ w _)).trans hl)
      ((hG (squareOfMaps_bottom _ _ _ _ w _)).trans hm'.symm)
      ((hG (squareOfMaps_right _ _ _ _ w _)).trans hc'.symm)
      (fibration_sPrecomp_mapBasis hinj₂ hdeg₂ hδ₂) (fibration_sPrecomp_mapBasis hinj₁ hdeg₁ hδ₁)
      fun T d x y e => existsUnique_levelHom_tensorSlot_cellPushout h hinj hdeg hδ a hl hm'.symm
        hc'.symm ((moduleHom_bijective _ _).1
          ((moduleHom_comp _ _).trans (w'.trans (moduleHom_comp _ _).symm))) x y e

omit [Algebra ℚ k] in
/-- Tensoring with fixed modules preserves small coproducts, which exist. -/
theorem hasPreservedColimit_tensorSlot_discrete (J : Type (u + 1)) [Small.{u} J]
    (p : (∐ fun _ : J => (Δ[0] : SSet.{u + 1})) ⟶ SimplicialNerve (semifreeModules R).Obj) :
    HasPreservedColimit (mapOfEnriched (tensorSlot i M)) p := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let e := (equivShrink.{u} J).symm
  let m : J → (semifreeModules R).Obj := fun j =>
    (SSet.yonedaEquiv (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u + 1})) j ≫ p)).obj ⟨⟨0⟩⟩
  let S : (semifreeModules R).Obj := SemifreeModule.sigma fun s => m (e s)
  let inc₀ : ∀ s, m (e s) ⟶ S := fun s => moduleHom (SemifreeModule.sigmaIncl (fun s => m (e s)) s)
  let inc : ∀ j, m j ⟶ S := Equiv.piCongrLeft (fun j => m j ⟶ S) e inc₀
  have hinc : ∀ s, inc (e s) = inc₀ s := Equiv.piCongrLeft_apply_apply (fun j => m j ⟶ S) e inc₀
  have key : ∀ {T S' : (semifreeModules R).Obj} {d : SimplexCategoryᵒᵖ}
      {m' : J → (semifreeModules R).Obj} (f : ∀ j, m' j ⟶ S'),
      (Function.Bijective fun (x : (sHom S' T).obj d) s => sComp (constSimplex (f (e s)) d) x) →
        Function.Bijective fun (x : (sHom S' T).obj d) j => sComp (constSimplex (f j) d) x :=
    fun {T S' d m'} f => (Function.Bijective.of_comp_iff'
      (Equiv.piCongrLeft' (fun j => (sHom (m' j) T).obj d) e.symm).bijective
      fun x j => sComp (constSimplex (f j) d) x).1
  refine hasPreservedColimit_coproduct (tensorSlot i M) inc (fun T d => key inc ?_)
    (fun T d => key (fun j => (underlying (tensorSlot i M)).map (inc j)) ?_) p fun j => ?_
  · simp only [hinc]
    exact sComp_sigmaIncl_bijective (fun s => m (e s)) T d
  · simp only [hinc]
    exact sComp_tensorSlot_sigmaIncl_bijective (fun s => m (e s)) T d
  · rw [← eq_vertexOf_semifreeModules, ← Equiv.apply_eq_iff_eq SSet.yonedaEquiv,
      yonedaEquiv_const]

variable (R) in
/-- **The modules over a semifree algebra have small colimits.** -/
theorem hasColimitsOfShape_moduleCategory (K : SSet.{u + 1}) (hK : ∀ m, Small.{u} (K.obj m)) :
    HasColimitsOfShape K (moduleCategory R) := by
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  let M : {j : Fin 1 // j ≠ 0} → (semifreeModules R).Obj := fun j =>
    absurd (Subsingleton.elim j.1 0) j.2
  refine HasColimitsOfShape.of_iso (moduleNerveIso R) (hasColimitsOfShape_of_isCocomplete
    (fun K hK p => exists_isColimitCocone_of_small (fun J _ q => ?_) (fun σ => ?_) K hK p) hK)
  · exact (hasPreservedColimit_tensorSlot_discrete 0 M J q).imp fun _ => And.left
  · exact (hasPreservedColimit_tensorSlot_span 0 M σ).imp fun _ => And.left

variable (R) in
/-- **The tensor product of modules over a semifree algebra preserves small colimits** in each
variable. -/
theorem isCompatibleWithColimitsOfShape_modProj (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) (modProj (algebraVertex R)) := by
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  rw [isCompatibleWithColimitsOfShape_id_iff]
  refine ⟨hasColimitsOfShape_moduleCategory R K hK, fun n i V G hG h x hh => ?_⟩
  obtain ⟨M, hM⟩ := exists_areNaturallyEquivalent_tensorSpaces hG
  exact (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hM hh.1).2
    (PreservesColimitsOfShape.iso_comp_iso (moduleNerveIso R).symm (moduleNerveIso R)
      (preservesColimitsOfShape_of_small (hasPreservedColimit_tensorSlot_discrete i M)
        (hasPreservedColimit_tensorSlot_span i M) K hK) h x hh)

end FurtherTheory.SheafColimits
