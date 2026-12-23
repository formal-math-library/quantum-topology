import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsSpectral.HK.Segal.Density
import Canon.Lemmas.LanglandsStatement.Hecke.DiscFunctions
import Canon.Lemmas.LanglandsStatement.Hecke.Modification

/-!
# Points of the Hecke stack and modifications of a bundle

A point of the Hecke stack with a map of its modified bundle to a bundle `P` on `X_R`, over a
tuple of `R`-points, gives a modification of `P`, and every modification comes from one.  Maps of
such points give inverse images of modifications, and every inverse image comes from exactly one
map.

## Main definitions

* `LanglandsSpectral.modificationOf`, `LanglandsSpectral.heckePointOf`

## Main results

* `LanglandsSpectral.isPush_modificationOf`, `LanglandsSpectral.isPush_modificationOf_heckePointOf`
* `LanglandsSpectral.existsUnique_heckePointOf_hom`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement
open Modification (IsPush)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

section Off

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {U U₀ U' U₀' Y Y' Y₀ : Over B}
  {P : SchemeTorsor G Y₀} {S T : SchemeTorsor G Y} {S' T' : SchemeTorsor G Y'}
  {j : U ⟶ Y} {j' : U' ⟶ Y'} {κ : U₀ ⟶ U} {κ' : U₀' ⟶ U'} {o : U₀ ⟶ Y₀} {o' : U₀' ⟶ Y₀}
  {b : Y ⟶ Y₀} {b' : Y' ⟶ Y₀}

/-- A torsor over `P`, restricted, receives the restriction of `P`. -/
def restrictionLift (j : U ⟶ Y) (e : MapOver b T P) (hκ : κ ≫ j ≫ b = o) :
    MapOver κ (P.pullback o) (T.pullback j) :=
  ((MapOver.ofPullback T j).comp e).lift (.ofPullback P o) κ hκ

/-- The map of restrictions lies over `P`. -/
theorem restrictionLift_hom (e : MapOver b T P) (hκ : κ ≫ j ≫ b = o) :
    (restrictionLift j e hκ).hom ≫ T.pullbackFst j ≫ e.hom = P.pullbackFst o :=
  MapOver.lift_hom_fst _ _ _ hκ

/-- A torsor with an isomorphism on an open with one over `P` receives the restriction of `P`. -/
def offOfIso (e : MapOver b T P) (hκ : κ ≫ j ≫ b = o) {i : U₀ ⟶ Y} (hi : κ ≫ j = i)
    (α : S.pullback j ≅ T.pullback j) : MapOver i (P.pullback o) S :=
  ((restrictionLift j e hκ).comp (MapOver.ofIso α.symm)).compOver (MapOver.ofPullback S j)
    (by rw [Category.comp_id, hi])

theorem offOfIso_hom (e : MapOver b T P) (hκ : κ ≫ j ≫ b = o) {i : U₀ ⟶ Y} (hi : κ ≫ j = i)
    (α : S.pullback j ≅ T.pullback j) :
    (offOfIso e hκ hi α).hom = (restrictionLift j e hκ).hom ≫ α.inv.hom ≫ S.pullbackFst j :=
  Category.assoc _ _ _

/-- An isomorphism of torsors followed by its inverse. -/
theorem hom_comp_inv {U : Over B} {S T : SchemeTorsor G U} (α : S ≅ T) :
    α.hom.hom ≫ α.inv.hom = 𝟙 _ := by
  rw [← SchemeTorsor.comp_hom, α.hom_inv_id, SchemeTorsor.id_hom]

/-- The inverse of an isomorphism of torsors followed by it. -/
theorem inv_comp_hom {U : Over B} {S T : SchemeTorsor G U} (α : S ≅ T) :
    α.inv.hom ≫ α.hom.hom = 𝟙 _ := by
  rw [← SchemeTorsor.comp_hom, α.inv_hom_id, SchemeTorsor.id_hom]

variable {a : Y' ⟶ Y} {c : U' ⟶ U} {w : c ≫ j = j' ≫ a} {u : U₀' ⟶ U₀}
  {e : MapOver b T P} {e' : MapOver b' T' P} {α : S.pullback j ≅ T.pullback j}
  {α' : S'.pullback j' ≅ T'.pullback j'}

/-- Maps of torsors compatible with isomorphisms on opens commute with them after restriction. -/
theorem restrict_comp_iso {s : MapOver a S' S} {t : MapOver a T' T}
    (hcomm : α'.hom.hom ≫ T'.pullbackFst j' ≫ t.hom =
      (s.restrict c w).hom ≫ α.hom.hom ≫ T.pullbackFst j) :
    (s.restrict c w).hom ≫ α.hom.hom = α'.hom.hom ≫ (t.restrict c w).hom := by
  refine (T.isPullback_pullbackFst j).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst, hcomm]
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, Hom.hom_proj,
      MapOver.restrict_hom_proj, Hom.hom_proj_assoc]

/-- Restriction of the lifts commutes with maps over `P`. -/
theorem restrictionLift_comp (t : MapOver a T' T) (he : t.hom ≫ e.hom = e'.hom)
    (hκ : κ ≫ j ≫ b = o) (hκ' : κ' ≫ j' ≫ b' = o') (μ : MapOver u (P.pullback o') (P.pullback o))
    (hμ : μ.hom ≫ P.pullbackFst o = P.pullbackFst o') (hu : (κ' ≫ c) ≫ j = (u ≫ κ) ≫ j)
    [Mono j] :
    (restrictionLift j' e' hκ').hom ≫ (t.restrict c w).hom =
      μ.hom ≫ (restrictionLift j e hκ).hom := by
  refine ((MapOver.ofPullback T j).comp e).isPullback.hom_ext ?_ ?_
  · change _ ≫ T.pullbackFst j ≫ e.hom = _ ≫ T.pullbackFst j ≫ e.hom
    rw [Category.assoc, Category.assoc, MapOver.restrict_hom_fst_assoc, he, restrictionLift_hom,
      restrictionLift_hom, hμ]
  · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj,
      (restrictionLift j e hκ).isPullback.w, reassoc_of% μ.isPullback.w,
      reassoc_of% (restrictionLift j' e' hκ').isPullback.w, (cancel_mono j).1 hu]

/-- Maps of torsors compatible with isomorphisms on opens commute with the maps from `P`. -/
theorem offOfIso_comp {s : MapOver a S' S} {t : MapOver a T' T}
    (hcomm : α'.hom.hom ≫ T'.pullbackFst j' ≫ t.hom =
      (s.restrict c w).hom ≫ α.hom.hom ≫ T.pullbackFst j)
    (he : t.hom ≫ e.hom = e'.hom) (hκ : κ ≫ j ≫ b = o) (hκ' : κ' ≫ j' ≫ b' = o')
    (μ : MapOver u (P.pullback o') (P.pullback o))
    (hμ : μ.hom ≫ P.pullbackFst o = P.pullbackFst o') (hu : (κ' ≫ c) ≫ j = (u ≫ κ) ≫ j)
    {i : U₀ ⟶ Y} (hi : κ ≫ j = i) {i' : U₀' ⟶ Y'} (hi' : κ' ≫ j' = i') [Mono j] :
    (offOfIso e' hκ' hi' α').hom ≫ s.hom = μ.hom ≫ (offOfIso e hκ hi α).hom := by
  rw [offOfIso_hom, offOfIso_hom, Category.assoc, Category.assoc,
    ← MapOver.restrict_hom_fst s c w, ← reassoc_of% restrictionLift_comp t he hκ hκ' μ hμ hu]
  refine congrArg (_ ≫ ·) ?_
  have key : α'.inv.hom ≫ (s.restrict c w).hom = (t.restrict c w).hom ≫ α.inv.hom := by
    calc α'.inv.hom ≫ (s.restrict c w).hom
        = α'.inv.hom ≫ ((s.restrict c w).hom ≫ α.hom.hom) ≫ α.inv.hom := by
          rw [Category.assoc, hom_comp_inv, Category.comp_id]
      _ = _ := by rw [restrict_comp_iso hcomm, Category.assoc, reassoc_of% inv_comp_hom α']
  rw [reassoc_of% key]

/-- Maps of torsors that commute with the maps from `P` are compatible with the isomorphisms. -/
theorem comm_of_offOfIso_comp {s : MapOver a S' S} {t : MapOver a T' T}
    (he : t.hom ≫ e.hom = e'.hom) (hκ : κ ≫ j ≫ b = o) (hκ' : κ' ≫ j' ≫ b' = o')
    (μ : MapOver u (P.pullback o') (P.pullback o))
    (hμ : μ.hom ≫ P.pullbackFst o = P.pullbackFst o') (hu : (κ' ≫ c) ≫ j = (u ≫ κ) ≫ j)
    {i : U₀ ⟶ Y} (hi : κ ≫ j = i) {i' : U₀' ⟶ Y'} (hi' : κ' ≫ j' = i') [Mono j] [IsIso κ']
    (h : (offOfIso e' hκ' hi' α').hom ≫ s.hom = μ.hom ≫ (offOfIso e hκ hi α).hom) :
    α'.hom.hom ≫ T'.pullbackFst j' ≫ t.hom =
      (s.restrict c w).hom ≫ α.hom.hom ≫ T.pullbackFst j := by
  have : IsIso (restrictionLift j' e' hκ').hom :=
    IsPullback.isIso_fst_of_isIso (restrictionLift j' e' hκ').isPullback inferInstance
  rw [offOfIso_hom, offOfIso_hom, Category.assoc, Category.assoc,
    ← reassoc_of% restrictionLift_comp (w := w) t he hκ hκ' μ hμ hu, cancel_epi] at h
  have hs : (s.restrict c w).hom = α'.hom.hom ≫ (t.restrict c w).hom ≫ α.inv.hom := by
    refine (S.isPullback_pullbackFst j).hom_ext ?_ ?_
    · rw [MapOver.restrict_hom_fst, Category.assoc, Category.assoc, ← h,
        reassoc_of% hom_comp_inv α']
    · rw [Category.assoc, Category.assoc, MapOver.restrict_hom_proj, Hom.hom_proj,
        MapOver.restrict_hom_proj, Hom.hom_proj_assoc]
  rw [hs, Category.assoc, Category.assoc, reassoc_of% inv_comp_hom α, MapOver.restrict_hom_fst]

/-- The isomorphism on an open given by a map from the restriction of `P`. -/
def isoOfOff (b : Y ⟶ Y₀) (j : U ⟶ Y) (off : MapOver j (P.pullback (j ≫ b)) S) :
    S.pullback j ≅ (P.pullback b).pullback j :=
  (((MapOver.ofPullback S j).lift
    (((MapOver.ofPullback P (j ≫ b)).lift
      ((MapOver.ofPullback (P.pullback b) j).comp (.ofPullback P b)) (𝟙 U)
        (Category.id_comp _)).compOver off (Category.id_comp _)) (𝟙 U)
      (Category.id_comp _)).toIso rfl).symm

/-- The map from the restriction of `P` of that isomorphism is the given one. -/
theorem offOfIso_isoOfOff (off : MapOver j (P.pullback (j ≫ b)) S) {κ : U ⟶ U} (hκi : κ = 𝟙 U)
    (hκ : κ ≫ j ≫ b = j ≫ b) (hi : κ ≫ j = j) :
    (offOfIso (MapOver.ofPullback P b) hκ hi (isoOfOff b j off)).hom = off.hom := by
  subst hκi
  let L := (MapOver.ofPullback P (j ≫ b)).lift
    ((MapOver.ofPullback (P.pullback b) j).comp (.ofPullback P b)) (𝟙 U) (Category.id_comp _)
  have h₁ : (isoOfOff b j off).inv.hom ≫ S.pullbackFst j = L.hom ≫ off.hom :=
    MapOver.lift_hom_fst _ _ _ (Category.id_comp _)
  have h₂ : (restrictionLift j (MapOver.ofPullback P b) hκ).hom ≫ L.hom = 𝟙 _ := by
    refine (P.isPullback_pullbackFst (j ≫ b)).hom_ext ?_ ?_
    · rw [Category.assoc, Category.id_comp,
        show L.hom ≫ P.pullbackFst (j ≫ b) = _ from MapOver.lift_hom_fst _ _ _ (Category.id_comp _)]
      exact restrictionLift_hom (MapOver.ofPullback P b) hκ
    · rw [Category.assoc, L.isPullback.w, Category.id_comp, Category.comp_id,
        (restrictionLift j (MapOver.ofPullback P b) hκ).isPullback.w, Category.comp_id]
  rw [offOfIso_hom, h₁, reassoc_of% h₂]

end Off

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R] {A : Type u} [CommRing A] [Algebra k A]
  {B : Type u} [CommRing B] [Algebra k B]
  {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {y : ι → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
  {y' : ι → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
  {S T : SchemeTorsor G (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
  {S' T' : SchemeTorsor G (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}

/-- The complement of the graphs of a tuple over the parameters, read as that over the identity. -/
abbrev tupleMap {f : R →ₐ[k] A} (hx : y = paramTuple x f) :
    graphsComplement (paramTuple x f) ⟶ graphsComplement y :=
  graphsComplementMap (𝟙 _) y (paramTuple x f) fun i => by rw [Category.id_comp, hx]

/-- It lies over the identity. -/
theorem tupleMap_ι {f : R →ₐ[k] A} (hx : y = paramTuple x f) :
    tupleMap hx ≫ graphsComplementι y = graphsComplementι (paramTuple x f) := by
  rw [tupleMap, graphsComplementMap_ι, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- It lies over the parameters. -/
theorem tupleMap_ι_whiskerLeft {f : R →ₐ[k] A} (hx : y = paramTuple x f) :
    tupleMap hx ≫ graphsComplementι y ≫ X ◁ algHomEquivSpec f = offToBase x f := by
  rw [← Category.assoc, tupleMap_ι, offToBase]

instance isIso_tupleMap {f : R →ₐ[k] A} (hx : y = paramTuple x f) : IsIso (tupleMap hx) :=
  ⟨graphsComplementMap (𝟙 _) (paramTuple x f) y (fun i => by rw [Category.id_comp, hx]),
    graphsComplement.hom_ext (by simp [graphsComplementMap_ι]),
    graphsComplement.hom_ext (by simp [graphsComplementMap_ι])⟩

/-- The complements of two tuples over the parameters. -/
theorem tupleMap_comp {g : A →ₐ[k] B} (hp : ∀ i, y' i = algHomEquivSpec g ≫ y i)
    {f : R →ₐ[k] A} {f' : R →ₐ[k] B} (hf : g.comp f = f') (hx : y = paramTuple x f)
    (hx' : y' = paramTuple x f') :
    (tupleMap hx' ≫ graphsComplementMap _ y y' hp) ≫ graphsComplementι y =
      (complementMap x hf ≫ tupleMap hx) ≫ graphsComplementι y := by
  rw [Category.assoc, graphsComplementMap_ι _ _ _ hp, reassoc_of% tupleMap_ι hx', Category.assoc,
    tupleMap_ι hx, complementMap_ι x hf]

/-- **The modification given by an isomorphism off the graphs** with a bundle over `P`. -/
def modificationOfData (f : R →ₐ[k] A) (hx : y = paramTuple x f)
    (α : S.pullback (graphsComplementι y) ≅ T.pullback (graphsComplementι y))
    (e : MapOver (X ◁ algHomEquivSpec f) T P) : Modification A x P where
  map := f
  source := S
  off := offOfIso e (tupleMap_ι_whiskerLeft hx) (tupleMap_ι hx) α

/-- Inverse images of modifications, by their parts. -/
theorem isPush_mk_iff {g : A →ₐ[k] B} {f : R →ₐ[k] A} {f' : R →ₐ[k] B}
    (E : MapOver (graphsComplementι (paramTuple x f)) (P.pullback (offToBase x f)) S)
    (E' : MapOver (graphsComplementι (paramTuple x f')) (P.pullback (offToBase x f')) S') :
    IsPush g (⟨f, S, E⟩ : Modification A x P) ⟨f', S', E'⟩ ↔
      ∃ (hf : g.comp f = f') (s : MapOver (X ◁ algHomEquivSpec g) S' S),
        E'.hom ≫ s.hom = (offMap x P hf).hom ≫ E.hom :=
  Iff.rfl

/-- The isomorphism of a modification gives it back. -/
theorem isPush_modificationOfData_isoOfOff (M : Modification A x P) :
    IsPush (AlgHom.id k A) M (modificationOfData M.map rfl
      (isoOfOff (X ◁ algHomEquivSpec M.map) (graphsComplementι (paramTuple x M.map)) M.off)
      (MapOver.ofPullback P _)) := by
  obtain ⟨f, S, E⟩ := M
  refine (isPush_mk_iff E _).2
    ⟨AlgHom.id_comp _, .idMap S Modification.whiskerLeft_algHomEquivSpec_id, ?_⟩
  refine (Category.comp_id _).trans (Eq.trans ?_ ((congrArg (· ≫ E.hom)
    (Modification.offMap_id (x := x) (P := P) (AlgHom.id_comp f))).trans
      (Category.id_comp _)).symm)
  exact offOfIso_isoOfOff E (graphsComplement.hom_ext
    ((tupleMap_ι (f := f) rfl).trans (Category.id_comp _).symm)) _ (tupleMap_ι rfl)

variable {g : A →ₐ[k] B} {f : R →ₐ[k] A} {f' : R →ₐ[k] B} {hx : y = paramTuple x f}
  {hx' : y' = paramTuple x f'}
  {α : S.pullback (graphsComplementι y) ≅ T.pullback (graphsComplementι y)}
  {α' : S'.pullback (graphsComplementι y') ≅ T'.pullback (graphsComplementι y')}
  {e : MapOver (X ◁ algHomEquivSpec f) T P} {e' : MapOver (X ◁ algHomEquivSpec f') T' P}

/-- Compatible maps of bundles give an inverse image of modifications. -/
theorem isPush_modificationOfData (hp : ∀ i, y' i = algHomEquivSpec g ≫ y i)
    (hf : g.comp f = f') (s : MapOver (X ◁ algHomEquivSpec g) S' S)
    (t : MapOver (X ◁ algHomEquivSpec g) T' T)
    (comm : α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
      (s.restrict (graphsComplementMap _ y y' hp) (graphsComplementMap_ι _ y y' hp)).hom ≫
        α.hom.hom ≫ T.pullbackFst (graphsComplementι y))
    (he : t.hom ≫ e.hom = e'.hom) :
    IsPush g (modificationOfData f hx α e) (modificationOfData f' hx' α' e') :=
  (isPush_mk_iff _ _).2 ⟨hf, s, offOfIso_comp comm he (tupleMap_ι_whiskerLeft hx)
    (tupleMap_ι_whiskerLeft hx')
    (offMap x P hf) (offMap_hom_fst hf) (tupleMap_comp hp hf hx hx') (tupleMap_ι hx)
    (tupleMap_ι hx')⟩

/-- An inverse image of modifications gives compatible maps of bundles. -/
theorem exists_of_isPush_modificationOfData (h : IsPush g (modificationOfData f hx α e)
      (modificationOfData f' hx' α' e')) (hp : ∀ i, y' i = algHomEquivSpec g ≫ y i)
    (t : MapOver (X ◁ algHomEquivSpec g) T' T) (he : t.hom ≫ e.hom = e'.hom) :
    ∃ s : MapOver (X ◁ algHomEquivSpec g) S' S,
      α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
        (s.restrict (graphsComplementMap _ y y' hp) (graphsComplementMap_ι _ y y' hp)).hom ≫
          α.hom.hom ≫ T.pullbackFst (graphsComplementι y) := by
  obtain ⟨hf, s, hs⟩ := (isPush_mk_iff _ _).1 h
  exact ⟨s, comm_of_offOfIso_comp he (tupleMap_ι_whiskerLeft hx) (tupleMap_ι_whiskerLeft hx')
    (offMap x P hf) (offMap_hom_fst hf) (tupleMap_comp hp hf hx hx') (tupleMap_ι hx)
    (tupleMap_ι hx') hs⟩

end Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ι : Type u} [Fintype ι] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : CommAlgCat.{u} k} {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- **The modification of a point of the Hecke stack** over a bundle and a tuple. -/
def modificationOf (h : HeckePoint X G ι) (f : R →ₐ[k] h.algebra)
    (hx : h.points = paramTuple x f) (e : MapOver (X ◁ algHomEquivSpec f) h.target P) :
    Modification h.algebra x P :=
  modificationOfData f hx h.modification e

/-- **The point of the Hecke stack of a modification.** -/
def heckePointOf {A : CommAlgCat.{u} k} (M : Modification A x P) : HeckePoint X G ι where
  algebra := A
  points := paramTuple x M.map
  source := M.source
  target := P.pullback (X ◁ algHomEquivSpec M.map)
  modification :=
    isoOfOff (X ◁ algHomEquivSpec M.map) (graphsComplementι (paramTuple x M.map)) M.off

/-- The modification of the point of a modification is the modification. -/
theorem isPush_modificationOf_heckePointOf {A : CommAlgCat.{u} k} (M : Modification A x P) :
    IsPush (AlgHom.id k A) M
      (modificationOf (heckePointOf M) M.map rfl (MapOver.ofPullback P _)) :=
  isPush_modificationOfData_isoOfOff M

section Maps

variable {h h' : HeckePoint X G ι}

/-- A morphism of points over the bundle gives an inverse image of modifications. -/
theorem isPush_modificationOf (m : HeckePoint.Hom h h') {f : R →ₐ[k] h.algebra}
    {f' : R →ₐ[k] h'.algebra} (hf : m.map.hom.comp f = f') (hx : h.points = paramTuple x f)
    (hx' : h'.points = paramTuple x f') (e : MapOver (X ◁ algHomEquivSpec f) h.target P)
    (e' : MapOver (X ◁ algHomEquivSpec f') h'.target P) (he : m.target.hom ≫ e.hom = e'.hom) :
    IsPush m.map.hom (modificationOf h f hx e) (modificationOf h' f' hx' e') :=
  isPush_modificationOfData (g := m.map.hom) m.points_eq hf m.source m.target m.modification_comm he

end Maps

section Curve

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {ι : Type u} [Fintype ι] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {R : CommAlgCat.{u} k}
  {x : ι → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
    (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {h : HeckePoint X ((Spec (.of H)).asOver (Spec (.of k))) ι} {f : R →ₐ[k] h.algebra}
  {hx : h.points = paramTuple x f} {e : MapOver (X ◁ algHomEquivSpec f) h.target P}
  {A : CommAlgCat.{u} k} {M : Modification A x P}

/-- Maps of bundles before modification are determined by those after. -/
theorem eq_of_comm {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    {y : ι → ((Spec (.of A)).asOver (Spec (.of k)) ⟶ X)}
    {y' : ι → ((Spec (.of B)).asOver (Spec (.of k)) ⟶ X)}
    {S T : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {S' T' : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of B)).asOver (Spec (.of k)))}
    {α : S.pullback (graphsComplementι y) ≅ T.pullback (graphsComplementι y)}
    {α' : S'.pullback (graphsComplementι y') ≅ T'.pullback (graphsComplementι y')}
    {g : A →ₐ[k] B} (hp : ∀ i, y' i = algHomEquivSpec g ≫ y i)
    {s s' : MapOver (X ◁ algHomEquivSpec g) S' S} {t : MapOver (X ◁ algHomEquivSpec g) T' T}
    (comm : α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
      (s.restrict (graphsComplementMap _ y y' hp) (graphsComplementMap_ι _ y y' hp)).hom ≫
        α.hom.hom ≫ T.pullbackFst (graphsComplementι y))
    (comm' : α'.hom.hom ≫ T'.pullbackFst (graphsComplementι y') ≫ t.hom =
      (s'.restrict (graphsComplementMap _ y y' hp) (graphsComplementMap_ι _ y y' hp)).hom ≫
        α.hom.hom ≫ T.pullbackFst (graphsComplementι y)) : s = s' := by
  refine mapOver_eq_of_hasGlueCharts (hasGlueCharts_discι y')
    (MapOver.ofPullback S' (graphsComplementι y')) ?_
  have : IsIso α.hom.hom := ⟨α.inv.hom, hom_comp_inv _, inv_comp_hom _⟩
  refine (MapOver.restrict_hom_fst s _ (graphsComplementMap_ι _ y y' hp)).symm.trans
    (Eq.trans (congrArg (· ≫ _) ?_) (MapOver.restrict_hom_fst s' _
      (graphsComplementMap_ι _ y y' hp)))
  exact (cancel_mono α.hom.hom).1 ((restrict_comp_iso comm).trans (restrict_comp_iso comm').symm)

/-- Two morphisms of points with the same maps of algebras and modified bundles agree. -/
theorem heckePointHom_ext {h' : HeckePoint X ((Spec (.of H)).asOver (Spec (.of k))) ι}
    {m n : HeckePoint.Hom h' h} (hmap : m.map = n.map) (ht : m.target.hom = n.target.hom) :
    m = n := by
  obtain ⟨g, hp, s, t, comm⟩ := m
  obtain ⟨g', hp', s', t', comm'⟩ := n
  obtain rfl : g = g' := hmap
  obtain rfl : t = t' := MapOver.ext ht
  obtain rfl : s = s' :=
    eq_of_comm (g := g.hom) (α := h'.modification) (α' := h.modification) (t := t) hp comm comm'
  rfl

/-- An inverse image of the modification of a point comes from exactly one morphism. -/
private theorem existsUnique_heckePointHom
    {h' : HeckePoint X ((Spec (.of H)).asOver (Spec (.of k))) ι} {f' : R →ₐ[k] h'.algebra}
    {hx' : h'.points = paramTuple x f'} (e' : MapOver (X ◁ algHomEquivSpec f') h'.target P)
    (g : h'.algebra ⟶ h.algebra)
    (hM : IsPush g.hom (modificationOf h' f' hx' e') (modificationOf h f hx e)) :
    ∃! m : HeckePoint.Hom h' h, m.map = g ∧ m.target.hom ≫ e'.hom = e.hom := by
  have hg : g.hom.comp f' = f := hM.1
  have hpts : ∀ i, h.points i = algHomEquivSpec g.hom ≫ h'.points i := fun i =>
    (congrFun hx i).trans ((paramTuple_comp hg i).trans (congrArg (_ ≫ ·) (congrFun hx' i).symm))
  have hw : (X ◁ algHomEquivSpec g.hom) ≫ X ◁ algHomEquivSpec f' = X ◁ algHomEquivSpec f := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← algHomEquivSpec_comp, hg]
  let t : MapOver (X ◁ algHomEquivSpec g.hom) h.target h'.target := e'.lift e _ hw
  have ht : t.hom ≫ e'.hom = e.hom := MapOver.lift_hom_fst _ _ _ hw
  obtain ⟨s, comm⟩ := exists_of_isPush_modificationOfData hM hpts t ht
  refine ⟨⟨g, hpts, s, t, comm⟩, ⟨rfl, ht⟩, fun n hn => heckePointHom_ext hn.1 ?_⟩
  obtain ⟨g', hp', s', t', comm'⟩ := n
  obtain ⟨rfl, hn⟩ := hn
  exact congrArg MapOver.hom (MapOver.hom_ext_of_comp e' (m := t') (m' := t)
    (hn.trans ht.symm))

/-- **An inverse image of a modification comes from exactly one morphism from its point.** -/
theorem existsUnique_heckePointOf_hom (g : A ⟶ h.algebra)
    (hM : IsPush g.hom M (modificationOf h f hx e)) :
    ∃! m : HeckePoint.Hom (heckePointOf M) h,
      m.map = g ∧ m.target.hom ≫ P.pullbackFst (X ◁ algHomEquivSpec M.map) = e.hom :=
  existsUnique_heckePointHom (h' := heckePointOf M) (hx' := rfl) (MapOver.ofPullback P _) g
    (Modification.IsPush.of_iso hM
      (Modification.IsPush.symm (isPush_modificationOf_heckePointOf M)))

end Curve

end LanglandsSpectral
