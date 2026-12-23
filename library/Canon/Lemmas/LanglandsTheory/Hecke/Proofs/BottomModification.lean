import Canon.Lemmas.LanglandsSpectral.HK.Segal.MorphismsFromCuts
import Canon.Lemmas.LanglandsStatement.Hecke.Modification

/-!
# The first modification of a chain, read at a part

Let chains `W` and `V` on the curve map to a chain `U` over one of its parts. At a node `N` of `U`
whose lifts lie over cuts `d` of `W` and `c` of `V`, the bundles at these cuts both restrict to
that of `U`. Off the graphs of the punctured points this identifies the bundle at `d` with the
inverse image of that at `c`, which is a modification of the latter. Compatible maps of the three
chains give inverse images of these modifications.

## Main definitions

* `LanglandsTheory.Hecke.sourceMap`: the bundle at a node of a part in that at a cut under it.
* `LanglandsTheory.Hecke.bottomModification`: the modification.

## Main results

* `LanglandsTheory.Hecke.sourceMap_cutMap`: source maps are natural.
* `LanglandsTheory.Hecke.isPush_bottomModification`: inverse images.
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section General

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Y'' : Over B} {P : SchemeTorsor G Y}
  {Q : SchemeTorsor G Y'} {R : SchemeTorsor G Y''}

/-- Maps into a torsor that have equal composites with a map out of it, over equal maps of bases,
are equal. -/
theorem hom_eq_of_comp {f : Y' ⟶ Y} {g g' : Y'' ⟶ Y'} (e : MapOver f Q P) (a : MapOver g R Q)
    (b : MapOver g' R Q) (hg : g = g') (h : a.hom ≫ e.hom = b.hom ≫ e.hom) : a.hom = b.hom := by
  subst hg
  exact congrArg MapOver.hom (MapOver.hom_ext_of_comp e h)

/-- The total map of a composite. -/
theorem comp_hom {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} (a : MapOver g R Q) (b : MapOver f Q P) :
    (a.comp b).hom = a.hom ≫ b.hom :=
  rfl

/-- The total map of a composite over an equal map. -/
theorem compOver_hom {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} (a : MapOver g R Q) (b : MapOver f Q P)
    {f' : Y'' ⟶ Y} (w : g ≫ f = f') : (a.compOver b w).hom = a.hom ≫ b.hom :=
  rfl

end General

section Tuples

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]

omit [IsSeparated X.hom] in
/-- The map of spectra of a map of algebras, in its two forms. -/
theorem algHomEquivSpec_eq_testHom {R A : CommAlgCat.{u} k} (φ : R ⟶ A) :
    algHomEquivSpec φ.hom = testHom φ :=
  Over.OverMorphism.ext rfl

variable {I : Type u} [Fintype I] {R A B : CommAlgCat.{u} k} {σ : ModuleOperation.{w}}
  (N : GlobalNode σ) (y : Fin σ.tgt.size → (testScheme B ⟶ X)) (ψ : B ⟶ A) (φ : R ⟶ A)
  (x : I → (testScheme R ⟶ X))
  (hN : ∀ i ∈ N.punctured, ∃ j : I, testHom ψ ≫ y i = paramTuple x φ.hom j)

/-- The complement of the graphs of a tuple in the part of the curve of a node whose punctured
points are among those of the tuple. -/
def offToDomain : graphsComplement (paramTuple x φ.hom) ⟶ N.domain y :=
  have h : ∀ p : {p // p ∈ N.puncturedPoints y}, ∃ j : I,
      paramTuple x φ.hom j = testHom ψ ≫ p.1 := fun p => by
    obtain ⟨i, hi, hp⟩ := (GlobalNode.mem_puncturedPoints y).1 p.2
    obtain ⟨j, hj⟩ := hN i hi
    exact ⟨j, hj.symm.trans (congrArg (testHom ψ ≫ ·) hp)⟩
  graphsComplementRelabel (fun p => (h p).choose) (paramTuple x φ.hom) ≫
    graphsComplementMap (testHom ψ) _ _ fun p => (h p).choose_spec

/-- It lies over the map of spectra. -/
theorem offToDomain_ι :
    offToDomain N y ψ φ x hN ≫ domainι y N =
      graphsComplementι (paramTuple x φ.hom) ≫ X ◁ testHom ψ := by
  rw [offToDomain, Category.assoc, graphsComplementMap_ι, ← Category.assoc]
  exact congrArg (· ≫ _) (graphsComplementRelabel_ι _ _)

end Tuples

section BundleMaps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {I : Type u} [Fintype I] {E C C' : BunPoint X G}
  (x : I → (testScheme E.algebra ⟶ X)) {D D' : Over (Spec (CommRingCat.of k))}
  {T : SchemeTorsor G D} {T' : SchemeTorsor G D'} (φ : E.algebra ⟶ C.algebra)
  {bs : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C.algebra)}
  {bt : D ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}

/-- The modification of a bundle by another with which it has a common restriction: the map into
the second of a torsor on a base under which the complement of the graphs lies. -/
def ofBundleMaps (s : MapOver bs T C.torsor) (t : MapOver bt T E.torsor)
    (a : graphsComplement (paramTuple x φ.hom) ⟶ D)
    (hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)) (ht : a ≫ bt = offToBase x φ.hom) :
    Modification C.algebra x E.torsor where
  map := φ.hom
  source := C.torsor
  off := (t.lift (MapOver.ofPullback E.torsor (offToBase x φ.hom)) a ht).compOver s hs

variable {φ} {φ' : E.algebra ⟶ C'.algebra} {ν : D' ⟶ D}
  {bs' : D' ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op C'.algebra)}
  {bt' : D' ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op E.algebra)}
  {s : MapOver bs T C.torsor} {t : MapOver bt T E.torsor}
  {a : graphsComplement (paramTuple x φ.hom) ⟶ D}
  {hs : a ≫ bs = graphsComplementι (paramTuple x φ.hom)} {ht : a ≫ bt = offToBase x φ.hom}
  {s' : MapOver bs' T' C'.torsor} {t' : MapOver bt' T' E.torsor}
  {a' : graphsComplement (paramTuple x φ'.hom) ⟶ D'}
  {hs' : a' ≫ bs' = graphsComplementι (paramTuple x φ'.hom)}
  {ht' : a' ≫ bt' = offToBase x φ'.hom}

/-- **Compatible bundle maps give inverse images of modifications.** -/
theorem isPush_ofBundleMaps (m : C ⟶ C') (n : MapOver ν T' T)
    (hm : (BunPoint.Hom.map m).hom.comp φ.hom = φ'.hom) (hν : a' ≫ ν = complementMap x hm ≫ a)
    (h₁ : s'.hom ≫ (BunPoint.Hom.torsor m).hom = n.hom ≫ s.hom)
    (h₂ : n.hom ≫ t.hom = t'.hom) :
    Modification.IsPush (BunPoint.Hom.map m).hom (ofBundleMaps x φ s t a hs ht)
      (ofBundleMaps x φ' s' t' a' hs' ht') := by
  let T₁ := t.lift (MapOver.ofPullback E.torsor (offToBase x φ.hom)) a ht
  let T₂ := t'.lift (MapOver.ofPullback E.torsor (offToBase x φ'.hom)) a' ht'
  have key : T₂.hom ≫ n.hom = (offMap x E.torsor hm).hom ≫ T₁.hom := by
    refine hom_eq_of_comp t (T₂.comp n) ((offMap x E.torsor hm).comp T₁) hν ?_
    rw [comp_hom, comp_hom, Category.assoc, h₂, Category.assoc]
    refine (MapOver.lift_hom_fst _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (_ ≫ ·) (MapOver.lift_hom_fst _ _ _ _)).symm
    exact (offMap_hom_fst hm).symm
  refine ⟨hm, (BunPoint.Hom.torsor m).compOver (MapOver.idMap _ rfl)
      ((Category.comp_id _).trans (by rw [algHomEquivSpec_eq_testHom])), ?_⟩
  refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
  show (T₂.hom ≫ s'.hom) ≫ (BunPoint.Hom.torsor m).hom = _ ≫ T₁.hom ≫ s.hom
  rw [Category.assoc, h₁, ← Category.assoc, key, Category.assoc]

end BundleMaps

section Chains

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V V' W W' U U' : GlobalChain.{u, w} X G}

/-- The inclusion of the part of the curve of a cut is inverse to the inclusion of the curve. -/
theorem domainι_wholeCurve (A : GlobalChain.{u, w} X G) (d : GlobalCut A.operation) :
    domainι A.points d.1 ≫ d.1.wholeCurve A.points d.2 = 𝟙 _ :=
  have := GlobalNode.isIso_ι A.points d.2
  IsIso.hom_inv_id _

/-- The inclusion of the part of the curve of a cut, in the curve of its bundle. -/
abbrev cutι (A : GlobalChain.{u, w} X G) (d : GlobalCut A.operation) :
    d.1.domain A.points ⟶
      X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op (A.cutBundle d.1 d.2).algebra) :=
  domainι A.points d.1

/-- The base of the bundle map from a node of a part to a cut of the whole. -/
abbrev sourceBase (f : GlobalChain.Hom W U) (d : GlobalCut W.operation)
    (N : GlobalNode U.operation) : N.domain U.points ⟶
      X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op (W.cutBundle d.1 d.2).algebra) :=
  domainι U.points N ≫ X ◁ testHom f.map

/-- The bundle at a cut in its inverse image on the curve. -/
def toCutBundle (A : GlobalChain.{u, w} X G) (d : GlobalCut A.operation) :
    MapOver (cutι A d) (A.torsor d.1) (A.cutBundle d.1 d.2).torsor :=
  (MapOver.ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)).lift
    (MapOver.idMap (A.torsor d.1) (f := 𝟙 _) rfl) (domainι A.points d.1) (domainι_wholeCurve A d)

/-- It is inverse to the projection. -/
theorem toCutBundle_hom_fst (A : GlobalChain.{u, w} X G) (d : GlobalCut A.operation) :
    (toCutBundle A d).hom ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) = 𝟙 _ :=
  MapOver.lift_hom_fst _ _ _ _

/-- Maps into the bundle at a cut over equal maps are equal if their projections are. -/
theorem cutBundle_hom_ext (A : GlobalChain.{u, w} X G) (d : GlobalCut A.operation)
    {Y : Over (Spec (CommRingCat.of k))} {R : SchemeTorsor G Y}
    {g g' : Y ⟶ X ⊗ (algSpec (CommRingCat.of k)).obj (Opposite.op (A.cutBundle d.1 d.2).algebra)}
    (a : MapOver g R (A.cutBundle d.1 d.2).torsor) (b : MapOver g' R (A.cutBundle d.1 d.2).torsor)
    (hg : g = g') (h : a.hom ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2) =
      b.hom ≫ (A.torsor d.1).pullbackFst (d.1.wholeCurve A.points d.2)) : a.hom = b.hom :=
  hom_eq_of_comp (MapOver.ofPullback (A.torsor d.1) (d.1.wholeCurve A.points d.2)) a b hg h

/-- The bundle of a part at a node, in that of the whole at a cut under it. -/
def sourceMap (f : GlobalChain.Hom W U) (d : GlobalCut W.operation) (N : GlobalNode U.operation)
    (h : d.1 ≤ N.lift f.operation) :
    MapOver (sourceBase f d N) (U.torsor N) (W.cutBundle d.1 d.2).torsor :=
  ((f.torsor N).compOver (W.restrict h) rfl).compOver (toCutBundle W d) (by
    rw [Category.assoc, restrictDomain_domainι, GlobalChain.liftDomain, GlobalNode.domainHom_ι])

/-- Its total map. -/
theorem sourceMap_hom (f : GlobalChain.Hom W U) (d : GlobalCut W.operation)
    (N : GlobalNode U.operation) (h : d.1 ≤ N.lift f.operation) :
    (sourceMap f d N h).hom =
      ((f.torsor N).hom ≫ (W.restrict h).hom) ≫ (toCutBundle W d).hom :=
  rfl

/-- The bundle map of a composite of chains at a node. -/
theorem comp_torsor_hom (e : GlobalChain.Hom W W') (f : GlobalChain.Hom W' U)
    (N : GlobalNode U.operation) :
    ((GlobalChain.Hom.comp e f).torsor N).hom =
      ((f.torsor N).hom ≫ (e.torsor (N.lift f.operation)).hom) ≫
        (W.restrict (GlobalNode.lift_comp e.operation f.operation N).le).hom :=
  rfl

/-- Its projection is the map of the part followed by restriction. -/
theorem sourceMap_hom_fst (f : GlobalChain.Hom W U) (d : GlobalCut W.operation)
    (N : GlobalNode U.operation) (h : d.1 ≤ N.lift f.operation) :
    (sourceMap f d N h).hom ≫ (W.torsor d.1).pullbackFst (d.1.wholeCurve W.points d.2) =
      (f.torsor N).hom ≫ (W.restrict h).hom := by
  rw [sourceMap_hom, Category.assoc, toCutBundle_hom_fst, Category.comp_id]

/-- Source maps along equal morphisms are equal. -/
theorem sourceMap_congr {f f' : GlobalChain.Hom W U} (e : f = f') (d : GlobalCut W.operation)
    (N : GlobalNode U.operation) (h : d.1 ≤ N.lift f.operation)
    (h' : d.1 ≤ N.lift f'.operation) : (sourceMap f d N h).hom = (sourceMap f' d N h').hom := by
  subst e
  rfl

/-- **Source maps followed by maps of bundles at cuts** are those of the composite. -/
theorem sourceMap_cutMap (e : GlobalChain.Hom W W') (f : GlobalChain.Hom W' U)
    (d : GlobalCut W.operation) (d' : GlobalCut W'.operation) (hd : d.1 ≤ d'.1.lift e.operation)
    (N : GlobalNode U.operation) (h : d'.1 ≤ N.lift f.operation)
    (h' : d.1 ≤ N.lift (GlobalChain.Hom.comp e f).operation) :
    (sourceMap f d' N h).hom ≫ (BunPoint.Hom.torsor (GlobalChain.cutMap e hd)).hom =
      (sourceMap (GlobalChain.Hom.comp e f) d N h').hom := by
  rw [← comp_hom]
  refine cutBundle_hom_ext W d _ _ ?_ ?_
  · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (
      (MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (X ◁ ·) (PuncturedDiscData.testHom_comp e.map f.map).symm)))
  · rw [comp_hom, Category.assoc, GlobalChain.cutMap_pullbackFst, ← Category.assoc,
      sourceMap_hom_fst, sourceMap_hom_fst, comp_torsor_hom]
    simp only [Category.assoc]
    rw [← Category.assoc (W'.restrict h).hom, e.naturality h, Category.assoc, W.restrict_trans,
      W.restrict_trans]

/-- The map of bundles at nodes of a morphism, to a node under the lift. -/
def nodeMap (j : GlobalChain.Hom U U') (N : GlobalNode U.operation) (N' : GlobalNode U'.operation)
    (h : N ≤ N'.lift j.operation) :
    MapOver (GlobalChain.liftDomain j.operation j.map j.points_eq N' ≫
      GlobalNode.restrictDomain U.points h) (U'.torsor N') (U.torsor N) :=
  (j.torsor N').compOver (U.restrict h) rfl

/-- **Source maps of a composite** pass through a node of the middle. -/
theorem nodeMap_sourceMap (f : GlobalChain.Hom W U) (j : GlobalChain.Hom U U')
    (d : GlobalCut W.operation) (N : GlobalNode U.operation) (N' : GlobalNode U'.operation)
    (hN : N ≤ N'.lift j.operation) (h : d.1 ≤ N.lift f.operation)
    (h' : d.1 ≤ N'.lift (GlobalChain.Hom.comp f j).operation) :
    (nodeMap j N N' hN).hom ≫ (sourceMap f d N h).hom =
      (sourceMap (GlobalChain.Hom.comp f j) d N' h').hom := by
  rw [nodeMap, compOver_hom, sourceMap_hom, sourceMap_hom, comp_torsor_hom]
  simp only [Category.assoc]
  rw [← Category.assoc (U.restrict hN).hom, f.naturality hN, Category.assoc,
    ← Category.assoc (W.restrict _).hom (W.restrict h).hom, W.restrict_trans,
    ← Category.assoc (W.restrict _).hom (W.restrict h').hom, W.restrict_trans]

end Chains

section Bottom

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V W W' U U' : GlobalChain.{u, w} X G}
  {I : Type u} [Fintype I] (f : GlobalChain.Hom W U) (g : GlobalChain.Hom V U) [IsIso f.map]
  (d : GlobalCut W.operation) (c : GlobalCut V.operation) (N : GlobalNode U.operation)
  (h₁ : c.1 ≤ N.lift g.operation) (h₂ : d.1 ≤ N.lift f.operation)
  (φ : (V.cutBundle c.1 c.2).algebra ⟶ (W.cutBundle d.1 d.2).algebra) (hφ : φ ≫ f.map = g.map)
  (x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X))
  (hN : ∀ i ∈ N.punctured, ∃ j : I, testHom (inv f.map) ≫ U.points i = paramTuple x φ.hom j)

/-- The complement of the graphs in the part of the curve of the node. -/
abbrev bottomDomain : graphsComplement (paramTuple x φ.hom) ⟶ N.domain U.points :=
  offToDomain (A := (W.cutBundle d.1 d.2).algebra) N U.points (inv f.map) φ x hN

/-- It lies over the map to the curve at `d`. -/
theorem bottomDomain_sourceBase :
    bottomDomain f d c N φ x hN ≫ sourceBase f d N = graphsComplementι (paramTuple x φ.hom) := by
  rw [sourceBase, ← Category.assoc, offToDomain_ι, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, IsIso.hom_inv_id]
  exact (congrArg (_ ≫ ·) ((congrArg (X ◁ ·) ((congrArg _ op_id).trans
    ((algSpec _).map_id _))).trans (MonoidalCategory.whiskerLeft_id _ _))).trans
      (Category.comp_id _)

include hφ in
/-- It lies over the map to the curve at `c`. -/
theorem bottomDomain_toBase :
    bottomDomain f d c N φ x hN ≫ sourceBase g c N = offToBase x φ.hom := by
  rw [sourceBase, ← Category.assoc, offToDomain_ι, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← PuncturedDiscData.testHom_comp, offToBase,
    algHomEquivSpec_eq_testHom, show g.map ≫ inv f.map = φ by rw [← hφ]; simp]

/-- **The first modification**: the bundle at `d` as a modification of the bundle at `c`. -/
def bottomModification :
    Modification (W.cutBundle d.1 d.2).algebra x (V.cutBundle c.1 c.2).torsor :=
  ofBundleMaps x φ (sourceMap f d N h₂) (sourceMap g c N h₁) (bottomDomain f d c N φ x hN)
    (bottomDomain_sourceBase f d c N φ x hN) (bottomDomain_toBase f g d c N φ hφ x hN)

variable {f g d c N h₁ h₂ φ hφ x hN} (e : GlobalChain.Hom W W') (j : GlobalChain.Hom U U')
  (f' : GlobalChain.Hom W' U') [IsIso f'.map] {g' : GlobalChain.Hom V U'}
  {d' : GlobalCut W'.operation} {N' : GlobalNode U'.operation}
  {h₁' : c.1 ≤ N'.lift g'.operation} {h₂' : d'.1 ≤ N'.lift f'.operation}
  {φ' : (V.cutBundle c.1 c.2).algebra ⟶ (W'.cutBundle d'.1 d'.2).algebra}
  {hφ' : φ' ≫ f'.map = g'.map}
  {hN' : ∀ i ∈ N'.punctured, ∃ i₀ : I, testHom (inv f'.map) ≫ U'.points i = paramTuple x φ'.hom i₀}

/-- **Compatible maps of chains give inverse images of first modifications**, by the map of
bundles at the cuts. -/
theorem isPush_bottomModification (hd : d.1 ≤ d'.1.lift e.operation)
    (hNN : N ≤ N'.lift j.operation) (hsq : GlobalChain.Hom.comp e f' = GlobalChain.Hom.comp f j)
    (hg : GlobalChain.Hom.comp g j = g') (hm : e.map.hom.comp φ.hom = φ'.hom) :
    Modification.IsPush e.map.hom (bottomModification f g d c N h₁ h₂ φ hφ x hN)
      (bottomModification f' g' d' c N' h₁' h₂' φ' hφ' x hN') := by
  have hf : d.1 ≤ N'.lift (GlobalChain.Hom.comp f j).operation :=
    h₂.trans ((GlobalNode.lift_monotone f.operation hNN).trans
      (GlobalNode.lift_comp f.operation j.operation N').ge)
  have hg₀ : c.1 ≤ N'.lift (GlobalChain.Hom.comp g j).operation := by rw [hg]; exact h₁'
  have he : d.1 ≤ N'.lift (GlobalChain.Hom.comp e f').operation := by rw [hsq]; exact hf
  refine isPush_ofBundleMaps x (GlobalChain.cutMap e hd) (nodeMap j N N' hNN) hm
    (graphsComplement.hom_ext ?_) ?_ ?_
  · simp only [Category.assoc, restrictDomain_domainι, GlobalChain.liftDomain,
      GlobalNode.domainHom_ι]
    rw [offToDomain_ι, ← Category.assoc, offToDomain_ι, ← Category.assoc, complementMap_ι,
      Category.assoc, Category.assoc, algHomEquivSpec_eq_testHom,
      ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      ← PuncturedDiscData.testHom_comp, ← PuncturedDiscData.testHom_comp]
    have hmap : f.map ≫ j.map = e.map ≫ f'.map :=
      (congrArg GlobalChain.Hom.map hsq).symm
    rw [show j.map ≫ inv f'.map = inv f.map ≫ e.map by
      rw [IsIso.eq_inv_comp, ← Category.assoc, hmap]; simp]
    rfl
  · rw [sourceMap_cutMap e f' d d' hd N' h₂' he, sourceMap_congr hsq d N' he hf]
    exact (nodeMap_sourceMap f j d N N' hNN h₂ hf).symm
  · rw [nodeMap_sourceMap g j c N N' hNN h₁ hg₀, sourceMap_congr hg c N' hg₀ h₁']

end Bottom

end LanglandsTheory.Hecke

end
