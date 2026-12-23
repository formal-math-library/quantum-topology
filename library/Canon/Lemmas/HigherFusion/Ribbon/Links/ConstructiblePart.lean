import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.PartHomotopy
import Canon.Lemmas.HigherFusion.Ribbon.Links.ChainBundles
import Canon.Lemmas.HigherFusion.Ribbon.Links.Isomorphisms
import Canon.Lemmas.HigherFusion.Ribbon.Links.Slides
import Canon.Lemmas.HigherFusion.Ribbon.Strata.FirstFibres
import Canon.Lemmas.HigherFusion.Ribbon.Strata.Strict

/-!
# The bundles whose link maps are fibre bundles over the walls

The solidly framed bundles over the simplex whose link maps are fibre bundles over the walls are a
part of the simplicial space of all solidly framed bundles.  On the stratified spaces of the cells
it is weakly equivalent to the whole space in every degree.  For a fixed number of isomorphisms the
bundles deform into it: the isomorphisms slide to those of the fibres, the link maps slide to their
values at the vertices, and then the slabs around the walls collapse.

## Main definitions

* `HigherFusion.Region.cleanBundles V`: this part.

## Main results

* `HigherFusion.Region.isWeakEquivalence_cleanBundlesι`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherBord CobordismProgram.Bisimplicial

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (simplex)

variable {O : SSet.{0}} {V : O ⟶ regions} {a n : ℕ} {N A L L' : SimplexCategoryᵒᵖ}

namespace LabelledChain

/-- The copies of a bundle with the fibres of the first one that the isomorphisms of the fibres
give. -/
def copies (c : LabelledChain V a n L) (b : SimplexBundle (simplex L.unop.len) n)
    (h : b.fibre = (c.chain.bundle 0).fibre) : LabelledChain V a n L where
  label := c.label
  chain := c.chain.copies b h
  fibre := c.fibre

/-- Copies of equal bundles are equal. -/
theorem copies_congr {c c' : LabelledChain V a n L} (hc : c = c')
    {b b' : SimplexBundle (simplex L.unop.len) n} (hb : b = b')
    (h : b.fibre = (c.chain.bundle 0).fibre) : c.copies b h = c'.copies b' (hc ▸ hb ▸ h) := by
  subst hc hb
  rfl

end LabelledChain

/-- A bundle for every simplex of `Y`, natural in the parameters, with the fibres of the first
bundle of the chain of isomorphisms that `p` gives. -/
structure FirstBundle {Y : SSet.{0}} (p : Y ⟶ ((bundles V).obj N).obj A) where
  /-- The bundle. -/
  obj : ∀ {L}, Y.obj L → SimplexBundle (simplex L.unop.len) N.unop.len
  fibre : ∀ {L} (y : Y.obj L), (obj y).fibre =
    ((LabelledChain.chain (p.app L y)).bundle 0).fibre
  pull : ∀ {L L'} (α : L ⟶ L') (y : Y.obj L), obj (Y.map α y) =
    (obj y).pull (simplexMap α.unop.toOrderHom) (isSmooth_simplexMap _)

/-- The chains of copies. -/
def FirstBundle.copies {Y : SSet.{0}} {p : Y ⟶ ((bundles V).obj N).obj A} (F : FirstBundle p) :
    Y ⟶ ((bundles V).obj N).obj A where
  app L := TypeCat.ofHom fun y => LabelledChain.copies (p.app L y) (F.obj y) (F.fibre y)
  naturality L L' α := by
    ext y : 3
    exact LabelledChain.copies_congr (ConcreteCategory.congr_hom (p.naturality α) y) (F.pull α y) _

variable (V N A) in
/-- The isomorphisms of bundles whose link maps are fibre bundles over the walls. -/
def cleanPart : (((bundles V).obj N).obj A).Subcomplex where
  obj _ := {c | ∀ d, ((LabelledChain.chain c).bundle d).IsConstructible}
  map _ _ hc d := (hc d).pull _ (isSmooth_simplexMap _)

namespace LabelledChain

/-- The slide of a chain by the clock, to one of copies of a bundle. -/
def straighten (c : LabelledChain V a n L) (β : (Δ[1] : SSet.{0}).obj L) :
    LabelledChain V a n L where
  label := c.label
  chain := c.chain.straighten (κ := clock β) (contDiff_clock β) (clock_nonneg β) (clock_le_one β)
  fibre := c.fibre

/-- The slide is natural in the parameters. -/
theorem straighten_restrict (c : LabelledChain V a n L) (β : (Δ[1] : SSet.{0}).obj L) (α : L ⟶ L') :
    (c.restrict α).straighten ((Δ[1] : SSet.{0}).map α β) = (c.straighten β).restrict α := by
  refine LabelledChain.ext rfl (Eq.trans ?_ (c.chain.straighten_pull _ _ _ _).symm)
  have key {κ κ' : (simplex L'.unop.len).Point → ℝ} (h : κ = κ') {h₁ h₂ h₃ h₁' h₂' h₃'} :
      (c.restrict α).chain.straighten (κ := κ) h₁ h₂ h₃ =
        (c.restrict α).chain.straighten (κ := κ') h₁' h₂' h₃' := by
    subst h
    rfl
  exact key (funext fun s => clock_map α.unop.toOrderHom β s)

variable (c : LabelledChain cellRegions a n L)

/-- The fibres are the stratified spaces of cells. -/
theorem exists_cell (d : Fin (a + 1)) (j : Fin (n + 1)) :
    ∃ J : SimplexCell L.unop.len, (c.chain.bundle d).fibre j = J.cell.region :=
  ⟨c.label d j, c.fibre d j⟩

/-- The first bundle, carried back to its own fibres, is constructible if it was so. -/
theorem isConstructible_toFirst (hc : (c.chain.bundle 0).IsConstructible) :
    (c.chain.toFirst.bundle 0).IsConstructible :=
  SimplexBundle.Conjugation.isConstructible _ hc (c.exists_cell 0) (c.exists_cell 0)

/-- Copies of constructible bundles are constructible. -/
theorem isConstructible_copies {b : SimplexBundle (simplex L.unop.len) n}
    (h : b.fibre = (c.chain.bundle 0).fibre) (hb : b.IsConstructible) (d : Fin (a + 1)) :
    ((c.copies b h).chain.bundle d).IsConstructible :=
  SimplexBundle.Conjugation.isConstructible _ hb (h ▸ c.exists_cell 0) (c.exists_cell d)

/-- The slide keeps constructible bundles. -/
theorem isConstructible_straighten (hc : (c.chain.bundle 0).IsConstructible)
    (β : (Δ[1] : SSet.{0}).obj L) (d : Fin (a + 1)) :
    ((c.straighten β).chain.bundle d).IsConstructible :=
  SimplexBundle.Conjugation.isConstructible _
    (SimplexBundle.Conjugation.isConstructible _ (c.isConstructible_toFirst hc) (c.exists_cell 0)
      (c.exists_cell 0)) (c.exists_cell 0) (c.exists_cell d)

end LabelledChain

namespace FirstBundle

/-- The first bundle after an operation. -/
def ofOperation (T : Operation N.unop.len) : FirstBundle (𝟙 (((bundles V).obj N).obj A)) where
  obj c := T.obj ((LabelledChain.chain c).toFirst.bundle 0)
  fibre _ := T.fibre _
  pull _ c := (T.pull ((LabelledChain.chain c).toFirst.bundle 0) _ (isSmooth_simplexMap _)).symm

/-- The first bundle on the way from one operation to another. -/
def ofSlide {S T : Operation N.unop.len} (H : OperationSlide S T) :
    FirstBundle (fst (((bundles V).obj N).obj A) Δ[1]) where
  obj z := H.obj (Operation.clockProgress z.2) ((LabelledChain.chain z.1).toFirst.bundle 0)
  fibre _ := H.fibre _ _
  pull α z := (congrArg (H.obj · _) (Operation.clockProgress_map α z.2)).trans
    (H.pull _ ((LabelledChain.chain z.1).toFirst.bundle 0) _ (isSmooth_simplexMap _)).symm

/-- The first bundle, straightened, on the way to one whose link maps are fibre bundles over the
walls. -/
def ofChains : FirstBundle (fst (((bundles cellRegions).obj N).obj A) Δ[1]) where
  obj z := chainBundle (chainMap (slidesAfter z.2) (bundleArrows (LabelledChain.label z.1 0)
    ((LabelledChain.chain z.1).toFirst.bundle 0) (LabelledChain.fibre z.1 0)))
  fibre z := funext fun j => (LabelledChain.fibre z.1 0 j).symm
  pull {L L'} α z := by
    let x := bundleArrows (LabelledChain.label z.1 0)
      ((LabelledChain.chain z.1).toFirst.bundle 0) (LabelledChain.fibre z.1 0)
    have h₁ := bundleArrows_restrict (LabelledChain.label z.1 0)
      ((LabelledChain.chain z.1).toFirst.bundle 0) (LabelledChain.fibre z.1 0) α.unop.toOrderHom
    have h {J K : RegionCell Cell.region L.unop.len} (f : J ⟶ K) :
        (RegionCell.restrict (V := Cell.region) (fun _ _ _ => rfl) α.unop.toOrderHom).map
            (slideArrow J z.2 ≫ f) = slideArrow _ ((Δ[1] : SSet.{0}).map α z.2) ≫
          (RegionCell.restrict (V := Cell.region) (fun _ _ _ => rfl) α.unop.toOrderHom).map f := by
      rw [Functor.map_comp, restrict_slideArrow]
      rfl
    have h₂ := chainMap_natural (F := slidesAfter z.2)
      (F' := slidesAfter ((Δ[1] : SSet.{0}).map α z.2))
      (A := RegionCell.restrict (V := Cell.region) (fun _ _ _ => rfl) α.unop.toOrderHom)
      (B := RegionCell.restrict (V := Cell.region) (fun _ _ _ => rfl) α.unop.toOrderHom)
      (Prefunctor.ext (fun _ => rfl) fun J K f => h f) x
    exact congrArg chainBundle ((congrArg (chainMap _) h₁).trans h₂)

end FirstBundle

variable (N A)

/-- The chains of copies of the first bundle after an operation. -/
def Operation.Constructible.partMap (T : Operation.Constructible N.unop.len) :
    PartMap (cleanPart cellRegions N A) :=
  ⟨(FirstBundle.ofOperation T.1).copies, fun _ c hc d =>
    LabelledChain.isConstructible_copies c _
      (T.2 _ (LabelledChain.isConstructible_toFirst c (hc 0))) d⟩

variable {N} in
/-- Homotopies of operations through constructible bundles act on chains. -/
theorem Operation.IsConstructiblyHomotopic.isPartHomotopic
    {S T : Operation.Constructible N.unop.len} (h : Operation.IsConstructiblyHomotopic S T) :
    IsPartHomotopic (S.partMap N A) (T.partMap N A) := by
  induction h with
  | rel S T h =>
    obtain ⟨H, hH⟩ := h
    refine .rel _ _ ⟨(FirstBundle.ofSlide H).copies, ?_, ?_, fun _ z hz d =>
      LabelledChain.isConstructible_copies z.1 _ (hH _ _
        (LabelledChain.isConstructible_toFirst z.1 (hz 0))) d⟩
    · ext L c : 5
      exact LabelledChain.copies_congr rfl (H.zero _ _ fun s => clock_const_zero s) _
    · ext L c : 5
      exact LabelledChain.copies_congr rfl (H.one _ _ fun s => clock_const_one s) _
  | refl S => exact .refl _
  | symm S T _ h => exact h.symm
  | trans S T U _ _ h h' => exact h.trans _ _ _ h'

/-- At the start of the way to link maps that are fibre bundles over the walls the first bundle is
straightened. -/
theorem FirstBundle.ofChains_zero {L : SimplexCategoryᵒᵖ}
    (c : (((bundles cellRegions).obj N).obj A).obj L) :
    (ofChains (N := N) (A := A)).obj (c, SSet.stdSimplex.const 1 0 L) =
      (Operation.straighten _).obj ((LabelledChain.chain c).toFirst.bundle 0) := by
  refine Eq.trans (congrArg chainBundle ?_) (chainBundle_bundleArrows (LabelledChain.label c 0)
    ((LabelledChain.chain c).toFirst.bundle 0) (LabelledChain.fibre c 0))
  have h : slidesAfter (SSet.stdSimplex.const 1 0 L) = 𝟭q (RegionCell Cell.region L.unop.len) :=
    Prefunctor.ext (fun _ => rfl) fun J _ f =>
      (congrArg (· ≫ f) (slideArrow_zero J)).trans (Category.id_comp f)
  exact (congrArg (chainMap · _) h).trans (chainMap_toPrefunctor (𝟭 _) _)

/-- For every number of isomorphisms the part of the bundles whose link maps are fibre bundles over
the walls is weakly equivalent to the whole. -/
theorem isWeakEquivalence_cleanPart_ι :
    IsWeakEquivalence (cleanPart cellRegions N A).ι := by
  let f : PartMap (cleanPart cellRegions N A) := ⟨SSet.ι₁ ≫ FirstBundle.ofChains.copies,
    fun L c _ d => LabelledChain.isConstructible_copies c _
      (isConstructible_chainBundle_slides_one _) d⟩
  refine isWeakEquivalence_ι_of_isPartHomotopic (f := f)
    (.trans _ ((Operation.Constructible.id _).partMap N A) _ (.rel _ _ ?_) (.trans _ _ _
      ((Operation.isConstructiblyHomotopic_straighten _).isPartHomotopic A) (.rel _ _ ?_)))
        fun L c d => LabelledChain.isConstructible_copies c _
          (isConstructible_chainBundle_slides_one _) d
  · refine ⟨{ app L := TypeCat.ofHom fun z => LabelledChain.straighten z.1 z.2
              naturality L L' α := ?_ }, ?_, ?_, fun _ z hz d =>
                LabelledChain.isConstructible_straighten z.1 (hz 0) z.2 d⟩
    · ext z : 3
      exact LabelledChain.straighten_restrict z.1 z.2 α
    · ext L c : 5
      exact LabelledChain.ext rfl (BundleChain.straighten_zero _ _ _ _ fun s => clock_const_zero s)
    · ext L c : 5
      exact LabelledChain.ext rfl (BundleChain.straighten_one _ _ _ _ fun s => clock_const_one s)
  · refine ⟨FirstBundle.ofChains.copies, ?_, rfl, fun L z hz d =>
      LabelledChain.isConstructible_copies z.1 _ ?_ d⟩
    · ext L c : 5
      exact LabelledChain.copies_congr rfl (FirstBundle.ofChains_zero N A c) _
    · refine isConstructible_chainBundle_slides _ ?_ z.2
      exact (congrArg SimplexBundle.IsConstructible (chainBundle_bundleArrows
        (LabelledChain.label z.1 0) ((LabelledChain.chain z.1).toFirst.bundle 0)
          (LabelledChain.fibre z.1 0))).mpr
          (Operation.isConstructible_straighten (LabelledChain.isConstructible_toFirst z.1 (hz 0)))

variable (V)

/-- The part of the nerves of the groupoids of bundles that consists of the bundles whose link maps
are fibre bundles over the walls. -/
def cleanBundles : SimplexCategoryᵒᵖ ⥤ SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj N :=
    { obj := fun A => cleanPart V N A
      map := fun β =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨LabelledChain.select β.unop.toOrderHom c.1, fun _ => c.2 _⟩
          naturality := fun _ _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map θ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun c =>
            ⟨LabelledChain.reindex θ.unop.toOrderHom c.1, fun d => (c.2 d).reindex _⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  map_id N := by
    ext A L c : 5
    exact Subtype.ext (LabelledChain.reindex_id c.1)
  map_comp θ φ := by
    ext A L c : 5
    exact Subtype.ext (LabelledChain.reindex_comp θ.unop.toOrderHom φ.unop.toOrderHom c.1)

/-- The inclusion in all bundles. -/
def cleanBundlesι : cleanBundles V ⟶ bundles V where
  app _ :=
    { app := fun _ => (cleanPart V _ _).ι
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

/-- **The solidly framed bundles over the simplex whose link maps are fibre bundles over the walls
are all of them, up to weak equivalence**, if the fibres are the stratified spaces of the cells. -/
theorem isWeakEquivalence_cleanBundlesι (N : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence ((Functor.whiskerRight (cleanBundlesι cellRegions) diag).app N) :=
  isWeakEquivalence_diag_map _ fun A => isWeakEquivalence_cleanPart_ι N A

end HigherFusion.Region

end
