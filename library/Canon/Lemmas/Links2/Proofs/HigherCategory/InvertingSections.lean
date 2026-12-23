import Canon.Bridge.Proofs.HigherCat.PointedMorita.Ambient.InvertingSections
import Canon.Lemmas.Links2.Proofs.HigherCategory.PushSections
import Canon.Lemmas.Links2.Proofs.HigherCategory.RelativeFunctors
import Canon.Published2.InfinityCat.MarkedMaps

/-!
# Sections of relative nerves that invert a set of edges

The proofs use the sections over `p : X ⟶ nerve I` of the relative nerve of a diagram `F` of
quasicategories that send the edges of a set `E` to equivalences. They are the maps of marked
simplicial sets over the nerve of `I` from `X`, where the edges of `E` are marked, to the official
relative nerve, where the coCartesian edges are marked.

## Main definitions and results

* `Published2.Links.HigherCategory.invertsOn_iff`: the sections that invert `E`.
* `Published2.Links.HigherCategory.invertingPartIso`: the simplicial sets of them agree.
* `Published2.Links.HigherCategory.invertingMap_comp_invertingPartIso`: the maps that a map of
  diagrams induces agree.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet Simplicial
  Opposite InfinityCat
open Canon (NerveSection)

noncomputable section

namespace Published2.Links.HigherCategory

variable {I : Type} [SmallCategory I] {X : SSet.{0}} {p : X ⟶ nerve I} {F G : I ⥤ SSet.{u}}

variable (p) in
/-- The map to the nerve in the larger universe. -/
abbrev baseMap : SSet.uliftFunctor.{u, 0}.obj X ⟶ nerve (AsSmall.{u} I) :=
  SSet.uliftFunctor.map p ≫ (smallNerveIso I).hom

/-- The maps that the sections of the proofs give lie over the map to the nerve. -/
theorem toMaps_ι_map : (toMaps p F ≫ Subcomplex.ι _) ≫ (ihom _).map (Export.relativeNerve.proj _) =
    stdSimplex.isTerminalObj₀.from _ ≫
      SSet.const (X := Δ[0]) (SSet.yonedaEquiv (curry (fst _ Δ[0] ≫ baseMap p))) :=
  SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun t => by
    have h := ((toMaps p F).app m t).2
    exact h

variable (p F) in
/-- The simplicial set of sections, as the official one of maps over the nerve. -/
def relativeSections : NerveSection.sectionSpace p F ⟶
    relativeFunctorSpace (baseMap p) (Export.relativeNerve.proj (smallDiagram F)) :=
  pullback.lift (toMaps p F ≫ Subcomplex.ι _) (stdSimplex.isTerminalObj₀.from _) toMaps_ι_map

/-- The map that a simplex of sections gives is that of its family. -/
theorem family_relativeSections {n : SimplexCategoryᵒᵖ}
    (t : (NerveSection.sectionSpace p F).obj n) :
    family ((relativeSections p F).app n t) = familyMap t := by
  obtain ⟨⟨k⟩⟩ := n
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _
    (toMaps_ι_map (p := p) (F := F))) (op ⦋k⦌)) t
  have h' : (toMaps p F ≫ Subcomplex.ι _).app (op ⦋k⦌) t =
    SSet.yonedaEquiv (n := ⦋k⦌) (curry (familyMap t)) := rfl
  rw [h'] at h
  refine (congrArg (fun s => uncurry ((SSet.yonedaEquiv (n := ⦋k⦌)).symm s)) h).trans ?_
  rw [Equiv.symm_apply_apply, uncurry_curry]

variable (E : Set (X _⦋1⦌))

/-- The edges of `E` in the larger universe. -/
abbrev IsMarked (e : (SSet.uliftFunctor.{u, 0}.obj X) _⦋1⦌) : Prop := e.down ∈ E

variable (p F) in
/-- The official simplicial set of the maps over the nerve of `I` that send the edges of `E` to
coCartesian edges of the relative nerve. -/
abbrev markedSections :
    (relativeFunctorSpace (baseMap p) (Export.relativeNerve.proj (smallDiagram F))).Subcomplex :=
  edgePreservingFunctors _ _ (IsMarked E) (IsCoCartesianEdge (Export.relativeNerve.proj _))

/-- The map that a vertex of the simplicial set of sections gives is the map of its section. -/
theorem toHom_relativeSections (v : (NerveSection.sectionSpace p F) _⦋0⦌) :
    relativeFunctorSpace.toHom ((relativeSections p F).app _ v) =
      sectionMap (v.atParam (stdSimplex.obj₀Equiv.symm 0)) := by
  refine Eq.trans ?_ (uliftMap_sectionMap v (lift (𝟙 X) (SSet.const _)))
  refine (congrArg (lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (family_relativeSections v)).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine congrArg (· ≫ sectionMap v)
    (SSet.hom_ext fun m => ConcreteCategory.hom_ext _ _ fun x => ?_)
  exact congrArg ULift.up (Prod.ext rfl
    (stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))

variable {E} in
/-- The edges of the official relative nerve to which a section sends the edges of `E`. -/
theorem invertsOn_iff_isCoCartesianEdge (hF : ∀ i, Quasicategory (F.obj i)) (s : NerveSection p F) :
    NerveSection.InvertsOn E s ↔ ∀ e : (SSet.uliftFunctor.{u, 0}.obj X) _⦋1⦌, e.down ∈ E →
      IsCoCartesianEdge (Export.relativeNerve.proj _) ((sectionMap s).app _ e) :=
  ⟨fun hs e he => (isCoCartesianEdge_sectionMap_iff hF s e.down).2 (hs _ he),
    fun hs e he => (isCoCartesianEdge_sectionMap_iff hF s e).1 (hs ⟨e⟩ he)⟩

variable {E} in
/-- **A section inverts the edges of `E`** exactly when it is a map over the nerve of `I` of marked
simplicial sets, if the edges of `E` and the coCartesian edges of the relative nerve are marked. -/
theorem invertsOn_iff (hF : ∀ i, Quasicategory (F.obj i)) (s : NerveSection p F)
    {v : (relativeFunctorSpace (baseMap p) (Export.relativeNerve.proj (smallDiagram F))) _⦋0⦌}
    (hv : relativeFunctorSpace.toHom v = sectionMap s) :
    NerveSection.InvertsOn E s ↔ v ∈ (markedSections p F E).obj (op ⦋0⦌) := by
  refine Iff.trans ?_ (ArrowVertex.mem_largestWith_zero_iff (k := 0)).symm
  have h (g : ⦋0⦌ ⟶ ⦋0⦌) : (relativeFunctorSpace (baseMap p) (Export.relativeNerve.proj
      (smallDiagram F))).map g.op v = v := by
    rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
  simp only [h, hv, forall_const]
  exact invertsOn_iff_isCoCartesianEdge hF s

/-- The simplices of sections that invert the edges of `E`. -/
theorem relativeSections_mem_iff (hF : ∀ i, Quasicategory (F.obj i)) {n : SimplexCategoryᵒᵖ}
    (t : (NerveSection.sectionSpace p F).obj n) :
    (relativeSections p F).app n t ∈ (markedSections p F E).obj n ↔
      t ∈ (NerveSection.invertingPart p F E).obj n := by
  refine (ArrowVertex.mem_largestWith_zero_iff (k := n.unop.len)).trans ?_
  have key (g : ⦋0⦌ ⟶ n.unop) : relativeFunctorSpace.toHom ((relativeFunctorSpace _ _).map g.op
      ((relativeSections p F).app n t)) = sectionMap (((NerveSection.sectionSpace p F).map g.op
        t).atParam (stdSimplex.obj₀Equiv.symm 0)) :=
    (congrArg _ (NatTrans.naturality_apply _ _ _).symm).trans (toHom_relativeSections _)
  simp only [key, ← invertsOn_iff_isCoCartesianEdge hF]
  refine ⟨fun h i => h (SimplexCategory.const ⦋0⦌ n.unop i), fun h g => ?_⟩
  rw [SimplexCategory.eq_const_of_zero g]
  exact h _

/-- A simplex of sections is determined by the official simplex. -/
theorem relativeSections_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((relativeSections p F).app n) := fun t t' h => by
  have h' := congrArg family h
  rw [family_relativeSections, family_relativeSections] at h'
  exact sectionMap_injective ((cancel_epi _).1 h')

/-- Every official simplex is that of a simplex of sections. -/
theorem relativeSections_surjective (n : SimplexCategoryᵒᵖ) :
    Function.Surjective ((relativeSections p F).app n) := fun x => by
  obtain ⟨t, ht⟩ := exists_sectionMap_eq (p := fst X (stdSimplex.obj n.unop) ≫ p) (F := F)
    ((uliftProdIso X n.unop).inv ≫ family x) (by rw [Category.assoc, family_comp]; rfl)
  exact ⟨t, family_injective
    ((family_relativeSections t).trans ((Iso.inv_comp_eq _).1 ht.symm).symm)⟩

/-- **The simplicial sets of sections that invert `E` agree.** For a diagram of quasicategories the
simplicial set `Canon.NerveSection.invertingPart p F E` is isomorphic to the official one of the
maps over the nerve that send the edges of `E` to coCartesian edges of the relative nerve. -/
def invertingPartIso (hF : ∀ i, Quasicategory (F.obj i)) :
    (NerveSection.invertingPart p F E : SSet.{u}) ≅ (markedSections p F E : SSet.{u}) :=
  NatIso.ofComponents (fun n => Equiv.toIso (Equiv.ofBijective
    (fun t => ⟨(relativeSections p F).app n t.1, (relativeSections_mem_iff E hF t.1).2 t.2⟩)
    ⟨fun _ _ h => Subtype.ext (relativeSections_injective n (congrArg Subtype.val h)), fun x => by
      obtain ⟨t, ht⟩ := relativeSections_surjective n x.1
      exact ⟨⟨t, (relativeSections_mem_iff E hF t).1 (ht ▸ x.2)⟩, Subtype.ext ht⟩⟩))
    fun {n m} φ => ConcreteCategory.hom_ext _ _ fun t =>
      Subtype.ext (NatTrans.naturality_apply (relativeSections p F) φ t.1)

/-- A map of diagrams of quasicategories keeps the coCartesian edges of their relative nerves. -/
theorem isCoCartesianEdge_nerveMap (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (φ : F ⟶ G)
    {e : (Export.relativeNerve (smallDiagram F)) _⦋1⦌}
    (he : IsCoCartesianEdge (Export.relativeNerve.proj _) e) :
    IsCoCartesianEdge (Export.relativeNerve.proj _) ((nerveMap φ).app _ e) := by
  refine Monadicity.isCoCartesianEdge_proj (fun i => hG _) _ ?_
  obtain ⟨h⟩ := Monadicity.isInvertibleEdge_lastValue (fun i => hF _) he rfl
  refine JoyalHorn.nonempty_invStruct_of_edge_eq (e := (Edge.mk' _).map (φ.app _)) ?_
    ⟨h.map (φ.app _)⟩
  refine (congrArg ((φ.app _).app _) (Monadicity.lastValue_rfl (F := smallDiagram F) e)).trans ?_
  exact (Monadicity.lastValue_rfl (F := smallDiagram G) ((nerveMap φ).app _ e)).symm

/-- Composition with a map `g` over the base composes the family of maps with `g`. -/
theorem family_markedPostcomp {A C D S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} {r : D ⟶ S}
    (IA : A _⦋1⦌ → Prop) {IC : C _⦋1⦌ → Prop} {ID : D _⦋1⦌ → Prop} (g : C ⟶ D) (hg : g ≫ r = q)
    (hm : ∀ e, IC e → ID (g.app _ e)) {n : SimplexCategoryᵒᵖ}
    (x : (edgePreservingFunctors f q IA IC : SSet.{u}).obj n) :
    family ((markedPostcomp (f := f) IA g hg hm).app n x).1 = family x.1 ≫ g := by
  have h : (pullback.fst ((ihom A).map r) _).app n
      ((markedPostcomp (f := f) IA g hg hm).app n x).1 =
        ((ihom A).map g).app n ((pullback.fst ((ihom A).map q) _).app n x.1) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (pullback.fst ((ihom A).map q) _ ≫ (ihom A).map g) _ _) n) x.1
  rw [family, h]
  refine (congrArg uncurry (SSet.yonedaEquiv_symm_comp _ _).symm).trans ?_
  rw [uncurry_natural_right, family]

/-- **The maps that a map of diagrams induces agree.** -/
theorem invertingMap_comp_invertingPartIso (hF : ∀ i, Quasicategory (F.obj i))
    (hG : ∀ i, Quasicategory (G.obj i)) (φ : F ⟶ G) :
    NerveSection.invertingMap (p := p) E φ ≫ (invertingPartIso E hG).hom =
      (invertingPartIso E hF).hom ≫ markedPostcomp (IsMarked E) (nerveMap φ) rfl
        fun _ => isCoCartesianEdge_nerveMap hF hG φ := by
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
    Subtype.ext (family_injective ?_)
  refine (family_relativeSections _).trans ((familyMap_push t.1 φ).trans ?_)
  refine Eq.trans ?_ (family_markedPostcomp (IsMarked E) (nerveMap φ) rfl
    (fun _ => isCoCartesianEdge_nerveMap hF hG φ) _).symm
  exact congrArg (· ≫ nerveMap φ) (family_relativeSections _).symm

end Published2.Links.HigherCategory
