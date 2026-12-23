import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.IteratedSpans.CompleteCriterion
import Canon.Lemmas.HigherCat.IteratedSpans.Invariance
import Canon.Lemmas.HigherCat.IteratedSpans.InvertibleSpans
import Canon.Lemmas.HigherCat.IteratedSpans.Slice
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Iterated spans are complete

An invertible span of spaces consists of two weak homotopy equivalences, and such a span is
naturally equivalent to the identity span of its tip.

## Main results

* `HigherCat.isWeakEquivalence_toInvSpace_spans`
-/

open CategoryTheory Simplicial Opposite Limits Supplements

namespace HigherCat

noncomputable section

open SpanShape

variable {n : ℕ} {m : SegalGamma} {R : Type} [SmallCategory R] {S : Set R} {i : Fin n}
  {k : Fin n → SimplexCategory}

/-- The legs of the spans in direction `i` of a grid with one step in this direction. -/
abbrev spanLeg (F : (SpanShape m ((sliceFunctor i k).obj ⦋1⦌))ᵒᵖ ⥤ SSet.{0}) (v : Fin 2)
    (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :=
  F.map (homOfLE (le_edge v x)).op

/-- The spans in direction `i` of a grid with one step in this direction have inverses. -/
def HasSpanInverses (F : (SpanShape m ((sliceFunctor i k).obj ⦋1⦌))ᵒᵖ ⥤ SSet.{0}) (u v : Fin 2) :
    Prop :=
  ∀ x K, HasSpanInverse (HomotopyClass.postcomp K (spanLeg F u x))
    (HomotopyClass.postcomp K (spanLeg F v x))

/-- A map in a diagram on a partial order depends only on its ends. -/
theorem isWeakEquivalence_map_congr {P : Type} [PartialOrder P] {F : Pᵒᵖ ⥤ SSet.{0}} {x y x' y' : P}
    (h : y ≤ x) (h' : y' ≤ x') (hx : x = x') (hy : y = y') :
    IsWeakEquivalence (F.map (homOfLE h).op) ↔ IsWeakEquivalence (F.map (homOfLE h').op) := by
  subst hx hy
  rfl

/-- A span with inverses on both sides consists of weak equivalences. -/
theorem isWeakEquivalence_of_hasSpanInverses
    {F : (SpanShape m ((sliceFunctor i k).obj ⦋1⦌))ᵒᵖ ⥤ SSet.{0}} (hF : IsSpanFamily F)
    (h : HasSpanInverses F 0 1) (h' : HasSpanInverses F 1 0)
    (x : SpanShape m ((sliceFunctor i k).obj ⦋1⦌)) :
    IsWeakEquivalence (F.map (homOfLE (le_widen i x)).op) := by
  have := hF.kanComplex
  have key (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) (v : Fin 2) :
      IsWeakEquivalence (spanLeg F v x) := isWeakEquivalence_of_bijective_postcomp fun K => by
    have := (h x K).bijective (h' x K)
    match v with
    | 0 => exact this.1
    | 1 => exact this.2
  obtain ⟨v, x, rfl⟩ | hx := eq_slice_or_eq_widen x
  · exact (isWeakEquivalence_map_congr _ _ (edge_eq v x) rfl).1 (key x v)
  · refine (isWeakEquivalence_map_congr le_rfl _ hx rfl).1 ?_
    have e : F.map (homOfLE (le_refl x)).op = 𝟙 _ := F.map_id _
    exact e ▸ isWeakEquivalence_id _

/-- The triangles that show that spans have inverses. -/
theorem hasSpanInverses_of_triangle {F : (SpanShape m ((sliceFunctor i k).obj ⦋2⦌))ᵒᵖ ⥤ SSet.{0}}
    (hF : IsSpanFamily F) (h : ∀ x, IsWeakEquivalence
      (((slice i k (SimplexCategory.δ 1)).monotone.functor.op ⋙ F).map
        (homOfLE (le_widen i x)).op)) :
    HasSpanInverses ((slice i k (SimplexCategory.δ 2)).monotone.functor.op ⋙ F) 0 1 ∧
      HasSpanInverses ((slice i k (SimplexCategory.δ 0)).monotone.functor.op ⋙ F) 1 0 := by
  have := hF.kanComplex
  have e (v : Fin 2) (f : ⦋1⦌ ⟶ ⦋2⦌) (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :
      slice i k f (slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x) =
        slice i k (SimplexCategory.const ⦋0⦌ ⦋2⦌ (f.toOrderHom v)) x := by
    rw [← slice_comp, SimplexCategory.const_comp]
  -- the ends of the long side
  have h' (v : Fin 2) (f : ⦋1⦌ ⟶ ⦋2⦌) (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌))
      (hv : f.toOrderHom v = (SimplexCategory.δ (1 : Fin 3)).toOrderHom v)
      (hle : slice i k f (slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x) ≤
        slice i k (SimplexCategory.δ 1) (edge i k x)) :
      IsWeakEquivalence (F.map (homOfLE hle).op) :=
    (isWeakEquivalence_map_congr _ _ (congrArg (slice i k (SimplexCategory.δ 1)) (edge_eq v x).symm)
      (by rw [e, e, hv])).1 (h (slice i k (SimplexCategory.const ⦋0⦌ ⦋1⦌ v) x))
  have c (x : SpanShape m ((sliceFunctor i k).obj ⦋0⦌)) :=
    isCut_slice x (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
  have hcomp {x y z : SpanShape m ((sliceFunctor i k).obj ⦋2⦌)} (hy : y ≤ x) (hz : z ≤ y)
      (hw : IsWeakEquivalence (F.map (homOfLE (hz.trans hy)).op)) :
      IsWeakEquivalence (F.map (homOfLE hy).op ≫ F.map (homOfLE hz).op) := by
    rwa [← F.map_comp]
  refine ⟨fun x K => ?_, fun x K => ?_⟩
  · have c₁ := e 1 (SimplexCategory.δ 2) x ▸ c x
    obtain ⟨hy, hz, hwy, hwz⟩ := c₁.le
    exact (hF.isHomotopyPullback c₁ hy hz hwy hwz).hasSpanInverse
      (q := F.map (homOfLE ((slice i k (SimplexCategory.δ 2)).monotone (le_edge 0 x))).op)
      (q' := F.map (homOfLE ((slice i k (SimplexCategory.δ 0)).monotone (le_edge 1 x))).op)
      (hcomp _ _ (h' 0 (SimplexCategory.δ 2) x rfl _))
      (hcomp _ _ (h' 1 (SimplexCategory.δ 0) x rfl _)) K
  · have c₁ := e 0 (SimplexCategory.δ 0) x ▸ c x
    obtain ⟨hy, hz, hwy, hwz⟩ := c₁.le
    exact ((CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
      (hF.isHomotopyPullback c₁ hy hz hwy hwz)).hasSpanInverse
      (q := F.map (homOfLE ((slice i k (SimplexCategory.δ 0)).monotone (le_edge 1 x))).op)
      (q' := F.map (homOfLE ((slice i k (SimplexCategory.δ 2)).monotone (le_edge 0 x))).op)
      (hcomp _ _ (h' 1 (SimplexCategory.δ 0) x rfl _))
      (hcomp _ _ (h' 0 (SimplexCategory.δ 2) x rfl _)) K

/-- A natural weak equivalence preserves and reflects inverses of spans. -/
theorem hasSpanInverses_congr {F G : (SpanShape m ((sliceFunctor i k).obj ⦋1⦌))ᵒᵖ ⥤ SSet.{0}}
    (α : F ⟶ G) (hα : ∀ x, IsWeakEquivalence (α.app x)) (hF : ∀ x, SSet.KanComplex (F.obj x))
    (hG : ∀ x, SSet.KanComplex (G.obj x)) (u v : Fin 2) :
    HasSpanInverses F u v ↔ HasSpanInverses G u v := by
  let e (x K) : HomotopyClass K (F.obj x) ≃ HomotopyClass K (G.obj x) :=
    Equiv.ofBijective _ (SSet.bijective_postcomp_of_isWeakEquivalence (K := K) (hα x))
  have he {x y} (f : x ⟶ y) (K) (z : HomotopyClass K (F.obj x)) :
      HomotopyClass.postcomp K (G.map f) (e x K z) =
        e y K (HomotopyClass.postcomp K (F.map f) z) := by
    have := congrFun (congrArg (HomotopyClass.postcomp K) (α.naturality f)) z
    rw [SSet.postcomp_comp_eq, SSet.postcomp_comp_eq] at this
    exact this.symm
  refine forall_congr' fun x => forall_congr' fun K =>
    ⟨.congr (e _ K) (e _ K) (e _ K) (he _ K) (he _ K), .congr (e _ K).symm (e _ K).symm (e _ K).symm
      (fun z => ?_) fun z => ?_⟩
  · rw [Equiv.eq_symm_apply, ← he, Equiv.apply_symm_apply]
  · rw [Equiv.eq_symm_apply, ← he, Equiv.apply_symm_apply]

variable (m S i k) in
/-- The grids with one step in direction `i` all of whose spans in this direction consist of weak
equivalences. -/
def invertibleGrids :
    ObjectProperty (EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋1⦌))) :=
  fun F => ∀ r x, IsWeakEquivalence
    ((Prod.sectL _ r ⋙ F.diagram).map (homOfLE (le_widen i x)).op)

/-- They are invariant under natural weak equivalences. -/
theorem invertibleGrids_iff
    {F G : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋1⦌))} (f : F ⟶ G) :
    invertibleGrids m S i k F ↔ invertibleGrids m S i k G := by
  refine forall_congr' fun r => forall_congr' fun x => ?_
  have e := (Functor.whiskerLeft (Prod.sectL _ r) f.1).naturality (homOfLE (le_widen i x)).op
  exact ⟨fun h => (f.2 _).of_comp_left (e ▸ h.comp (f.2 _)),
    fun h => (f.2 _).of_comp_right (e ▸ (f.2 _).comp h)⟩

/-- Natural weak equivalences preserve and reflect left inverses. -/
theorem forall_hasSpanInverses_iff
    {F G : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋1⦌))} (f : F ⟶ G) :
    (∀ r, HasSpanInverses (Prod.sectL _ r ⋙ F.diagram) 1 0) ↔
      ∀ r, HasSpanInverses (Prod.sectL _ r ⋙ G.diagram) 1 0 :=
  forall_congr' fun r => hasSpanInverses_congr (Functor.whiskerLeft (Prod.sectL _ r) f.1)
    (fun _ => f.2 _) (F.property.1 r).kanComplex (G.property.1 r).kanComplex 1 0

/-- The longest spans of a grid of invertible spans are the spans of a grid. -/
theorem isSpanDiagram_edge
    {F : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋1⦌))}
    (hF : invertibleGrids m S i k F) : IsSpanDiagram S m ((sliceFunctor i k).obj ⦋0⦌)
      ((edge i k).monotone.functor.op.prod (𝟭 R) ⋙ F.diagram) := by
  have h : IsSpanDiagram S m ((sliceFunctor i k).obj ⦋1⦌)
      ((widen i).monotone.functor.op.prod (𝟭 R) ⋙ F.diagram) :=
    (isSpanDiagram_iff ((shapeHom (s := .id) (le_widen i)).app F.diagram)
      (fun x => hF x.2 x.1.unop) (fun x => (F.property.1 x.2).kanComplex _)
      fun x => (F.property.1 x.2).kanComplex _).2 F.property
  exact ((spanReindex S (𝟙 m) ((sliceFunctor i k).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).obj
    ⟨_, h⟩).property

variable (m S i k) in
/-- The tips of invertible spans. -/
def spanTip : (invertibleGrids m S i k).FullSubcategory ⥤
    EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋0⦌)) :=
  EquivalenceCategory.lift ((invertibleGrids m S i k).ι ⋙ EquivalenceCategory.forget _ ⋙
      (Functor.whiskeringLeft _ _ _).obj ((edge i k).monotone.functor.op.prod (𝟭 R)))
    (fun F => isSpanDiagram_edge F.property) fun f _ => f.hom.2 _

/-- The map of a diagram between equal shapes is a weak equivalence. -/
theorem isWeakEquivalence_map_of_eq {P : Type} [PartialOrder P] {F : Pᵒᵖ ⥤ SSet.{0}} {x y : P}
    (h : y ≤ x) (e : y = x) : IsWeakEquivalence (F.map (homOfLE h).op) := by
  subst e
  have e : F.map (homOfLE h).op = 𝟙 _ := F.map_id _
  exact e ▸ isWeakEquivalence_id _

variable (m S i k) in
/-- The identity spans. -/
def identitySpan : EquivalenceCategory (IsSpanDiagram S m ((sliceFunctor i k).obj ⦋0⦌)) ⥤
    (invertibleGrids m S i k).FullSubcategory :=
  (invertibleGrids m S i k).lift
    (spanReindex S (𝟙 m) ((sliceFunctor i k).map (SimplexCategory.σ 0))) fun F r x =>
    isWeakEquivalence_map_of_eq (F := Prod.sectL _ r ⋙ F.diagram)
      ((slice i k (SimplexCategory.σ 0)).monotone (le_widen i x)) (eq_of_box (fun j hj =>
        (congrArg (fun I => I.map ((sliceFunctor i k).map (SimplexCategory.σ 0) j).toOrderHom)
          (widen_box_of_ne i hj x).symm)) rfl)

/-- The tip of an identity span. -/
def identitySpanTip : identitySpan m S i k ⋙ spanTip m S i k ⟶ 𝟭 _ :=
  EquivalenceCategory.liftHom
    (Functor.whiskerLeft (EquivalenceCategory.forget _) (shapeHom (s := .id)
      (t := (slice i k (SimplexCategory.σ 0)).comp (edge i k)) fun x =>
        (slice_widen_slice _ _ x).ge))
    fun F x => isWeakEquivalence_map_of_eq (F := Prod.sectL _ x.2 ⋙ F.diagram)
      (slice_widen_slice _ _ x.1.unop).ge (slice_widen_slice _ _ _).symm

/-- An invertible span is equivalent to the identity span of its tip. -/
def spanTipIdentity : spanTip m S i k ⋙ identitySpan m S i k ⟶ 𝟭 _ where
  app F := InducedCategory.homMk
    ⟨(shapeHom (s := .id) (t := (edge i k).comp (slice i k (SimplexCategory.σ 0)))
        fun x => (le_widen i x).trans_eq (edge_slice _ x).symm).app F.obj.diagram, fun x =>
      (isWeakEquivalence_map_congr (F := Prod.sectL _ x.2 ⋙ F.obj.diagram) (le_widen i x.1.unop) _
        (edge_slice _ _).symm rfl).1 (F.property x.2 x.1.unop)⟩
  naturality _ _ f := InducedCategory.hom_ext (Subtype.ext (NatTrans.ext (funext fun _ =>
    (f.hom.1.naturality _).symm)))

variable (m S i k) in
/-- Identity spans are all invertible spans. -/
theorem isWeakEquivalence_nerveMap_identitySpan :
    IsWeakEquivalence (nerveMap (identitySpan m S i k)) :=
  FurtherProofs.MultifusionClassification.isWeakEquivalence_nerveMap_of_zigzag _
    (spanTip m S i k) (.of_hom identitySpanTip) (.of_hom spanTipIdentity)

/-- A property of objects that arrows preserve and reflect is constant on the path components of the
nerve. -/
theorem nerve_congr_of_π₀_mk_eq {C : Type 1} [Category.{0} C] {p : C → Prop}
    (hp : ∀ {a b : C}, (a ⟶ b) → (p a ↔ p b)) {x y : (nerve C : SSet.{1}) _⦋0⦌}
    (h : SSet.π₀.mk x = SSet.π₀.mk y) : p (nerveEquiv x) ↔ p (nerveEquiv y) := by
  rw [SSet.π₀.mk_eq_mk_iff] at h
  induction h with
  | rel a b hab => exact hp (nerve.homEquiv hab.some)
  | refl a => exact Iff.rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

variable (m S i k) in
/-- The slice of iterated spans, as nerves of categories of natural weak equivalences. -/
def spanNerveSlice : SimplicialObject SSet.{1} :=
  (sliceFunctor i k).op ⋙ (Functor.curry.obj (spanNerve n S)).obj m

variable (m S i k) in
/-- The levelwise replacement by Kan complexes. -/
def spanNerveSliceUnit : spanNerveSlice m S i k ⟶ ((spans n S).obj m).slice i k where
  app a := kanReplacementUnit.app ((spanNerveSlice m S i k).obj a)
  naturality _ _ f := kanReplacementUnit.naturality ((spanNerveSlice m S i k).map f)

/-- The full simplicial subset of a nerve on a property that arrows preserve and reflect is a union
of components. -/
theorem isComponentUnion_nerveVertices {C : Type 1} [Category.{0} C] {P : ObjectProperty C}
    (hP : ∀ {a b : C}, (a ⟶ b) → (P a ↔ P b)) :
    StableMappingClass.PositiveBoundary.IsComponentUnion
      (InfinityCat.fullSubcomplex (nerve C) (InfinityCat.nerveVertices P)) := by
  intro L v σ hσ w
  obtain ⟨j, hj⟩ := SimplexCategory.exists_eq_const_of_zero v.unop
  obtain ⟨l, rfl⟩ := SimplexCategory.exists_eq_const_of_zero w
  obtain rfl : v = (SimplexCategory.const ⦋0⦌ L.unop j).op := Quiver.Hom.unop_inj hj
  exact (nerve_congr_of_π₀_mk_eq hP (π₀_mk_vertex_eq σ j l)).1
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 hσ)

variable (S) in
/-- **Iterated spans are complete.** -/
theorem isWeakEquivalence_toInvSpace_spans (m : SegalGamma) (i : Fin n)
    (k : Fin n → SimplexCategory) :
    IsWeakEquivalence (toInvSpace (((spans n S).obj m).slice i k)) := by
  refine isWeakEquivalence_toInvSpace_of_isComponentUnion (η := spanNerveSliceUnit m S i k)
    (fun a => isWeakEquivalence_kanReplacementUnit_app _)
    (fun a => kanComplex_kanReplacement_obj _)
    (isComponentUnion_nerveVertices (P := invertibleGrids m S i k) invertibleGrids_iff)
    (fun t t' ht ht' htt' => ?_)
    (nerveMap (identitySpan m S i k) ≫ InfinityCat.nerveToFull _) rfl
    ((isWeakEquivalence_nerveMap_identitySpan m S i k).comp ?_)
  · let T := nerveEquiv t
    let T' := nerveEquiv t'
    have h (r : R) := (hasSpanInverses_of_triangle (T.property.1 r)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ht r)).1
    have h' (r : R) := (hasSpanInverses_of_triangle (T'.property.1 r)
      ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 ht' r)).2
    have e := nerve_congr_of_π₀_mk_eq forall_hasSpanInverses_iff htt'
    refine (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 fun r =>
      isWeakEquivalence_of_hasSpanInverses ?_ (h r) (e.2 h' r)
    exact (T.property.1 r).comp _ _
  · exact @isWeakEquivalence_of_isIso _ _ _ ⟨InfinityCat.fullToNerve _,
      InfinityCat.nerveToFull_fullToNerve _, InfinityCat.fullToNerve_nerveToFull _⟩

end

end HigherCat
