/-
The category of framed tangles between all framed point sets of the open square.
-/
import Canon.Lemmas.DefectTQFT.PointCategory
import Canon.Lemmas.RibbonGraph.DeformationTangle
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.OfClass
import Canon.Lemmas.RibbonGraph.TangleBridge.Tensor
import Canon.Tangle.FramedRibbon

/-!
# Framed tangles between framed point sets

A framed point set is a finite set of points of the open square, each with a framing vector and a
direction; the points may lie anywhere.  A framed tangle from one framed point set to another is a
ribbon diagram without coupons in the cube, up to isotopy.  A ribbon diagram is read as a framed
tangle with every ribbon run against its direction, as in `RibbonGraphB.Diagram.IsTangle`, so the
direction `false` is the sign `+` of a strand that goes upwards.

Diagrams between point sets on the centre line with the standard framing draw the classes of framed
tangles between sign words, and isomorphic diagrams, stacks and juxtapositions draw equal classes,
composites and tensor products.

## Main definitions

* `FurtherTheory.HomflySkein.PointTangles`: the category of all framed point sets.
* `FurtherTheory.HomflySkein.IsDrawing`: a diagram draws a class of framed tangles.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TangleB

noncomputable section

namespace FurtherTheory.HomflySkein

/-- The one colour of the strands of framed tangles. -/
abbrev Strand : Type := Discrete PUnit.{1}

attribute [local instance] DefectTQFT.PointCategory.rightRigid

/-- The framed tangles from one framed point set to another, up to isotopy: the classes of the
ribbon diagrams without coupons. -/
def PointTangle (A B : Boundary Strand) : Type :=
  {a : Quot (Diagram.Isomorphic (A := A) (B := B)) //
    ∃ D : Diagram A B, D.graph.coupons = 0 ∧ Quot.mk _ D = a}

namespace PointTangle

variable {A B D E : Boundary Strand}

/-- The class of a ribbon diagram without coupons. -/
def mk (T : Diagram A B) (h : T.graph.coupons = 0) : PointTangle A B :=
  ⟨Quot.mk _ T, T, h, rfl⟩

/-- Every class is the class of a diagram. -/
theorem exists_mk (a : PointTangle A B) : ∃ (T : Diagram A B) (h : T.graph.coupons = 0),
    mk T h = a := by
  obtain ⟨_, T, h, rfl⟩ := a
  exact ⟨T, h, rfl⟩

/-- Two diagrams have the same class exactly when they are isomorphic. -/
theorem mk_eq_mk_iff {T T' : Diagram A B} {h : T.graph.coupons = 0} {h' : T'.graph.coupons = 0} :
    mk T h = mk T' h' ↔ T.Isomorphic T' := by
  refine Subtype.ext_iff.trans (Quot.eq.trans ?_)
  exact Equivalence.eqvGen_iff (Relation.EqvGen.is_equivalence _)

/-- The stack of two classes. -/
def comp (a : PointTangle A B) (b : PointTangle B D) : PointTangle A D :=
  ⟨RibbonCat.stackClass a.1 b.1, by
    obtain ⟨_, T, h, rfl⟩ := a
    obtain ⟨_, T', h', rfl⟩ := b
    obtain ⟨S, hS⟩ := T.exists_isStack T'
    exact ⟨S, hS.coupons_eq_zero h h', (RibbonCat.stackClass_mk hS).symm⟩⟩

/-- The stack of the classes of two diagrams is the class of their stacks. -/
theorem mk_comp_mk {T : Diagram A B} {T' : Diagram B D} {S : Diagram A D}
    (hS : T.IsStack T' S) (h : T.graph.coupons = 0) (h' : T'.graph.coupons = 0) :
    (mk T h).comp (mk T' h') = mk S (hS.coupons_eq_zero h h') :=
  Subtype.ext (RibbonCat.stackClass_mk hS)

/-- Vertical ribbons have no coupons. -/
theorem coupons_eq_zero_of_isVertical {V : Diagram A A} (hV : V.IsVertical) :
    V.graph.coupons = 0 := by
  rw [Diagram.coupons_eq_zero_iff_figure, (hV : V.figure = _)]
  rfl

end PointTangle

/-- The framed point sets of the open square, with the framed tangles between them. -/
def PointTangles : Type := Boundary Strand

instance : Category PointTangles where
  Hom A B := PointTangle A B
  id A := PointTangle.mk _
    (PointTangle.coupons_eq_zero_of_isVertical (Boundary.exists_isVertical A).choose_spec)
  comp a b := PointTangle.comp a b
  id_comp {A B} a := by
    obtain ⟨T, h, rfl⟩ := PointTangle.exists_mk a
    have hV := (Boundary.exists_isVertical A).choose_spec
    obtain ⟨S, hS⟩ := (Boundary.exists_isVertical A).choose.exists_isStack T
    refine (PointTangle.mk_comp_mk hS (PointTangle.coupons_eq_zero_of_isVertical hV) h).trans ?_
    exact PointTangle.mk_eq_mk_iff.2 (Diagram.isomorphic_of_cylinder_isStack _ T S hV hS)
  comp_id {A B} a := by
    obtain ⟨T, h, rfl⟩ := PointTangle.exists_mk a
    have hV := (Boundary.exists_isVertical B).choose_spec
    obtain ⟨S, hS⟩ := T.exists_isStack (Boundary.exists_isVertical B).choose
    refine (PointTangle.mk_comp_mk hS h (PointTangle.coupons_eq_zero_of_isVertical hV)).trans ?_
    exact PointTangle.mk_eq_mk_iff.2 (Diagram.isomorphic_of_isStack_cylinder T _ S hV hS)
  assoc a b c := Subtype.ext (RibbonCat.stackClass_assoc a.1 b.1 c.1)

/-! ### Diagrams of framed tangles -/

section Drawing

variable {A B D X Y : Boundary Strand} {u v w u' w' : List Bool}

/-- The ribbon diagram `T` has no coupons, and its framed tangles are in the class `t`. -/
def IsDrawing (t : FT.of u ⟶ FT.of w) (T : Diagram A B) : Prop :=
  T.graph.coupons = 0 ∧ ∃ (n c : ℕ) (S : FramedTangleB n c), T.IsTangle S ∧ FT.IsMember t S

/-- The signs of the boundaries of a drawn class. -/
theorem IsDrawing.signs (hA : A.IsCentred) (hB : B.IsCentred) {t : FT.of u ⟶ FT.of w}
    {T : Diagram A B} (h : IsDrawing t T) : u = A.signs ∧ w = B.signs := by
  obtain ⟨h0, n, c, S, hS, hends, -⟩ := h
  have h' := hS.hasEnds h0 hA hB
  exact ⟨hends.1.symm.trans h'.1, hends.2.symm.trans h'.2⟩

/-- Every diagram without coupons between centred boundaries draws a class. -/
theorem exists_isDrawing (hA : A.IsCentred) (hB : B.IsCentred) (hu : A.signs = u)
    (hw : B.signs = w) (T : Diagram A B) (h0 : T.graph.coupons = 0) :
    ∃ t : FT.of u ⟶ FT.of w, IsDrawing t T := by
  subst hu hw
  exact ⟨T.tangleClass h0 hA hB, h0, _, _, _, T.isTangle_tangle h0 hA hB,
    (T.isTangle_tangle h0 hA hB).isClassOf h0 hA hB⟩

/-- Isomorphic diagrams draw one class. -/
theorem IsDrawing.eq_of_isomorphic (hA : A.IsCentred) (hB : B.IsCentred)
    {t t' : FT.of u ⟶ FT.of w} {T T' : Diagram A B} (h : IsDrawing t T) (h' : IsDrawing t' T')
    (e : T.Isomorphic T') : t = t' := by
  obtain ⟨rfl, rfl⟩ := h.signs hA hB
  obtain ⟨h0, n, c, S, hS, hf⟩ := h
  obtain ⟨h0', n', c', S', hS', hf'⟩ := h'
  exact (FramedHom.IsClassOf.eq hf (hS.isClassOf h0 hA hB)).trans
    ((Diagram.tangleClass_eq_of_isomorphic h0 hA hB e h0').trans
      (FramedHom.IsClassOf.eq hf' (hS'.isClassOf h0' hA hB)).symm)

/-- Diagrams of one class between two boundaries are isomorphic. -/
theorem IsDrawing.isomorphic (hA : A.IsCentred) (hB : B.IsCentred) {t : FT.of u ⟶ FT.of w}
    {T T' : Diagram A B} (h : IsDrawing t T) (h' : IsDrawing t T') : T.Isomorphic T' := by
  obtain ⟨h0, n, c, S, hS, hf⟩ := h
  obtain ⟨h0', n', c', S', hS', hf'⟩ := h'
  obtain ⟨rfl, rfl⟩ := FramedHom.IsClassOf.components hf hf'
  obtain ⟨T₁, hT₁, hfig⟩ := T.exists_isomorphic_of_freeEndIsotopic T' h0 h0' hA hB
    (fun _ => rfl) hS hS' (FramedHom.IsClassOf.freeEndIsotopic hf hf')
  have h1 : ∀ F G : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × Strand),
      (fun z => (z.1, z.2.1, z.2.2.1)) '' F ⊆ (fun z => (z.1, z.2.1, z.2.2.1)) '' G → F ⊆ G := by
    rintro F G h ⟨x, y, z, c⟩ hz
    obtain ⟨⟨x', y', z', c'⟩, hz', e⟩ := h ⟨_, hz, rfl⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl, rfl⟩ := e
    rwa [Subsingleton.elim c c']
  have h2 : T₁.figure.2 = T'.figure.2 := by
    rw [(Diagram.coupons_eq_zero_iff_figure T').1 h0', ← Diagram.coupons_eq_zero_iff_figure,
      ← Diagram.coupons_eq_zero_iff_of_isomorphic hT₁]
    exact h0
  exact hT₁.trans _ _ _ (.rel _ _ (Diagram.isotopic_of_figure_eq
    (Prod.ext (Set.Subset.antisymm (h1 _ _ hfig.superset) (h1 _ _ hfig.subset)) h2.symm)))

/-- Stacks draw composites. -/
theorem IsDrawing.comp (hA : A.IsCentred) (hB : B.IsCentred) (hD : D.IsCentred)
    {s : FT.of u ⟶ FT.of v} {t : FT.of v ⟶ FT.of w} {T : Diagram A B} {T' : Diagram B D}
    {S : Diagram A D} (h : IsDrawing s T) (h' : IsDrawing t T') (hS : T.IsStack T' S) :
    IsDrawing (s ≫ t) S := by
  obtain ⟨rfl, rfl⟩ := h.signs hA hB
  obtain ⟨-, rfl⟩ := h'.signs hB hD
  obtain ⟨h0, n, c, U, hU, hf⟩ := h
  obtain ⟨h0', n', c', U', hU', hf'⟩ := h'
  obtain rfl := FramedHom.IsClassOf.eq hf (hU.isClassOf h0 hA hB)
  obtain rfl := FramedHom.IsClassOf.eq hf' (hU'.isClassOf h0' hB hD)
  have hS0 := hS.coupons_eq_zero h0 h0'
  refine ⟨hS0, _, _, S.tangle hS0 hA hD, S.isTangle_tangle hS0 hA hD, ?_⟩
  show FramedHom.IsClassOf (FramedHom.comp _ _) _
  rw [← (FramedHom.isComp_iff _ _ _).1 (hS.isComp_tangleClass h0 h0' hS0 hA hB hD)]
  exact (S.isTangle_tangle hS0 hA hD).isClassOf hS0 hA hD

/-- Isomorphic diagrams draw the same class. -/
theorem IsDrawing.of_isomorphic (hA : A.IsCentred) (hB : B.IsCentred) {t : FT.of u ⟶ FT.of w}
    {T T' : Diagram A B} (h : IsDrawing t T) (e : T.Isomorphic T') : IsDrawing t T' := by
  obtain ⟨t', ht'⟩ := exists_isDrawing hA hB (h.signs hA hB).1.symm (h.signs hA hB).2.symm T'
    ((Diagram.coupons_eq_zero_iff_of_isomorphic e).1 h.1)
  rwa [h.eq_of_isomorphic hA hB ht' e]

/-- A diagram that another one deforms to draws the same class. -/
theorem IsDrawing.of_isDeformableTo (hA : A.IsCentred) (hB : B.IsCentred) {t : FT.of u ⟶ FT.of w}
    {T T' : Diagram A B} (h : IsDrawing t T) (e : T.IsDeformableTo T') : IsDrawing t T' := by
  obtain ⟨rfl, rfl⟩ := h.signs hA hB
  obtain ⟨h0, n, c, S, hS, hf⟩ := h
  have h0' := e.coupons_eq_zero_iff.1 h0
  obtain rfl := (FramedHom.IsClassOf.eq hf (hS.isClassOf h0 hA hB)).trans
    (e.tangleClass_eq h0 h0' hA hB)
  exact ⟨h0', _, _, _, T'.isTangle_tangle h0' hA hB,
    (T'.isTangle_tangle h0' hA hB).isClassOf h0' hA hB⟩

/-- Juxtapositions draw tensor products. -/
theorem IsDrawing.tensor {s : FT.of u ⟶ FT.of u'} {t : FT.of w ⟶ FT.of w'} {F : Diagram A B}
    {E : Diagram X Y} {H : Diagram (A.tensor X) (B.tensor Y)} (hF : IsDrawing s F)
    (hE : IsDrawing t E) (hH : F.IsTensor E H) :
    IsDrawing (show FT.of (u ++ w) ⟶ FT.of (u' ++ w') from s ⊗ₘ t) H := by
  obtain ⟨hF0, _, _, S, hS, hs, rfl⟩ := hF
  obtain ⟨hE0, _, _, T, hT, ht, rfl⟩ := hE
  have hU := FramedTangleB.isTensor_tensor S T (hS.2.1.trans hT.2.1.symm)
  refine ⟨hH.coupons_eq_zero hF0 hE0, _, _, _, hH.isTangle_rescale hS hT hU, ?_⟩
  have hends : (S.tensor T (hS.2.1.trans hT.2.1.symm)).HasEnds (u ++ w) (u' ++ w') :=
    ⟨by rw [hU.1.botWord_eq, hs.1, ht.1], by rw [hU.1.topWord_eq, hs.2, ht.2]⟩
  have h : FramedHom.IsClassOf (FramedHom.tensor (FramedHom.mk S hs) (FramedHom.mk T ht))
      (S.tensor T (hS.2.1.trans hT.2.1.symm)) :=
    ⟨hends, FramedHom.tensor_mk hs ht hU hends⟩
  exact h.of_freeEndIsotopic (FramedTangleB.isotopic_rescale _ _ _ _ _).freeEndIsotopic

end Drawing

end FurtherTheory.HomflySkein

end
