import Canon.Lemmas.HigherCat.IteratedSpans.FibrePowers
import Canon.Lemmas.HigherCat.IteratedSpans.Proofs.Strings

/-!
# Strings of spans given by a map of spaces

A natural Kan fibration `f : M → G` between diagrams of single cells of iterated spans gives
the strings of the spans from `M` to `G` and back, whose values are fibre powers of `f`.  If `f` is
an equivalence where the single cell has a single place in an earlier direction, these strings and
the maps between them are grids of cells.

## Main definitions

* `HigherCat.SpanLegs.chainMarks c`: the marked places of a chain `c` of maps of strings.
* `HigherCat.SpanLegs.(stringSpans f ab).obj c`: the diagram of fibre powers that it gives.

## Main results

* `HigherCat.SpanLegs.IsSpanLeg.isSpanDiagram_stringSpans`: they are grids of iterated spans.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen
  CobordismSingularities.Pullback

namespace HigherCat.SpanLegs

variable {n p : ℕ} {m : SegalGamma} {ab : SimplexCategory × SimplexCategory}

/-- The marked places of a chain of maps of strings. -/
def chainMarks (c : ComposableArrows (AdjString ab.1) ab.2.len) : CellShape n p m ab ⥤ Type where
  obj X := (c.obj X.second.fst).marks.obj X.first
  map {X Y} h := (c.map (homOfLE (leOfHom h).2.1.1)).1.app X.first ≫
    (c.obj Y.second.fst).marks.map (homOfLE (leOfHom h).1)
  map_id X := by
    have h : c.map (homOfLE (le_refl X.second.fst)) = 𝟙 _ := c.map_id _
    rw [h]
    rfl
  map_comp {X Y Z} f g := by
    have h : c.map (homOfLE ((leOfHom g).2.1.1.trans (leOfHom f).2.1.1)) =
      c.map (homOfLE (leOfHom g).2.1.1) ≫ c.map (homOfLE (leOfHom f).2.1.1) := c.map_comp _ _
    rw [h]
    have h' := (c.map (homOfLE (leOfHom g).2.1.1)).1.naturality (homOfLE (leOfHom f).1)
    simp only [Category.assoc, reassoc_of% h']
    rfl

variable (n p m) in
/-- The marked places of chains of strings, as a functor. -/
def chainMarksFunctor (ab : SimplexCategory × SimplexCategory) :
    ComposableArrows (AdjString ab.1) ab.2.len ⥤ (CellShape n p m ab ⥤ Type)ᵒᵖ where
  obj c := op (chainMarks c)
  map {c c'} α := Quiver.Hom.op
    { app X := (α.app X.second.fst).1.app X.first
      naturality X Y h := by
        have h₁ := congrArg Subtype.val (α.naturality (homOfLE (leOfHom h).2.1.1))
        have h₂ := (α.app Y.second.fst).1.naturality (homOfLE (leOfHom h).1)
        change ((c'.map _).1.app X.first ≫ (c'.obj Y.second.fst).marks.map _) ≫
          (α.app Y.second.fst).1.app Y.first = (α.app X.second.fst).1.app X.first ≫
            (c.map _).1.app X.first ≫ (c.obj Y.second.fst).marks.map _
        rw [Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ _) (congrArg (fun β => NatTrans.app β X.first) h₁.symm) }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The shape of a single cell in that of a grid. -/
def CellShape.toBase : CellShape n p m ab →o BaseShape n p m where
  toFun X := X.base
  monotone' _ _ h := h.2.2

variable {R : Type} [SmallCategory R] {S : Set R} {M G : (BaseShape n p m)ᵒᵖ × R ⥤ SSet.{0}}
  (f : M ⟶ G)

variable (n p m R) in
/-- The marked places and the single cells in a string, as a functor. -/
def stringIndex (ab : SimplexCategory × SimplexCategory) :
    ComposableArrows (AdjString ab.1) ab.2.len ⥤
      (CellShape n p m ab)ᵒᵖ × R ⥤ Typeᵒᵖ × (BaseShape n p m)ᵒᵖ × R where
  obj c := Functor.prod' (CategoryTheory.Prod.fst _ _ ⋙ (chainMarks c).op)
    (CellShape.toBase.monotone.functor.op.prod (𝟭 R))
  map α :=
    { app x := Prod.mkHom (((chainMarksFunctor n p m ab).map α).unop.app x.1.unop).op (𝟙 _)
      naturality _ _ h := Prod.ext (Quiver.Hom.unop_inj
        (((chainMarksFunctor n p m ab).map α).unop.naturality h.1.unop).symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) }
  map_id _ := rfl
  map_comp _ _ := NatTrans.ext (funext fun _ => Prod.ext rfl (Category.comp_id _).symm)

/-- The strings of spans, as a functor. -/
noncomputable def stringSpans (ab : SimplexCategory × SimplexCategory) :
    ComposableArrows (AdjString ab.1) ab.2.len ⥤ (CellShape n p m ab)ᵒᵖ × R ⥤ SSet.{0} :=
  stringIndex n p m R ab ⋙ (Functor.whiskeringRight _ _ _).obj (fibrePowers f)

variable {c : ComposableArrows (AdjString ab.1) ab.2.len}

instance (X : CellShape n p m ab) : Finite ((chainMarks c).obj X) :=
  inferInstanceAs (Finite {_c : Fin 5 // _})

/-- A single string of a chain. -/
theorem chainMarks_map_val {X Y : CellShape n p m ab} (h : X ≤ Y)
    (hs : X.second.fst = Y.second.fst) (u : (chainMarks c).obj X) :
    ((chainMarks c).map (homOfLE h) u).1 = u.1 := by
  have key {v w : Fin (ab.2.len + 1)} (h : v ≤ w) (e : w = v) (I) (u : (c.obj w).marks.obj I) :
      ((c.map (homOfLE h)).1.app I u).1 = u.1 := by
    subst e
    have h : c.map (homOfLE h) = 𝟙 _ := c.map_id _
    rw [h]
    rfl
  exact key _ hs _ u

theorem injective_chainMarks_map {X Y : CellShape n p m ab} (h : X ≤ Y)
    (hs : X.second.fst = Y.second.fst) :
    Function.Injective ((chainMarks c).map (homOfLE h)) := fun u v e =>
  Subtype.ext ((chainMarks_map_val h hs u).symm.trans
    ((congrArg Subtype.val e).trans (chainMarks_map_val h hs v)))

/-- The marked places do not change in the second direction after the first place. -/
theorem bijective_chainMarks_map {X Y : CellShape n p m ab} (h : X ≤ Y) (hf : X.first = Y.first)
    (hs : X.second.fst = Y.second.fst) :
    Function.Bijective ((chainMarks c).map (homOfLE h)) := by
  refine ⟨injective_chainMarks_map h hs, fun v => ?_⟩
  have hv := v.2
  refine ⟨⟨v.1, ?_⟩, Subtype.ext (chainMarks_map_val h hs _)⟩
  rw [hf, hs]
  exact hv

/-- The maps of a chain of strings are bijective on the marked places at a single place. -/
theorem bijective_chainMarks_map_of_place {X Y : CellShape n p m ab} (h : X ≤ Y)
    (hY : Y.first.fst = Y.first.snd) : Function.Bijective ((chainMarks c).map (homOfLE h)) := by
  obtain ⟨I, J, d⟩ := X
  obtain ⟨I', J', d'⟩ := Y
  obtain rfl : I = I' := eq_of_le_of_fst_eq_snd h.1 hY
  obtain ⟨⟨v, w⟩, hvw⟩ := I
  obtain rfl : v = w := hY
  exact (c.map (homOfLE h.2.1.1)).2 v

/-- The map of a string of spans to a smaller shape with the same single cell. -/
theorem cellHom_stringSpan {I I' J J'} {d : BaseShape n p m}
    (h : (⟨I', J', d⟩ : CellShape n p m ab) ≤ ⟨I, J, d⟩) (r : R) :
    cellHom ((stringSpans f ab).obj c) r h =
      fibrePower.map (f.app (op d, r)) ((chainMarks c).map (homOfLE h)) :=
  fibrePowers_map_mkHom f _ _

/-- It is an equivalence if the marked places are the same. -/
theorem isWeakEquivalence_cellHom_stringSpan {X Y : CellShape n p m ab} (h : Y ≤ X) (r : R)
    (hb : Y.base = X.base) (hj : Function.Bijective ((chainMarks c).map (homOfLE h))) :
    IsWeakEquivalence (cellHom ((stringSpans f ab).obj c) r h) := by
  obtain ⟨I, J, d⟩ := X
  obtain ⟨I', J', d'⟩ := Y
  obtain rfl : d' = d := hb
  rw [cellHom_stringSpan]
  exact @isWeakEquivalence_of_isIso _ _ _ (fibrePower.isIso_map hj)

/-- Strings of spans are composed by fibre products. -/
theorem isPullback_cellHom_stringSpan {I I₁ I₂ I₀ : NonemptyInterval (Fin (ab.1.len + 1))} {J}
    {d : BaseShape n p m} (h₁ : (⟨I₁, J, d⟩ : CellShape n p m ab) ≤ ⟨I, J, d⟩)
    (h₂ : (⟨I₂, J, d⟩ : CellShape n p m ab) ≤ ⟨I, J, d⟩)
    (h₀₁ : (⟨I₀, J, d⟩ : CellShape n p m ab) ≤ ⟨I₁, J, d⟩)
    (h₀₂ : (⟨I₀, J, d⟩ : CellShape n p m ab) ≤ ⟨I₂, J, d⟩) (hc : IsIntervalCut I I₁ I₂ I₀) (r : R) :
    IsPullback (cellHom ((stringSpans f ab).obj c) r h₁) (cellHom ((stringSpans f ab).obj c) r h₂)
      (cellHom ((stringSpans f ab).obj c) r h₀₁) (cellHom ((stringSpans f ab).obj c) r h₀₂) := by
  rw [cellHom_stringSpan, cellHom_stringSpan, cellHom_stringSpan, cellHom_stringSpan]
  have hv {X Y : CellShape n p m ab} (h : X ≤ Y) (hs : X.second.fst = Y.second.fst)
    (u : (chainMarks c).obj X) := chainMarks_map_val h hs u
  let σ := (c.obj J.fst).place
  have a₁ : σ I₁.fst = σ I.fst := congrArg σ hc.left_fst
  have a₂ : σ I₁.snd = σ I₀.fst := congrArg σ hc.left_snd
  have a₃ : σ I₂.fst = σ I₀.fst := congrArg σ (hc.right_fst.trans hc.place.symm)
  have a₄ : σ I₂.snd = σ I.snd := congrArg σ hc.right_snd
  have a₀ : σ I₀.fst = σ I₀.snd := congrArg σ hc.place
  refine fibrePower.isPullback_map (fun u => Subtype.ext ?_)
    (injective_chainMarks_map h₁ rfl) (injective_chainMarks_map h₂ rfl) (fun u => ?_)
    fun u v e => ?_
  · exact ((hv h₁ rfl _).trans (hv h₀₁ rfl u)).trans ((hv h₂ rfl _).trans (hv h₀₂ rfl u)).symm
  · refine (le_total u.1 (σ I₀.fst)).imp (fun h => ?_) fun h => ?_
    · exact ⟨⟨u.1, u.2.1, a₁.trans_le u.2.2.1, h.trans_eq a₂.symm⟩, Subtype.ext (hv h₁ rfl _)⟩
    · exact ⟨⟨u.1, u.2.1, a₃.trans_le h, u.2.2.2.trans_eq a₄.symm⟩, Subtype.ext (hv h₂ rfl _)⟩
  · have e' : u.1 = v.1 := (hv h₁ rfl u).symm.trans ((congrArg Subtype.val e).trans (hv h₂ rfl v))
    exact ⟨⟨u.1, u.2.1, a₃.symm.trans_le (v.2.2.1.trans_eq e'.symm),
      u.2.2.2.trans_eq (a₂.trans a₀)⟩, Subtype.ext (hv h₀₁ rfl _),
      Subtype.ext ((hv h₀₂ rfl _).trans e')⟩

variable (S) in
/-- A *leg* of spans: a natural Kan fibration of grids of single cells of iterated spans that is an
equivalence where the cell has a single place in an earlier direction. -/
structure IsSpanLeg : Prop where
  fibration (x) : Fibration (f.app x)
  source : IsSpanDiagram S m _ M
  target : IsSpanDiagram S m _ G
  isWeakEquivalence (i : Fin n) (d : BaseShape n p m) (r : R) (hi : (i : ℕ) < p)
    (hd : (d.box i).fst = (d.box i).snd) : IsWeakEquivalence (f.app (op d, r))

variable {f} in
/-- The strings of spans given by a leg are grids of iterated spans. -/
theorem IsSpanLeg.isSpanDiagram_stringSpans (hf : IsSpanLeg S f) (hp : p + 1 < n)
    (c : ComposableArrows (AdjString ab.1) ab.2.len) : IsSpanDiagram S m _
      ((toCellShape hp ab).monotone.functor.op.prod (𝟭 R) ⋙ (stringSpans f ab).obj c) := by
  have := hf.fibration
  have hG := hf.target.1
  have hK (x) : SSet.KanComplex (((stringSpans f ab).obj c).obj x) := by
    have : SSet.KanComplex (G.obj (op x.1.unop.base, x.2)) := (hG x.2).kanComplex _
    have h : SSet.KanComplex (fibrePower (f.app (op x.1.unop.base, x.2))
        ((chainMarks c).obj x.1.unop)) := isFibrant_of_fibration (fibrePower.base _ _)
    exact h
  refine isSpanDiagram_toCellShape hp _ (fun I J => ?_)
    (fun {X Y Z W} hY hZ hWY hWZ r hc hT => ?_) (fun {X Y Z W} hY hZ hWY hWZ r hc hT => ?_)
    (fun {X Y} h r i hi hX hl hl' => ?_) fun {X Y} h r hX hb => ?_
  · have : Finite ((c.obj J.fst).marks.obj I) := inferInstanceAs (Finite {_c : Fin 5 // _})
    refine Eq.subst (motive := IsSpanDiagram S m _) ?_
      (isSpanDiagram_fibrePowers f hf.source hf.target ((c.obj J.fst).marks.obj I))
    refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y g => heq_of_eq ?_
    refine congrArg (fun u => (fibrePowers f).map (Prod.mkHom (Quiver.Hom.op u) g)) ?_
    exact ((chainMarks (n := n) (p := p) (m := m) c).map_id ⟨I, J, x.1.unop⟩).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hT
    obtain ⟨I, J, d⟩ := X
    obtain ⟨I₁, J₁, d₁⟩ := Y
    obtain ⟨I₂, J₂, d₂⟩ := Z
    obtain ⟨I₀, J₀, d₀⟩ := W
    obtain ⟨⟨h₁, h₁'⟩, ⟨h₂, h₂'⟩, h₀, h₀'⟩ := hT
    dsimp only at h₁ h₁' h₂ h₂' h₀ h₀'
    subst h₁ h₁' h₂ h₂' h₀ h₀'
    have := hK
    have : Fibration (cellHom ((stringSpans f ab).obj c) r hWY) := by
      rw [cellHom_stringSpan]
      exact fibrePower.fibration_map (injective_chainMarks_map _ rfl)
    exact isHomotopyPullback_of_isPullback_of_fibration_left
      (isPullback_cellHom_stringSpan f hY hZ hWY hWZ hc r)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hT
    refine (isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
      (isWeakEquivalence_cellHom_stringSpan f hWZ r (hT.2.2.2.trans hT.2.1.2.symm)
        (bijective_chainMarks_map _ (hT.2.2.1.trans hT.2.1.1.symm)
          (hc.place.trans hc.right_fst.symm)))).2 ⟨?_,
      isWeakEquivalence_cellHom_stringSpan f hY r hT.1.2
        (bijective_chainMarks_map _ hT.1.1 hc.left_fst)⟩
    exact (cellHom_comp _ _ _ _).trans (cellHom_comp _ _ _ _).symm
  · have hY : (Y.base.box i).fst = (Y.base.box i).snd := by
      have hYX : Y.base.box i = X.base.box i := eq_of_le_of_fst_eq_snd (h.2.2.1 i) hX
      rw [hYX]
      exact hX
    have : SSet.KanComplex (G.obj (op X.base, r)) := (hG r).kanComplex _
    have : SSet.KanComplex (G.obj (op Y.base, r)) := (hG r).kanComplex _
    refine .of_comp_right (fibrePower.isWeakEquivalence_base (hf.isWeakEquivalence i Y.base r hi hY)
      ((chainMarks c).obj Y)) ?_
    have e := fibrePowers_map_base f (((CategoryTheory.Prod.fst _ _ ⋙ (chainMarks c).op).prod'
      (CellShape.toBase.monotone.functor.op.prod (𝟭 R))).map (Prod.mkHom (homOfLE h).op (𝟙 r)))
    refine Eq.subst (motive := IsWeakEquivalence) e.symm ?_
    exact (fibrePower.isWeakEquivalence_base (hf.isWeakEquivalence i X.base r hi hX)
      ((chainMarks c).obj X)).comp ((hG r).isWeakEquivalence h.2.2 hX hl hl')
  · exact isWeakEquivalence_cellHom_stringSpan f h r hb (bijective_chainMarks_map_of_place h hX)

end HigherCat.SpanLegs
