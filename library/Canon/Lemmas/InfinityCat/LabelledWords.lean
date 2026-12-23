import Canon.Lemmas.InfinityCat.BMInert
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# Words of `BM^⊗` with labels in a preorder

For a preorder `L` the category `LabelledWord L` has as objects the words of `BM^⊗` with a label
in `L` at each letter, and as maps the maps of words that send each label below the label of its
image. Its nerve lies over that of `BM^⊗`; its colours are pairs of a colour and a label, with
an operation exactly when each input label is at most the output label.

* `SSet.LabelledWord.lift`: a map into the nerve is given by its composite to `BM^⊗` and labels
  at the vertices that grow along every edge; `SSet.LabelledWord.hom_ext`: and is determined by
  them.
* `SSet.LabelledWord.byColour`: for `a ≤ m` and `b ≤ m`, the section that labels the colours
  `a₋`, `m`, `a₊` by `a`, `m`, `b`.
* `SSet.LabelledWord.isInertOver_byColour`: it sends inert edges to inert edges.
-/

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

namespace SSet

/-- A word of `BM^⊗` with a label in `L` at each letter. -/
structure LabelledWord (L : Type) where
  /-- The word. -/
  word : BM
  /-- The labels of the letters. -/
  lab : Fin word.n → L

namespace LabelledWord

variable {L : Type} [Preorder L]

/-- The maps of labelled words: maps of words under which labels grow. -/
instance : Category.{0} (LabelledWord L) where
  Hom X Y := {f : X.word ⟶ Y.word //
    ∀ i j, f.toAss.toFun i = some j → X.lab i ≤ Y.lab j}
  id X := ⟨𝟙 _, fun i j h => le_of_eq (congrArg X.lab (Option.some_injective _ h))⟩
  comp {X Y Z} f g := ⟨f.1 ≫ g.1, fun i k h => by
    change g.1.toAss.toFinPointed.hom.toFun (f.1.toAss.toFinPointed.hom.toFun (some i)) = some k at h
    cases hf : f.1.toAss.toFinPointed.hom.toFun (some i) with
    | none =>
      rw [hf] at h
      cases g.1.toAss.toFinPointed.hom.map_point.symm.trans h
    | some j =>
      rw [hf] at h
      exact (f.2 i j hf).trans (g.2 j k h)⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

variable (L) in
/-- The word of a labelled word. -/
def forget : LabelledWord L ⥤ BM where
  obj X := X.word
  map f := f.1

variable (L) in
/-- The nerve of the labelled words. -/
abbrev total : SSet.{u} := uliftFunctor.obj (nerve (LabelledWord L))

variable (L) in
/-- The labelled words over `BM^⊗`. -/
def over : total.{u} L ⟶ bmNerve.{u} := uliftFunctor.map (nerveMap (forget L))

/-- The labels read at numbers, none beyond the length of the word. -/
def labNat (X : LabelledWord L) (i : ℕ) : Option L :=
  if h : i < X.word.n then some (X.lab ⟨i, h⟩) else none

omit [Preorder L] in
/-- The label at a letter. -/
theorem labNat_val (X : LabelledWord L) (i : Fin X.word.n) : X.labNat i.1 = some (X.lab i) :=
  dif_pos i.2

omit [Preorder L] in
/-- A labelled word is its word and its labels. -/
theorem ext_labNat {X Y : LabelledWord L} (h : X.word = Y.word) (h' : X.labNat = Y.labNat) :
    X = Y := by
  obtain ⟨x, l⟩ := X
  obtain ⟨y, l'⟩ := Y
  obtain rfl : x = y := h
  obtain rfl : l = l' := funext fun i => Option.some_injective _
    ((labNat_val ⟨x, l⟩ i).symm.trans ((congrFun h' i.1).trans (labNat_val ⟨x, l'⟩ i)))
  rfl

/-- The labels at a vertex of the nerve. -/
def vertexLab (v : (total.{u} L) _⦋0⦌) : ℕ → Option L := (v.down.obj 0).labNat

/-- The labelled word at a place of a simplex is the one at that vertex. -/
theorem labNat_obj {X : SSet.{u}} (f : X ⟶ total.{u} L) {k : ℕ} (s : X _⦋k⦌) (i : Fin (k + 1)) :
    ((f.app _ s).down.obj i).labNat =
      vertexLab (f.app _ (X.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op s)) := by
  rw [NatTrans.naturality_apply]
  rfl

/-- Functors to labelled words with equal words, maps and labels are equal. -/
theorem functor_ext {J : Type*} [Category J] {F G : J ⥤ LabelledWord L}
    (h : F ⋙ forget L = G ⋙ forget L) (h' : ∀ j, (F.obj j).labNat = (G.obj j).labNat) : F = G := by
  refine CategoryTheory.Functor.ext (fun j => ext_labNat (Functor.congr_obj h j) (h' j)) ?_
  intro i j f
  have : (forget L).Faithful := ⟨fun {_ _} {_ _} e => Subtype.ext e⟩
  refine (forget L).map_injective ?_
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom h f

/-- Maps into the nerve of labelled words are determined by their composites to `BM^⊗` and their
labels at the vertices. -/
theorem hom_ext {X : SSet.{u}} {f g : X ⟶ total.{u} L} (h : f ≫ over L = g ≫ over L)
    (h' : ∀ x : X _⦋0⦌, vertexLab (f.app _ x) = vertexLab (g.app _ x)) : f = g := by
  refine SSet.hom_ext fun k => ?_
  ext s
  induction k using Opposite.rec with | op k => ?_
  induction k using SimplexCategory.rec with | _ k => ?_
  refine congrArg ULift.up (functor_ext ?_ fun i => ?_)
  · exact congrArg ULift.down (congrArg (fun φ : X ⟶ bmNerve.{u} => φ.app (op ⦋k⦌) s) h)
  · exact (labNat_obj f s i).trans ((h' _).trans (labNat_obj g s i).symm)

section Lift

variable {X : SSet.{u}} (f : X ⟶ bmNerve.{u}) (lab : X _⦋0⦌ → ℕ → L)

/-- Labels at the vertices that grow along every edge. -/
def Grows : Prop :=
  ∀ (e : X _⦋1⦌) (i : Fin ((f.app _ e).down.obj 0).n) (j : Fin ((f.app _ e).down.obj 1).n),
    ((f.app _ e).down.map' 0 1).toAss.toFun i = some j →
      lab (X.δ 1 e) i.1 ≤ lab (X.δ 0 e) j.1

/-- The vertex at a place of a simplex. -/
abbrev place {k : SimplexCategory} (s : X.obj (op k)) (i : Fin (k.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ k i).op s

variable {f lab}

/-- Labels that grow along edges grow between the places of every simplex. -/
theorem Grows.le (hlab : Grows f lab) {k : SimplexCategory} (s : X.obj (op k))
    {a b : Fin (k.len + 1)} (hab : a ≤ b) (i : Fin ((f.app _ s).down.obj a).n)
    (j : Fin ((f.app _ s).down.obj b).n)
    (h : ((f.app _ s).down.map (homOfLE hab)).toAss.toFun i = some j) :
    lab (place s a) i.1 ≤ lab (place s b) j.1 := by
  set φ : ⦋1⦌ ⟶ k := SimplexCategory.Hom.mk ⟨![a, b], Fin.monotone_iff_le_succ.2 fun t => by
    fin_cases t; exact hab⟩ with hφ
  have h0 : X.δ 1 (X.map φ.op s) = place s a := by
    rw [place, SimplicialObject.δ, ← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun α : ⦋0⦌ ⟶ k => X.map α.op s) ?_
    ext t
    fin_cases t
    rfl
  have h1 : X.δ 0 (X.map φ.op s) = place s b := by
    rw [place, SimplicialObject.δ, ← CategoryTheory.Functor.map_comp_apply, ← op_comp]
    refine congrArg (fun α : ⦋0⦌ ⟶ k => X.map α.op s) ?_
    ext t
    fin_cases t
    rfl
  rw [← h0, ← h1]
  have he : (f.app _ (X.map φ.op s)).down = (bmNerve.{u}.map φ.op (f.app _ s)).down := by
    rw [NatTrans.naturality_apply]
  have key : ∀ (F : ComposableArrows BM 1), F = (bmNerve.{u}.map φ.op (f.app _ s)).down →
      (∀ (i : Fin (F.obj 0).n) (j : Fin (F.obj 1).n), (F.map' 0 1).toAss.toFun i = some j →
        lab (X.δ 1 (X.map φ.op s)) i.1 ≤ lab (X.δ 0 (X.map φ.op s)) j.1) →
      lab (X.δ 1 (X.map φ.op s)) i.1 ≤ lab (X.δ 0 (X.map φ.op s)) j.1 := by
    rintro F rfl hF
    exact hF i j h
  exact key _ he (hlab _)

/-- The map into the nerve of labelled words with given composite and labels. -/
def lift (hlab : Grows f lab) : X ⟶ total.{u} L where
  app k := TypeCat.ofHom fun s => ULift.up
    { obj := fun a => ⟨(f.app k s).down.obj a, fun i => lab (place (k := k.unop) s a) i.1⟩
      map := fun {a b} g => ⟨(f.app k s).down.map g, fun i j h => hlab.le s (leOfHom g) i j h⟩
      map_id := fun a => Subtype.ext ((f.app k s).down.map_id a)
      map_comp := fun g g' => Subtype.ext ((f.app k s).down.map_comp g g') }
  naturality k k' g := by
    ext s
    refine congrArg ULift.up (functor_ext ?_ fun a => ?_)
    · exact congrArg ULift.down (NatTrans.naturality_apply f g s)
    · refine congrArg labNat (ext_labNat (Functor.congr_obj
        (congrArg ULift.down (NatTrans.naturality_apply f g s)) a) (funext fun i => ?_))
      unfold labNat
      have hw : (f.app k' (X.map g s)).down.obj a = (f.app k s).down.obj (g.unop.toOrderHom a) :=
        Functor.congr_obj (congrArg ULift.down (NatTrans.naturality_apply f g s)) a
      have hv : place (k := k'.unop) (X.map g s) a = place (k := k.unop) s (g.unop.toOrderHom a) := by
        rw [place, place, ← CategoryTheory.Functor.map_comp_apply]
        rfl
      change (if h : i < ((f.app k' (X.map g s)).down.obj a).n then
          some (lab (place (k := k'.unop) (X.map g s) a) i) else none) =
        if h : i < ((f.app k s).down.obj (g.unop.toOrderHom a)).n then
          some (lab (place (k := k.unop) s (g.unop.toOrderHom a)) i) else none
      rw [hw, hv]

/-- The lift lies over the given map. -/
theorem lift_over (hlab : Grows f lab) : lift hlab ≫ over L = f := rfl

/-- The labels of the lift at a vertex. -/
theorem vertexLab_lift (hlab : Grows f lab) (x : X _⦋0⦌) (i : Fin ((f.app _ x).down.obj 0).n) :
    vertexLab ((lift hlab).app _ x) i.1 = some (lab x i.1) := by
  change (if h : i.1 < ((f.app _ x).down.obj 0).n then some (lab (place x 0) i.1) else none) = _
  rw [dif_pos i.2, place, Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
    Functor.map_id_apply]

end Lift

/-! ### The section by colours -/

/-- The label of a letter whose ends are `lo` and `hi`. -/
def colourLabel (a m b : L) (lo hi : Fin 2) : L :=
  if lo = hi then (if lo = 0 then a else b) else m

/-- The sizes of the ends along a chain. -/
theorem chain_le_bounds : ∀ (l : List (Fin 2 × Fin 2)) (p r : Fin 2), (∀ x ∈ l, x.1 ≤ x.2) →
    BM.chain p l = some r → p ≤ r ∧ ∀ x ∈ l, p ≤ x.1 ∧ x.2 ≤ r := by
  intro l
  induction l with
  | nil =>
    intro p r _ h
    simp only [BM.chain, List.foldlM_nil] at h
    exact ⟨le_of_eq (Option.some_injective _ h), fun x hx => absurd hx (by simp)⟩
  | cons x l ih =>
    intro p r hl h
    simp only [BM.chain, List.foldlM_cons] at h
    split_ifs at h with hx
    · replace h : BM.chain x.2 l = some r := h
      obtain ⟨h1, h2⟩ := ih x.2 r (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
      have hx' : p ≤ x.2 := hx ▸ hl x List.mem_cons_self
      refine ⟨hx'.trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨le_of_eq hx, h1⟩
      · exact ⟨hx'.trans (h2 y hy).1, (h2 y hy).2⟩
    · simp at h

/-- The ends of a letter lie between those of its image. -/
theorem bounds_le {X Y : BM} (f : X ⟶ Y) {i : Fin X.n} {j : Fin Y.n}
    (h : f.toAss.toFun i = some j) : Y.lo j ≤ X.lo i ∧ X.hi i ≤ Y.hi j :=
  (chain_le_bounds _ _ _ (fun x hx => by
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hx
    exact X.lo_le_hi t) (f.chain j)).2 _ (List.mem_map.2 ⟨i, (f.toAss.mem_fibre i j).2 h, rfl⟩)

variable {a m b : L}

/-- With `a` and `b` below `m`, the label of a colour grows along maps of words. -/
theorem colourLabel_le (ha : a ≤ m) (hb : b ≤ m) {X Y : BM} (f : X ⟶ Y) {i : Fin X.n}
    {j : Fin Y.n} (h : f.toAss.toFun i = some j) :
    colourLabel a m b (X.lo i) (X.hi i) ≤ colourLabel a m b (Y.lo j) (Y.hi j) := by
  obtain ⟨h1, h2⟩ := bounds_le f h
  have h3 := X.lo_le_hi i
  have h4 := Y.lo_le_hi j
  revert h1 h2 h3 h4
  generalize X.lo i = p
  generalize X.hi i = r
  generalize Y.lo j = p'
  generalize Y.hi j = r'
  intro h1 h2 h3 h4
  fin_cases p <;> fin_cases r <;> fin_cases p' <;> fin_cases r' <;>
    simp_all [colourLabel]

/-- The word with each letter labelled by its colour, as a functor. -/
def byColourFunctor (ha : a ≤ m) (hb : b ≤ m) : BM ⥤ LabelledWord L where
  obj X := ⟨X, fun i => colourLabel a m b (X.lo i) (X.hi i)⟩
  map f := ⟨f, fun _ _ h => colourLabel_le ha hb f h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The section of labelled words over `BM^⊗` given by colours. -/
def byColour (ha : a ≤ m) (hb : b ≤ m) : bmNerve.{u} ⟶ total.{u} L :=
  uliftFunctor.map (nerveMap (byColourFunctor ha hb))

/-- The section lies over `BM^⊗`. -/
theorem byColour_over (ha : a ≤ m) (hb : b ≤ m) : byColour.{u} ha hb ≫ over L = 𝟙 _ := rfl

/-- An edge of labelled words over an inert map, with equal labels along it, is coCartesian over
pointed sets. -/
theorem existsUnique_of_inert {X Y : LabelledWord L} (f : X ⟶ Y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.1))
    (hlab : ∀ i j, f.1.toAss.toFun i = some j → Y.lab j ≤ X.lab i) ⦃Z : LabelledWord L⦄
    (g : X ⟶ Z) (w : (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed).obj Y ⟶
      (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed).obj Z)
    (hw : (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed).map f ≫ w =
      (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed).map g) :
    ∃! h : Y ⟶ Z, (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed).map h = w ∧ f ≫ h = g := by
  obtain ⟨h, ⟨hh, hfh⟩, hu⟩ := BMInert.bm_isCoCartesian_of_inert f.1 hf g.1 w hw
  refine ⟨⟨h, fun j k hjk => ?_⟩, ⟨hh, Subtype.ext hfh⟩, fun h' hh' =>
    Subtype.ext (hu h'.1 ⟨hh'.1, congrArg Subtype.val hh'.2⟩)⟩
  obtain ⟨i, -, hi, -, -⟩ := BMInert.fibre_eq_singleton_of_inert f.1 hf j
  refine (hlab i j hi).trans (g.2 i k ?_)
  rw [← hfh]
  change h.toAss.toFinPointed.hom.toFun (f.1.toAss.toFinPointed.hom.toFun (some i)) = some k
  exact (congrArg h.toAss.toFinPointed.hom.toFun hi).trans hjk

/-- The section sends edges over inert maps to inert edges. -/
theorem isInertOver_byColour (ha : a ≤ m) (hb : b ≤ m) (e : bmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (bmProj.app _ e).down.hom) :
    IsInertOver (over L ≫ bmProj) ((byColour ha hb).app _ e) := by
  refine ⟨he, ?_⟩
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hedge : (byColour ha hb).app _ (ULift.up (ComposableArrows.mk₁ f) : bmNerve.{u} _⦋1⦌) =
      (ULift.up (ComposableArrows.mk₁ ((byColourFunctor ha hb).map f)) : (total.{u} L) _⦋1⦌) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  rw [hedge]
  refine isCocartesianEdge_uliftFunctor_nerveMap (forget L ⋙ BM.toAss ⋙ Ass.toFinPointed) _
    (existsUnique_of_inert _ he fun i j hij => le_of_eq ?_)
  obtain ⟨i', hfib, -, hlo, hhi⟩ := BMInert.fibre_eq_singleton_of_inert f he j
  obtain rfl : i = i' := List.mem_singleton.1 (hfib ▸ (f.toAss.mem_fibre i j).2 hij)
  change colourLabel a m b (y.lo j) (y.hi j) = colourLabel a m b (x.lo i) (x.hi i)
  rw [hlo, hhi]

end LabelledWord

end SSet

end
