import Canon.Lemmas.InfinityCat.CommutativeModules.ForgetLabels
import Canon.Lemmas.InfinityCat.Proofs.BarCells
import Canon.Lemmas.InfinityCat.Proofs.CutsCriterion
import Canon.Lemmas.InfinityCat.Proofs.FillPoints

/-!
# The bar construction below the fold of two points

Over the fold `⟨2⟩ ⟶ ⟨1⟩` the maps at the position `0` and the null ones that lie over the
identity of `⟨1⟩` are the semi-inert maps out of `⟨2⟩` with an active map to `⟨1⟩`, up to points
that this map forgets.  The bar construction gives a simplicial object among them, and an arrow
into it is a map of the remaining points to cuts; so it is cofinal (compare Lurie, *Higher
algebra*, proof of Theorem 4.5.2.1).

## Main definitions and results

* `InfinityCat.SemiInertOver.foldBar`
* `InfinityCat.SemiInertOver.isCofinal_nerveMap_foldBar`
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat.KanExtension

namespace InfinityCat.SemiInertOver

/-- The fold of two points, as a chain. -/
abbrev foldChain : ComposableArrows FinPtd.{u} 1 :=
  ComposableArrows.mk₁ (FinPtd.fold.{u} 2)

/-- The fold hits every point at every position. -/
theorem exists_foldChain_map {i j : Fin 2} (f : i ⟶ j) (t : Fin (foldChain.{u}.obj j).card) :
    ∃ s, foldChain.{u}.map f s = some t := by
  match i, j, f with
  | 0, 0, f => exact ⟨t, congrFun ((congrArg foldChain.map (Subsingleton.elim f (𝟙 _))).trans
      (foldChain.map_id _)) t⟩
  | 0, 1, f => exact ⟨(0 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
  | 1, 0, f => exact absurd (leOfHom f) (by decide)
  | 1, 1, f => exact ⟨t, congrFun ((congrArg foldChain.map (Subsingleton.elim f (𝟙 _))).trans
      (foldChain.map_id _)) t⟩

/-- The identity of `⟨1⟩` at the position `1`. -/
def foldTop : SemiInertOver foldChain.{u} :=
  ⟨{ left := 1, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩

/-- It is not in the initial part. -/
theorem not_isStartPart_foldTop : ¬ IsStartPart foldTop.{u} := by
  rintro (h | h)
  · exact absurd h (show ¬ ((1 : Fin 2) = 0) by decide)
  · exact Option.some_ne_none (0 : Fin 1) (h (0 : Fin 1))

/-- An object of the bar construction at the position `0`. -/
def foldBarObj (X : (DeltaN.{u} 1)ᵒᵖ) : SemiInertOver foldChain.{u} :=
  ⟨{ left := 0
     right := (DeltaN.cut.{u} 1).obj (op (DeltaN.of (DeltaN.barTarget X.unop)))
     hom := (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom },
    (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).property⟩

/-- All points of the bar construction go to the point. -/
def foldBarToTop (X : (DeltaN.{u} 1)ᵒᵖ) : foldBarObj X ⟶ foldTop :=
  ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := fun _ ↦ some (0 : Fin 1)
      w := by
        funext i
        change some (0 : Fin 1) = ((DeltaN.cutArrow.obj _).obj.hom i).bind _
        rw [DeltaN.cutArrow_bar_hom X.unop i]
        rfl }

/-- A map of the bar construction at the position `0`. -/
def foldBarMap {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) : foldBarObj X ⟶ foldBarObj Y :=
  ObjectProperty.homMk
    { left := 𝟙 _
      right := (DeltaN.cut.{u} 1).map (DeltaN.bar.map f.unop).hom.left.op
      w := (congrArg (· ≫ (foldBarObj Y).obj.hom) (foldChain.map_id 0)).trans
        (DeltaN.cutArrow.map (DeltaN.bar.map f.unop).op).hom.w }

/-- The bar construction among the objects of the initial part over the identity of `⟨1⟩`. -/
def foldBar : (DeltaN.{u} 1)ᵒᵖ ⥤ Below IsStartPart foldTop.{u} where
  obj X := CostructuredArrow.mk (S := ObjectProperty.ι IsStartPart)
    (Y := (⟨foldBarObj X, Or.inl rfl⟩ : ObjectProperty.FullSubcategory IsStartPart))
    (foldBarToTop X)
  map {X Y} f := CostructuredArrow.homMk (ObjectProperty.homMk (foldBarMap f)) (by
    refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) (funext fun p ↦ ?_))
    obtain ⟨x, rfl⟩ := (DeltaN.barNum X.unop).surjective p
    change ((DeltaN.cut.{u} 1).map (DeltaN.bar.map f.unop).hom.left.op _).bind _ = some _
    rw [DeltaN.cut_bar_map]
    rfl)
  map_id X := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _)
      (congrArg (fun g ↦ g.hom.right) ((DeltaN.bar.op ⋙ DeltaN.cutArrow).map_id X)))))
  map_comp {X Y Z} f g := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (congrArg (fun φ ↦ φ.hom.right) ((DeltaN.bar.op ⋙ DeltaN.cutArrow).map_comp f g)))))

/-- The semi-inert maps of the initial part over a map form a small set. -/
instance small_belowStartPart (c : SemiInertOver foldChain.{u}) :
    Small.{0} (Below IsStartPart c) :=
  small_of_injective (β := Σ l : Fin 2, Σ t : ℕ,
      (Fin (foldChain.{u}.obj l).card → Option (Fin t)) × (Fin t → Option (Fin c.obj.right.card)))
    (f := fun a ↦ ⟨a.left.obj.obj.left, a.left.obj.obj.right.card, a.left.obj.obj.hom,
      a.hom.hom.right⟩) (by
      rintro ⟨⟨⟨⟨l, ⟨t⟩, h⟩, _⟩, _⟩, ⟨⟨⟩⟩, g⟩ ⟨⟨⟨⟨l', ⟨t'⟩, h'⟩, _⟩, _⟩, ⟨⟨⟩⟩, g'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [heq_eq_eq, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      congr 1
      exact ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) e))

/-- A map of the fold forgets nothing. -/
theorem foldChain_map_ne_none {l j : Fin 2} (f : l ⟶ j) (i : Fin (foldChain.{u}.obj l).card) :
    foldChain.{u}.map f i ≠ none := by
  match l, j, f, i with
  | 0, 0, f, i =>
    exact fun h ↦ Option.some_ne_none i ((congrFun ((congrArg foldChain.map
      (Subsingleton.elim f (𝟙 _))).trans (foldChain.map_id _)) i).symm.trans h)
  | 0, 1, f, i => exact Option.some_ne_none _
  | 1, 0, f, i => exact absurd (leOfHom f) (by decide)
  | 1, 1, f, i =>
    exact fun h ↦ Option.some_ne_none i ((congrFun ((congrArg foldChain.map
      (Subsingleton.elim f (𝟙 _))).trans (foldChain.map_id _)) i).symm.trans h)

/-- Each of the two stages of the fold has a point. -/
theorem card_foldChain_pos (l : Fin 2) : 0 < (foldChain.{u}.obj l).card := by
  match l with
  | 0 => exact Nat.succ_pos 1
  | 1 => exact Nat.one_pos

/-- A map of the initial part over the identity of `⟨1⟩` has the position `0`, and takes both
points to points over the point. -/
theorem lev_eq_zero_of_hom (b : SemiInertOver foldChain.{u}) (hb : IsStartPart b)
    (g : b ⟶ foldTop) :
    lev b = 0 ∧ ∀ i, ∃ z, b.obj.hom i = some z ∧ g.hom.right z = some (0 : Fin 1) := by
  have key : ∀ i, ∃ z, b.obj.hom i = some z ∧ g.hom.right z = some (0 : Fin 1) := fun i ↦ by
    have e := congrFun g.hom.w i
    change (foldChain.map g.hom.left i).bind _ = (b.obj.hom i).bind g.hom.right at e
    obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.1 (foldChain_map_ne_none g.hom.left i)
    rw [hs] at e
    obtain rfl : s = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact Option.bind_eq_some_iff.1 e.symm
  refine ⟨hb.elim id fun hn ↦ ?_, key⟩
  by_contra
  obtain ⟨z, hz, -⟩ := key ⟨0, card_foldChain_pos b.obj.left⟩
  exact Option.some_ne_none z (hz.symm.trans (hn _))

section

variable {T : FinPtd.{u}} {m : foldChain.{u}.obj 0 ⟶ T} {hm : FinPtd.IsSemiInert m}
  (g : (⟨{ left := 0, right := T, hom := m }, hm⟩ : SemiInertOver foldChain.{u}) ⟶ foldTop)

/-- The object of the initial part over the identity of `⟨1⟩` given by a map. -/
def foldBelow : Below IsStartPart foldTop.{u} :=
  CostructuredArrow.mk (S := ObjectProperty.ι IsStartPart)
    (Y := (⟨⟨{ left := 0, right := T, hom := m }, hm⟩, Or.inl rfl⟩ :
      ObjectProperty.FullSubcategory IsStartPart)) g

variable {g} {X : (DeltaN.{u} 1)ᵒᵖ}

/-- An arrow into the bar construction forgets what the map to the point forgets. -/
theorem right_eq_none_iff (h : foldBelow g ⟶ foldBar.obj X) (p : Fin T.card) :
    h.left.hom.hom.right p = none ↔ g.hom.right p = none := by
  have hw := congrArg (fun φ ↦ φ.hom.right) (CostructuredArrow.w h)
  have e := congrFun hw p
  change (h.left.hom.hom.right p).bind _ = g.hom.right p at e
  rw [← e]
  cases h.left.hom.hom.right p with
  | none => exact iff_of_true rfl rfl
  | some z => exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none (0 : Fin 1))

/-- An arrow into the bar construction takes the two points to the outer cells. -/
theorem right_of_hom (h : foldBelow g ⟶ foldBar.obj X) (i : Fin 2) (z : Fin T.card)
    (hz : m i = some z) :
    h.left.hom.hom.right z =
      some (DeltaN.barNum X.unop (if i = 0 then 0 else Fin.last _)) := by
  have e := congrFun h.left.hom.hom.w i
  change (foldChain.map h.left.hom.hom.left i).bind _ = (m i).bind _ at e
  have e := e.trans ((congrArg (fun o ↦ Option.bind o h.left.hom.hom.right) hz :).trans
    (Option.bind_some _ _))
  refine e.symm.trans ?_
  rw [(congrArg foldChain.map (Subsingleton.elim h.left.hom.hom.left (𝟙 _))).trans
    (foldChain.map_id _)]
  exact DeltaN.cutArrow_bar_hom X.unop i

/-- Arrows into the bar construction with the same map of points agree. -/
theorem foldBelow_hom_ext {h h' : foldBelow g ⟶ foldBar.obj X}
    (e : h.left.hom.hom.right = h'.left.hom.hom.right) : h = h' :=
  CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (CommaMorphism.ext (Subsingleton.elim _ _) e)))

/-- A map of points with these properties is an arrow into the bar construction. -/
theorem exists_hom_foldBar (r : Fin T.card → Option (Fin (DeltaN.numCells
      (DeltaN.barTarget X.unop)))) (h₁ : ∀ p, r p = none ↔ g.hom.right p = none)
    (h₂ : ∀ i : Fin 2, ∀ z, m i = some z →
      r z = some (DeltaN.barNum X.unop (if i = 0 then 0 else Fin.last _)))
    (himg : ∀ i : Fin 2, ∃ z, m i = some z) :
    ∃ h : foldBelow g ⟶ foldBar.obj X, h.left.hom.hom.right = r := by
  let φ : (⟨{ left := 0, right := T, hom := m }, hm⟩ : SemiInertOver foldChain.{u}) ⟶
      foldBarObj X :=
    ObjectProperty.homMk
      { left := 𝟙 _
        right := r
        w := by
          refine (congrArg (· ≫ _) (foldChain.map_id 0)).trans (funext fun i : Fin 2 ↦ ?_)
          obtain ⟨z, hz⟩ := himg i
          change _ = (m i).bind r
          rw [hz, Option.bind_some, h₂ i z hz]
          exact DeltaN.cutArrow_bar_hom X.unop i }
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk φ) ?_, rfl⟩
  refine ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (funext fun p : Fin T.card ↦ ?_))
  change (r p).bind _ = g.hom.right p
  cases hr : r p with
  | none => exact ((h₁ p).1 hr).symm
  | some c =>
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
      (fun e ↦ Option.some_ne_none c (hr.symm.trans ((h₁ p).2 e)))
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hz.symm

end

/-- **The bar construction is cofinal in the initial part over the identity of `⟨1⟩`.** -/
theorem isCofinal_nerveMap_foldBar : IsCofinal (nerveMap foldBar.{u}) := by
  refine isCofinal_nerveMap_of_cutPoints foldBar fun a ↦ ?_
  obtain ⟨hl, himg⟩ := lev_eq_zero_of_hom a.left.obj a.left.property a.hom
  obtain ⟨⟨⟨⟨l, T, m⟩, hm⟩, hstart⟩, ⟨⟨⟩⟩, g⟩ := a
  change l = 0 at hl
  subst hl
  choose z hz hgz using himg
  let K : Fin T.card → Prop := fun p ↦ g.hom.right p = none
  have hinj : Function.Injective z := fun i j e ↦
    hm i j ((hz i).trans ((congrArg some e).trans (hz j).symm))
      (fun h ↦ Option.some_ne_none _ ((hz i).symm.trans h))
  have hK : ∀ i, ¬ K (z i) := fun i h ↦ Option.some_ne_none _ ((hgz i).symm.trans h)
  let ε (X : (DeltaN.{u} 1)ᵒᵖ) (i : Fin 2) : Fin (DeltaN.numCells (DeltaN.barTarget X.unop)) :=
    DeltaN.barNum X.unop (if i = 0 then 0 else Fin.last _)
  let toFill (X : (DeltaN.{u} 1)ᵒᵖ) (h : foldBelow g ⟶ foldBar.obj X) :
      {r : Fin T.card → Option (Fin (DeltaN.numCells (DeltaN.barTarget X.unop))) //
        (∀ p, r p = none ↔ K p) ∧ ∀ i, r (z i) = some (ε X i)} :=
    ⟨h.left.hom.hom.right, right_eq_none_iff h, fun i ↦ right_of_hom h i (z i) (hz i)⟩
  have hbij : ∀ X, Function.Bijective (toFill X) := fun X ↦
    ⟨fun h h' e ↦ foldBelow_hom_ext (congrArg Subtype.val e), fun r ↦ by
      obtain ⟨h, hh⟩ := exists_hom_foldBar r.1 r.2.1 (fun i w hw ↦ by
        obtain rfl : z i = w := Option.some.inj ((hz i).symm.trans hw)
        exact r.2.2 i) fun i ↦ ⟨z i, hz i⟩
      exact ⟨h, Subtype.ext hh⟩⟩
  refine ⟨FreePoints K z, Subtype.finite, fun X ↦
    ((Equiv.ofBijective _ (hbij X)).trans (fillEquiv hinj hK)).trans
      (Equiv.arrowCongr (Equiv.refl _) (DeltaN.barNum X.unop).symm), fun {X Y} f h p ↦ ?_⟩
  have eX := some_fillEquiv hinj hK (toFill X h) p
  have eY := some_fillEquiv hinj hK (toFill Y (h ≫ foldBar.map f)) p
  change (DeltaN.barNum Y.unop).symm (fillEquiv hinj hK (toFill Y (h ≫ foldBar.map f)) p) =
    SimplexCategory.II.map' (f.unop 0).toOrderHom
      ((DeltaN.barNum X.unop).symm (fillEquiv hinj hK (toFill X h) p))
  refine (Equiv.symm_apply_eq _).2 (Option.some.inj (eY.trans ?_))
  change (h.left.hom.hom.right p.1).bind (foldBarMap f).hom.right = _
  refine (congrArg (fun o ↦ Option.bind o (foldBarMap f).hom.right) eX.symm).trans ?_
  refine (Option.bind_some _ _).trans ?_
  obtain ⟨x, hx⟩ := (DeltaN.barNum X.unop).surjective (fillEquiv hinj hK (toFill X h) p)
  refine (congrArg (foldBarMap f).hom.right hx.symm).trans ?_
  refine (DeltaN.cut_bar_map f.unop x).trans (congrArg (fun y ↦ some (DeltaN.barNum Y.unop
    (SimplexCategory.II.map' (f.unop 0).toOrderHom y))) ?_)
  exact ((DeltaN.barNum X.unop).symm_apply_eq.2 hx.symm).symm

end InfinityCat.SemiInertOver
