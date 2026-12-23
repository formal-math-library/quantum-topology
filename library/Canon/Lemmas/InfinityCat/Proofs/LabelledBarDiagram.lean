import Canon.Lemmas.InfinityCat.KanExtension.Extension
import Canon.Lemmas.InfinityCat.Proofs.BarCells
import Canon.Lemmas.InfinityCat.Proofs.CutsCriterion
import Canon.Lemmas.InfinityCat.Proofs.FillPoints
import Canon.Lemmas.InfinityCat.Proofs.PairLabels

/-!
# The labelled bar construction of a change of algebras

Over the step that stays at `⟨1⟩` the labelled maps of the initial part with a map to the
identity of `⟨1⟩` at the position `1` are those with points labelled `0` and `1` and one marked
point.  The bar construction of a pair gives a simplicial object among them, its first cell
labelled `1` and its last one marked; an arrow into it is a map to cuts of the other points with
the label `0`, so it is cofinal (compare Lurie, *Higher algebra*, proof of Theorem 4.5.3.1).

## Main definitions and results

* `InfinityCat.LabelledSemiInert.labelBar`
* `InfinityCat.LabelledSemiInert.isCofinal_nerveMap_labelBar`
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat.KanExtension InfinityCat.MarkedPointed

noncomputable section

namespace InfinityCat.LabelledSemiInert

/-- The bar construction as semi-inert maps out of `⟨2⟩`. -/
def pairBar : (DeltaN.{u} 1)ᵒᵖ ⥤ SemiInertOver pairChain.{u} where
  obj X := ⟨{ left := 0
              right := (DeltaN.cut.{u} 1).obj (op (DeltaN.of (DeltaN.barTarget X.unop)))
              hom := (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom },
    (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).property⟩
  map f := ObjectProperty.homMk
    { left := 𝟙 _
      right := (DeltaN.cut.{u} 1).map (DeltaN.bar.map f.unop).hom.left.op
      w := (DeltaN.cutArrow.map (DeltaN.bar.map f.unop).op).hom.w }
  map_id X := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun g ↦ g.hom.right) ((DeltaN.bar.op ⋙ DeltaN.cutArrow).map_id X)))
  map_comp f g := ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (congrArg (fun φ ↦ φ.hom.right) ((DeltaN.bar.op ⋙ DeltaN.cutArrow).map_comp f g)))

/-- They are the semi-inert maps of the bar construction. -/
theorem pairBar_toArrows :
    pairBar.{u} ⋙ SemiInertOver.toArrows pairChain =
      DeltaN.bar.{u}.op ⋙ DeltaN.cutArrow.{u} :=
  CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ heq_of_eq
    (ObjectProperty.hom_ext _ (Arrow.hom_ext _ _ rfl rfl))

/-- The identity of `⟨1⟩` at the position `1`. -/
def topBase : SemiInertOver (pointChain.{u} 1) :=
  ⟨{ left := 1, right := FinPtd.of 1, hom := 𝟙 _ }, FinPtd.isSemiInert_id _⟩

/-- The identity of `⟨1⟩` at the position `1`, with its label. -/
abbrev top : LabelledSemiInert (pointChain.{u} 1) :=
  (ofSemiInert _).obj topBase

/-- It is not in the initial part. -/
theorem not_isInitialPart_top : ¬ IsInitialPart top.{u} := by
  rintro (h | h)
  · exact absurd h (show ¬ ((1 : Fin (1 + 1)) = 0) by decide)
  · exact Option.some_ne_none (0 : Fin 1) (h (0 : Fin 1))

/-- All cells go to the point. -/
def pairBarToTop (X : (DeltaN.{u} 1)ᵒᵖ) : pairLabel.obj (pairBar.obj X) ⟶ top :=
  ⟨ObjectProperty.homMk
    { left := homOfLE (Fin.zero_le _)
      right := fun _ ↦ some (0 : Fin 1)
      w := by
        refine (Category.id_comp _).trans (funext fun i ↦ ?_)
        change some i = ((DeltaN.cutArrow.obj _).obj.hom (1 : Fin 2)).bind _
        rw [DeltaN.cutArrow_bar_hom X.unop (1 : Fin 2)]
        exact congrArg some (Subsingleton.elim (α := Fin 1) _ _) },
    fun _ _ _ ↦ Fin.le_last _⟩

/-- **The labelled bar construction.** -/
def labelBar : (DeltaN.{u} 1)ᵒᵖ ⥤ Below IsInitialPart top.{u} where
  obj X := CostructuredArrow.mk (S := ObjectProperty.ι IsInitialPart)
    (Y := (⟨pairLabel.obj (pairBar.obj X), Or.inl rfl⟩ :
      ObjectProperty.FullSubcategory (IsInitialPart (σ := pointChain.{u} 1))))
    (pairBarToTop X)
  map {X Y} f := CostructuredArrow.homMk (ObjectProperty.homMk (pairLabel.map (pairBar.map f)))
    (hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (funext fun p ↦ by
        obtain ⟨x, rfl⟩ := (DeltaN.barNum X.unop).surjective p
        change ((DeltaN.cut.{u} 1).map (DeltaN.bar.map f.unop).hom.left.op _).bind _ = some _
        rw [DeltaN.cut_bar_map]
        rfl))))
  map_id X := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((congrArg pairLabel.map (pairBar.map_id X)).trans (pairLabel.map_id _)))
  map_comp f g := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((congrArg pairLabel.map (pairBar.map_comp f g)).trans (pairLabel.map_comp _ _)))

/-- The labelled maps of the initial part over one map form a small set. -/
instance small_belowInitialPart (c : LabelledSemiInert (pointChain.{u} 1)) :
    Small.{0} (Below IsInitialPart c) :=
  small_of_injective (β := Σ l : Fin (1 + 1), Σ t : ℕ,
      (Fin ((pointChain.{u} 1).obj l).card → Option (Fin t)) × (Fin t → Fin (1 + 1)) ×
        (Fin t → Option (Fin c.base.obj.right.card)))
    (f := fun a ↦ ⟨a.left.obj.base.obj.left, a.left.obj.base.obj.right.card,
      a.left.obj.base.obj.hom, a.left.obj.label, a.hom.toHom.hom.right⟩) (by
      rintro ⟨⟨⟨⟨⟨l, ⟨t⟩, h⟩, _⟩, lb, _, _⟩, _⟩, ⟨⟨⟩⟩, g⟩
        ⟨⟨⟨⟨⟨l', ⟨t'⟩, h'⟩, _⟩, lb', _, _⟩, _⟩, ⟨⟨⟩⟩, g'⟩ e
      simp only [Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [heq_eq_eq, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      simp only [heq_eq_eq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, e⟩ := e
      congr 1
      exact hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) e)))

/-- A map of the initial part to the identity of `⟨1⟩` has the position `0` and takes the marked
point to the point. -/
theorem lev_eq_zero_of_hom_top (b : LabelledSemiInert (pointChain.{u} 1)) (hb : IsInitialPart b)
    (g : b ⟶ top) :
    b.base.obj.left = 0 ∧
      ∃ z, b.base.obj.hom (0 : Fin 1) = some z ∧ g.toHom.hom.right z = some (0 : Fin 1) := by
  have e := congrFun g.toHom.hom.w (0 : Fin 1)
  change some (0 : Fin 1) = (b.base.obj.hom (0 : Fin 1)).bind g.toHom.hom.right at e
  obtain ⟨z, hz, hgz⟩ := Option.bind_eq_some_iff.1 e.symm
  exact ⟨hb.resolve_right fun h ↦ Option.some_ne_none z (hz.symm.trans (h _)), z, hz, hgz⟩

section

variable {T : FinPtd.{u}} {m : FinPtd.of.{u} 1 ⟶ T} {ℓ : Fin T.card → Fin (1 + 1)}
  {hm : FinPtd.IsSemiInert m} {h₁ : ∀ z, (0 : Fin (1 + 1)) ≤ ℓ z}
  {h₂ : ∀ i z, m i = some z → ℓ z = 0}
  (g : (⟨⟨{ left := 0, right := T, hom := m }, hm⟩, ℓ, h₁, h₂⟩ :
    LabelledSemiInert (pointChain.{u} 1)) ⟶ top)

/-- The object of the initial part over the identity of `⟨1⟩` given by a map. -/
def labelBelowTop : Below IsInitialPart top.{u} :=
  CostructuredArrow.mk (S := ObjectProperty.ι IsInitialPart)
    (Y := (⟨⟨⟨{ left := 0, right := T, hom := m }, hm⟩, ℓ, h₁, h₂⟩, Or.inl rfl⟩ :
      ObjectProperty.FullSubcategory (IsInitialPart (σ := pointChain.{u} 1)))) g

variable {g} {X : (DeltaN.{u} 1)ᵒᵖ}

/-- An arrow into the bar construction forgets what the map to the point forgets. -/
theorem label_right_eq_none_iff (h : labelBelowTop g ⟶ labelBar.obj X) (p : Fin T.card) :
    h.left.hom.toHom.hom.right p = none ↔ g.toHom.hom.right p = none := by
  have e := congrFun (congrArg (fun φ ↦ φ.toHom.hom.right) (CostructuredArrow.w h)) p
  change (h.left.hom.toHom.hom.right p).bind _ = g.toHom.hom.right p at e
  rw [← e]
  cases h.left.hom.toHom.hom.right p with
  | none => exact iff_of_true rfl rfl
  | some z => exact iff_of_false (Option.some_ne_none _) (Option.some_ne_none (0 : Fin 1))

/-- An arrow into the bar construction takes the marked point to the last cell. -/
theorem label_right_marked (h : labelBelowTop g ⟶ labelBar.obj X) (z : Fin T.card)
    (hz : m (0 : Fin 1) = some z) :
    h.left.hom.toHom.hom.right z = some (DeltaN.barNum X.unop (Fin.last _)) := by
  have e := congrFun h.left.hom.toHom.hom.w (0 : Fin 1)
  change (DeltaN.cutArrow.obj _).obj.hom (1 : Fin 2) = (m (0 : Fin 1)).bind _ at e
  have e := e.trans ((congrArg (fun o ↦ Option.bind o h.left.hom.toHom.hom.right) hz :).trans
    (Option.bind_some _ _))
  exact e.symm.trans (DeltaN.cutArrow_bar_hom X.unop (1 : Fin 2))

/-- An arrow into the bar construction takes the points with the label `1` to the first cell. -/
theorem label_right_one (h : labelBelowTop g ⟶ labelBar.obj X) (p : Fin T.card)
    (hp : ℓ p = 1) (hg : g.toHom.hom.right p ≠ none) :
    h.left.hom.toHom.hom.right p = some (DeltaN.barNum X.unop 0) := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun e ↦ hg ((label_right_eq_none_iff h p).1 e)
  have hle := h.left.hom.label_le p c hc
  change ℓ p ≤ markLabel
    ((DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom (0 : Fin 2)) 0 c at hle
  by_cases hc0 : (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom (0 : Fin 2) = some c
  · exact hc.trans (hc0.symm.trans (DeltaN.cutArrow_bar_hom X.unop (0 : Fin 2)))
  · rw [markLabel_of_ne hc0, hp] at hle
    exact absurd hle (by decide)

/-- A map of points with these properties is an arrow into the bar construction. -/
theorem exists_hom_labelBar (r : Fin T.card → Option (Fin (DeltaN.numCells
      (DeltaN.barTarget X.unop)))) (h₀ : ∀ p, r p = none ↔ g.toHom.hom.right p = none)
    (hmark : ∀ z, m (0 : Fin 1) = some z → r z = some (DeltaN.barNum X.unop (Fin.last _)))
    (hone : ∀ p, g.toHom.hom.right p ≠ none → ℓ p = 1 → r p = some (DeltaN.barNum X.unop 0))
    (himg : ∃ z, m (0 : Fin 1) = some z) :
    ∃ h : labelBelowTop g ⟶ labelBar.obj X, h.left.hom.toHom.hom.right = r := by
  let φ : (⟨⟨{ left := 0, right := T, hom := m }, hm⟩, ℓ, h₁, h₂⟩ :
      LabelledSemiInert (pointChain.{u} 1)) ⟶ pairLabel.obj (pairBar.obj X) :=
    ⟨ObjectProperty.homMk
      { left := 𝟙 _
        right := r
        w := by
          refine (Category.id_comp _).trans (funext fun i : Fin 1 ↦ ?_)
          obtain rfl : i = 0 := Subsingleton.elim _ _
          obtain ⟨z, hz⟩ := himg
          change (DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom (1 : Fin 2) =
            (m (0 : Fin 1)).bind r
          rw [hz, Option.bind_some, hmark z hz]
          exact DeltaN.cutArrow_bar_hom X.unop (1 : Fin 2) },
      fun p c hc ↦ by
        change ℓ p ≤ markLabel
          ((DeltaN.cutArrow.obj (op (DeltaN.bar.obj X.unop))).obj.hom (0 : Fin 2)) 0 c
        change r p = some c at hc
        rcases Fin.eq_zero_or_eq_succ (ℓ p) with hp | ⟨j, hp⟩
        · rw [hp]
          exact Fin.zero_le _
        · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
          have hg : g.toHom.hom.right p ≠ none := fun e ↦
            Option.some_ne_none c (hc.symm.trans ((h₀ p).2 e))
          rw [markLabel_self ((DeltaN.cutArrow_bar_hom X.unop (0 : Fin 2)).trans
            ((hone p hg hp).symm.trans hc))]
          exact Fin.le_last _⟩
  refine ⟨CostructuredArrow.homMk (ObjectProperty.homMk φ) ?_, rfl⟩
  refine hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
    (funext fun p : Fin T.card ↦ ?_)))
  change (r p).bind _ = g.toHom.hom.right p
  cases hr : r p with
  | none => exact ((h₀ p).1 hr).symm
  | some c =>
    obtain ⟨z, hz⟩ := Option.ne_none_iff_exists'.1
      (fun e ↦ Option.some_ne_none c (hr.symm.trans ((h₀ p).2 e)))
    obtain rfl : z = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact hz.symm

/-- The points whose values an arrow into the bar construction does not choose: the marked point
and the kept points with the label `1`. -/
abbrev BoundPoints (g : (⟨⟨{ left := 0, right := T, hom := m }, hm⟩, ℓ, h₁, h₂⟩ :
    LabelledSemiInert (pointChain.{u} 1)) ⟶ top) (z : Fin T.card) : Type :=
  {p : Fin T.card // ¬ g.toHom.hom.right p = none ∧ (ℓ p = 1 ∨ p = z)}

/-- An arrow into the bar construction takes the marked point to the last and the other bound
points to the first cell. -/
theorem label_right_bound {z : Fin T.card} (hz : m (0 : Fin 1) = some z)
    (h : labelBelowTop g ⟶ labelBar.obj X) (i : BoundPoints g z) :
    h.left.hom.toHom.hom.right i.1 =
      some (DeltaN.barNum X.unop (if i.1 = z then Fin.last _ else 0)) := by
  by_cases hi : i.1 = z
  · rw [if_pos hi, hi]
    exact label_right_marked h z hz
  · rw [if_neg hi]
    exact label_right_one h i.1 (i.2.2.resolve_right hi) i.2.1

/-- The arrows into the bar construction are the maps forgetting what the map to the point forgets
with these values at the bound points. -/
theorem bijective_label_right {z : Fin T.card} (hz : m (0 : Fin 1) = some z)
    (hgz : ¬ g.toHom.hom.right z = none) :
    Function.Bijective fun h : labelBelowTop g ⟶ labelBar.obj X ↦
      (⟨h.left.hom.toHom.hom.right, label_right_eq_none_iff h, label_right_bound hz h⟩ :
        {r : Fin T.card → Option (Fin (DeltaN.numCells (DeltaN.barTarget X.unop))) //
          (∀ p, r p = none ↔ g.toHom.hom.right p = none) ∧ ∀ i : BoundPoints g z,
            r i.1 = some (DeltaN.barNum X.unop (if i.1 = z then Fin.last _ else 0))}) := by
  refine ⟨fun h h' e ↦ CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ (hom_ext
    (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _)
      (congrArg Subtype.val e))))), fun r ↦ ?_⟩
  obtain ⟨h, hh⟩ := exists_hom_labelBar r.1 r.2.1
    (fun w hw ↦ by
      obtain rfl : z = w := Option.some.inj (hz.symm.trans hw)
      exact (r.2.2 ⟨z, hgz, Or.inr rfl⟩).trans
        (congrArg (fun c ↦ some (DeltaN.barNum X.unop c)) (if_pos rfl)))
    (fun p hp hℓ ↦ (r.2.2 ⟨p, hp, Or.inl hℓ⟩).trans
      (congrArg (fun c ↦ some (DeltaN.barNum X.unop c)) (if_neg fun e : p = z ↦ absurd
        (hℓ.symm.trans ((congrArg ℓ e).trans (h₂ _ _ hz)))
        (show (1 : Fin (1 + 1)) ≠ 0 by decide))))
    ⟨z, hz⟩
  exact ⟨h, Subtype.ext hh⟩

end

open Classical in
/-- **The labelled bar construction is cofinal in the initial part over the identity of `⟨1⟩`.** -/
theorem isCofinal_nerveMap_labelBar : IsCofinal (nerveMap labelBar.{u}) := by
  refine isCofinal_nerveMap_of_cutPoints labelBar fun a ↦ ?_
  obtain ⟨hl, z, hz, hgz⟩ := lev_eq_zero_of_hom_top a.left.obj a.left.property a.hom
  obtain ⟨⟨⟨⟨⟨l, T, m⟩, hm⟩, ℓ, h₁, h₂⟩, hstart⟩, ⟨⟨⟩⟩, g⟩ := a
  change l = 0 at hl
  subst hl
  change m (0 : Fin 1) = some z at hz
  have hinj : Function.Injective (Subtype.val : BoundPoints g z → Fin T.card) :=
    Subtype.val_injective
  have hK : ∀ i : BoundPoints g z, ¬ g.toHom.hom.right i.1 = none := fun i ↦ i.2.1
  have hgz' : ¬ g.toHom.hom.right z = none := fun h ↦ Option.some_ne_none _ (hgz.symm.trans h)
  refine ⟨FreePoints (fun p ↦ g.toHom.hom.right p = none) Subtype.val, Subtype.finite, fun X ↦
    ((Equiv.ofBijective _ (bijective_label_right (X := X) hz hgz')).trans
      (fillEquiv hinj hK)).trans
      (Equiv.arrowCongr (Equiv.refl _) (DeltaN.barNum X.unop).symm), fun {X Y} f h p ↦ ?_⟩
  let RX := Equiv.ofBijective _ (bijective_label_right (X := X) hz hgz') h
  let RY := Equiv.ofBijective _ (bijective_label_right (X := Y) hz hgz') (h ≫ labelBar.map f)
  have eX := some_fillEquiv hinj hK RX p
  have eY := some_fillEquiv hinj hK RY p
  change (DeltaN.barNum Y.unop).symm (fillEquiv hinj hK RY p) =
    SimplexCategory.II.map' (f.unop 0).toOrderHom
      ((DeltaN.barNum X.unop).symm (fillEquiv hinj hK RX p))
  refine (Equiv.symm_apply_eq _).2 (Option.some.inj (eY.trans ?_))
  change (h.left.hom.toHom.hom.right p.1).bind (pairBar.map f).hom.right = _
  refine (congrArg (fun o ↦ Option.bind o (pairBar.map f).hom.right) eX.symm).trans ?_
  refine (Option.bind_some _ _).trans ?_
  obtain ⟨x, hx⟩ := (DeltaN.barNum X.unop).surjective (fillEquiv hinj hK RX p)
  refine (congrArg (pairBar.map f).hom.right hx.symm).trans ?_
  refine (DeltaN.cut_bar_map f.unop x).trans (congrArg (fun y ↦ some (DeltaN.barNum Y.unop
    (SimplexCategory.II.map' (f.unop 0).toOrderHom y))) ?_)
  exact ((DeltaN.barNum X.unop).symm_apply_eq.2 hx.symm).symm

end InfinityCat.LabelledSemiInert
