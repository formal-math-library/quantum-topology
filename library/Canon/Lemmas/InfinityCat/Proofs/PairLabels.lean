import Canon.Lemmas.InfinityCat.CommutativeModules.Admissible
import Canon.Lemmas.InfinityCat.CommutativeModules.RestrictionShape
import Canon.Lemmas.InfinityCat.Proofs.RestrictionUnique

/-!
# Labels for a pair of modules and for a restricted algebra

Over the step that stays at `⟨1⟩` a semi-inert map out of `⟨2⟩` becomes a labelled map at the
position `0`: the second point is the marked one and the image of the first has the label `1`,
where the algebra at the end sits.  A marked pointed set with a level becomes a null map whose
marked point has the label `1`.  These give the pair `(B, M)` of modules and the restriction of
`B` from an admissible extension of a transport (compare Lurie, *Higher algebra*, proof of
Theorem 4.5.3.1).

## Main definitions

* `InfinityCat.LabelledSemiInert.pairLabel`
* `InfinityCat.LabelledSemiInert.levelLabel`
-/

universe u

open CategoryTheory Simplicial Opposite
open InfinityCat.MarkedPointed

namespace InfinityCat.LabelledSemiInert

/-- The chain that stays at `⟨2⟩`. -/
abbrev pairChain : ComposableArrows FinPtd.{u} 0 :=
  (Functor.const _).obj (FinPtd.of 2)

/-- The second point of a semi-inert map out of `⟨2⟩`, as a map out of `⟨1⟩`. -/
def secondPoint (a : SemiInertOver pairChain.{u}) : FinPtd.of.{u} 1 ⟶ a.obj.right :=
  fun _ ↦ a.obj.hom (1 : Fin 2)

section Mark

variable {X Y : FinPtd.{u}} {x : Option (Fin X.card)} {y : Option (Fin Y.card)}
  {r : Fin X.card → Option (Fin Y.card)} {p : Fin X.card} {p' : Fin Y.card} {l l' : Fin (1 + 1)}

open Classical in
/-- The label `1` at a marked point and a given one elsewhere. -/
noncomputable def markLabel {X : FinPtd.{u}} (x : Option (Fin X.card)) (l : Fin (1 + 1))
    (p : Fin X.card) : Fin (1 + 1) :=
  if x = some p then 1 else l

/-- The label of the marked point. -/
theorem markLabel_self (h : x = some p) : markLabel x l p = 1 :=
  if_pos h

/-- The label of another point. -/
theorem markLabel_of_ne (h : x ≠ some p) : markLabel x l p = l :=
  if_neg h

/-- The given label is the lowest. -/
theorem le_markLabel : l ≤ markLabel x l p := by
  unfold markLabel
  split_ifs
  · exact Fin.le_last _
  · exact le_rfl

/-- Maps that keep the marked point lower no label. -/
theorem markLabel_le (hy : y = x.bind r) (hp : r p = some p') (hl : l ≤ l') :
    markLabel x l p ≤ markLabel y l' p' := by
  by_cases h : x = some p
  · rw [markLabel_self h, markLabel_self (by rw [hy, h]; exact hp)]
  · rw [markLabel_of_ne h]
    exact hl.trans le_markLabel

/-- Maps that keep the marked point and are injective there keep the labels. -/
theorem markLabel_eq (hy : y = x.bind r) (hr : ∀ q, r q = some p' → q = p) (hp : r p = some p')
    (hl : l = l' ∨ x = some p) : markLabel x l p = markLabel y l' p' := by
  by_cases h : x = some p
  · rw [markLabel_self h, markLabel_self (by rw [hy, h]; exact hp)]
  · rw [markLabel_of_ne h, markLabel_of_ne fun h' ↦ h (by
      rw [hy] at h'
      obtain ⟨q, hq, hqp⟩ := Option.bind_eq_some_iff.1 h'
      rw [hq, hr q hqp])]
    exact hl.resolve_right h

end Mark

/-- **A semi-inert map out of `⟨2⟩` as a labelled map out of `⟨1⟩`.** -/
noncomputable def pairLabel :
    SemiInertOver pairChain.{u} ⥤ LabelledSemiInert (pointChain.{u} 1) where
  obj a :=
    { base := ⟨{ left := 0, right := a.obj.right, hom := secondPoint a },
        fun i j _ _ ↦ Subsingleton.elim (α := Fin 1) i j⟩
      label := markLabel (a.obj.hom (0 : Fin 2)) 0
      lev_le_label := fun _ ↦ Fin.zero_le _
      label_eq_of_mem_image := fun _ p hp ↦ markLabel_of_ne fun h ↦ by
        change a.obj.hom (1 : Fin 2) = some p at hp
        have e := a.property (0 : Fin 2) (1 : Fin 2) (h.trans hp.symm)
          (fun h' ↦ Option.some_ne_none p (h.symm.trans h'))
        exact absurd e (show (0 : Fin 2) ≠ 1 by decide) }
  map {a b} g :=
    ⟨ObjectProperty.homMk
      { left := 𝟙 _
        right := g.hom.right
        w := (Category.id_comp _).trans (funext fun _ ↦ congrFun g.hom.w (1 : Fin 2)) },
      fun p p' hp ↦ markLabel_le (congrFun g.hom.w (0 : Fin 2)) hp le_rfl⟩
  map_id a := hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) rfl))
  map_comp f g := hom_ext (ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim _ _) rfl))

/-- An inert arrow gives one that keeps the labels. -/
theorem isInertHom_pairLabel {a b : SemiInertOver pairChain.{u}} (g : a ⟶ b)
    (hg : FinPtd.IsInert g.hom.right) : IsInertHom (pairLabel.map g) :=
  ⟨hg, fun _ p' hp ↦ markLabel_eq (congrFun g.hom.w (0 : Fin 2))
    (fun _ hq ↦ (hg p').unique hq hp) hp (Or.inl rfl), Or.inl rfl⟩

/-- Null maps get constant labels. -/
theorem isPure_pairLabel {a : SemiInertOver pairChain.{u}} (ha : SemiInertOver.IsNull a) :
    IsPure (pairLabel.obj a) := fun p ↦
  markLabel_of_ne fun h ↦ Option.some_ne_none p (h.symm.trans (ha _))

/-- Null maps stay null. -/
theorem isNull_pairLabel {a : SemiInertOver pairChain.{u}} (ha : SemiInertOver.IsNull a) :
    SemiInertOver.IsNull (pairLabel.obj a).base :=
  fun _ ↦ ha (1 : Fin 2)

/-- The null map at a position. -/
abbrev nullBase (a : SemiInertOver (pointChain.{u} 1)) : SemiInertOver (pointChain.{u} 1) :=
  ⟨{ left := a.obj.left, right := a.obj.right, hom := fun _ ↦ none },
    fun i j _ _ ↦ Subsingleton.elim (α := Fin 1) i j⟩

/-- **A marked pointed set with a level as a null labelled map.** -/
noncomputable def levelLabel :
    SemiInertOver (pointChain.{u} 1) ⥤ LabelledSemiInert (pointChain.{u} 1) where
  obj a :=
    { base := nullBase a
      label := markLabel (a.obj.hom (0 : Fin 1)) a.obj.left
      lev_le_label := fun _ ↦ le_markLabel
      label_eq_of_mem_image := fun _ p hp ↦ absurd hp.symm (Option.some_ne_none p) }
  map g :=
    ⟨ObjectProperty.homMk
      { left := g.hom.left
        right := g.hom.right
        w := funext fun _ ↦ rfl },
      fun _ _ hp ↦ markLabel_le (congrFun g.hom.w (0 : Fin 1)) hp (leOfHom g.hom.left)⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

/-- An inert arrow at one position, or onto the marked points, gives one that keeps the
labels. -/
theorem isInertHom_levelLabel {a b : SemiInertOver (pointChain.{u} 1)} (g : a ⟶ b)
    (hg : FinPtd.IsInert g.hom.right)
    (hl : a.obj.left = b.obj.left ∨
      ∀ p, g.hom.right p ≠ none → a.obj.hom (0 : Fin 1) = some p) :
    IsInertHom (levelLabel.map g) :=
  ⟨hg, fun p p' hp ↦ markLabel_eq (congrFun g.hom.w (0 : Fin 1))
    (fun _ hq ↦ (hg p').unique hq hp) hp
    (hl.imp id fun h ↦ h p fun h' ↦ Option.some_ne_none p' (hp.symm.trans h')),
    Or.inr fun _ ↦ rfl⟩

/-- At the position `1` and at the null maps the labels are constant. -/
theorem isPure_levelLabel {a : SemiInertOver (pointChain.{u} 1)}
    (ha : a.obj.left = 1 ∨ SemiInertOver.IsNull a) : IsPure (levelLabel.obj a) := fun p ↦ by
  change markLabel (a.obj.hom (0 : Fin 1)) a.obj.left p = a.obj.left
  by_cases h : a.obj.hom (0 : Fin 1) = some p
  · rw [markLabel_self h]
    exact (ha.resolve_right fun hn ↦ Option.some_ne_none p (h.symm.trans (hn _))).symm
  · exact markLabel_of_ne h

end InfinityCat.LabelledSemiInert
