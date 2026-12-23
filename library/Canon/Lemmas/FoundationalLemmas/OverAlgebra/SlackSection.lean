import Canon.AlgebraicTopology.Quasicategory.Operad.Module
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.InfinityCat.LabelledWords

/-!
# A family of labelled left modules that is slack in the right algebra

For labels `a ≤ m` and `c ≤ m` with `c ≤ b`, every word `Pr(Y, X)` is labelled by its colours,
the colour `a₊` getting the label `c` when `X` has a module letter and `b` when it has none. At
each fixed `X` this is a left module, while along the projection from `(m, a)` to `a` the label
rises from `c` to `b`: as a functor of `X` it does not keep inert maps.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable {L : Type} [Preorder L] {a m b c : L}

/-- The label of the colour `a₊` beside a word: `c` next to a module letter, otherwise `b`. -/
def slackLabel (b c : L) (y : LM) : L :=
  if ∃ j, y.col j = .m then c else b

omit [Preorder L] in
/-- A word with no module letter maps only to words with none. -/
theorem no_module_of_map {y y' : LM} (g : y ⟶ y') (h : ¬ ∃ j, y.col j = .m) :
    ¬ ∃ j, y'.col j = .m := by
  rintro ⟨j, hj⟩
  obtain ⟨N, hN⟩ := g.coloring j
  rw [hj] at hN
  have hm : LM.Color.m ∈ ((LM.Hom.toAss g).fibre j).map y.col := by rw [hN]; simp
  obtain ⟨i, -, hi⟩ := List.mem_map.1 hm
  exact h ⟨i, hi⟩

variable (ha : a ≤ m) (hc : c ≤ m) (hcb : c ≤ b)

include ha hc hcb in
/-- The slack labels grow along the maps `Pr(f, g)`. -/
theorem slack_le {p q : LM × LM} (φ : p ⟶ q) {i : Fin (BM.prFunctor.obj p).n}
    {j : Fin (BM.prFunctor.obj q).n} (h : (BM.prFunctor.map φ).toAss.toFun i = some j) :
    LabelledWord.colourLabel a m (slackLabel b c p.2) ((BM.prFunctor.obj p).lo i)
        ((BM.prFunctor.obj p).hi i) ≤
      LabelledWord.colourLabel a m (slackLabel b c q.2) ((BM.prFunctor.obj q).lo j)
        ((BM.prFunctor.obj q).hi j) := by
  by_cases hp : ∃ t, p.2.col t = .m
  · refine le_trans (le_of_eq ?_) (le_trans (LabelledWord.colourLabel_le ha hc _ h) ?_)
    · rw [slackLabel, if_pos hp]
    · simp only [LabelledWord.colourLabel, slackLabel]
      split_ifs
      all_goals first
        | exact hcb
        | exact le_rfl
  · have hq := no_module_of_map φ.2 hp
    simp only [slackLabel, if_neg hp, if_neg hq]
    have key : ∀ (r : LM × LM), (¬ ∃ t, r.2.col t = .m) → ∀ k : Fin (BM.prFunctor.obj r).n,
        (BM.prFunctor.obj r).lo k = 1 ∧ (BM.prFunctor.obj r).hi k = 1 := by
      intro r hr k
      have hlo : (BM.prFunctor.obj r).lo k = 1 := if_neg fun hk => hr ⟨_, hk⟩
      have hle := (BM.prFunctor.obj r).lo_le_hi k
      rw [hlo] at hle
      exact ⟨hlo, le_antisymm (Fin.le_last _) hle⟩
    rw [(key p hp i).1, (key p hp i).2, (key q hq j).1, (key q hq j).2]

/-- The slack labelling of `Pr`, as a functor. -/
def slackFunctor : LM × LM ⥤ LabelledWord L where
  obj p := ⟨BM.prFunctor.obj p, fun i => LabelledWord.colourLabel a m (slackLabel b c p.2)
    ((BM.prFunctor.obj p).lo i) ((BM.prFunctor.obj p).hi i)⟩
  map φ := ⟨BM.prFunctor.map φ, fun _ _ h => slack_le ha hc hcb φ h⟩
  map_id p := Subtype.ext (BM.prFunctor.map_id p)
  map_comp φ ψ := Subtype.ext (BM.prFunctor.map_comp φ ψ)

/-- The slack labelling of `Pr`, on nerves. -/
def slackMap : lmNerve.{u} ⊗ rmNerve.{u} ⟶ LabelledWord.total.{u} L where
  app k := TypeCat.ofHom fun s : (lmNerve.{u} ⊗ rmNerve.{u} : SSet.{u}).obj k =>
    ULift.up (s.1.down.prod' (s.2.down ⋙ RM.reverse) ⋙ slackFunctor ha hc hcb)
  naturality _ _ _ := by ext; rfl

/-- The slack labelling lies over `Pr`. -/
theorem slackMap_over : slackMap.{u} ha hc hcb ≫ LabelledWord.over L = prNerveMap := rfl

/-- At each object `X` the slack labelling sends inert edges to inert edges. -/
theorem isInertOver_slackMap (X : RM) (e : lmNerve.{u} _⦋1⦌) (he : IsInertOver lmProj e) :
    IsInertOver (LabelledWord.over L ≫ bmProj)
      ((lift (𝟙 _) (const (rmVertex X)) ≫ slackMap ha hc hcb).app _ e) := by
  set φ : ((e.down.obj 0, X.toLM) : LM × LM) ⟶ (e.down.obj 1, X.toLM) :=
    (e.down.map' 0 1, 𝟙 X.toLM)
  have heq : (lift (𝟙 _) (const (rmVertex.{u} X)) ≫ slackMap ha hc hcb).app _ e =
      ULift.up (ComposableArrows.mk₁ ((slackFunctor ha hc hcb).map φ)) := by
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    change (slackFunctor ha hc hcb).map ((e.down.map' 0 1, RM.reverse.map (𝟙 X)) :
      ((e.down.obj 0, X.toLM) : LM × LM) ⟶ (e.down.obj 1, X.toLM)) = _
    rw [RM.reverse.map_id]
    rfl
  have hin : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map (BM.prFunctor.map φ)) :=
    DisjointCopies.inert_prAss_id _ he.1 _
  rw [heq]
  refine ⟨hin, isCocartesianEdge_uliftFunctor_nerveMap
    (LabelledWord.forget L ⋙ BM.toAss ⋙ Ass.toFinPointed) _
    (LabelledWord.existsUnique_of_inert _ hin fun i j hij => le_of_eq ?_)⟩
  obtain ⟨i', hfib, -, hlo, hhi⟩ := BMInert.fibre_eq_singleton_of_inert _ hin j
  obtain rfl : i = i' := List.mem_singleton.1
    (hfib ▸ ((BM.prFunctor.map φ).toAss.mem_fibre i j).2 hij)
  change LabelledWord.colourLabel a m (slackLabel b c X.toLM) _ _ =
    LabelledWord.colourLabel a m (slackLabel b c X.toLM) _ _
  rw [hlo, hhi]

/-- The slack left modules, as a map over `RM^⊗` to `P`. -/
def slackFamily : rmNerve.{u} ⟶ leftModuleFamily (LabelledWord.over.{u} L) :=
  pullback.lift (curry (slackMap ha hc hcb)) (𝟙 _) (by
    rw [← curry_natural_right, slackMap_over, Category.id_comp])

end FoundationalLemmas.OverAlgebra
