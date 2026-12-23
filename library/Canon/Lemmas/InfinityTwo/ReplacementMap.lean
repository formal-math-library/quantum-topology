import Canon.Lemmas.InfinityCat.RelativeNerveConstantsOn
import Canon.Lemmas.InfinityTwo.DiagramsOfShapes

/-!
# The map to the replacement

A simplex of the level `n` of `T` has a restriction for each operator to `n`. These restrictions
form a diagram of the shape of the standard simplex, and so a simplex of the replacement of `T`.

## Main definitions and results

* `AdditionalLemmas.InfinityTwo.restrictionFamily`: the restrictions of the simplices of a level.
* `AdditionalLemmas.InfinityTwo.exists_toReplacement`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherFusion
open InfinityCat.Monadicity

noncomputable section

namespace AdditionalLemmas.InfinityTwo

variable {T : SimplicialObject SSet.{u}} {n : SimplexCategory}

variable (T) in
/-- The restriction of the level `n` of `T` to the last simplex of a chain. -/
def lastRestriction (k : SimplexCategory)
    (a : ComposableArrows (stdSimplex.obj n : SSet.{u}).Elements k.len) :
    T.obj (op n) ⟶ T.obj (a.obj (Fin.last k.len)).1 :=
  T.map (stdSimplex.objEquiv (a.obj (Fin.last k.len)).2).op

/-- The restrictions to the last simplices are compatible with the operators. -/
theorem lastRestriction_comp {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : (nerve (stdSimplex.obj n : SSet.{u}).Elements).obj (op k)) :
    lastRestriction T l ((nerve (stdSimplex.obj n : SSet.{u}).Elements).map ψ.op a) ≫
      (seqDiagram T).map (lastTransition (simplicesProj (stdSimplex.obj n)) ψ a) =
        lastRestriction T k a := by
  have h : lastTransition (simplicesProj (stdSimplex.obj n)) ψ a =
    AsSmall.up.map (a.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))).1 :=
      Category.id_comp _
  rw [h]
  refine (T.map_comp _ _).symm.trans (congrArg T.map ?_)
  exact congrArg (fun z => (stdSimplex.objEquiv z).op)
    (a.map (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))).2

variable (T n) in
/-- The family of the restrictions of the simplices of a level. -/
def restrictionFamily :
    nerve (stdSimplex.obj n : SSet.{u}).Elements ⊗ T.obj (op n) ⟶ totalSpace T :=
  (InfinityCat.RelativeNerve.constantsFamily (F := seqDiagram T) (simplicesProj (stdSimplex.obj n))
    (lastRestriction T) lastRestriction_comp).toHom

/-- The family of the restrictions lies over the operators. -/
theorem restrictionFamily_proj :
    restrictionFamily T n ≫ totalSpace.proj T = fst _ _ ≫ simplicesProj (stdSimplex.obj n) :=
  Family.toHom_proj _

/-- The family of the restrictions sends the arrows between simplices to coCartesian edges. -/
theorem isCoCartesianEdge_restrictionFamily (hT : ∀ a, Quasicategory (T.obj a))
    (e : (nerve (stdSimplex.obj n : SSet.{u}).Elements) _⦋1⦌) (x : (T.obj (op n)) _⦋0⦌) :
    InfinityCat.IsCoCartesianEdge (totalSpace.proj T)
      ((restrictionFamily T n).app _ (e, (T.obj (op n)).σ 0 x)) := by
  refine isCoCartesianEdge_proj (fun i => hT _) _ ?_
  have h := congrArg (fun φ : Family _ _ => φ.val ⦋1⦌ (e, (T.obj (op n)).σ 0 x))
    (InfinityCat.RelativeNerve.constantsFamily (F := seqDiagram T)
      (simplicesProj (stdSimplex.obj n)) (lastRestriction T) lastRestriction_comp).ofHom_toHom
  have h' := σ_naturality_apply (lastRestriction T ⦋1⦌ e) 0 x
  exact ⟨(Edge.InvStruct.invStructId _).ofEq (h.trans h').symm⟩

/-- The families of restrictions are compatible with the operators. -/
theorem restrictionFamily_naturality {m : SimplexCategory} (θ : m ⟶ n) :
    nerve (stdSimplex.obj m : SSet.{u}).Elements ◁ T.map θ.op ≫ restrictionFamily T m =
      simplicesMap (SSet.stdSimplex.map θ) ▷ T.obj (op n) ≫ restrictionFamily T n := by
  refine hom_ext (F := seqDiagram T) (b := fst _ _ ≫ simplicesProj (stdSimplex.obj m)) ?_ ?_
    fun k a => ?_
  · rw [Category.assoc]
    exact (congrArg (_ ≫ ·) restrictionFamily_proj).trans (whiskerLeft_fst_assoc _ _ _)
  · rw [Category.assoc]
    exact (congrArg (_ ≫ ·) restrictionFamily_proj).trans (whiskerRight_fst_assoc _ _ _)
  · have h (n : SimplexCategory) := (InfinityCat.RelativeNerve.constantsFamily (F := seqDiagram T)
      (simplicesProj (stdSimplex.obj n)) (lastRestriction T) lastRestriction_comp).ofHom_toHom
    refine Eq.trans (b := (lastRestriction T k a.1).app (op k) ((T.map θ.op).app (op k) a.2)) ?_ ?_
    · exact congrArg (fun φ : Family _ _ => φ.val k (a.1, (T.map θ.op).app (op k) a.2)) (h m)
    · refine Eq.trans ?_ (congrArg (fun φ : Family _ _ => φ.val k ((simplicesMap
        (SSet.stdSimplex.map θ)).app (op k) a.1, a.2)) (h n)).symm
      have h' : T.map θ.op ≫ lastRestriction T k a.1 = lastRestriction T k
          ((simplicesMap (SSet.stdSimplex.map θ)).app (op k) a.1) := (T.map_comp _ _).symm
      exact congrArg
        (fun g : T.obj (op n) ⟶ T.obj (a.1.obj (Fin.last k.len)).1 => g.app (op k) a.2) h'

variable (T n) in
/-- The family of maps of a level of the replacement. -/
def levelFamily : (replacement T).obj (op n) ⟶
    (ihom (nerve (stdSimplex.obj n : SSet.{u}).Elements)).obj (totalSpace T) :=
  (InfinityCat.coCartesianSections (totalSpace.proj T)
    (fst _ Δ[0] ≫ simplicesProj (stdSimplex.obj n))).ι ≫ fst _ _

/-- The families of maps are compatible with the operators. -/
theorem map_levelFamily {m : SimplexCategory} (θ : m ⟶ n) :
    (replacement T).map θ.op ≫ levelFamily T m = levelFamily T n ≫
      (MonoidalClosed.pre (simplicesMap (SSet.stdSimplex.map θ))).app (totalSpace T) := by
  have := InfinityCat.coCartesianSectionsRestrictTo_ι (q := totalSpace.proj T) (simplicesMap
    (SSet.stdSimplex.map θ)) (simplicesMap_proj (SSet.stdSimplex.map θ))
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst _ _) this).trans ?_)
  rw [Category.assoc, whiskerRight_fst]
  exact (Category.assoc _ _ _).symm

/-- Maps to a level of the replacement are determined by their families. -/
theorem replacement_hom_ext {B : SSet.{u}} {f g : B ⟶ (replacement T).obj (op n)}
    (h : f ≫ levelFamily T n = g ≫ levelFamily T n) : f = g :=
  InfinityCat.coCartesianSections_hom_ext (congrArg MonoidalClosed.uncurry h)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- **The map to the replacement.** It sends a simplex of a level to the diagram of its
restrictions. -/
theorem exists_toReplacement (hT : ∀ a, Quasicategory (T.obj a)) :
    ∃ c : T ⟶ replacement T, ∀ n : SimplexCategory,
      c.app (op n) ≫ levelFamily T n = MonoidalClosed.curry (restrictionFamily T n) := by
  have h (n : SimplexCategory) : ∃ c : T.obj (op n) ⟶ (replacement T).obj (op n),
      c ≫ levelFamily T n = MonoidalClosed.curry (restrictionFamily T n) := by
    obtain ⟨c, hc, -⟩ := InfinityCat.exists_hom_coCartesianSections (q := totalSpace.proj T)
      (g := fst _ Δ[0] ≫ simplicesProj (stdSimplex.obj n)) (restrictionFamily T n)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (restrictionFamily_proj.trans
        (whiskerLeft_fst_assoc _ _ _).symm) (isCoCartesianEdge_restrictionFamily hT)
    exact ⟨c, (MonoidalClosed.curry_uncurry _).symm.trans (congrArg MonoidalClosed.curry hc)⟩
  choose c hc using h
  refine ⟨{ app := fun a => c a.unop, naturality := fun a b θ => replacement_hom_ext ?_ }, hc⟩
  have e : (replacement T).map θ ≫ levelFamily T b.unop = _ := map_levelFamily θ.unop
  rw [Category.assoc, Category.assoc, e, reassoc_of% (hc a.unop), hc b.unop,
    MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left]
  exact congrArg MonoidalClosed.curry (restrictionFamily_naturality θ.unop)

end AdditionalLemmas.InfinityTwo
