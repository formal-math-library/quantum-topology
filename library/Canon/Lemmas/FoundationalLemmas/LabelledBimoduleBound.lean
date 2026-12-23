import Canon.Lemmas.InfinityCat.LabelledBimodules
import Canon.Lemmas.SSet.HornStdSimplex
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.RightCut

/-!
# The right bound on a bimodule of labelled words

In the labelled words over `BM^⊗`, a right module among the left modules over the algebra of `a`
has a label `x` on the algebra letters of `RM^⊗` that is at most the label `m` of its underlying
module. So a bimodule over `a` and `b` has `b ≤ m`, and the two algebras cannot be interchanged.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.LabelledBimodules.Bound

open SSet SSet.LabelledBimodules
open SSet.LabelledWord (over total vertexLab)

variable {L : Type} [Preorder L]

/-- The word of an algebra letter and a module letter of `RM^⊗`. -/
abbrev pairX : RM := LM.revRM.obj (LM.tuple 1)

/-- The word of one algebra letter of `RM^⊗`. -/
abbrev algX : RM := LM.revRM.obj (LM.ofColor .a)

/-- The word of one module letter of `RM^⊗`. -/
abbrev modY : RM := LM.revRM.obj (LM.ofColor .m)

/-- The inert map to the algebra letter. -/
abbrev toAlg : pairX ⟶ algX := LM.revRM.map (LM.inertA 0)

/-- The action map to the module letter. -/
abbrev toMod : pairX ⟶ modY := LM.revRM.map (LM.act 1)

/-- The edge of a map of `RM^⊗`. -/
abbrev rmArrow {x y : RM} (f : x ⟶ y) : rmNerve.{0} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ f)

/-- The map to the algebra letter is inert. -/
theorem isInertOver_toAlg : IsInertOver rmProj.{0} (rmArrow toAlg) := by
  rw [RMCocartesian.isInertOver_rmProj_iff]
  intro j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  refine ⟨some (0 : Fin 2), rfl, fun o ho => ?_⟩
  change Option (Fin 2) at o
  rcases o with _ | i
  · cases toAlg.toAss.toFinPointed.hom.map_point.symm.trans ho
  · have hi : i ∈ toAlg.toAss.fibre (0 : Fin 1) := (toAlg.toAss.mem_fibre i (0 : Fin 1)).2 ho
    exact congrArg some (List.mem_singleton.1 hi)

/-- The projection of a word of `LM^⊗` to one of its module letters. -/
def projM {t : LM} (i : Fin t.n) (h : t.col i = .m) : t ⟶ LM.ofColor .m :=
  ⟨Ass.ofOrdering [i] (List.nodup_singleton _), fun _ =>
    (LM.IsColoring.singleton t.col i).of_eq h⟩

variable {a m : L}

/-- The map on `LM^⊗ × K` of a map to the left modules. -/
def modMap {K : SSet.{0}} (w : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a)) :
    lmNerve.{0} ⊗ K ⟶ total.{0} L :=
  uncurry (w ≫ leftModuleOperadOver.toLeftModule _ _ ≫ (relativeLeftModuleOperad _).ι ≫
    pullback.fst _ _)

/-- The map of a restriction. -/
theorem modMap_comp {J K : SSet.{0}} (χ : J ⟶ K)
    (w : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a)) :
    modMap (χ ≫ w) = lmNerve.{0} ◁ χ ≫ modMap w := by
  rw [modMap, modMap, ← uncurry_natural_left, Category.assoc]

/-- The map of left modules lies over `Pr`. -/
theorem modMap_over {K : SSet.{0}} (w : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a)) :
    modMap w ≫ over L = lmNerve.{0} ◁ (w ≫ leftModuleOperadOver.proj _ _) ≫ prNerveMap := by
  refine curry_injective ?_
  rw [curry_natural_left, modMap, ← uncurry_natural_right, curry_uncurry]
  simp only [Category.assoc, pullback.condition]
  rw [← leftModuleOperadOver.fst_proj, relativeLeftModuleOperad.proj]
  simp only [Category.assoc]

/-- The map of left modules is the algebra of `a` on the algebra letters. -/
theorem modMap_restrict {K : SSet.{0}} (w : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a)) :
    assToLM ▷ K ≫ modMap w = assNerve.{0} ◁ (w ≫ leftModuleOperadOver.proj _ _) ≫
      assNerve.{0} ◁ tauNerveMap ≫ wedgeNerveMap ≫ algebraMap 0 a := by
  apply curry_injective
  rw [← curry_pre_app, modMap, curry_uncurry, curry_natural_left]
  have h := congrArg (· ≫ (minusAlgebraOperad (over.{0} L)).ι ≫ pullback.fst _ _)
    (pullback.condition (f := relativeLeftModuleOperad.toMinusAlgebras
      (over.{0} L)) (g := algebraRightModuleLift _ (algebra 0 a)))
  simp only [Category.assoc, algebraRightModuleLift_comp_fst,
    relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst,
    toHom_algebra] at h
  simp only [Category.assoc]
  exact congrArg (w ≫ ·) h

/-- The map of the section by colours. -/
theorem modMap_sectionMap {b : L} (ha : a ≤ m) (hb : b ≤ m) :
    modMap (sectionMap.{0} ha hb) = prNerveMap ≫ LabelledWord.byColour ha hb := by
  simp only [modMap, sectionMap, leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc,
    modules, Subcomplex.lift_ι_assoc, pullback.lift_fst, uncurry_curry]

variable (G : rmNerve.{0} ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a))

/-- The underlying modules are the values at the module colour. -/
theorem comp_toModule : G ≫ leftModuleOperadOver.toModule _ _ =
    lift (const lmModuleVertex) (𝟙 _) ≫ modMap G := by
  rw [modMap, uncurry_eq, leftModuleOperadOver.toModule, relativeLeftModuleOperad.forget,
    pullback.lift_fst, lift_whiskerLeft_assoc, Category.id_comp]
  simp only [comp_lift_assoc, comp_const, Category.comp_id]

variable (hG : G ≫ leftModuleOperadOver.proj _ _ = 𝟙 _)

include hG in
/-- The map on `LM^⊗ × RM^⊗` of a section lies over `Pr`. -/
theorem modMap_section_over : modMap G ≫ over L = prNerveMap := by
  rw [modMap_over, hG, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The label of a section at a place. -/
def labelAt (t : LM) (X : RM) (i : ℕ) : L :=
  (vertexLab ((modMap G).app _ ((lmVertex t, rmVertex X) :
    (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)) i).getD a

include hG in
/-- Along the action every letter beside a module letter has a label at most the label of the
underlying module. -/
theorem labelAt_le
    (hm : vertexLab ((G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex modY)) 0 = some m)
    (t : LM) (k : Fin (BM.pr t (RM.reverse.obj pairX)).n)
    (h : t.col (BM.prPoint k).1 = .m) : labelAt G t pairX k.1 ≤ m := by
  set F := (modMap G).app _ ((lmEdge (projM _ h), rmArrow toMod) :
    (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋1⦌)
  have hw : (over L).app _ F =
      (ULift.up (ComposableArrows.mk₁ (BM.prFunctor.map
        ((projM _ h, RM.reverse.map toMod) :
          (t, RM.reverse.obj pairX) ⟶ (LM.ofColor .m, RM.reverse.obj modY)))) :
        bmNerve.{0} _⦋1⦌) := by
    refine (congrArg (fun φ : lmNerve.{0} ⊗ rmNerve.{0} ⟶ bmNerve.{0} =>
      φ.app (op ⦋1⦌) (lmEdge (projM _ h), rmArrow toMod)) (modMap_section_over G hG)).trans ?_
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    exact Eq.trans rfl ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  have hi : (projM _ h).toAss.toFun (BM.prPoint k).1 = some (0 : Fin 1) :=
    if_pos (List.mem_singleton.2 rfl)
  have hj : (RM.reverse.map toMod).toAss.toFun (BM.prPoint k).2 = some (0 : Fin 1) := by
    generalize (BM.prPoint k).2 = j
    change Fin 2 at j
    fin_cases j <;> rfl
  have hk : BM.prFun (projM _ h) (RM.reverse.map toMod) k = some ⟨0, by decide⟩ := by
    refine (congrArg (fun o => Option.bind o _) hi).trans
      ((congrArg (fun o => Option.bind o _) hj).trans ?_)
    rfl
  have key : ∀ (E : bmNerve.{0} _⦋1⦌), E = (over L).app _ F →
      ∀ i, (∃ (i' : Fin (E.down.obj 0).n) (j' : Fin (E.down.obj 1).n),
        (E.down.map' 0 1).toAss.toFun i' = some j' ∧ i'.1 = i ∧ j'.1 = 0) →
      ∃ x y, vertexLab ((total.{0} L).δ 1 F) i = some x ∧
        vertexLab ((total.{0} L).δ 0 F) 0 = some y ∧ x ≤ y := by
    rintro E rfl i ⟨i', j', hij, rfl, hj'⟩
    obtain ⟨x, y, hx, hy, hxy⟩ := exists_le_of_edge F i' j' hij
    exact ⟨x, y, hx, (congrArg (vertexLab ((total.{0} L).δ 0 F)) hj'.symm).trans hy, hxy⟩
  obtain ⟨x, y, hx, hy, hxy⟩ := key _ hw.symm k.1 ⟨k, ⟨0, by exact Nat.one_pos⟩, hk, rfl, rfl⟩
  have h1 : (total.{0} L).δ 1 F =
      (modMap G).app _ ((lmVertex t, rmVertex pairX) :
        (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌) :=
    (SSet.δ_naturality_apply _ 1 _).symm.trans (congrArg (fun z => (modMap G).app _ z)
      (Prod.ext (congrArg ULift.up (ComposableArrows.ext₀ rfl))
        (congrArg ULift.up (ComposableArrows.ext₀ rfl))))
  have h0 : (total.{0} L).δ 0 F =
      (G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex modY) := by
    rw [comp_toModule]
    refine (SSet.δ_naturality_apply _ 0 _).symm.trans (congrArg (fun z => (modMap G).app _ z)
      (Prod.ext ?_ ?_))
    · refine Eq.trans ?_ (DisjointCopies.const_app_zero lmModuleVertex (rmVertex modY)).symm
      exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
    · exact congrArg ULift.up (ComposableArrows.ext₀ rfl)
  rw [h1] at hx
  rw [h0, hm] at hy
  rw [labelAt, hx, Option.getD_some, Option.some_injective _ hy]
  exact hxy

/-- Maps to labelled words over the same map with the same labels at the letters are equal. -/
theorem hom_ext_getD {K : SSet.{0}} {f g : K ⟶ total.{0} L} (h : f ≫ over L = g ≫ over L)
    (h' : ∀ (x : K _⦋0⦌) (i : Fin (((over L).app _ (f.app _ x)).down.obj 0).n),
      (vertexLab (f.app _ x) i.1).getD a = (vertexLab (g.app _ x) i.1).getD a) : f = g := by
  refine LabelledWord.hom_ext h fun x => funext fun i => ?_
  have hn : ((f.app _ x).down.obj 0).word.n = ((g.app _ x).down.obj 0).word.n :=
    congrArg (fun φ : K ⟶ bmNerve.{0} => ((φ.app _ x).down.obj 0).n) h
  by_cases hi : i < ((f.app _ x).down.obj 0).word.n
  · have h1 : vertexLab (f.app _ x) i = some _ := LabelledWord.labNat_val _ ⟨i, hi⟩
    have h2 : vertexLab (g.app _ x) i = some _ := LabelledWord.labNat_val _ ⟨i, hn ▸ hi⟩
    have := h' x ⟨i, hi⟩
    change (vertexLab (f.app _ x) i).getD a = (vertexLab (g.app _ x) i).getD a at this
    rw [h1, h2, Option.getD_some, Option.getD_some] at this
    rw [h1, h2, this]
  · exact (dif_neg hi : vertexLab (f.app _ x) i = none).trans
      (dif_neg (hn ▸ hi) : vertexLab (g.app _ x) i = none).symm

/-- A map to labelled words lifts to left modules when it preserves inert edges at each vertex and
is the algebra of `a` on the algebra letters. -/
theorem exists_lift_of {K : SSet.{0}} (e₀ : K ⟶ rmNerve.{0}) (F : lmNerve.{0} ⊗ K ⟶ total.{0} L)
    (hF : F ≫ over L = lmNerve.{0} ◁ e₀ ≫ prNerveMap)
    (hinert : ∀ (x : K _⦋0⦌) (e : lmNerve.{0} _⦋1⦌), IsInertOver lmProj e →
      IsInertOver (over L ≫ bmProj) ((lift (𝟙 _) (const x) ≫ F).app _ e))
    (hres : assToLM ▷ K ≫ F =
      assNerve.{0} ◁ e₀ ≫ assNerve.{0} ◁ tauNerveMap ≫ wedgeNerveMap ≫ algebraMap 0 a) :
    ∃ l : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a),
      l ≫ leftModuleOperadOver.proj _ _ = e₀ ∧ modMap l = F := by
  set l₁ : K ⟶ leftModuleFamily (over.{0} L) :=
    pullback.lift (curry F) e₀ (by rw [← curry_natural_right, hF, curry_natural_left]) with hl₁
  have hle : Subcomplex.range l₁ ≤ relativeLeftModuleOperad (over.{0} L) :=
    OverAlgebra.range_le_largestWith_zero _ fun x e he => by
      rw [← NatTrans.comp_app_apply, hl₁, pullback.lift_fst, OverAlgebra.mapOfVertex_curry_app]
      exact hinert x e he
  refine ⟨pullback.lift (Subcomplex.lift l₁ hle) e₀ ?_, pullback.lift_snd _ _ _, ?_⟩
  · refine (cancel_mono (minusAlgebraOperad (over.{0} L)).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [hl₁, pullback.lift_fst_assoc, curry_pre_app, ← curry_natural_left, toHom_algebra, hres]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift,
        Category.assoc, Category.comp_id, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj, hl₁]
  · simp only [modMap, leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc,
      Subcomplex.lift_ι_assoc, hl₁, pullback.lift_fst, uncurry_curry]

/-- A map to labelled words lifts to left modules when it does so at each vertex. -/
theorem exists_lift {K : SSet.{0}} (e₀ : K ⟶ rmNerve.{0}) (F : lmNerve.{0} ⊗ K ⟶ total.{0} L)
    (hF : F ≫ over L = lmNerve.{0} ◁ e₀ ≫ prNerveMap)
    (hv : ∀ x : K _⦋0⦌, ∃ y : Δ[0] ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a),
      y ≫ leftModuleOperadOver.proj _ _ = SSet.yonedaEquiv.symm x ≫ e₀ ∧
        modMap y = lmNerve.{0} ◁ SSet.yonedaEquiv.symm x ≫ F) :
    ∃ l : K ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a),
      l ≫ leftModuleOperadOver.proj _ _ = e₀ ∧ modMap l = F := by
  refine exists_lift_of e₀ F hF (fun x e he => ?_) (LabelledWord.hom_ext ?_ fun p => ?_)
  · obtain ⟨y, -, hy'⟩ := hv x
    have h := OverAlgebra.of_mem_largestWith_zero
      ((leftModuleOperadOver.toLeftModule _ _).app _ (SSet.yonedaEquiv y)).2 e he
    have hm : mapOfVertex ((pullback.fst _ _ : leftModuleFamily (over.{0} L) ⟶ _).app _
        ((relativeLeftModuleOperad (over.{0} L)).ι.app _
          ((leftModuleOperadOver.toLeftModule _ _).app _ (SSet.yonedaEquiv y)))) =
        lift (𝟙 _) (const x) ≫ F := by
      have hy0 : lift (𝟙 lmNerve.{0}) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ modMap y =
          lift (𝟙 _) (const x) ≫ F := by
        rw [hy', lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, comp_const]
      rw [← hy0, modMap, mapOfVertex]
      refine congrArg (fun φ => lift (𝟙 lmNerve.{0}) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
        uncurry φ) (SSet.yonedaEquiv.injective ?_)
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    rw [← hm]
    exact h
  · rw [Category.assoc, hF, ← whisker_exchange_assoc, assToLM_whiskerRight_prNerveMap]
    simp only [Category.assoc, algebraMap_over]
  · obtain ⟨s, x⟩ := p
    obtain ⟨y, hy, hy'⟩ := hv x
    have h := modMap_restrict y
    rw [hy', hy] at h
    have h2 := congrArg (fun φ : assNerve.{0} ⊗ Δ[0] ⟶ total.{0} L =>
      vertexLab (φ.app _ ((s, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) :
        (assNerve.{0} ⊗ Δ[0] : SSet.{0}) _⦋0⦌))) h
    have hx : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{0}))) =
        x := by
      rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    conv_lhs => rw [← hx]
    conv_rhs => rw [← hx]
    exact h2

/-- The edge of `RM^⊗` to the algebra letter, as a map. -/
abbrev toAlgMap : (Δ[1] : SSet.{0}) ⟶ rmNerve.{0} := SSet.yonedaEquiv.symm (rmArrow toAlg)

/-- The source of the edge. -/
theorem toAlgMap_zero :
    toAlgMap.app _ (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = rmVertex pairX :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

/-- The target of the edge. -/
theorem toAlgMap_one :
    toAlgMap.app _ (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = rmVertex algX :=
  congrArg ULift.up (ComposableArrows.ext₀ rfl)

variable (m) in
/-- The labels of the edge: those of the section at the source and `m` at the target. -/
def edgeLab (p : (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋0⦌) (i : ℕ) : L :=
  if SSet.stdSimplex.obj₀Equiv p.2 = 0 then
    (vertexLab ((modMap G).app _ ((p.1, rmVertex pairX) :
      (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)) i).getD a
  else m

include hG in
/-- The labels of the edge grow. -/
theorem grows_edgeLab
    (hm : vertexLab ((G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex modY)) 0 = some m) :
    LabelledWord.Grows (lmNerve.{0} ◁ toAlgMap ≫ prNerveMap) (edgeLab m G) := by
  intro p i j h
  obtain ⟨t, d⟩ := p
  have hd : d 0 ≤ d 1 := SSet.stdSimplex.monotone_apply d (by decide)
  change (if d 0 = 0 then _ else m) ≤ (if d 1 = 0 then _ else m)
  by_cases h1 : d 1 = 0
  · have h0 : d 0 = 0 := le_antisymm (hd.trans (le_of_eq h1)) (Fin.zero_le _)
    rw [if_pos h0, if_pos h1]
    set F := (lmNerve.{0} ◁ toAlgMap ≫ modMap G).app _
      ((t, d) : (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋1⦌)
    have hF : (over L).app _ F = (lmNerve.{0} ◁ toAlgMap ≫ prNerveMap).app _
        ((t, d) : (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋1⦌) :=
      congrArg (fun φ : lmNerve.{0} ⊗ rmNerve.{0} ⟶ bmNerve.{0} =>
        φ.app (op ⦋1⦌) (t, toAlgMap.app _ d)) (modMap_section_over G hG)
    have key : ∀ (E : bmNerve.{0} _⦋1⦌), E = (over L).app _ F →
        ∀ (i : Fin (E.down.obj 0).n) (j : Fin (E.down.obj 1).n),
          (E.down.map' 0 1).toAss.toFun i = some j →
        ∃ x y, vertexLab ((total.{0} L).δ 1 F) i.1 = some x ∧
          vertexLab ((total.{0} L).δ 0 F) j.1 = some y ∧ x ≤ y := by
      rintro E rfl i j h
      exact exists_le_of_edge F i j h
    obtain ⟨x, y, hx, hy, hxy⟩ := key _ hF.symm i j h
    have hend : ∀ k : Fin 2, (Δ[1] : SSet.{0}).δ k d = SSet.stdSimplex.obj₀Equiv.symm 0 :=
        fun k => by
      refine SSet.stdSimplex.ext _ _ fun l => ?_
      fin_cases l
      fin_cases k
      · exact h1
      · exact h0
    have hδ : ∀ k : Fin 2, (total.{0} L).δ k F = (modMap G).app _
        ((lmNerve.{0}.δ k t, rmVertex pairX) : (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌) := by
      intro k
      refine (SSet.δ_naturality_apply _ k _).symm.trans ?_
      refine congrArg (fun z => (modMap G).app (op ⦋0⦌) ((lmNerve.{0}.δ k t, z) :
        (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)) ?_
      exact (congrArg (fun z => toAlgMap.app (op ⦋0⦌) z) (hend k)).trans toAlgMap_zero
    rw [hδ] at hx hy
    exact (le_of_eq (congrArg (fun o : Option L => o.getD a) hx)).trans
      (hxy.trans (le_of_eq (congrArg (fun o : Option L => o.getD a) hy).symm))
  · rw [if_neg h1]
    by_cases h0 : d 0 = 0
    swap
    · rw [if_neg h0]
    rw [if_pos h0]
    obtain rfl : d = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0})) := SSet.stdSimplex.ext _ _ fun l => by
      fin_cases l
      · exact h0
      · exact (Fin.eq_one_of_ne_zero _ h1)
    obtain ⟨t⟩ := t
    obtain ⟨x, y, g, rfl⟩ := ComposableArrows.mk₁_surjective t
    have hE : (lmNerve.{0} ◁ toAlgMap ≫ prNerveMap).app _
        ((ULift.up (ComposableArrows.mk₁ g), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{0}))) :
          (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋1⦌) =
        (ULift.up (ComposableArrows.mk₁ (BM.prFunctor.map ((g, RM.reverse.map toAlg) :
          (x, RM.reverse.obj pairX) ⟶ (y, RM.reverse.obj algX)))) : bmNerve.{0} _⦋1⦌) := by
      refine (congrArg (fun z => prNerveMap.app (op ⦋1⦌) ((lmEdge g, z) :
        (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋1⦌))
          ((SSet.yonedaEquiv_comp (𝟙 (Δ[1] : SSet.{0})) toAlgMap).symm.trans
            ((congrArg SSet.yonedaEquiv (Category.id_comp _)).trans
              (Equiv.apply_symm_apply _ _)))).trans ?_
      refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
      exact Eq.trans rfl ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    have key : ∀ (E : bmNerve.{0} _⦋1⦌), E = (ULift.up (ComposableArrows.mk₁
        (BM.prFunctor.map ((g, RM.reverse.map toAlg) :
          (x, RM.reverse.obj pairX) ⟶ (y, RM.reverse.obj algX)))) : bmNerve.{0} _⦋1⦌) →
        ∀ (i : Fin (E.down.obj 0).n) (j : Fin (E.down.obj 1).n),
          (E.down.map' 0 1).toAss.toFun i = some j →
        ∃ k : Fin (BM.pr x (RM.reverse.obj pairX)).n,
          k.1 = i.1 ∧ x.col (BM.prPoint k).1 = .m := by
      rintro E rfl i j h
      change Fin (BM.pr x (RM.reverse.obj pairX)).n at i
      change BM.prFun g (RM.reverse.map toAlg) i = some j at h
      refine ⟨i, rfl, ?_⟩
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨j', hj, -⟩ := Option.bind_eq_some_iff.1 h
      have hmem := ((RM.reverse.map toAlg).toAss.mem_fibre _ j').2 hj
      obtain rfl : j' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine ((DisjointCopies.mem_prSupport_iff _).1
        (List.get_mem (BM.prSupport x (RM.reverse.obj pairX)) i)).resolve_right fun hc => ?_
      rw [show (BM.prPoint i).2 = (0 : Fin 2) from List.mem_singleton.1 hmem] at hc
      exact absurd hc (by decide)
    obtain ⟨k, hk, hcol⟩ := key _ hE i j h
    rw [← hk]
    refine le_trans (le_of_eq ?_) (labelAt_le G hG hm x k hcol)
    exact congrArg (fun z => (vertexLab ((modMap G).app _ ((z, rmVertex pairX) :
      (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)) k.1).getD a)
      (congrArg ULift.up (ComposableArrows.ext₀ rfl))

include hG in
/-- An edge of left modules from the value of the section to a module with every label `m`. -/
theorem exists_edge (ha : a ≤ m)
    (hm : vertexLab ((G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex modY)) 0 = some m) :
    ∃ l : (Δ[1] : SSet.{0}) ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a),
      l ≫ leftModuleOperadOver.proj _ _ = toAlgMap ∧
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ l =
        SSet.yonedaEquiv.symm (rmVertex pairX) ≫ G ∧
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ l =
        SSet.yonedaEquiv.symm (rmVertex algX) ≫ sectionMap ha (le_refl m) := by
  set F := LabelledWord.lift (grows_edgeLab G hG hm) with hF
  have hFover : F ≫ over L = lmNerve.{0} ◁ toAlgMap ≫ prNerveMap := LabelledWord.lift_over _
  have hpt : ∀ {X : SSet.{0}} (v : X _⦋0⦌) (u : (Δ[0] : SSet.{0}) _⦋0⦌),
      (SSet.yonedaEquiv.symm v).app _ u = v := fun v u => by
    rw [SSet.yonedaEquiv_symm_zero, DisjointCopies.const_app_zero]
  have h₀ : modMap (SSet.yonedaEquiv.symm (rmVertex pairX) ≫ G) =
      lmNerve.{0} ◁ SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ F := by
    rw [modMap_comp]
    refine hom_ext_getD (a := a) ?_ fun p i => ?_
    · rw [Category.assoc, modMap_section_over G hG, Category.assoc, hFover,
        ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.yonedaEquiv_symm_comp, toAlgMap_zero]
    · obtain ⟨t, u⟩ := p
      change (vertexLab ((modMap G).app _ (t, (SSet.yonedaEquiv.symm (rmVertex pairX)).app _ u))
        i.1).getD a = (vertexLab (F.app _ (t, (SSet.yonedaEquiv.symm
          (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))).app _ u)) i.1).getD a
      rw [hpt, hpt]
      have hi : i.1 < (((lmNerve.{0} ◁ toAlgMap ≫ prNerveMap).app _ ((t,
          SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
            (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋0⦌)).down.obj 0).n := by
        refine lt_of_lt_of_eq i.2 ?_
        change (((over L).app _ ((modMap G).app _
          (t, (SSet.yonedaEquiv.symm (rmVertex pairX)).app _ u))).down.obj 0).n = _
        rw [hpt]
        refine (congrArg (fun φ : lmNerve.{0} ⊗ rmNerve.{0} ⟶ bmNerve.{0} =>
          ((φ.app (op ⦋0⦌) (t, rmVertex pairX)).down.obj 0).n) (modMap_section_over G hG)).trans ?_
        exact congrArg (fun z => ((prNerveMap.app (op ⦋0⦌) ((t, z) :
          (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)).down.obj 0).n) toAlgMap_zero.symm
      refine Eq.symm ((congrArg (fun o : Option L => o.getD a)
        (LabelledWord.vertexLab_lift (grows_edgeLab G hG hm) _ ⟨i.1, hi⟩)).trans ?_)
      exact Eq.trans (b := edgeLab m G ((t, SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
          (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋0⦌) i.1) rfl (if_pos (Equiv.apply_symm_apply _ _))
  have h₁ : modMap (SSet.yonedaEquiv.symm (rmVertex algX) ≫ sectionMap ha (le_refl m)) =
      lmNerve.{0} ◁ SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ F := by
    rw [modMap_comp, modMap_sectionMap]
    refine hom_ext_getD (a := a) ?_ fun p i => ?_
    · simp only [Category.assoc, LabelledWord.byColour_over, Category.comp_id]
      rw [hFover, ← MonoidalCategory.whiskerLeft_comp_assoc, SSet.yonedaEquiv_symm_comp,
          toAlgMap_one]
    · obtain ⟨t, u⟩ := p
      change (vertexLab ((LabelledWord.byColour ha (le_refl m)).app _ (prNerveMap.app _
        (t, (SSet.yonedaEquiv.symm (rmVertex algX)).app _ u))) i.1).getD a =
          (vertexLab (F.app _ (t, (SSet.yonedaEquiv.symm
            (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ u)) i.1).getD a
      rw [hpt, hpt]
      have hi : i.1 < (((lmNerve.{0} ◁ toAlgMap ≫ prNerveMap).app _ ((t,
          SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋0⦌)).down.obj 0).n := by
        refine lt_of_lt_of_eq i.2 ?_
        change ((prNerveMap.app _ (t, (SSet.yonedaEquiv.symm (rmVertex algX)).app _ u)).down.obj
            0).n = _
        rw [hpt]
        exact congrArg (fun z => ((prNerveMap.app (op ⦋0⦌) ((t, z) :
          (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)).down.obj 0).n) toAlgMap_one.symm
      have he1 : edgeLab m G ((t, SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
          (lmNerve.{0} ⊗ Δ[1] : SSet.{0}) _⦋0⦌) i.1 = m :=
        if_neg (by rw [Equiv.apply_symm_apply]; decide)
      refine Eq.trans ?_ ((congrArg (fun o : Option L => o.getD a)
        (LabelledWord.vertexLab_lift (grows_edgeLab G hG hm) _ ⟨i.1, hi⟩)).trans
          ((Option.getD_some).trans he1)).symm
      have hi' : i.1 < (BM.pr (t.down.obj 0) (RM.reverse.obj algX)).n := by
        refine lt_of_lt_of_eq i.2 ?_
        change ((prNerveMap.app _ (t, (SSet.yonedaEquiv.symm (rmVertex algX)).app _ u)).down.obj
            0).n = _
        rw [hpt]
        rfl
      refine (congrArg (fun o : Option L => o.getD a) (LabelledWord.labNat_val
        ((LabelledWord.byColourFunctor ha (le_refl m)).obj
          (BM.pr (t.down.obj 0) (RM.reverse.obj algX))) ⟨i.1, hi'⟩)).trans ?_
      set Y := BM.pr (t.down.obj 0) (RM.reverse.obj algX)
      change LabelledWord.colourLabel a m m (Y.lo ⟨i.1, hi'⟩) (Y.hi ⟨i.1, hi'⟩) = m
      have hlo : Y.lo ⟨i.1, hi'⟩ = (1 : Fin 2) :=
        if_neg (c := (LM.Color.a = LM.Color.m)) (t := (0 : Fin 2)) fun h => by cases h
      have hhi := Y.lo_le_hi ⟨i.1, hi'⟩
      rw [hlo] at hhi ⊢
      rw [le_antisymm (Fin.le_last _) hhi]
      rfl
  have hproj₀ : (SSet.yonedaEquiv.symm (rmVertex pairX) ≫ G) ≫ leftModuleOperadOver.proj _ _ =
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ toAlgMap := by
    rw [Category.assoc, hG, Category.comp_id, SSet.yonedaEquiv_symm_comp, toAlgMap_zero]
  have hproj₁ : (SSet.yonedaEquiv.symm (rmVertex algX) ≫ sectionMap ha (le_refl m)) ≫
      leftModuleOperadOver.proj _ _ =
      SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ toAlgMap := by
    rw [Category.assoc, sectionMap_proj, Category.comp_id, SSet.yonedaEquiv_symm_comp, toAlgMap_one]
  obtain ⟨l, hl, hl'⟩ := exists_lift toAlgMap F hFover fun x => by
    obtain ⟨k, rfl⟩ : ∃ k, SSet.stdSimplex.obj₀Equiv.symm k = x := ⟨_, Equiv.symm_apply_apply _ x⟩
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · exact ⟨_, hproj₀, h₀⟩
    · exact ⟨_, hproj₁, h₁⟩
  have hinj : ∀ {y y' : Δ[0] ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a)},
      y ≫ leftModuleOperadOver.proj _ _ = y' ≫ leftModuleOperadOver.proj _ _ →
        modMap y = modMap y' → y = y' := fun {y y'} hp hy => by
    refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1
      (pullback.hom_ext ?_ ?_)) hp
    · simp only [Category.assoc]
      exact uncurry_injective hy
    · have h := leftModuleOperadOver.fst_proj (over.{0} L) (algebra 0 a)
      rw [relativeLeftModuleOperad.proj, leftModuleOperadOver.toLeftModule] at h
      simp only [Category.assoc, h]
      exact hp
  refine ⟨l, hl, hinj ?_ ?_, hinj ?_ ?_⟩
  · rw [Category.assoc, hl, hproj₀]
  · rw [modMap_comp _ l, hl', h₀]
  · rw [Category.assoc, hl, hproj₁]
  · rw [modMap_comp _ l, hl', h₁]

/-- In a triangle of labelled words whose edges out of the first vertex send a letter `i` to the
letters at place `0`, the labels there grow along the last edge. -/
theorem le_of_triangle₂ (s : (total.{0} L) _⦋2⦌) (E : bmNerve.{0} _⦋1⦌)
    (h2 : (over L).app _ ((total.{0} L).δ 2 s) = E) (h1 : (over L).app _ ((total.{0} L).δ 1 s) = E)
    (hE : ∃ (i : Fin (E.down.obj 0).n) (j : Fin (E.down.obj 1).n),
      (E.down.map' 0 1).toAss.toFun i = some j ∧ j.1 = 0) :
    ∃ x y, vertexLab ((total.{0} L).δ 0 ((total.{0} L).δ 2 s)) 0 = some x ∧
      vertexLab ((total.{0} L).δ 0 ((total.{0} L).δ 1 s)) 0 = some y ∧ x ≤ y := by
  obtain ⟨i, j, hij, hj⟩ := hE
  have conv : ∀ (E' : bmNerve.{0} _⦋1⦌), E = E' →
      ∃ (i' : Fin (E'.down.obj 0).n) (j' : Fin (E'.down.obj 1).n),
        (E'.down.map' 0 1).toAss.toFun i' = some j' ∧ i'.1 = i.1 ∧ j'.1 = 0 := by
    rintro E' rfl
    exact ⟨i, j, hij, rfl, hj⟩
  obtain ⟨i2, j2, hij2, hi2, hj2⟩ := conv _ h2.symm
  obtain ⟨i1, j1, hij1, hi1, hj1⟩ := conv _ h1.symm
  obtain ⟨S⟩ := s
  change ComposableArrows (LabelledWord L) 2 at S
  change Fin (S.obj 0).word.n at i1 i2
  change Fin (S.obj 1).word.n at j2
  change Fin (S.obj 2).word.n at j1
  change (S.map' 0 1).1.toAss.toFun i2 = some j2 at hij2
  change (S.map' 0 2).1.toAss.toFun i1 = some j1 at hij1
  obtain rfl : i1 = i2 := Fin.ext (hi1.trans hi2.symm)
  rw [S.map'_comp 0 1 2] at hij1
  change (S.map' 1 2).1.toAss.toFinPointed.hom.toFun ((S.map' 0 1).1.toAss.toFun i1) = some j1
    at hij1
  rw [hij2] at hij1
  refine ⟨(S.obj 1).lab j2, (S.obj 2).lab j1, ?_, ?_, (S.map' 1 2).2 j2 j1 hij1⟩
  · exact (congrArg (vertexLab _) hj2.symm).trans (LabelledWord.labNat_val (S.obj 1) j2)
  · exact (congrArg (vertexLab _) hj1.symm).trans (LabelledWord.labNat_val (S.obj 2) j1)

include hG in
/-- A right module among the left modules has a label on the algebra letter at most the label of
its underlying module. -/
theorem le_of_section (hin : IsInertOver (leftModuleOperadOver.proj _ _ ≫ rmProj)
      (G.app _ (rmArrow toAlg))) (ha : a ≤ m)
    (hm : vertexLab ((G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex modY)) 0 = some m)
    {x : L}
    (hx : vertexLab ((G ≫ leftModuleOperadOver.toModule _ _).app _ (rmVertex algX)) 0 = some x) :
    x ≤ m := by
  obtain ⟨l, hl, hl0, hl1⟩ := exists_edge G hG ha hm
  have hw : SSet.stdSimplex.{0}.δ (1 : Fin 2) ≫ toAlgMap ≫ G = SSet.stdSimplex.δ 1 ≫ l := by
    rw [SSet.stdSimplex.δ_one_eq_const, ← SSet.yonedaEquiv_symm_zero, hl0, ← Category.assoc,
      SSet.yonedaEquiv_symm_comp, toAlgMap_zero]
  have he : horn.edge.{0} 2 0 0 1 (Fin.zero_le _) (by decide) =
      SSet.yonedaEquiv horn₂₀.ι₀₁ :=
    Subtype.ext (SSet.stdSimplex.ext _ _ (by decide))
  have sq : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι (leftModuleOperadOver.proj _ _)
      (SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ toAlgMap) := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · rw [horn₂₀.isPushout.inl_desc_assoc, horn.ι_ι_assoc, Category.assoc, hG, Category.comp_id]
      erw [← Functor.map_comp_assoc]
      rw [← Category.id_comp toAlgMap, ← SSet.stdSimplex.map_id]
      refine congrArg (fun φ => SSet.stdSimplex.map φ ≫ _) ?_
      ext i : 3
      fin_cases i <;> rfl
    · rw [horn₂₀.isPushout.inr_desc_assoc, horn.ι_ι_assoc, hl]
      erw [← Functor.map_comp_assoc]
      rw [← Category.id_comp toAlgMap, ← SSet.stdSimplex.map_id]
      refine congrArg (fun φ => SSet.stdSimplex.map φ ≫ _) ?_
      ext i : 3
      fin_cases i <;> rfl⟩
  have sq' : CommSq (horn₂₀.isPushout.desc _ _ hw) Λ[2, 0].ι
      (leftModuleOperadOver.proj _ _ ≫ rmProj)
      ((SSet.stdSimplex.map (SimplexCategory.σ 1) ≫ toAlgMap) ≫ rmProj) :=
    ⟨by rw [← Category.assoc, sq.w, Category.assoc]⟩
  obtain ⟨⟨φ, hφ, -⟩⟩ := hin.2 0 _ _ (by
    rw [he, ← SSet.yonedaEquiv_comp, horn₂₀.isPushout.inl_desc, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]) sq'
  set P := leftModuleOperadOver.toModule (over.{0} L) (algebra 0 a)
  have h2 : SSet.stdSimplex.{0}.δ (2 : Fin 3) ≫ φ = toAlgMap ≫ G := by
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, hφ]
    exact horn₂₀.isPushout.inl_desc _ _ _
  have h1 : SSet.stdSimplex.{0}.δ (1 : Fin 3) ≫ φ = l := by
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, hφ]
    exact horn₂₀.isPushout.inr_desc _ _ _
  set s := SSet.yonedaEquiv (φ ≫ P)
  have hs : ∀ k : Fin 3, (total.{0} L).δ k s = SSet.yonedaEquiv (SSet.stdSimplex.δ k ≫ φ ≫ P) :=
      fun k =>
    SSet.yonedaEquiv_naturality _ _
  have hover : ∀ w : (Δ[1] : SSet.{0}) ⟶ leftModuleOperadOver (over.{0} L) (algebra 0 a),
      w ≫ leftModuleOperadOver.proj _ _ = toAlgMap →
        (over L).app _ (SSet.yonedaEquiv (w ≫ P)) = prModuleSlice.app _ (rmArrow toAlg) :=
            fun w hw => by
    rw [← SSet.yonedaEquiv_comp, Category.assoc, leftModuleOperadOver.toModule_comp,
        ← Category.assoc,
      hw, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  have hend : ∀ w : (Δ[1] : SSet.{0}) ⟶ total.{0} L, (total.{0} L).δ 0 (SSet.yonedaEquiv w) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ w) :=
          fun w => by
    rw [SSet.yonedaEquiv_symm_zero, ← SSet.stdSimplex.δ_zero_eq_const]
    exact SSet.yonedaEquiv_naturality _ _
  obtain ⟨p, r, hp, hr, hpr⟩ := le_of_triangle₂ s (prModuleSlice.app _ (rmArrow toAlg))
    (by rw [hs, reassoc_of% h2, ← Category.assoc, hover _ (by
      rw [Category.assoc, hG, Category.comp_id])])
    (by rw [hs, reassoc_of% h1, hover _ hl])
    ⟨⟨0, by decide⟩, ⟨0, by decide⟩, by decide, rfl⟩
  rw [hs, reassoc_of% h2, hend, ← Category.assoc, SSet.yonedaEquiv_symm_comp, toAlgMap_one,
    SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply, hx] at hp
  rw [hs, reassoc_of% h1, hend, reassoc_of% hl1, SSet.yonedaEquiv_symm_comp,
    Equiv.apply_symm_apply] at hr
  have hv : vertexLab ((sectionMap ha (le_refl m) ≫ P).app _ (rmVertex algX)) 0 = some m := by
    rw [comp_toModule, modMap_sectionMap]
    refine (congrArg (fun z => vertexLab ((prNerveMap ≫
      LabelledWord.byColour ha (le_refl m)).app (op ⦋0⦌) ((z, rmVertex algX) :
        (lmNerve.{0} ⊗ rmNerve.{0} : SSet.{0}) _⦋0⦌)) 0)
          (DisjointCopies.const_app_zero lmModuleVertex (rmVertex algX))).trans ?_
    rfl
  rw [hv] at hr
  rwa [Option.some_injective _ hp, Option.some_injective _ hr]

end FoundationalLemmas.LabelledBimodules.Bound

namespace FoundationalLemmas.LabelledBimodules

open SSet SSet.LabelledBimodules
open SSet.LabelledWord (over total vertexLab)

variable {L : Type} [Preorder L] {a b m : L}

/-- The functor of a bimodule of labelled words is the algebra of `b` on the algebra letters. -/
theorem assToRM_bimodule_toModule
    (v : (bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b)) _⦋0⦌) :
    assToRM ≫ relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b) ⟶
        rightModuleObjects (leftModuleOperadOver.proj _ _)).app _ v)) ≫
      leftModuleOperadOver.toModule _ _ = algebraMap 1 b := by
  have hv : (bimoduleAlgebraRestriction _ _).app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b) ⟶
        rightModuleObjects (leftModuleOperadOver.proj _ _)).app _ v) =
        (bmSideAlgebras (over.{0} L) 1).ι.app _ (algebra 1 b) := by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
      DisjointCopies.const_app_zero]
  have hcomp : ∀ {A A' D E : SSet.{0}} (g : A' ⟶ A) (φ : D ⟶ E) (w : ((ihom A).obj D) _⦋0⦌),
      mapOfVertex (((pre g).app D ≫ (ihom A').map φ).app _ w) = g ≫ mapOfVertex w ≫ φ := by
    intro A A' D E g φ w
    rw [← Category.assoc, ← OverAlgebra.mapOfVertex_pre_app g w, NatTrans.comp_app_apply,
      mapOfVertex, mapOfVertex, Category.assoc, ← uncurry_natural_right, SSet.yonedaEquiv_symm_comp]
  refine Eq.trans ?_ ((congrArg relativeFunctorSpace.toHom hv).trans (toHom_algebra (L := L) 1 b))
  refine (hcomp _ _ _).symm.trans ?_
  refine Eq.trans ?_ (congrArg mapOfVertex (congrArg
    (fun φ : (rightModuleObjects (leftModuleOperadOver.proj (over.{0} L) (algebra 0 a)) :
        SSet.{0}) ⟶ (ihom assNerve.{0}).obj (total.{0} L) => φ.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b) ⟶ _).app _ v))
    (bimoduleAlgebraRestriction_fst (over.{0} L) (algebra 0 a))).symm)
  rfl

/-- **A bimodule needs `b ≤ m`.** A right `b`-module among the left modules over `a`, of
underlying label `m` above `a`, has `b` below `m`. -/
theorem le_of_bimodule_right
    (v : (bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b)) _⦋0⦌) (ha : a ≤ m)
    (hm : vertexLab ((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _
      ((pullback.fst _ _ : bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b) ⟶
        rightModuleObjects (leftModuleOperadOver.proj _ _)).app _ v)) ≫
          leftModuleOperadOver.toModule _ _).app _ (rmVertex ⟨1, fun _ => LM.Color.m⟩)) 0 =
      some m) : b ≤ m := by
  set w := (pullback.fst _ _ : bimoduleObjectsOver (over.{0} L) (algebra 0 a) (algebra 1 b) ⟶
    rightModuleObjects (leftModuleOperadOver.proj _ _)).app _ v
  set M := relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ w)
  refine Bound.le_of_section M (relativeFunctorSpace.toHom_over_base _)
    (OverAlgebra.of_mem_largestWith_zero w.2 _ Bound.isInertOver_toAlg) ha hm ?_
  have h := congrArg (fun φ : assNerve.{0} ⟶ total.{0} L => vertexLab (φ.app _
    (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))) : assNerve.{0} _⦋0⦌)) 0)
      (assToRM_bimodule_toModule v)
  have hv1 : assToRM.{0}.app _
      (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))) : assNerve.{0} _⦋0⦌) =
      rmVertex Bound.algX := congrArg ULift.up (ComposableArrows.ext₀ rfl)
  exact ((congrArg (fun z => vertexLab ((M ≫ leftModuleOperadOver.toModule _ _).app _ z) 0)
    hv1).symm.trans h).trans rfl

end FoundationalLemmas.LabelledBimodules
