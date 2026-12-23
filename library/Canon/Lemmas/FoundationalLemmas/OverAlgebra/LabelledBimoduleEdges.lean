import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleFamilies
import Canon.Lemmas.InfinityCat.LabelledBimodules

/-!
# Morphisms of bimodules among labelled words

In the words labelled in a preorder, with the labels `a` and `b` as algebras in the two algebra
colours, the morphisms of bimodules are the inequalities of their underlying labels: for upper
bounds `m` and `m'` of `a` and `b` there is a morphism from a bimodule on `m` to one on `m'`
exactly when `m ≤ m'`. So the bimodules are neither a discrete set nor a groupoid.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet
open SSet.LabelledWord (over total vertexLab colourLabel)
open SSet.LabelledBimodules (algebra algebraMap)

variable {L : Type} [Preorder L] {a b m m' : L}

/-- The label of a colour grows with the middle label. -/
theorem colourLabel_mono (h : m ≤ m') (lo hi : Fin 2) :
    colourLabel a m b lo hi ≤ colourLabel a m' b lo hi := by
  unfold colourLabel
  split_ifs <;> first
    | exact le_rfl
    | exact h

variable (ha : a ≤ m) (hb : b ≤ m) (h : m ≤ m')

/-- The middle label before and after the step. -/
abbrev stepLabel (m m' : L) : Fin 2 → L := ![m, m']

include ha h in
/-- The first algebra lies below both middle labels. -/
theorem le_stepLabel : ∀ t, a ≤ stepLabel m m' t :=
  Fin.forall_fin_two.2 ⟨ha, ha.trans h⟩

include h in
/-- The middle label grows along the step. -/
theorem stepLabel_mono {s t : Fin 2} (hst : s ≤ t) : stepLabel m m' s ≤ stepLabel m m' t := by
  fin_cases s <;> fin_cases t <;> first
    | exact le_rfl
    | exact h
    | simp at hst

/-- The sections of `m` and of `m'` with the step between them, as a functor. -/
def stepFunctor : BM × Fin 2 ⥤ LabelledWord L where
  obj p := (LabelledWord.byColourFunctor (le_stepLabel ha h p.2) (le_stepLabel hb h p.2)).obj p.1
  map {_ q} f := ⟨f.1, fun _ _ hij =>
    (colourLabel_mono (stepLabel_mono h (leOfHom f.2)) _ _).trans
      (LabelledWord.colourLabel_le (le_stepLabel ha h q.2) (le_stepLabel hb h q.2) f.1 hij)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The step between the sections, on nerves. -/
def stepNerve : bmNerve.{u} ⊗ Δ[1] ⟶ total.{u} L where
  app _ := TypeCat.ofHom fun p => ULift.up
    ((p.1.down.prod' (stdSimplex.asOrderHom p.2).monotone.functor) ⋙ stepFunctor ha hb h)
  naturality _ _ _ := rfl

/-- The step lies over `BM^⊗`. -/
theorem stepNerve_over : stepNerve.{u} ha hb h ≫ over L = fst _ _ :=
  rfl

/-- At a vertex the step is the section of its middle label. -/
theorem stepNerve_vertex (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (const t) ≫ stepNerve ha hb h =
      LabelledWord.byColour (le_stepLabel ha h (stdSimplex.obj₀Equiv t))
        (le_stepLabel hb h (stdSimplex.obj₀Equiv t)) := by
  refine LabelledWord.hom_ext rfl fun x => ?_
  have hc : (const t : bmNerve.{u} ⟶ Δ[1]).app _ x = t := DisjointCopies.const_app_zero _ _
  change vertexLab ((stepNerve ha hb h).app _
    ((x, (const t : bmNerve.{u} ⟶ Δ[1]).app _ x) : (bmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋0⦌)) = _
  rw [hc]
  rfl

/-- The step keeps the algebra of `a` on the letters of `a₋`. -/
theorem stepNerve_minus :
    bmAlgColour 0 ▷ Δ[1] ≫ stepNerve ha hb h =
      fst _ _ ≫ relativeFunctorSpace.toHom
        ((bmSideAlgebras (over.{u} L) 0).ι.app _ (algebra 0 a)) := by
  rw [LabelledBimodules.toHom_algebra, ← LabelledBimodules.minus_byColour ha hb]
  refine LabelledWord.hom_ext ?_ fun x => ?_
  · rw [Category.assoc, stepNerve_over, whiskerRight_fst]
    rfl
  · exact congrArg LabelledWord.labNat (LabelledWord.ext_labNat rfl rfl)

/-- The step keeps the algebra of `b` on the letters of `a₊`. -/
theorem stepNerve_plus :
    bmAlgColour 1 ▷ Δ[1] ≫ stepNerve ha hb h =
      fst _ _ ≫ relativeFunctorSpace.toHom
        ((bmSideAlgebras (over.{u} L) 1).ι.app _ (algebra 1 b)) := by
  rw [LabelledBimodules.toHom_algebra, ← LabelledBimodules.plus_byColour ha hb]
  refine LabelledWord.hom_ext ?_ fun x => ?_
  · rw [Category.assoc, stepNerve_over, whiskerRight_fst]
    rfl
  · exact congrArg LabelledWord.labNat (LabelledWord.ext_labNat rfl rfl)

/-- At each vertex the step keeps inert edges. -/
theorem stepNerve_inert (t : (Δ[1] : SSet.{u}) _⦋0⦌) (e : bmNerve.{u} _⦋1⦌)
    (he : IsInertOver bmProj e) :
    IsInertOver (over L ≫ bmProj) ((lift (𝟙 _) (const t) ≫ stepNerve ha hb h).app _ e) := by
  rw [stepNerve_vertex]
  exact LabelledWord.isInertOver_byColour _ _ e he.1

/-- The left modules of the step at a vertex are the section of its middle label. -/
theorem stepModules_vertex (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    lift (𝟙 _) (const t) ≫ familyOverAlgebra (stepNerve_over ha hb h) (stepNerve_inert ha hb h)
        (stepNerve_minus ha hb h) =
      LabelledBimodules.sectionMap (le_stepLabel ha h (stdSimplex.obj₀Equiv t))
        (le_stepLabel hb h (stdSimplex.obj₀Equiv t)) := by
  refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad _).ι).1 (pullback.hom_ext ?_ ?_)) ?_
  · simp only [familyOverAlgebra, familyModules, LabelledBimodules.sectionMap,
      LabelledBimodules.modules, Category.assoc, pullback.lift_fst, Subcomplex.lift_ι_assoc]
    rw [← curry_natural_left]
    refine congrArg curry ?_
    rw [← stepNerve_vertex ha hb h t]
    rfl
  · simp only [familyOverAlgebra, familyModules, LabelledBimodules.sectionMap,
      LabelledBimodules.modules, Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd,
      Subcomplex.lift_ι_assoc, lift_fst]
  · rw [Category.assoc, familyOverAlgebra, LabelledBimodules.sectionMap, pullback.lift_snd,
      pullback.lift_snd, lift_fst]

/-- The bimodules of the step. -/
def stepBimodules :
    (Δ[1] : SSet.{u}) ⟶ bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b) :=
  familyBimodules (stepNerve_over ha hb h) (stepNerve_inert ha hb h) (stepNerve_minus ha hb h)
    (fun t e he => by
      rw [stepModules_vertex]
      exact LabelledBimodules.isInertOver_sectionMap _ _ e he) (stepNerve_plus ha hb h)

/-- The label of the module underlying a bimodule. -/
abbrev bimoduleLabel
    (v : (bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)) _⦋0⦌) : Option L :=
  vertexLab ((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b) ⟶
        rightModuleObjects _).app _ v)) ≫
    leftModuleOperadOver.toModule _ _).app _ (rmVertex ⟨1, fun _ => .m⟩)) 0

/-- A bimodule of the step has the middle label of its vertex. -/
theorem bimoduleLabel_step (t : (Δ[1] : SSet.{u}) _⦋0⦌) :
    bimoduleLabel ((stepBimodules ha hb h).app _ t) =
      some (stepLabel m m' (stdSimplex.obj₀Equiv t)) := by
  have hf : relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b) ⟶
        rightModuleObjects _).app _ ((stepBimodules ha hb h).app _ t))) =
      lift (𝟙 _) (const t) ≫ familyOverAlgebra (stepNerve_over ha hb h) (stepNerve_inert ha hb h)
        (stepNerve_minus ha hb h) := by
    refine Eq.trans ?_ (SSet.OverAlgebra.mapOfVertex_curry_app _ _)
    exact congrArg mapOfVertex
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ _ => φ.app (op ⦋0⦌) t) (familyBimodules_fst _ _ _ _ _))
  rw [bimoduleLabel, hf, Category.assoc, familyOverAlgebra_toModule, ← Category.assoc,
    lift_whiskerRight, Category.id_comp]
  rw [show lift prModuleSlice (const t) ≫ stepNerve.{u} ha hb h =
      prModuleSlice ≫ LabelledWord.byColour (le_stepLabel ha h (stdSimplex.obj₀Equiv t))
        (le_stepLabel hb h (stdSimplex.obj₀Equiv t)) by
    rw [← stepNerve_vertex ha hb h t, ← Category.assoc, comp_lift, Category.comp_id, comp_const]]
  exact (LabelledWord.labNat_val ((LabelledWord.byColourFunctor
    (le_stepLabel ha h (stdSimplex.obj₀Equiv t)) (le_stepLabel hb h (stdSimplex.obj₀Equiv t))).obj
      (BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj ⟨1, fun _ => .m⟩))) ⟨0, Nat.one_pos⟩).trans
        (congrArg some rfl)

include ha hb h in
/-- A step of labels is a morphism of bimodules between bimodules with those labels. -/
theorem exists_bimodule_edge_of_le :
    ∃ e : (bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)) _⦋1⦌,
      bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 1 e) =
          some m ∧
        bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 0 e) =
          some m' := by
  refine ⟨(stepBimodules ha hb h).app _ (stdSimplex.objEquiv.symm (𝟙 _)), ?_, ?_⟩ <;>
    rw [← SSet.δ_naturality_apply, bimoduleLabel_step] <;> rfl

/-- A morphism of bimodules between bimodules with labels `m` and `m'` has `m ≤ m'`. -/
theorem le_of_bimodule_edge
    (e : (bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)) _⦋1⦌)
    (h1 : bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 1 e) =
      some m)
    (h0 : bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 0 e) =
      some m') : m ≤ m' := by
  let M : SSet.{u} := bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)
  let D : M ⟶ (ihom rmNerve.{u}).obj (leftModuleOperadOver (over.{u} L) (algebra 0 a)) :=
    (pullback.fst _ _ : M ⟶ rightModuleObjects _) ≫ (rightModuleObjects _).ι ≫ pullback.fst _ _
  have hD : uncurry D ≫ leftModuleOperadOver.proj (over.{u} L) (algebra 0 a) = fst _ _ := by
    refine curry_injective ?_
    rw [curry_natural_right, curry_uncurry, Category.assoc, Category.assoc, pullback.condition]
    simp only [comp_const]
    exact ((curry_fst_comp (𝟙 rmNerve.{u})).symm.trans (congrArg curry (Category.comp_id _)))
  set F := (uncurry D ≫ leftModuleOperadOver.toModule _ _).app (op ⦋1⦌)
    ((rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩), e) : (rmNerve.{u} ⊗ M : SSet.{u}) _⦋1⦌)
    with hF
  have hend : ∀ k : Fin 2, vertexLab ((total.{u} L).δ k F) 0 = bimoduleLabel (M.δ k e) := fun k => by
    have hk : ((rmNerve.{u} ⊗ M : SSet.{u})).δ k
        (rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩), e) =
        (rmVertex ⟨1, fun _ => .m⟩, M.δ k e) := by
      refine Prod.ext ?_ rfl
      fin_cases k
      · exact SSet.δ_comp_σ_self_apply (S := rmNerve.{u}) (i := (0 : Fin 1)) (rmVertex ⟨1, fun _ => .m⟩)
      · exact SSet.δ_comp_σ_succ_apply (S := rmNerve.{u}) (i := (0 : Fin 1)) (rmVertex ⟨1, fun _ => .m⟩)
    refine congrArg (fun v => vertexLab v 0) ?_
    refine ((SSet.δ_naturality_apply (uncurry D ≫ leftModuleOperadOver.toModule _ _) k
      ((rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩), e) :
        (rmNerve.{u} ⊗ M : SSet.{u}) _⦋1⦌)).symm.trans (congrArg _ hk)).trans ?_
    have hv : lift (𝟙 rmNerve.{u}) (const (M.δ k e)) ≫ uncurry D =
        mapOfVertex (D.app _ (M.δ k e)) := by
      rw [← SSet.OverAlgebra.mapOfVertex_curry_app, curry_uncurry]
    refine Eq.trans ?_ (congrArg (fun φ : rmNerve.{u} ⟶ _ =>
      (φ ≫ leftModuleOperadOver.toModule (over.{u} L) (algebra 0 a)).app (op ⦋0⦌)
        (rmVertex ⟨1, fun _ => .m⟩)) hv)
    change _ = (uncurry D ≫ leftModuleOperadOver.toModule _ _).app (op ⦋0⦌)
      ((rmVertex ⟨1, fun _ => .m⟩, (const (M.δ k e) : rmNerve.{u} ⟶ M).app _
        (rmVertex ⟨1, fun _ => .m⟩)) : (rmNerve.{u} ⊗ M : SSet.{u}) _⦋0⦌)
    rw [DisjointCopies.const_app_zero]
  have hover : (over L).app _ F =
      prModuleSlice.app _ (rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩)) := by
    have hc : (uncurry D ≫ leftModuleOperadOver.toModule _ _) ≫ over L =
        fst _ _ ≫ prModuleSlice := by
      rw [Category.assoc, leftModuleOperadOver.toModule_comp, ← Category.assoc, hD]
    exact congrArg (fun φ : rmNerve.{u} ⊗ M ⟶ bmNerve.{u} => φ.app (op ⦋1⦌)
      ((rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩), e) : (rmNerve.{u} ⊗ M : SSet.{u}) _⦋1⦌)) hc
  have key : ∀ E : bmNerve.{u} _⦋1⦌, E = (over L).app _ F →
      ∀ (i : Fin (E.down.obj 0).n) (j : Fin (E.down.obj 1).n),
      (E.down.map' 0 1).toAss.toFun i = some j → i.1 = 0 → j.1 = 0 → m ≤ m' := by
    rintro E rfl i j hij hi hj
    obtain ⟨x, y, hx, hy, hxy⟩ := LabelledBimodules.exists_le_of_edge F i j hij
    rw [hi, hend, h1] at hx
    rw [hj, hend, h0] at hy
    rwa [Option.some_injective _ hx, Option.some_injective _ hy]
  exact key _ hover.symm ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
    (congrArg (fun f : BM.Hom _ _ => f.toAss.toFun ⟨0, Nat.one_pos⟩)
      (BM.prFunctor.map_id (LM.ofColor .m, RM.reverse.obj ⟨1, fun _ => .m⟩))) rfl rfl

/-- Between bimodules the morphisms are the inequalities of their labels: for upper bounds `m`
and `m'` of `a` and `b` there is one exactly when `m ≤ m'`. -/
theorem exists_bimodule_edge_iff (ha : a ≤ m) (hb : b ≤ m) :
    (∃ e : (bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)) _⦋1⦌,
      bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 1 e) =
          some m ∧
        bimoduleLabel ((bimoduleObjectsOver (over.{u} L) (algebra 0 a) (algebra 1 b)).δ 0 e) =
          some m') ↔ m ≤ m' :=
  ⟨fun ⟨e, h1, h0⟩ => le_of_bimodule_edge e h1 h0, fun h => exists_bimodule_edge_of_le ha hb h⟩

/-- The edge of the step beside the module letter. -/
abbrev moduleStep : (rmNerve.{u} ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  (rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩), stdSimplex.objEquiv.symm (𝟙 _))

include ha h in
/-- A step of labels above `a` is a morphism of left `a`-modules over the module colour. -/
theorem exists_leftModule_edge_of_le :
    ∃ e : (leftModuleOperadOver (over.{u} L) (algebra 0 a)) _⦋1⦌,
      (leftModuleOperadOver.proj _ _).app _ e = rmNerve.{u}.σ 0 (rmVertex ⟨1, fun _ => .m⟩) ∧
        vertexLab ((leftModuleOperadOver.toModule _ _).app _
          ((leftModuleOperadOver (over.{u} L) (algebra 0 a)).δ 1 e)) 0 = some m ∧
        vertexLab ((leftModuleOperadOver.toModule _ _).app _
          ((leftModuleOperadOver (over.{u} L) (algebra 0 a)).δ 0 e)) 0 = some m' := by
  set φ := familyOverAlgebra (stepNerve_over.{u} ha ha h) (stepNerve_inert ha ha h)
    (stepNerve_minus ha ha h) with hφ
  have hp : ∀ z, (leftModuleOperadOver.proj _ _).app (op ⦋1⦌) (φ.app _ z) =
      (fst rmNerve.{u} Δ[1]).app (op ⦋1⦌) z := fun z =>
    congrArg (fun ψ : rmNerve.{u} ⊗ Δ[1] ⟶ rmNerve.{u} => ψ.app (op ⦋1⦌) z)
      (familyOverAlgebra_proj _ _ _)
  have hm : ∀ k : Fin 2, vertexLab ((leftModuleOperadOver.toModule _ _).app _
      ((leftModuleOperadOver (over.{u} L) (algebra 0 a)).δ k (φ.app _ moduleStep))) 0 =
        some (stepLabel m m' (stdSimplex.obj₀Equiv
          ((Δ[1] : SSet.{u}).δ k (stdSimplex.objEquiv.symm (𝟙 _))))) := fun k => by
    rw [← SSet.δ_naturality_apply]
    have hd : (rmNerve.{u} ⊗ Δ[1] : SSet.{u}).δ k moduleStep =
        (rmVertex ⟨1, fun _ => .m⟩, (Δ[1] : SSet.{u}).δ k (stdSimplex.objEquiv.symm (𝟙 _))) := by
      refine Prod.ext ?_ rfl
      fin_cases k
      · exact SSet.δ_comp_σ_self_apply (S := rmNerve.{u}) (i := (0 : Fin 1)) (rmVertex ⟨1, fun _ => .m⟩)
      · exact SSet.δ_comp_σ_succ_apply (S := rmNerve.{u}) (i := (0 : Fin 1)) (rmVertex ⟨1, fun _ => .m⟩)
    refine (congrArg (fun z => vertexLab
      ((φ ≫ leftModuleOperadOver.toModule _ _).app (op ⦋0⦌) z) 0) hd).trans ?_
    rw [hφ, familyOverAlgebra_toModule]
    exact (LabelledWord.labNat_val ((LabelledWord.byColourFunctor
      (le_stepLabel ha h _) (le_stepLabel ha h _)).obj
        (BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj ⟨1, fun _ => .m⟩))) ⟨0, Nat.one_pos⟩).trans
          (congrArg some rfl)
  exact ⟨φ.app _ moduleStep, hp _, hm 1, hm 0⟩

end FoundationalLemmas.OverAlgebra

end
