import Canon.Lemmas.FoundationalLemmas.OverAlgebra.ModuleEdges

/-!
# Maps of bimodules over a monoid acting on itself from the two sides

In the words with operations on a monoid `G` an edge of `RMod_G(LMod_G(C_m))` between bimodules
whose underlying functor is multiplication has a component `f` at the module colour.

* `bimoduleEdge_equivariant`: it commutes with the right action, `f (x * h) = f x * h`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

/-- A map into a function complex, evaluated at a degenerate edge, is the functor at the vertex. -/
theorem uncurry_app_degenerate {K M X : SSet.{u}} (F : M ⟶ (ihom K).obj X) (a : K _⦋1⦌)
    (w : M _⦋0⦌) : (uncurry F).app _ (a, M.σ 0 w) = (mapOfVertex (F.app _ w)).app _ a := by
  have h := functorAt_curry (uncurry F) w
  rw [curry_uncurry] at h
  refine Eq.trans ?_ (congrArg (fun φ : K ⟶ X => φ.app (op ⦋1⦌) a) h).symm
  exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (uncurry F).app (op ⦋1⦌)
    ((a, M.map r.op w) : (K ⊗ M : SSet.{u}) _⦋1⦌)) (Subsingleton.elim _ _)

/-- Uncurrying the constant map at a vertex of a function complex forgets the second factor. -/
theorem uncurry_const {K M X : SSet.{u}} (v : ((ihom K).obj X) _⦋0⦌) :
    uncurry (const v : M ⟶ (ihom K).obj X) = fst K M ≫ mapOfVertex v := by
  rw [show (const v : M ⟶ (ihom K).obj X) =
    stdSimplex.isTerminalObj₀.from M ≫ SSet.yonedaEquiv.symm v by
      rw [SSet.yonedaEquiv_symm_zero, comp_const],
    uncurry_natural_left, mapOfVertex, ← Category.assoc (fst K M)]
  congr 1

section Evaluation

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u}) (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
  (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌)

/-- The evaluation of bimodules at the letters of `RM^⊗`. -/
abbrev bimoduleEval : rmNerve.{u} ⊗ bimoduleObjectsOver q A B ⟶ C :=
  uncurry ((pullback.fst _ _ :
      bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)) ≫
    (rightModuleObjects (leftModuleOperadOver.proj q A)).ι ≫ pullback.fst _ _) ≫
      leftModuleOperadOver.toModule q A

/-- On the algebra letters the bimodules over `B` are `B`. -/
theorem assToRM_bimoduleEval :
    assToRM ▷ bimoduleObjectsOver q A B ≫ bimoduleEval q A B =
      fst _ _ ≫ relativeFunctorSpace.toHom ((bmSideAlgebras q 1).ι.app _ B) := by
  refine curry_injective ?_
  rw [bimoduleEval, ← Category.assoc, curry_natural_right, ← curry_pre_app, curry_uncurry]
  have h : (pullback.fst _ _ :
        bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)) ≫
      (rightModuleObjects (leftModuleOperadOver.proj q A)).ι ≫ pullback.fst _ _ ≫
        (pre assToRM.{u}).app (leftModuleOperadOver q A) ≫
          (ihom assNerve.{u}).map (leftModuleOperadOver.toModule q A) =
      const ((pullback.fst _ _ : relativeFunctorSpace (bmAlgColour 1) q ⟶ _).app _
        ((bmSideAlgebras q 1).ι.app _ B)) := by
    rw [← bimoduleAlgebraRestriction_fst, pullback.condition_assoc, const_comp, comp_const]
  simp only [Category.assoc]
  refine h.trans (uncurry_injective ?_)
  rw [uncurry_curry]
  exact uncurry_const _

end Evaluation

variable {G : Type} [Monoid G]

/-- The map of `RM^⊗` to the algebra letter of an algebra and a module letter. -/
def rightInertA : pairRM ⟶ Ass.toRM.obj (1 : ℕ) :=
  ⟨Ass.reverse.map (LM.inertA 0).toAss, LM.inertA 0,
    Ass.Hom.ext rfl (funext fun _ => (List.reverse_reverse _).symm)⟩

/-- The map of `RM^⊗` to the module letter of an algebra and a module letter. -/
def rightInertM : pairRM ⟶ moduleRM :=
  ⟨Ass.reverse.map LM.inertM.toAss, LM.inertM,
    Ass.Hom.ext rfl (funext fun _ => (List.reverse_reverse _).symm)⟩

/-- The operation of the edge of a product of words beside the module letter of `LM^⊗`. -/
theorem value_rightSlice {t t' : RM} (α : t ⟶ t') (v : ℕ → G) (k : ℕ) :
    value ((prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _
        (ULift.up (ComposableArrows.mk₁ α) : rmNerve.{u} _⦋1⦌)) v k =
      if hk : k < (BM.pr (LM.ofColor .m) (RM.reverse.obj t')).n then
        (((BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map α) :
          (LM.ofColor .m, RM.reverse.obj t) ⟶ (LM.ofColor .m, RM.reverse.obj t'))).toAss.fibre
            ⟨k, hk⟩).map fun i => v i.1).prod else 1 := by
  have h : (prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _
      (ULift.up (ComposableArrows.mk₁ α) : rmNerve.{u} _⦋1⦌) =
        (ULift.up (ComposableArrows.mk₁ ((EndWord.multiplication G).map
          (BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map α) :
            (LM.ofColor .m, RM.reverse.obj t) ⟶ (LM.ofColor .m, RM.reverse.obj t'))))) :
          (endTotal.{u} G) _⦋1⦌) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl (by
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      rfl))
  rw [h]
  unfold value
  refine dite_congr rfl (fun hk => ?_) (fun _ => rfl)
  refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
  exact dif_pos ((Ass.Hom.mem_fibre _ i _).1 hi)

/-- A bimodule over a monoid whose underlying functor is multiplication. -/
def IsRegularBimodule
    (v : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋0⦌) :
        Prop :=
  relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶
        rightModuleObjects _).app _ v)) ≫ leftModuleOperadOver.toModule _ _ =
    prModuleSlice ≫ sectionNerve (EndWord.multiplication G)

/-- The component at the module colour of an edge of bimodules over a monoid. -/
def bimoduleComponent
    (e : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋1⦌)
    (x : G) : G :=
  value ((bimoduleEval _ _ _).app _ (rmNerve.{u}.σ 0 (rmVertex moduleRM), e))
    (fun i => if i = 0 then x else 1) 0

/-- An edge of bimodules over a monoid between regular bimodules commutes with the right action. -/
theorem bimoduleEdge_equivariant
    (e : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋1⦌)
    (h1 : IsRegularBimodule
      ((bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).δ 1 e))
    (h0 : IsRegularBimodule
      ((bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)).δ 0 e))
    (x h : G) : bimoduleComponent e (x * h) = bimoduleComponent e x * h := by
  let M : SSet.{u} := bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)
  set ev := bimoduleEval (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) with hev
  let v : ℕ → G := fun i => if i = 0 then h else if i = 1 then x else 1
  set c := value (ev.app _ (rmNerve.{u}.σ 0 (rmVertex pairRM), e)) v
  have nat : ∀ {t t' : RM} (α : t ⟶ t') (k : ℕ),
      value ((prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _
          (ULift.up (ComposableArrows.mk₁ α) : rmNerve.{u} _⦋1⦌))
          (value (ev.app _ (rmNerve.{u}.σ 0 (rmVertex t), e)) v) k =
        value (ev.app _ (rmNerve.{u}.σ 0 (rmVertex t'), e))
          (value ((prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _
            (ULift.up (ComposableArrows.mk₁ α) : rmNerve.{u} _⦋1⦌)) v) k := by
    intro t t' α k
    set a : rmNerve.{u} _⦋1⦌ := ULift.up (ComposableArrows.mk₁ α)
    have hend : ∀ w : M _⦋0⦌, IsRegularBimodule w →
        ev.app _ (a, M.σ 0 w) =
          (prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _ a := fun w hw =>
      (congrArg ((leftModuleOperadOver.toModule _ _).app _) (uncurry_app_degenerate _ a w)).trans
        (congrArg (fun φ : rmNerve.{u} ⟶ _ => φ.app (op ⦋1⦌) a) hw)
    have hn := eval_naturality ev a e v k
    have ha1 : rmNerve.{u}.δ 1 a = rmVertex t := congrArg ULift.up (ComposableArrows.ext₀ rfl)
    have ha0 : rmNerve.{u}.δ 0 a = rmVertex t' := congrArg ULift.up (ComposableArrows.ext₀ rfl)
    rwa [ha1, ha0, hend _ h0, hend _ h1] at hn
  have halg : ∀ w : ℕ → G,
      value (ev.app _ (rmNerve.{u}.σ 0 (rmVertex (Ass.toRM.obj (1 : ℕ))), e)) w 0 = w 0 :=
          fun w => by
    have h := congrArg (fun φ : assNerve.{u} ⊗ M ⟶ endTotal.{u} G => φ.app (op ⦋1⦌)
      (assNerve.{u}.σ 0 (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ)))), e))
      (assToRM_bimoduleEval (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1))
    have hl : ev.app _ (rmNerve.{u}.σ 0 (rmVertex (Ass.toRM.obj (1 : ℕ))), e) =
        (relativeFunctorSpace.toHom ((bmSideAlgebras (endOver.{u} G) 1).ι.app _
          (monoidAlgebra G 1))).app _
            (assNerve.{u}.σ 0 (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))))) := by
      refine Eq.trans ?_ h
      refine congrArg (fun z => ev.app (op ⦋1⦌) ((z, e) : (rmNerve.{u} ⊗ M : SSet.{u}) _⦋1⦌)) ?_
      refine Eq.trans ?_ (SSet.σ_naturality_apply assToRM 0 _).symm
      rfl
    rw [hl]
    refine (congrArg (fun z => value z w 0) (SSet.σ_naturality_apply _ 0 _)).trans (value_σ _ w ?_)
    rw [monoidAlgebra, toHom_algebraOfSection (monoidSection G) 1]
    exact Nat.one_pos
  have hA := nat rightInertA 0
  have hM := nat rightInertM 0
  have hact := nat rightActionMap 0
  rw [halg] at hA
  simp only [value_rightSlice] at hA hM hact
  have hnA : 0 < (BM.pr (LM.ofColor .m) (RM.reverse.obj (Ass.toRM.obj (1 : ℕ)))).n := by decide
  have hnM : 0 < (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM)).n := by decide
  rw [dif_pos hnA, dif_pos hnA] at hA
  rw [dif_pos hnM] at hM hact
  have hfA : ((BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map rightInertA) :
      (LM.ofColor .m, RM.reverse.obj pairRM) ⟶
        (LM.ofColor .m, RM.reverse.obj (Ass.toRM.obj (1 : ℕ))))).toAss.fibre
          ⟨0, Nat.one_pos⟩).map Fin.val = [0] := by decide
  have hfM : ((BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map rightInertM) :
      (LM.ofColor .m, RM.reverse.obj pairRM) ⟶
        (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre ⟨0, Nat.one_pos⟩).map Fin.val =
            [1] := by
    decide
  have hfact : ((BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map rightActionMap) :
      (LM.ofColor .m, RM.reverse.obj pairRM) ⟶
        (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre ⟨0, Nat.one_pos⟩).map Fin.val =
            [1, 0] := by
    decide
  have hcomp : ∀ {n : ℕ} (l : List (Fin n)) (w : ℕ → G),
      (l.map fun i => w i.1) = (l.map Fin.val).map w := fun l w => by
    rw [List.map_map]
    rfl
  have hone : ∀ (α : pairRM ⟶ moduleRM) (y : G),
      (if hk : 0 < (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM)).n then
        (((BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map α) :
          (LM.ofColor .m, RM.reverse.obj pairRM) ⟶
            (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre ⟨0, hk⟩).map
          fun i => v i.1).prod else 1) = y →
      value ((prModuleSlice ≫ sectionNerve (EndWord.multiplication G)).app _
        (ULift.up (ComposableArrows.mk₁ α) : rmNerve.{u} _⦋1⦌)) v =
          fun i => if i = 0 then y else 1 := fun α y hy => funext fun i => by
    rw [value_rightSlice]
    split_ifs with hi h0' h0'
    · subst h0'
      rwa [dif_pos hi] at hy
    · exact absurd (lt_of_lt_of_eq hi (show (BM.pr (LM.ofColor .m)
        (RM.reverse.obj moduleRM)).n = 1 by decide)) (by omega)
    · subst h0'
      exact absurd hnM hi
    · rfl
  rw [hcomp, hfA] at hA
  rw [hcomp (w := c), hfM] at hM
  rw [hcomp (w := c), hfact] at hact
  rw [hcomp, hfA] at hA
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hA hM hact
  replace hA : c 0 = v 0 := hA
  rw [hone rightInertM x (by rw [dif_pos hnM, hcomp, hfM]; simp [v])] at hM
  rw [hone rightActionMap (x * h) (by rw [dif_pos hnM, hcomp, hfact]; simp [v]), hA, hM] at hact
  have hfin := hact.symm
  simp [v] at hfin
  exact hfin

end FoundationalLemmas.OverAlgebra

end
