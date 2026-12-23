import Canon.Lemmas.FoundationalLemmas.OverAlgebra.MonoidBimodule
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.RegularEdges

/-!
# Maps of left modules over a monoid acting on itself

In the words with operations on a monoid `G` an edge of left modules over the identity of the
module colour has a component at each colour.

* `moduleEdge_equivariant`: an edge of `LMod_G(C_m)` between regular modules has a component `f`
  at the module colour with `f (g * x) = g * f x`.
* `exists_leftModule_edge_not_fixed`: for a unit that does not commute with some element, an edge
  of `LMod(C_m)` between two modules over `G` is no edge of `LMod_G(C_m)`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

section Evaluation

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- On the algebra letters the left modules over `A` are `A` after `∧'`. -/
theorem assToLM_leftModuleEval (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    assToLM ▷ leftModuleOperadOver q A ≫
        lmNerve.{u} ◁ leftModuleOperadOver.toLeftModule q A ≫ leftModuleEval q =
      assNerve.{u} ◁ (leftModuleOperadOver.proj q A ≫ tauNerveMap) ≫ wedgeNerveMap ≫
        relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A) := by
  refine curry_injective ?_
  have h := congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _) (pullback.condition
    (f := relativeLeftModuleOperad.toMinusAlgebras q) (g := algebraRightModuleLift q A))
  simp only [Category.assoc, algebraRightModuleLift_comp_fst,
    relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst] at h
  rw [← curry_pre_app, leftModuleEval, ← uncurry_natural_left, curry_uncurry]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [curry_natural_left, leftModuleOperadOver.proj]
  exact h

end Evaluation

variable {G : Type} [Monoid G]

/-- An edge of left modules over a monoid between regular modules is equivariant. -/
theorem moduleEdge_equivariant
    (e : (leftModuleOperadOver (endOver.{u} G) (monoidAlgebra G 0)) _⦋1⦌)
    (he : (leftModuleOperadOver.proj _ _).app _ e = rmNerve.{u}.σ 0 (rmVertex moduleRM))
    (h0 : IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 1
      ((leftModuleOperadOver.toLeftModule _ _).app _ e)))
    (h1 : IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 0
      ((leftModuleOperadOver.toLeftModule _ _).app _ e)))
    (g x : G) :
    component ((leftModuleOperadOver.toLeftModule _ _).app _ e) .m (g * x) =
      g * component ((leftModuleOperadOver.toLeftModule _ _).app _ e) .m x := by
  set e' := (leftModuleOperadOver.toLeftModule (endOver.{u} G) (monoidAlgebra G 0)).app _ e
  let v : ℕ → G := fun i => if i = 0 then g else if i = 1 then x else 1
  set c := value ((leftModuleEval _).app _ (lmNerve.{u}.σ 0 (lmVertex (LM.tuple 1)), e')) v
  have halg : ∀ w : ℕ → G,
      value ((leftModuleEval _).app _ (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor .a)), e')) w 0 =
        w 0 := fun w => by
    have h := congrArg (fun φ : assNerve.{u} ⊗ leftModuleOperadOver (endOver.{u} G)
        (monoidAlgebra G 0) ⟶ endTotal.{u} G =>
      φ.app (op ⦋1⦌)
        (assNerve.{u}.σ 0 (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ)))), e))
      (assToLM_leftModuleEval (endOver.{u} G) (monoidAlgebra G 0))
    have hl : (leftModuleEval (endOver.{u} G)).app _
        (lmNerve.{u}.σ 0 (lmVertex (LM.ofColor .a)), e') =
      (assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫ relativeFunctorSpace.toHom
          ((bmSideAlgebras (endOver.{u} G) 0).ι.app _ (monoidAlgebra G 0))).app _
        ((assNerve.{u} ⊗ rmNerve.{u} : SSet.{u}).σ 0
          (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))), rmVertex moduleRM)) := by
      refine Eq.trans ?_ (h.trans ?_)
      · refine congrArg (fun z => (leftModuleEval (endOver.{u} G)).app (op ⦋1⦌)
          ((z, e') : (lmNerve.{u} ⊗ _ : SSet.{u}) _⦋1⦌)) ?_
        refine Eq.trans ?_ (SSet.σ_naturality_apply assToLM 0 _).symm
        rfl
      · refine congrArg (fun z => (wedgeNerveMap ≫ relativeFunctorSpace.toHom
          ((bmSideAlgebras (endOver.{u} G) 0).ι.app _ (monoidAlgebra G 0))).app (op ⦋1⦌)
          ((_, tauNerveMap.app _ z) : (assNerve.{u} ⊗ trivNerve.{u} : SSet.{u}) _⦋1⦌)) he
    rw [hl]
    refine (congrArg (fun z => value z w 0) (SSet.σ_naturality_apply _ 0 _)).trans (value_σ _ w ?_)
    rw [monoidAlgebra, toHom_algebraOfSection (monoidSection G) 0]
    exact Nat.one_pos
  have hA := component_naturality e' h0 h1 (LM.inertA 0) v 0
  have hM := component_naturality e' h0 h1 LM.inertM v 0
  have hact := component_naturality e' h0 h1 (LM.act 1) v 0
  rw [halg] at hA
  simp only [value_slice] at hA hM hact
  have hn : ∀ t : LM, t = LM.ofColor .a ∨ t = LM.ofColor .m →
      0 < (BM.pr t (RM.reverse.obj moduleRM)).n := by
    rintro t (rfl | rfl) <;> decide
  rw [dif_pos (hn _ (Or.inl rfl)), dif_pos (hn _ (Or.inl rfl))] at hA
  rw [dif_pos (hn _ (Or.inr rfl))] at hM hact
  have hfA : ((BM.prFunctor.map ((LM.inertA 0, 𝟙 (RM.reverse.obj moduleRM)) :
      (LM.tuple 1, RM.reverse.obj moduleRM) ⟶ (LM.ofColor .a, RM.reverse.obj moduleRM))).toAss.fibre
        ⟨0, Nat.one_pos⟩).map Fin.val = [0] := by decide
  have hfM : ((BM.prFunctor.map ((LM.inertM, 𝟙 (RM.reverse.obj moduleRM)) :
      (LM.tuple 1, RM.reverse.obj moduleRM) ⟶ (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre
        ⟨0, Nat.one_pos⟩).map Fin.val = [1] := by decide
  have hfact : ((BM.prFunctor.map ((LM.act 1, 𝟙 (RM.reverse.obj moduleRM)) :
      (LM.tuple 1, RM.reverse.obj moduleRM) ⟶ (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre
        ⟨0, Nat.one_pos⟩).map Fin.val = [0, 1] := by decide
  have hcomp : ∀ {n : ℕ} (l : List (Fin n)) (w : ℕ → G),
      (l.map fun i => w i.1) = (l.map Fin.val).map w := fun l w => by
    rw [List.map_map]
    rfl
  have hone : ∀ (α : LM.tuple 1 ⟶ LM.ofColor .m) (y : G),
      (if hk : 0 < (BM.pr (LM.ofColor .m) (RM.reverse.obj moduleRM)).n then
        (((BM.prFunctor.map ((α, 𝟙 (RM.reverse.obj moduleRM)) :
          (LM.tuple 1, RM.reverse.obj moduleRM) ⟶
            (LM.ofColor .m, RM.reverse.obj moduleRM))).toAss.fibre ⟨0, hk⟩).map
          fun i => v i.1).prod else 1) = y →
      value ((lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
        sectionNerve (EndWord.multiplication G)).app _ (lmEdge α)) v =
          fun i => if i = 0 then y else 1 := fun α y hy => funext fun i => by
    rw [value_slice]
    split_ifs with hi h0 h0
    · subst h0
      rwa [dif_pos hi] at hy
    · exact absurd (lt_of_lt_of_eq hi (show (BM.pr (LM.ofColor .m)
        (RM.reverse.obj moduleRM)).n = 1 by decide)) (by omega)
    · subst h0
      exact absurd (hn _ (Or.inr rfl)) hi
    · rfl
  rw [hcomp, hfA] at hA
  rw [hcomp (w := c), hfM] at hM
  rw [hcomp (w := c), hfact] at hact
  rw [hcomp, hfA] at hA
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hA hM hact
  replace hA : c 0 = v 0 := hA
  rw [hone LM.inertM x (by rw [dif_pos (hn _ (Or.inr rfl)), hcomp, hfM]; simp [v])] at hM
  rw [hone (LM.act 1) (g * x) (by rw [dif_pos (hn _ (Or.inr rfl)), hcomp, hfact]; simp [v]), hA, hM]
    at hact
  simpa [component, v] using hact.symm

/-- For a unit that does not commute with some element, some edge of left modules between two
regular modules over the same algebra moves the algebra, so it is no edge of the left modules
over that algebra. -/
theorem exists_leftModule_edge_not_fixed {c : Gˣ} {g : G} (hc : ↑c * g ≠ g * ↑c) :
    ∃ e : (relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}) _⦋1⦌,
      (relativeLeftModuleOperad.proj (endOver.{u} G)).app _ e =
        rmNerve.{u}.σ 0 (rmVertex moduleRM) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 1 e) ∧
      IsRegular ((relativeLeftModuleOperad (endOver.{u} G) : SSet.{u}).δ 0 e) ∧
      ¬ ∃ e' : (leftModuleOperadOver (endOver.{u} G) (monoidAlgebra G 0)) _⦋1⦌,
        (leftModuleOperadOver.proj _ _).app _ e' = rmNerve.{u}.σ 0 (rmVertex moduleRM) ∧
          (leftModuleOperadOver.toLeftModule _ _).app _ e' = e := by
  obtain ⟨e, he, h1, h0, -, hm⟩ := exists_leftModule_edge_twist.{u} ![c, 1]
  refine ⟨e, he, h1, h0, ?_⟩
  rintro ⟨e', he', rfl⟩
  have h := moduleEdge_equivariant e' he' h1 h0 g 1
  rw [hm, hm] at h
  exact hc (by simpa using h)

end FoundationalLemmas.OverAlgebra

end
