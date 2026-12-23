import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleOfSection
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.MonoidSection

/-!
# A monoid acting on itself, as a bimodule over the bimodule operad

For a monoid `G`, the words of `BM^⊗` with operations on `G` carry `G` as an algebra in each
algebra colour and as a bimodule over itself: a word `g₁ … g_k x h₁ … h_l` goes to the product
in this order.  For a monoid that is not commutative this tells the two sides apart.

* `exists_monoid_bimodule`: the bimodule, with its underlying functor.
* `leftAction_value`, `rightAction_value`: `(g, x) ↦ g * x` and `(x, h) ↦ x * h`.
* `not_exists_bimodule_opposite`: with two elements that do not commute it is no right module
  over the opposite monoid.
* `not_exists_leftModule_opposite`: the left regular action is no module over the opposite
  monoid.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.OverAlgebra

open SSet

variable (G : Type) [Monoid G]

/-- A monoid is a bimodule over itself, by multiplication in the order of the letters. -/
theorem exists_monoid_bimodule :
    ∃ v : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1)) _⦋0⦌,
      relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
        bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (monoidAlgebra G 1) ⟶
          rightModuleObjects _).app _ v)) ≫ leftModuleOperadOver.toModule _ _ =
        prModuleSlice ≫ sectionNerve (EndWord.multiplication G) :=
  exists_bimodule_ofSection (monoidSection G)

/-- On a fibre of two letters the multiplication is the product in their order. -/
theorem multiplication_pair {x y : BM} (f : x ⟶ y) (j : Fin y.n) {i i' : ℕ}
    (hfib : (f.toAss.fibre j).map Fin.val = [i, i']) (v : ℕ → G) :
    ((EndWord.multiplication G).map f).oper j (fun k _ => v k.1) = v i * v i' := by
  change EndWord.fibreProd G f j (fun k _ => v k.1) = _
  rw [EndWord.fibreProd, List.map_congr_left fun k hk => dif_pos ((f.toAss.mem_fibre k j).1 hk),
    show (fun k : Fin x.n => v k.1) = v ∘ Fin.val from rfl, ← List.map_map, hfib]
  simp

/-- Two letters, the module letter last. -/
abbrev pairRM : RM := ⟨2, (LM.tuple 1).col⟩

/-- The right action map: the module letter comes first. -/
def rightActionMap : pairRM ⟶ moduleRM :=
  ⟨Ass.reverse.map (LM.act 1).toAss, LM.act 1,
    Ass.Hom.ext rfl (funext fun _ => (List.reverse_reverse _).symm)⟩

/-- The left action beside the module colour, as a map of words. -/
abbrev leftActionWord : BM.prFunctor.obj (LM.tuple 1, RM.reverse.obj moduleRM) ⟶
    BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj moduleRM) :=
  BM.prFunctor.map ((LM.act 1, 𝟙 (RM.reverse.obj moduleRM)) :
    (LM.tuple 1, RM.reverse.obj moduleRM) ⟶ (LM.ofColor .m, RM.reverse.obj moduleRM))

/-- The right action beside the module colour, as a map of words. -/
abbrev rightActionWord : BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj pairRM) ⟶
    BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj moduleRM) :=
  BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map rightActionMap) :
    (LM.ofColor .m, RM.reverse.obj pairRM) ⟶ (LM.ofColor .m, RM.reverse.obj moduleRM))

/-- The left action of `G` on itself: the algebra letter is `0` and the module letter `1`, and
the operation is `g * x`. -/
theorem leftAction_value (v : ℕ → G) :
    ((EndWord.multiplication G).map leftActionWord).oper ⟨0, Nat.one_pos⟩ (fun i _ => v i.1) =
      v 0 * v 1 :=
  multiplication_pair G leftActionWord ⟨0, Nat.one_pos⟩ (by decide) v

/-- The right action of `G` on itself: in the source the algebra letter is `0` and the module
letter `1`, and the operation is `x * h`. -/
theorem rightAction_value (v : ℕ → G) :
    ((EndWord.multiplication G).map rightActionWord).oper ⟨0, Nat.one_pos⟩ (fun i _ => v i.1) =
      v 1 * v 0 :=
  multiplication_pair G rightActionWord ⟨0, Nat.one_pos⟩ (by decide) v

/-- The opposite multiplication on the same type. -/
abbrev oppositeMonoid : Monoid G where
  mul a b := b * a
  mul_assoc a b c := (mul_assoc c b a).symm
  one := 1
  one_mul := mul_one
  mul_one := one_mul
  npow n x := x ^ n
  npow_zero := pow_zero
  npow_succ n x := pow_succ' x n

/-- The opposite monoid as an algebra in an algebra colour. -/
def oppositeAlgebra (c : Fin 2) : (bmSideAlgebras (endOver.{u} G) c : SSet.{u}) _⦋0⦌ :=
  @monoidAlgebra G (oppositeMonoid G) c

/-- If two elements do not commute, a monoid and its opposite differ as algebras in every algebra
colour: their products of two letters differ. -/
theorem algebraMapOf_opposite_ne {a b : G} (hab : a * b ≠ b * a) (c : Fin 2) :
    algebraMapOf.{u} (EndWord.multiplication G) c ≠
      algebraMapOf.{u} (@EndWord.multiplication G (oppositeMonoid G)) c := by
  intro h
  let m : (show Assoc from (2 : ℕ)) ⟶ (show Assoc from (1 : ℕ)) :=
    Ass.ofOrdering (List.finRange 2) (List.nodup_finRange 2)
  let f : (BM.algColour c).obj _ ⟶ (BM.algColour c).obj _ := (BM.algColour c).map m
  have hobj : ∀ Φ : BM ⥤ EndWord G, (algebraMapOf.{u} Φ c).app _
      (ULift.up (ComposableArrows.mk₁ m) : assNerve.{u} _⦋1⦌) =
        (ULift.up (ComposableArrows.mk₁ (Φ.map f)) :
          (SSet.uliftFunctor.{u}.obj (nerve (EndWord G))) _⦋1⦌) := fun Φ =>
    congrArg ULift.up (nerveMap_app_mk₁ (BM.algColour c ⋙ Φ) m)
  have h2 := congrArg (fun φ => φ.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ m) : assNerve.{u} _⦋1⦌)) h
  dsimp only at h2
  rw [hobj, hobj] at h2
  have h3 : (EndWord.multiplication G).map f =
      (@EndWord.multiplication G (oppositeMonoid G)).map f :=
    (Arrow.mk_inj _ _).1
      (congrArg (fun F : ComposableArrows (EndWord G) 1 => Arrow.mk F.hom) (congrArg ULift.down h2))
  let v : ℕ → G := fun i => if i = 0 then a else b
  have hfib : (f.toAss.fibre ⟨0, Nat.one_pos⟩).map Fin.val = [0, 1] :=
    show ((Ass.Hom.fibre m (0 : Fin 1)).map Fin.val) = [0, 1] by decide
  have h4 : ∀ {X Y : EndWord G} (φ ψ : X ⟶ Y) (j : Fin Y.word.n), φ = ψ →
      φ.oper j (fun i _ => v i.1) = ψ.oper j (fun i _ => v i.1) := by
    rintro X Y φ _ j rfl
    rfl
  exact hab ((multiplication_pair G f _ hfib v).symm.trans
    ((h4 _ _ ⟨0, Nat.one_pos⟩ h3).trans
      (@multiplication_pair G (oppositeMonoid G) _ _ f _ _ _ hfib v)))

variable {G}

/-- Composing the map of a vertex of a function complex. -/
theorem mapOfVertex_pre_map {A A' D F : SSet.{u}} (g : A' ⟶ A) (φ : D ⟶ F)
    (w : ((ihom A).obj D) _⦋0⦌) :
    mapOfVertex (((pre g).app D ≫ (ihom A').map φ).app _ w) = g ≫ mapOfVertex w ≫ φ := by
  rw [← Category.assoc, ← SSet.OverAlgebra.mapOfVertex_pre_app g w, NatTrans.comp_app_apply,
    mapOfVertex, mapOfVertex, Category.assoc, ← uncurry_natural_right, yonedaEquiv_symm_comp]

/-- With two elements that do not commute, multiplication is no bimodule over the monoid and its
opposite: the right action is by `G`, not by its opposite. -/
theorem not_exists_bimodule_opposite {a b : G} (hab : a * b ≠ b * a) :
    ¬ ∃ v : (bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (oppositeAlgebra G 1)) _⦋0⦌,
      relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
        bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0) (oppositeAlgebra G 1) ⟶
          rightModuleObjects _).app _ v)) ≫ leftModuleOperadOver.toModule _ _ =
        prModuleSlice ≫ sectionNerve (EndWord.multiplication G) := by
  rintro ⟨v, hv⟩
  have hr : (bimoduleAlgebraRestriction (endOver.{u} G) (monoidAlgebra G 0)).app _
      ((pullback.fst _ _ : bimoduleObjectsOver (endOver.{u} G) (monoidAlgebra G 0)
        (oppositeAlgebra G 1) ⟶ rightModuleObjects _).app _ v) =
        (bmSideAlgebras (endOver.{u} G) 1).ι.app _ (oppositeAlgebra G 1) := by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply,
      DisjointCopies.const_app_zero]
  have h1 := congrArg (fun w : (relativeFunctorSpace (bmAlgColour 1) (endOver.{u} G)) _⦋0⦌ =>
    mapOfVertex
      ((pullback.fst _ _ : relativeFunctorSpace (bmAlgColour 1) (endOver.{u} G) ⟶ _).app _ w))
      hr
  dsimp only at h1
  rw [← NatTrans.comp_app_apply, bimoduleAlgebraRestriction_fst] at h1
  replace h1 := (mapOfVertex_pre_map _ _ _).symm.trans h1
  refine algebraMapOf_opposite_ne.{u} G hab 1 (Eq.trans ?_ (h1.trans
    (toHom_algebraOfSection (@monoidSection G (oppositeMonoid G)) 1)))
  refine Eq.trans ?_ (congrArg (assToRM ≫ ·) hv).symm
  rw [algebraMapOf, ← Category.assoc, assToRM_prModuleSlice]

/-- A left module over the module colour restricts to the algebra on the algebra letters. -/
theorem leftModule_restrict {C : SSet.{u}} (q : C ⟶ bmNerve.{u})
    (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) (v : (leftModuleOperadOver q A) _⦋0⦌)
    (hv : (leftModuleOperadOver.proj q A).app _ v = rmVertex moduleRM) :
    assToLM ≫ mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
        ((relativeLeftModuleOperad q).ι.app _ ((leftModuleOperadOver.toLeftModule q A).app _ v))) =
      relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A) := by
  have h := congrArg (fun φ : leftModuleOperadOver q A ⟶ (ihom assNerve.{u}).obj C => φ.app _ v)
    (congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _) (pullback.condition
      (f := relativeLeftModuleOperad.toMinusAlgebras q) (g := algebraRightModuleLift q A)))
  have ht : relativeLeftModuleOperad.toMinusAlgebras q ≫ (minusAlgebraOperad q).ι ≫
      pullback.fst _ _ =
        (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C := by
    rw [relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst]
  rw [← algebraRightModuleLift_module q A, ← hv, ← SSet.OverAlgebra.mapOfVertex_pre_app]
  simp only [Category.assoc, ht] at h
  exact congrArg mapOfVertex h

/-- Beside the module colour the algebra letters have the colour `a₋`. -/
theorem assToLM_moduleSlice :
    assToLM.{u} ≫ lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap =
      bmAlgColour 0 := by
  have h := congrArg (fun φ => lift (𝟙 assNerve.{u}) (const (rmVertex moduleRM)) ≫ φ)
    SSet.assToLM_whiskerRight_prNerveMap.{u}
  rw [lift_whiskerRight_assoc, Category.id_comp] at h
  rw [← Category.assoc, comp_lift, Category.comp_id, comp_const, h, ← Category.assoc,
    lift_whiskerLeft, const_comp]
  rw [← Category.assoc,
    show lift (𝟙 assNerve.{u}) (const (tauNerveMap.app _ (rmVertex moduleRM))) ≫
      wedgeNerveMap = 𝟙 _ from ?_, Category.id_comp]
  refine SSet.hom_ext fun k => ConcreteCategory.hom_ext _ _ fun s => ?_
  refine congrArg ULift.up (Eq.trans ?_ ((congrArg (fun G : Assoc ⥤ Assoc => s.down ⋙ G)
    Ass.prod'_one_wedge).trans (Functor.comp_id s.down)))
  refine Eq.trans ?_ (Functor.assoc _ _ _)
  refine congrArg (fun H : Fin _ ⥤ Assoc × FinPointed.Triv => H ⋙ Ass.wedge) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_
  exact Eq.trans (b := (s.down ⋙ Functor.prod' (𝟭 Assoc) ((Functor.const Assoc).obj
      (show FinPointed.Triv from (1 : ℕ)))).map g)
    (Prod.ext rfl ((RM.reverse ⋙ LM.toTriv).map_id (RM.mk 1 fun _ => LM.Color.m)))
    ((Category.id_comp _).trans (Category.comp_id _)).symm


/-- Multiplication restricted to the module letters is no left module over the opposite monoid
when two elements do not commute: the left action is by `G`, not by its opposite. -/
theorem not_exists_leftModule_opposite {a b : G} (hab : a * b ≠ b * a) :
    ¬ ∃ v : (leftModuleOperadOver (endOver.{u} G) (oppositeAlgebra G 0)) _⦋0⦌,
      (leftModuleOperadOver.proj _ _).app _ v = rmVertex moduleRM ∧
      mapOfVertex ((pullback.fst _ _ : leftModuleFamily (endOver.{u} G) ⟶ _).app _
        ((relativeLeftModuleOperad _).ι.app _ ((leftModuleOperadOver.toLeftModule _ _).app _ v))) =
        lift (𝟙 lmNerve.{u}) (const (rmVertex moduleRM)) ≫ prNerveMap ≫
          sectionNerve (EndWord.multiplication G) := by
  rintro ⟨v, hv, hF⟩
  have h1 := (leftModule_restrict _ _ v hv).trans
    (toHom_algebraOfSection (@monoidSection G (oppositeMonoid G)) 0)
  refine algebraMapOf_opposite_ne.{u} G hab 0 (Eq.trans ?_ h1)
  rw [hF, algebraMapOf]
  rw [← assToLM_moduleSlice]
  simp only [Category.assoc]

end FoundationalLemmas.OverAlgebra

end
