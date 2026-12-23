import Canon.Lemmas.HigherCat.LaxArrowEvaluation
import Canon.Lemmas.HigherCat.LaxArrowSquare
import Canon.Lemmas.HigherCat.OrderedDelooping

/-!
# The 2-morphisms of a lax transformation in the delooping of an ordered group

A symmetric monoidal functor to the lax arrows of the delooping of an ordered group fills the
square of every arrow `a` of its source. If its ends are given by homomorphisms `φ` and `ψ`, the
2-morphism runs from `ψ a` to `φ a`, up to the component at the one object; such a 2-morphism
exists only when `φ a - ψ a` is in the order.

## Main results

* `HigherCat.orderedDelooping.sub_mem`: the differences `φ a - ψ a` lie in the order.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat.NUpleSimplicialSpace HigherCat.BasedComplex

namespace HigherCat

namespace orderedDelooping

variable {M N : Type u} [AddCommGroup M] [AddCommGroup N] {P Q : AddSubmonoid M}
  {R : AddSubmonoid N}

/-- The source and the target of a 2-morphism. -/
theorem comap_squareSide (j : Fin 2) (s : cells P Q ((initFunctor 2).obj squareIndex)) :
    (comap ((initFunctor 2).map (squareSide j)) s).1 (0 : Fin 1) (0 : Fin 1) =
      s.1 (0 : Fin 1) j := by
  have h : edgeCoeff (SimplexCategory.Hom.toOrderHom (𝟙 ⦋1⦌)) (0 : Fin 1) (0 : Fin 1) = 1 := by
    decide +kernel
  change ∑ e : Fin 1, edgeCoeff (SimplexCategory.Hom.toOrderHom (𝟙 ⦋1⦌)) (0 : Fin 1) e •
    s.1 e j = _
  rw [Fin.sum_univ_one, h, one_smul]

/-- The faces of a chain of two arrows: the last arrow, the composite and the first arrow. -/
theorem comap_chainArrow (i : Fin 3) (s : cells P Q ((initFunctor 2).obj chainIndex)) :
    (comap ((initFunctor 2).map (chainArrow (SimplexCategory.δ i))) s).1 (0 : Fin 1) (0 : Fin 1) =
      (if i = 0 then 0 else s.1 (0 : Fin 2) (0 : Fin 1)) +
        if i = 2 then 0 else s.1 (1 : Fin 2) (0 : Fin 1) := by
  have h : ∀ i : Fin 3,
      edgeCoeff (SimplexCategory.δ (n := 1) i).toOrderHom (0 : Fin 1) (0 : Fin 2) =
          (if i = 0 then 0 else 1) ∧
        edgeCoeff (SimplexCategory.δ (n := 1) i).toOrderHom (0 : Fin 1) (1 : Fin 2) =
          (if i = 2 then 0 else 1) := by
    decide +kernel
  change ∑ e : Fin 2, edgeCoeff (SimplexCategory.δ (n := 1) i).toOrderHom (0 : Fin 1) e •
    s.1 e (0 : Fin 1) = _
  rw [Fin.sum_univ_two, (h i).1, (h i).2]
  split_ifs <;> simp

/-- The arrow `a` of the delooping. -/
def ofElement (a : R) : cells R ⊥ arrowIndex :=
  ⟨fun _ _ => a, fun _ => ⟨fun _ => a.2, fun _ _ _ => sub_self _⟩⟩

/-- For a functor to the lax arrows with the ends `φ` and `ψ` there is a 2-morphism from `ψ a` to
`φ a`, for every arrow `a`. -/
theorem sub_mem {φ ψ : N →+ M}
    {Z : (symmMonoidalFun (orderedDelooping R ⊥) (laxArrow (orderedDelooping ⊤ Q))).Obj}
    (h₀ : symmMonoidalFun.postcompObj (laxArrowEnd 0 _) Z =
      symmMonoidalFun.postcompObj (toLaxArrowEndsModel _)
        (symmMonoidalFun.ofNatTrans (ofHom R Q φ)))
    (h₁ : symmMonoidalFun.postcompObj (laxArrowEnd 1 _) Z =
      symmMonoidalFun.postcompObj (toLaxArrowEndsModel _)
        (symmMonoidalFun.ofNatTrans (ofHom R Q ψ)))
    (a : R) : φ a - ψ a ∈ Q := by
  let p : (((orderedDelooping R ⊥).obj (1 : ℕ)).obj (op arrowIndex)) _⦋0⦌ :=
    fun _ : Fin 1 => ofElement a
  let val : ∀ {K : Fin 3 → SimplexCategory} (f : (pasting 3).obj K ⟶
      withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex))),
      cells ⊤ Q ((initFunctor 2).obj K) := fun f =>
    (show Fin 1 → cells ⊤ Q _ from laxValue Z p f) 0
  have hval : ∀ {K K' : Fin 3 → SimplexCategory} (g : K' ⟶ K) (f : (pasting 3).obj K ⟶
      withArrow.obj ((pasting 3).obj ((appendZero 2).obj arrowIndex))),
      val ((pasting 3).map g ≫ f) = comap ((initFunctor 2).map g) (val f) :=
    fun g f => congrFun (laxValue_map Z p g (hasConstantPaths_discrete _) f) 0
  have happly : ∀ {k : Fin 2 → SimplexCategory} {s t : cells (M := M) ⊤ Q k}, s = t →
      ∀ e j, s.1 e j = t.1 e j := fun h e j => congrFun (congrFun (congrArg Subtype.val h) e) j
  -- the source and the target of the 2-morphism are composites of two arrows
  have hside (j : Fin 2) : (val laxSquare).1 (0 : Fin 1) j =
      (val (laxSide j)).1 (0 : Fin 2) (0 : Fin 1) +
        (val (laxSide j)).1 (1 : Fin 2) (0 : Fin 1) := by
    have h := congrArg val (map_squareSide_comp_laxSquare j)
    rw [hval, hval] at h
    exact (comap_squareSide j _).symm.trans ((happly h (0 : Fin 1) (0 : Fin 1)).trans
      (comap_chainArrow 1 _))
  -- one of the arrows is the image of `a` at one end
  have hend : ∀ (j : Fin 2) (χ : N →+ M), symmMonoidalFun.postcompObj (laxArrowEnd j.rev _) Z =
      symmMonoidalFun.postcompObj (toLaxArrowEndsModel _)
        (symmMonoidalFun.ofNatTrans (ofHom R Q χ)) →
      (val (laxSide j)).1 (j.rev : Fin 2) (0 : Fin 1) = χ a := by
    intro j χ h
    have h1 : val ((pasting 3).map (𝟙 _) ≫ (endInclusion j.rev).app _) =
        comap ((appendZeroInit 2).app arrowIndex) (mapCells R Q χ _ (ofElement a)) :=
      congrFun ((laxValue_end h p).trans (congrArg _ (coherentNat.evalAt_ofNatTrans _ _ _)))
        (0 : Fin 1)
    have h2 := (hval _ _).symm.trans ((congrArg val (laxSide_edge j)).trans h1)
    have h3 : edgeCoeff ((appendZeroInit 2).app arrowIndex 0).toOrderHom (0 : Fin 1)
        (0 : Fin 1) = 1 := by
      decide +kernel
    refine Eq.trans ?_ ((happly h2 (0 : Fin 1) (0 : Fin 1)).trans ?_)
    · refine Eq.trans ?_ (comap_chainArrow _ _).symm
      fin_cases j
      exacts [(zero_add _).symm, (add_zero _).symm]
    · change ∑ e : Fin 1, edgeCoeff ((appendZeroInit 2).app arrowIndex 0).toOrderHom (0 : Fin 1) e •
        χ a = χ a
      rw [Fin.sum_univ_one, h3, one_smul]
  -- the other one is the component at the one object
  let c : M := ((show Fin 1 → cells ⊤ Q _ from laxValue Z (l := zeroIndex 2)
    (fun _ : Fin 1 => (0 : cells R ⊥ (zeroIndex 2))) laxObject) 0).1 (0 : Fin 1) (0 : Fin 1)
  have hobj : ∀ j : Fin 2, (val (laxSide j)).1 j (0 : Fin 1) = c := by
    intro j
    have hp : ((((orderedDelooping R ⊥).obj (1 : ℕ)).map (arrowObject j).op).app (op ⦋0⦌) p) =
        fun _ : Fin 1 => (0 : cells R ⊥ (zeroIndex 2)) :=
      funext fun _ => Subtype.ext (funext fun e => Fin.elim0 e)
    have h1 := laxValue_comap Z (arrowObject j) p (𝟙 _) laxObject
    rw [hp] at h1
    have h2 := (hval _ _).symm.trans ((congrArg val (laxSide_object j)).trans
      (congrFun h1.symm (0 : Fin 1)))
    refine Eq.trans ?_ (happly h2 (0 : Fin 1) (0 : Fin 1))
    refine Eq.trans ?_ (comap_chainArrow _ _).symm
    fin_cases j
    exacts [(add_zero _).symm, (zero_add _).symm]
  have hu : (val laxSquare).1 (0 : Fin 1) (1 : Fin 2) - (val laxSquare).1 (0 : Fin 1) (0 : Fin 2) ∈
      Q := ((val laxSquare).2 (0 : Fin 1)).2 (0 : Fin 2) (1 : Fin 2) (Fin.zero_le _)
  have e0 := (hside 0).trans (congrArg₂ (· + ·) (hobj 0) (hend 0 ψ h₁))
  have e1 := (hside 1).trans (congrArg₂ (· + ·) (hend 1 φ h₀) (hobj 1))
  rwa [e0, e1, add_comm c, add_sub_add_right_eq_sub] at hu

end orderedDelooping

end HigherCat
