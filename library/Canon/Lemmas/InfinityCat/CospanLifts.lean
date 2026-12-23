import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Maps out of the nerve of the cospan

The nerve of the category `left → one ← right` is the union of its two edges.  So a map from it
lifts along `p : E ⟶ W` as soon as its two edges lift with equal ends.

## Main definitions and results

* `InfinityCat.cospanIndex`, `InfinityCat.cospanInl`, `InfinityCat.cospanInr`: the nerve and its
  edges.
* `InfinityCat.exists_lift_cospan`: the lifting.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The nerve of the cospan, in the universe `u`. -/
abbrev cospanIndex : SSet.{u} := nerve (AsSmall.{u, 0, 0} WalkingCospan)

/-- The edge of the left leg. -/
abbrev cospanInl : cospanIndex.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inl)

/-- The edge of the right leg. -/
abbrev cospanInr : cospanIndex.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inr)

/-- The foot of a leg of the cospan shape that a vertex is, as one of `0` and `1`. -/
def cospanSide (a : WalkingCospan) (x : AsSmall.{u, 0, 0} WalkingCospan) : Fin 2 :=
  open Classical in if AsSmall.down.obj x = a then 0 else 1

/-- The side is monotone along arrows when the foot has no arrow into it. -/
theorem cospanSide_mono (a : WalkingCospan) (ha : a ≠ WalkingCospan.one)
    {x y : AsSmall.{u, 0, 0} WalkingCospan} (f : x ⟶ y) : cospanSide a x ≤ cospanSide a y := by
  have g := AsSmall.down.map f
  unfold cospanSide
  generalize AsSmall.down.obj x = x', AsSmall.down.obj y = y' at g ⊢
  cases g
  · exact le_rfl
  · rename_i j
    simp [ha.symm]
    split_ifs <;> simp

/-- The collapse of the cospan shape onto the leg of a foot. -/
def cospanFootCollapse (a : WalkingCospan) (ha : a ≠ WalkingCospan.one) :
    cospanIndex.{u} ⟶ Δ[1] where
  app d := ↾fun σ => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    { toFun := fun i => cospanSide a ((σ : ComposableArrows _ d.unop.len).obj i)
      monotone' := fun _ _ h => cospanSide_mono a ha
        ((σ : ComposableArrows _ d.unop.len).map (homOfLE h)) })
  naturality _ _ _ := rfl

/-- **A cospan lifts when its legs lift with equal ends.** -/
theorem exists_lift_cospan {W E : SSet.{u}} (p : E ⟶ W) (y : cospanIndex ⟶ W) (dl dr : E _⦋1⦌)
    (hl : p.app _ dl = y.app _ cospanInl) (hr : p.app _ dr = y.app _ cospanInr)
    (h : E.δ 0 dl = E.δ 0 dr) :
    ∃ e : cospanIndex ⟶ E, e ≫ p = y ∧ e.app _ cospanInl = dl ∧ e.app _ cospanInr = dr := by
  have : Quiver.IsThin (AsSmall.{u, 0, 0} WalkingCospan) := fun a b =>
    ⟨fun f g => ULift.ext _ _ (Subsingleton.elim _ _)⟩
  let cl := cospanFootCollapse.{u} WalkingCospan.left (fun h => nomatch h)
  let cr := cospanFootCollapse.{u} WalkingCospan.right (fun h => nomatch h)
  let A : cospanIndex.{u}.Subcomplex := fullSubcomplex _
    {v | AsSmall.down.obj ((v : ComposableArrows _ 0).obj 0) ≠ WalkingCospan.right}
  let B : cospanIndex.{u}.Subcomplex := fullSubcomplex _
    {v | AsSmall.down.obj ((v : ComposableArrows _ 0).obj 0) ≠ WalkingCospan.left}
  -- an object of a simplex in one of the parts
  have hobjA : ∀ {d} (x : cospanIndex.obj d), x ∈ A.obj d → ∀ i : Fin (d.unop.len + 1),
      AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj i) ≠ WalkingCospan.right :=
    fun x hx i => hx (SimplexCategory.const ⦋0⦌ _ i)
  have hobjB : ∀ {d} (x : cospanIndex.obj d), x ∈ B.obj d → ∀ i : Fin (d.unop.len + 1),
      AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj i) ≠ WalkingCospan.left :=
    fun x hx i => hx (SimplexCategory.const ⦋0⦌ _ i)
  have hcover : ∀ {d} (x : cospanIndex.obj d), x ∈ A.obj d ∨ x ∈ B.obj d := fun {d} x => by
    rcases hx : AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj 0) with _ | _ | _
    · refine Or.inl fun v => ?_
      intro hv
      have g := AsSmall.down.map
        ((x : ComposableArrows _ d.unop.len).map (homOfLE (Fin.zero_le (v.toOrderHom 0))))
      rw [hx] at g
      revert g
      rw [show AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj (v.toOrderHom 0)) = _
        from hv]
      intro g
      cases g
    · refine Or.inl fun v => ?_
      intro hv
      have g := AsSmall.down.map
        ((x : ComposableArrows _ d.unop.len).map (homOfLE (Fin.zero_le (v.toOrderHom 0))))
      rw [hx] at g
      revert g
      rw [show AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj (v.toOrderHom 0)) = _
        from hv]
      intro g
      cases g
    · refine Or.inr fun v => ?_
      intro hv
      have g := AsSmall.down.map
        ((x : ComposableArrows _ d.unop.len).map (homOfLE (Fin.zero_le (v.toOrderHom 0))))
      rw [hx] at g
      revert g
      rw [show AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj (v.toOrderHom 0)) = _
        from hv]
      intro g
      cases g
  -- the collapses are inverse to the legs on the parts
  have hinl : ∀ {d} (x : cospanIndex.obj d), x ∈ A.obj d →
      (SSet.yonedaEquiv.symm cospanInl).app d (cl.app d x) = x := fun x hx => by
    refine nerve.ext_of_isThin (funext fun i => ?_)
    have hne := hobjA x hx i
    change (ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inl)).obj
      (cospanSide WalkingCospan.left _) = _
    unfold cospanSide
    generalize hz : (x : ComposableArrows _ _).obj i = z at hne ⊢
    rcases hw : AsSmall.down.obj z with _ | _ | _
    · simp only [reduceCtorEq, if_false]; exact congrArg AsSmall.up.obj hw.symm
    · simp only [if_true]; exact congrArg AsSmall.up.obj hw.symm
    · exact absurd hw hne
  have hinr : ∀ {d} (x : cospanIndex.obj d), x ∈ B.obj d →
      (SSet.yonedaEquiv.symm cospanInr).app d (cr.app d x) = x := fun x hx => by
    refine nerve.ext_of_isThin (funext fun i => ?_)
    have hne := hobjB x hx i
    change (ComposableArrows.mk₁ (AsSmall.up.map WalkingCospan.Hom.inr)).obj
      (cospanSide WalkingCospan.right _) = _
    unfold cospanSide
    generalize hz : (x : ComposableArrows _ _).obj i = z at hne ⊢
    rcases hw : AsSmall.down.obj z with _ | _ | _
    · simp only [reduceCtorEq, if_false]; exact congrArg AsSmall.up.obj hw.symm
    · exact absurd hw hne
    · simp only [if_true]; exact congrArg AsSmall.up.obj hw.symm
  obtain ⟨F, hFA, hFB⟩ := exists_glue A B ⊤ (fun d x _ => hcover x)
    (A.ι ≫ cl ≫ SSet.yonedaEquiv.symm dl) (B.ι ≫ cr ≫ SSet.yonedaEquiv.symm dr)
    (fun d x hxA hxB => by
      have e : ∀ (a : WalkingCospan) (ha : a ≠ WalkingCospan.one),
          a = WalkingCospan.left ∨ a = WalkingCospan.right →
          (cospanFootCollapse a ha).app d x =
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1) := by
        intro a ha ha'
        refine congrArg SSet.stdSimplex.objEquiv.symm ?_
        refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
        change cospanSide a _ = 1
        refine if_neg fun hc => ?_
        rcases ha' with rfl | rfl
        · exact hobjB x hxB i hc
        · exact hobjA x hxA i hc
      have h1 : ∀ z : E _⦋1⦌, (SSet.yonedaEquiv.symm z).app d
          (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋1⦌ 1)) =
          E.map (SimplexCategory.const d.unop ⦋0⦌ 0).op (E.δ 0 z) := fun z => by
        change _ = E.map _ (E.map (SimplexCategory.δ 0).op z)
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun f => E.map (Quiver.Hom.op f) z)
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))
      change (SSet.yonedaEquiv.symm dl).app d (cl.app d x) =
        (SSet.yonedaEquiv.symm dr).app d (cr.app d x)
      rw [e _ _ (Or.inl rfl), e _ _ (Or.inr rfl), h1, h1, h])
  refine ⟨(SSet.Subcomplex.topIso _).inv ≫ F, ?_, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
    change p.app d (F.app d ⟨x, trivial⟩) = y.app d x
    rcases hcover x with hx | hx
    · rw [hFA d x trivial hx]
      refine Eq.trans ?_ (congrArg (y.app d) (hinl x hx))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (show SSet.yonedaEquiv.symm dl ≫ p = SSet.yonedaEquiv.symm cospanInl ≫ y by
          rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hl]) d) (cl.app d x))
    · rw [hFB d x trivial hx]
      refine Eq.trans ?_ (congrArg (y.app d) (hinr x hx))
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app
        (show SSet.yonedaEquiv.symm dr ≫ p = SSet.yonedaEquiv.symm cospanInr ≫ y by
          rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hr]) d) (cr.app d x))
  · change F.app _ ⟨cospanInl, trivial⟩ = dl
    have hA : cospanInl.{u} ∈ A.obj (op ⦋1⦌) := fun v => by
      change AsSmall.down.obj ((cospanInl.{u} : ComposableArrows _ 1).obj (v.toOrderHom 0)) ≠ _
      generalize v.toOrderHom 0 = i
      fin_cases i <;> intro h <;> cases h
    rw [hFA _ _ trivial hA]
    change (SSet.yonedaEquiv.symm dl).app _ (cl.app _ cospanInl) = dl
    have e : cl.app _ cospanInl.{u} = SSet.stdSimplex.objEquiv.symm (𝟙 _) :=
      congrArg SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i
          · exact if_pos rfl
          · exact if_neg fun h => nomatch h)))
    rw [e]
    exact SSet.yonedaEquiv.apply_symm_apply dl
  · change F.app _ ⟨cospanInr, trivial⟩ = dr
    have hB : cospanInr.{u} ∈ B.obj (op ⦋1⦌) := fun v => by
      change AsSmall.down.obj ((cospanInr.{u} : ComposableArrows _ 1).obj (v.toOrderHom 0)) ≠ _
      generalize v.toOrderHom 0 = i
      fin_cases i <;> intro h <;> cases h
    rw [hFB _ _ trivial hB]
    change (SSet.yonedaEquiv.symm dr).app _ (cr.app _ cospanInr) = dr
    have e : cr.app _ cospanInr.{u} = SSet.stdSimplex.objEquiv.symm (𝟙 _) :=
      congrArg SSet.stdSimplex.objEquiv.symm
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
          fin_cases i
          · exact if_pos rfl
          · exact if_neg fun h => nomatch h)))
    rw [e]
    exact SSet.yonedaEquiv.apply_symm_apply dr

end InfinityCat
