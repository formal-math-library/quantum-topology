import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.Stable.RightExactFunctors
import Canon.Lemmas.InfinityCat.Stable.SquareExistence
import Canon.Lemmas.SSet.CoconeSpaceAltSlice

/-!
# Cofibres from colimits of spans

In a quasicategory with a zero object and colimits of spans every edge is the upper edge of a
pushout square with zero lower left corner.  So the right exact maps out of a pointed
quasicategory with values in a quasicategory with finite colimits have cofibres (Lurie, *Higher
algebra*, Definition 1.1.1.6).

## Main results

* `InfinityCat.exists_cofiber_of_hasColimitsOfShape`
* `InfinityCat.exists_cofiber_rightExactFunctors`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X : SSet.{u}}

/-- The upper edge of the span. -/
def spanUpperEdge : (squareSpan : SSet.{u}) _⦋1⦌ :=
  ⟨(unitSquareEdge 0 0 1 0).edge, Or.inr fun l => by fin_cases l <;> rfl⟩

/-- The lower left corner of the span. -/
def spanLowerVertex : (squareSpan : SSet.{u}) _⦋0⦌ :=
  ⟨unitSquareVertex 0 1, Or.inl fun l => by
    rw [Subsingleton.elim (α := Fin 1) l 0]
    rfl⟩

/-- The upper edge of the span is the first arm of the horn. -/
theorem spanToHorn_spanUpperEdge :
    spanToHorn.app _ spanUpperEdge.{u} = horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
  fin_cases l <;> rfl

/-- The lower left corner of the span is the end of the second arm of the horn. -/
theorem spanToHorn_spanLowerVertex :
    spanToHorn.app _ spanLowerVertex.{u} =
      horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
  fin_cases l
  rfl

/-- **Cofibres from colimits of spans.** -/
theorem exists_cofiber_of_hasColimitsOfShape [Quasicategory X]
    (hX : HasColimitsOfShape (Λ[2, 0] : SSet.{u}) X) (hz : ∃ z, IsZeroVertex X z)
    {x'' x : X _⦋0⦌} (g'' : Edge x'' x) :
    ∃ (y'' y : X _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y) (f : Edge x y) (h : Edge x'' y)
      (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
      IsZeroVertex X y'' ∧ IsPushoutSquare τ₁ τ₂ := by
  obtain ⟨v, hv⟩ := hz
  obtain ⟨a⟩ := ((isStronglyFinal_iff_isHomTerminal v).2 hv.2).nonempty_edge x''
  obtain ⟨h, y, h₀, hh⟩ := hX (hornSpan g'' a)
  have hh' := (isColimitCocone_whiskerRight_iff squareSpanIsoHorn h y hh.1).2 hh
  obtain ⟨z, hzs, -, hpo⟩ := exists_pushoutSquare hh'
  rw [ι₀_comp_assoc, h₀] at hzs
  have hg : z.app _ (unitSquareEdge 0 0 1 0).edge = g''.edge := by
    refine (congrArg (fun φ => φ.app _ spanUpperEdge) hzs).trans
      ((congrArg ((hornSpan g'' a).app _) spanToHorn_spanUpperEdge).trans ?_)
    rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
    exact SSet.yonedaEquiv_symm_app_id _
  have hc : z.app _ (unitSquareVertex 0 1) = v := by
    refine (congrArg (fun φ => φ.app _ spanLowerVertex) hzs).trans
      ((congrArg ((hornSpan g'' a).app _) spanToHorn_spanLowerVertex).trans ?_)
    rw [hornSpan, ← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
    refine Eq.trans ?_ a.tgt_eq
    generalize a.edge = e
    obtain ⟨φ, rfl⟩ := SSet.yonedaEquiv.surjective e
    rw [Equiv.symm_apply_apply, δ_zero_yonedaEquiv]
  obtain rfl : z.app _ (unitSquareVertex 0 0) = x'' :=
    ((unitSquareEdge 0 0 1 0).map z).src_eq.symm.trans
      ((congrArg (X.δ 1) hg).trans g''.src_eq)
  obtain rfl : z.app _ (unitSquareVertex 1 0) = x :=
    ((unitSquareEdge 0 0 1 0).map z).tgt_eq.symm.trans
      ((congrArg (X.δ 0) hg).trans g''.tgt_eq)
  obtain rfl : (unitSquareEdge 0 0 1 0).map z = g'' := Edge.ext hg
  exact ⟨_, _, _, _, _, _, _, _, hc.symm ▸ hv, hpo⟩

variable {D E : SSet.{u}} [Quasicategory D] [Quasicategory E]

/-- **The right exact maps out of a pointed quasicategory have cofibres.** -/
theorem exists_cofiber_rightExactFunctors (hE : SSet.HasFiniteColimits E)
    (hD : ∃ z, IsZeroVertex D z) {x'' x : (rightExactFunctors D E : SSet.{u}) _⦋0⦌}
    (g'' : Edge x'' x) :
    ∃ (y'' y : (rightExactFunctors D E : SSet.{u}) _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y)
      (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
      (τ₂ : Edge.CompStruct g'' f h),
      IsZeroVertex (rightExactFunctors D E : SSet.{u}) y'' ∧ IsPushoutSquare τ₁ τ₂ :=
  exists_cofiber_of_hasColimitsOfShape
    (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_rightExactFunctors hE) _)
    (exists_isZeroVertex_rightExactFunctors hE hD) g''

end InfinityCat
