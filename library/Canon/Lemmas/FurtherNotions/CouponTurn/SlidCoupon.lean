import Canon.Lemmas.RibbonGraph.Diagrams

/-!
# The diagram of a morphism with its coupon pushed sideways

## Main definitions

* `FurtherNotions.CouponTurn.slidElementary`: the diagram of a morphism `f` with its coupon pushed
  sideways, so that its ribbons are attached to other points of the bases.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram

universe v u

noncomputable section

namespace FurtherNotions.CouponTurn

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {X Y : C} {a : ℝ}

/-- The diagram of a morphism `f : X ⟶ Y` with its coupon pushed sideways: the coupon is the
rectangle `{1 / 2} × [a, a + 1 / 2] × [1 / 3, 2 / 3]`, and the ribbons stay over the centre of the
square. So they are attached to the points `1 - 2 * a` of the two bases. -/
def slidElementary (f : X ⟶ Y) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    Diagram (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) X true)
      (Boundary.single (1 / 2, 1 / 2) half_mem_openSquare (1, 0) (by simp) Y true) where
  __ := elementary f
  plaque _ := flatPlaque (1 / 2, a, 1 / 3) (1 / 2) (1 / 3)
  plaque_upward _ q _ := by
    rw [fderiv_flatPlaque]
    norm_num
  plaque_contDiff _ := contDiff_flatPlaque _ _ _
  plaque_immersion _ q _ := fderiv_flatPlaque_injective _ (by norm_num) (by norm_num) q
  plaque_injective c c' _ _ _ _ h :=
    ⟨Subsingleton.elim (α := Fin 1) c c', flatPlaque_injective _ (by norm_num) (by norm_num) h⟩
  strand_plaque r c s q hs hq h := by
    have h3 := congrArg (fun z => z.2.2) h
    fin_cases r
    · replace h3 : (legStrand 0 s).2.2 = 1 / 3 + 1 / 3 * q.2 := h3
      rw [legStrand_zero_apply] at h3
      refine ⟨true, false, List.mem_singleton_self ((0 : Fin 2), true), ?_, ?_⟩ <;>
      simp only [level, if_true, Bool.false_eq_true, if_false] <;> linarith [hs.2, hq.2.1]
    · replace h3 : (legStrand 1 s).2.2 = 1 / 3 + 1 / 3 * q.2 := h3
      rw [legStrand_one_apply] at h3
      refine ⟨false, true, List.mem_singleton_self ((1 : Fin 2), false), ?_, ?_⟩ <;>
      simp only [level, if_true, Bool.false_eq_true, if_false] <;> linarith [hs.1, hq.2.2]
  legs_attached c top := by
    refine ⟨[1 - 2 * a], by simp [List.sortedLT_iff_pairwise], ?_, ?_⟩
    · simp only [List.mem_singleton, forall_eq]
      constructor <;> linarith [ha.1, ha.2]
    · cases top
      · show List.Forall₂ _ [((0 : Fin 2), true)] [(1 - 2 * a : ℝ)]
        refine List.Forall₂.cons (isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num)
          true false _ rfl ?_ (by simp [level]) (by simp [outward])) List.Forall₂.nil
        ring
      · show List.Forall₂ _ [((1 : Fin 2), false)] [(1 - 2 * a : ℝ)]
        refine List.Forall₂.cons (isLegAt_vsegment_flatPlaque _ _ _ _ (by norm_num) (by norm_num)
          false true _ rfl ?_ (by simp [level]; norm_num) (by simp [outward]; norm_num))
          List.Forall₂.nil
        ring
  plaque_mem_openCube _ _ hq := by
    refine flatPlaque_mem_openCube ?_ ?_ hq <;>
    simp only [openCube, openSquare, mem_ofPred_eq, mem_prod, mem_Ioo] <;>
    refine ⟨⟨by norm_num, ?_⟩, by norm_num⟩ <;> constructor <;> linarith [ha.1, ha.2]

/-- Pushing the coupon sideways changes no ribbon. -/
theorem slidElementary_figure (f : X ⟶ Y) (ha : a ∈ Ioo (0 : ℝ) (1 / 2)) :
    (slidElementary f ha).figure = ((elementary f).figure.1,
      {(unitSquare.domRestrict (flatPlaque (1 / 2, a, 1 / 3) (1 / 2) (1 / 3)), Arrow.mk f)}) :=
  Prod.ext rfl (range_unique (ι := Fin 1))

end FurtherNotions.CouponTurn
