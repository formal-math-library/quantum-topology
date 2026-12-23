/-
The product of a decorated surface with the circle.
-/
import Canon.Lemmas.Bordism.GluingDesc
import Canon.Lemmas.Bordism.PushLagrangian
import Canon.Lemmas.DGGPR.LawsHold.CylinderUnit
import Canon.Lemmas.FurtherTheory.GraphTheory.MarkedDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The product of a decorated surface with the circle

The two bent cylinders over a decorated surface `S` glue to `S × S¹`, with the circles over the
marked points and the sum of the weights: this product is the trace of the identity of `S` in the
category of decorated cobordisms.

## Main results

* `FurtherTheory.GraphTheory.exists_homeomorph_prod_circle`: the gluing is the product, with slices
  going to slices.
* `FurtherTheory.GraphTheory.maslovIndexB_prodCircle`: the weights add.
* `FurtherTheory.GraphTheory.exists_prod_circle`
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory Set DGGPR DGGPR.DecoratedCobordism AlgebraicTopology
open LinearMap.BilinForm ClosedOrientedManifold Manifold

noncomputable section

universe v u

namespace FurtherTheory.GraphTheory

section Surface

variable {M : ClosedOrientedManifold 2}
  {X : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {j₁ : (cylinder M).carrier → X.carrier} {j₂ : (cylinder M).carrier → X.carrier}

/-- The two bent cylinders glue to the product with the circle, slices going to slices. -/
theorem exists_homeomorph_prod_circle
    (h : IsGluing (cylinder M).bendIn
      ((cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse))
      X j₁ j₂) :
    ∃ Φ : X.carrier ≃ₜ M.carrier × Circle, (∀ w, (Φ (j₁ w)).1 = CGP.cylinderProj M w) ∧
      ∀ w, (Φ (j₂ w)).1 = CGP.cylinderProj M w := by
  let e := cylinderDiffeomorph M
  let H : ℝ → (cylinder M).carrier → M.carrier × Circle :=
    fun c w => ((e w).2, Circle.exp (Real.pi * (c + (e w).1.1)))
  have hH : ∀ c, Continuous (H c) := fun c => (continuous_snd.comp e.continuous).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul (continuous_const.add
      (continuous_subtype_val.comp (continuous_fst.comp e.continuous)))))
  have hexp : ∀ c c' (w w' : (cylinder M).carrier), H c w = H c' w' →
      (e w).2 = (e w').2 ∧ ∃ k : ℤ, (c + (e w).1.1) - (c' + (e w').1.1) = 2 * k := by
    intro c c' w w' h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h₂
    exact ⟨h₁, k, mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)⟩
  have hinj : ∀ c, Function.Injective (H c) := fun c w w' h => by
    obtain ⟨hx, k, hk⟩ := hexp c c w w' h
    have h1 := (e w).1.2
    have h2 := (e w').1.2
    obtain rfl : k = 0 := by
      have hk1 : (-1 : ℤ) < k := by
        exact_mod_cast (show (-1 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
      have hk2 : k < (1 : ℤ) := by
        exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
      omega
    have h3 : ((e w).1 : ℝ) = (e w').1 := by push_cast at hk; linarith
    exact e.injective (Prod.ext (Subtype.ext h3) hx)
  have hin : ∀ x, e ((cylinder M).inCollar (halfLineMk 0, x)) = (⟨0, by simp⟩, x) :=
    fun x => cylinderDiffeomorph_inCollar_zero x
  have hout : ∀ x, e ((cylinder M).outCollar (halfLineMk 0, x)) = (⟨1, by simp⟩, x) :=
    fun x => cylinderDiffeomorph_outCollar_zero x
  have hi : ∀ (c : ℝ) (x : M.carrier), H c ((cylinder M).inCollar (halfLineMk 0, x)) =
      (x, Circle.exp (Real.pi * c)) := fun c x => by simp [H, hin]
  have ho : ∀ (c : ℝ) (x : M.carrier), H c ((cylinder M).outCollar (halfLineMk 0, x)) =
      (x, Circle.exp (Real.pi * (c + 1))) := fun c x => by simp [H, hout]
  have hseam : ∀ y : (M.sum M.reverse).carrier,
      H 0 ((cylinder M).bendIn.outCollar (halfLineMk 0, y)) =
        H 1 (((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)).inCollar (halfLineMk 0, y)) := by
    rintro (x | x)
    · exact (ho 0 x).trans ((hi 1 x).trans (by rw [zero_add])).symm
    · refine (hi 0 x).trans ((ho 1 x).trans ?_).symm
      rw [show Real.pi * (1 + 1) = 2 * Real.pi by ring, Circle.exp_two_pi, mul_zero,
        Circle.exp_zero]
  have hcross : ∀ w w', H 0 w = H 1 w' → ∃ y : (M.sum M.reverse).carrier,
      w = (cylinder M).bendIn.outCollar (halfLineMk 0, y) ∧
        w' = ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
          (preserves_sumComm M M.reverse)).inCollar (halfLineMk 0, y) := by
    intro w w' h
    obtain ⟨hx, k, hk⟩ := hexp 0 1 w w' h
    have h1 := (e w).1.2
    have h2 := (e w').1.2
    have hk1 : (-2 : ℤ) < k := by
      exact_mod_cast (show (-2 : ℝ) < k by linarith [h1.1, h1.2, h2.1, h2.2])
    have hk2 : k < (1 : ℤ) := by
      exact_mod_cast (show (k : ℝ) < 1 by linarith [h1.1, h1.2, h2.1, h2.2])
    have hy : ∃ y : (M.sum M.reverse).carrier,
        w = (cylinder M).bendIn.outCollar (halfLineMk 0, y) := by
      rcases (show k = 0 ∨ k = -1 by omega) with rfl | rfl <;> push_cast at hk
      · have h3 : e w = (⟨1, by simp⟩, (e w).2) :=
          Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 1 by linarith [h1.2, h2.1])) rfl
        exact ⟨Sum.inl (e w).2, e.injective (h3.trans (hout (e w).2).symm)⟩
      · have h3 : e w = (⟨0, by simp⟩, (e w).2) :=
          Prod.ext (Subtype.ext (show ((e w).1 : ℝ) = 0 by linarith [h1.1, h2.2])) rfl
        exact ⟨Sum.inr (e w).2, e.injective (h3.trans (hin (e w).2).symm)⟩
    obtain ⟨y, rfl⟩ := hy
    exact ⟨y, rfl, hinj 1 (h.symm.trans (hseam y))⟩
  have hbij : Function.Bijective (h.desc (H 0) (H 1)) := by
    refine ⟨h.injective_desc hseam (hinj 0) (hinj 1) hcross, ?_⟩
    rw [← range_eq_univ, h.range_desc hseam]
    refine eq_univ_of_forall fun ⟨x, z⟩ => ?_
    have hpi := Real.pi_pos
    have hz := Circle.exp_arg z
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 := Complex.arg_le_pi (z : ℂ)
    rcases le_or_gt 0 (z : ℂ).arg with h0 | h0
    · refine Or.inl ⟨e.symm (⟨(z : ℂ).arg / Real.pi, div_nonneg h0 hpi.le,
        (div_le_one hpi).2 h2⟩, x), ?_⟩
      simp only [H, Diffeomorph.apply_symm_apply, zero_add, mul_div_cancel₀ _ hpi.ne', hz]
    · refine Or.inr ⟨e.symm (⟨(z : ℂ).arg / Real.pi + 1, ?_, ?_⟩, x), ?_⟩
      · rw [div_add_one hpi.ne']
        exact div_nonneg (by linarith) hpi.le
      · linarith [div_neg_of_neg_of_pos h0 hpi]
      · simp only [H, Diffeomorph.apply_symm_apply]
        refine Prod.ext rfl (Eq.trans ?_ hz)
        rw [show Real.pi * (1 + ((z : ℂ).arg / Real.pi + 1)) = (z : ℂ).arg + 2 * Real.pi by
          field_simp; ring, Circle.periodic_exp]
  exact ⟨(h.continuous_desc hseam (hH 0) (hH 1)).homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ hbij),
    fun w => congrArg Prod.fst (h.desc_left (H 0) (H 1) w),
    fun w => congrArg Prod.fst (h.desc_right hseam w)⟩

/-- A class carried back through the second bent cylinder is carried forwards through the first. -/
theorem pullLagrangian_le_pushLagrangian
    (L₀ L₁ : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1)) :
    ((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
      (preserves_sumComm M M.reverse)).pullLagrangian L₁ ≤
      (cylinder M).bendIn.pushLagrangian L₀ := by
  have : Subsingleton
      (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1) := by
    have := isEmpty_singularSimplex (X := (ClosedOrientedManifold.empty 2).carrier) 1
    unfold singularCohomologyB
    infer_instance
  rintro _ ⟨c, -, rfl⟩
  let W := (cylinder M).bendOut.relabelIn (sumComm M M.reverse) (preserves_sumComm M M.reverse)
  let W' := (cylinder M).bendIn
  refine ⟨c, ?_, ?_⟩
  · show singularCohomologyB.map ℝ ℝ 1 W'.inEnd c ∈ L₀
    rw [Subsingleton.elim (singularCohomologyB.map ℝ ℝ 1 W'.inEnd c) 0]
    exact L₀.zero_mem
  · let l : C(M.carrier, M.carrier ⊕ M.carrier) := ContinuousMap.sumInl
    let r : C(M.carrier, M.carrier ⊕ M.carrier) := ContinuousMap.sumInr
    have h₁ := map_map_eq (f := W'.outEnd) (g := l) (f' := ContinuousMap.id _)
      (g' := (cylinder M).outEnd) rfl c
    have h₂ := map_map_eq (f := W.inEnd) (g := l) (f' := ContinuousMap.id _)
      (g' := (cylinder M).inEnd) rfl c
    have h₃ := map_map_eq (f := W'.outEnd) (g := r) (f' := ContinuousMap.id _)
      (g' := (cylinder M).inEnd) rfl c
    have h₄ := map_map_eq (f := W.inEnd) (g := r) (f' := ContinuousMap.id _)
      (g' := (cylinder M).outEnd) rfl c
    refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_map_inl_eq_zero_of_map_inr_eq_zero
      (X := M.carrier) (Y := M.carrier) ℝ ℝ 1 _ ?_ ?_)
    · exact (LinearMap.map_sub _ _ _).trans
        (sub_eq_zero.2 (h₁.trans ((map_ends _).symm.trans h₂.symm)))
    · exact (LinearMap.map_sub _ _ _).trans
        (sub_eq_zero.2 (h₃.trans ((map_ends _).trans h₄.symm)))

/-- **No correction in the product with the circle**: the Maslov index of the gluing of the two
bent cylinders vanishes. -/
theorem maslovIndexB_prodCircle
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ (M.sum M.reverse).carrier ℝ 1)}
    (hβ : (M.sum M.reverse).IsCupPairing (p := 1) (q := 1) ℝ β)
    (L₀ L₁ : Submodule ℝ (singularCohomologyB ℝ (ClosedOrientedManifold.empty 2).carrier ℝ 1))
    (L : Submodule ℝ (singularCohomologyB ℝ (M.sum M.reverse).carrier ℝ 1)) :
    β.maslovIndexB ((cylinder M).bendIn.pushLagrangian L₀) L
      (((cylinder M).bendOut.relabelIn (sumComm M M.reverse)
        (preserves_sumComm M M.reverse)).pullLagrangian L₁) = 0 := by
  obtain ⟨β₀, hβ₀, h₀⟩ := isLagrangian_of_isEmpty (ClosedOrientedManifold.empty 2) L₀
  have h := (isLagrangianB_pushLagrangian (cylinder M).bendIn hβ₀ hβ h₀).1
  refine maslovIndexB_eq_zero_of_forall β fun a ha b _ hab => ?_
  have hab' := pullLagrangian_le_pushLagrangian L₀ L₁ hab
  exact h b ((Submodule.add_mem_iff_right _ ha).1 hab') _ hab'

end Surface

section Decorated

open SkeinStructure.GraphBasis

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The product with the circle.**  The two bent cylinders over a decorated surface `S` with
vertical ribbons compose to the product of `S` with the circle, with the circles over the marked
points as graph and the sum of the weights. -/
theorem exists_prod_circle {S : GraphCob C} {n : ℕ} (D : MarkTubes S.surface n) (a b : ℤ) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      coev D a ≫ (β_ S ⟨opposite S.surface⟩).hom ≫ ev D b =
        GraphCob.homMk (S := 𝟙_ (GraphCob C)) (T := 𝟙_ (GraphCob C)) X ∧
      X.weight = a + b ∧
      ∃ Φ : X.toBordismB.carrier ≃ₜ S.surface.surface.carrier × Circle,
        ∀ x, x ∈ X.graph.support ↔ (Φ x).1 ∈ MarkedPoint.pt '' S.surface.marks := by
  obtain ⟨X, hX⟩ := exists_isGluing (Bent.inCob D a)
    ((Bent.outCob D b).relabelIn (SurfaceIso.sumComm S.surface (opposite S.surface)))
  refine ⟨X, ?_, ?_⟩
  · refine Eq.trans ?_ (GraphCob.homMk_comp (S := 𝟙_ (GraphCob C))
      (T := S ⊗ ⟨opposite S.surface⟩) (U := 𝟙_ (GraphCob C)) hX)
    exact congrArg (coev D a ≫ ·) (ofIso_comp_homMk (R := S ⊗ ⟨opposite S.surface⟩)
      (S := ⟨opposite S.surface⟩ ⊗ S) (T := 𝟙_ (GraphCob C))
      (SurfaceIso.sumComm S.surface (opposite S.surface)) (Bent.outCob D b))
  · obtain ⟨j₁, j₂, hj, hs, -, -, β, hβ, hw⟩ := hX
    obtain ⟨Φ, h₁, h₂⟩ := exists_homeomorph_prod_circle hj
    refine ⟨hw.trans ((congrArg (a + b - ·) (maslovIndexB_prodCircle hβ _ _ _)).trans
      (sub_zero _)), Φ, fun x => ?_⟩
    have e₁ : ∀ w, w ∈ (Bent.inCob D a).graph.support ↔
        CGP.cylinderProj S.surface.surface w ∈ MarkedPoint.pt '' S.surface.marks := fun w =>
      (Set.ext_iff.1 (Bent.support_inGraph D) w).trans (mem_support_model D w)
    have e₂ : ∀ w, w ∈ ((Bent.outCob D b).relabelIn
          (SurfaceIso.sumComm S.surface (opposite S.surface))).graph.support ↔
        CGP.cylinderProj S.surface.surface w ∈ MarkedPoint.pt '' S.surface.marks := fun w =>
      (Set.ext_iff.1 ((CobordismGraph.support_relabelIn _ _).trans
        (Bent.support_outGraph D)) w).trans (mem_support_model D w)
    rw [hs]
    constructor
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (h₁ w).symm ▸ (e₁ w).1 hw
      · exact (h₂ w).symm ▸ (e₂ w).1 hw
    · intro hx
      rcases hj.range_union.symm ▸ mem_univ x with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · exact Or.inl ⟨w, (e₁ w).2 (h₁ w ▸ hx), rfl⟩
      · exact Or.inr ⟨w, (e₂ w).2 (h₂ w ▸ hx), rfl⟩

end Decorated

end FurtherTheory.GraphTheory

end
