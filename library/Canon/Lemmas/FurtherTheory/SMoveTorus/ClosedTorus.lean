/-
Homeomorphisms of the torus without a hole and the morphism of an S-move.
-/
import Canon.Lemmas.FurtherTheory.Bordism.ParametrizedMorphismLaws
import Canon.Lemmas.FurtherTheory.SMoveTorus.HalfTurn
import Canon.Lemmas.FurtherTheory.SMoveTorus.SquareWeight

/-!
# The closed torus of an S-move

Without its hole the torus of an S-move has room for more isotopies: the two twists move to linear
maps, so the square of `t_a t_b t_a` moves to the point reflection, as does the half turn.

## Main definitions

* `FurtherTheory.SMoveTorus.closedTorus`: the torus without a hole.
* `FurtherTheory.SMoveTorus.SameClass h k`: `h` and `k` represent one morphism of it.

## Main results

* `FurtherTheory.SMoveTorus.sameClass_of_family`: a path of homeomorphisms stays in one class.
* `FurtherTheory.SMoveTorus.sameClass_sMap_sMap`: the square of `t_a t_b t_a` is the half turn.
-/

open Set Function Metric Topology AlgebraicTopology
open scoped Manifold unitInterval
open BordismB BordismB.ParametrizedSurface BordismPresentation.ModularFunctor
open Manifold.FlatTorus

noncomputable section

namespace FurtherTheory.SMoveTorus

/-- The torus without a hole, with the line of the first winding class. -/
abbrev closedTorus : ParametrizedSurface :=
  TorusPlug.bare (windingClassOne ℝ) (windingClassOne_ne_zero ℝ)

/-- Two homeomorphisms of the torus represent one morphism of the closed torus. -/
def SameClass (h k : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2) : Prop :=
  ∃ f : Morphism closedTorus closedTorus, f.IsRepresentedBy h ∧ f.IsRepresentedBy k

namespace SameClass

variable {h k l h' k' : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}

theorem symm (hhk : SameClass h k) : SameClass k h :=
  hhk.imp fun _ => And.symm

theorem trans (hhk : SameClass h k) (hkl : SameClass k l) : SameClass h l := by
  obtain ⟨f, h1, h2⟩ := hhk
  obtain ⟨g, h3, h4⟩ := hkl
  have e : f = { g with weight := f.weight } :=
    ParametrizedMorphism.eq_of_rep (Equiv.ext fun i => i.elim) h2 h3 rfl
  exact ⟨f, h1, e ▸ h4⟩

theorem comp (hhk : SameClass h k) (hhk' : SameClass h' k') :
    SameClass (h.trans h') (k.trans k') := by
  obtain ⟨f, h1, h2⟩ := hhk
  obtain ⟨g, h3, h4⟩ := hhk'
  exact ⟨g.comp f, ParametrizedMorphism.comp_rep h3 h1, ParametrizedMorphism.comp_rep h4 h2⟩

theorem inv (hhk : SameClass h k) : SameClass h.symm k.symm :=
  hhk.imp' ParametrizedMorphism.inverse fun _ h =>
    ⟨ParametrizedMorphism.inverse_rep h.1, ParametrizedMorphism.inverse_rep h.2⟩

/-- The two homeomorphisms act alike on cohomology. -/
theorem comap_eq (hhk : SameClass h k)
    (L : Submodule ℝ (singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1)) :
    L.comap (singularCohomologyB.map ℝ ℝ 1
        (h : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) =
      L.comap (singularCohomologyB.map ℝ ℝ 1
        (k : C(Manifold.FlatTorus 2, Manifold.FlatTorus 2))) := by
  obtain ⟨f, h1, h2⟩ := hhk
  exact (ParametrizedMorphism.push_eq_comap h1 L).symm.trans
    (ParametrizedMorphism.push_eq_comap h2 L)

end SameClass

/-- Preserving orientation is all that is asked on the closed torus. -/
theorem isDiscHomeo_closedTorus {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
      (Manifold.FlatTorus.orientation 2) h) :
    IsDiscHomeo (S := closedTorus) (T := closedTorus) (_root_.Equiv.refl _) h :=
  ⟨hh, fun i => i.elim⟩

/-- A path of homeomorphisms of the torus stays in one class. -/
theorem sameClass_of_family {F : I → Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hF : Continuous fun p : I × Manifold.FlatTorus 2 => F p.1 p.2)
    (h0 : (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
      (Manifold.FlatTorus.orientation 2) (F 0)) : SameClass (F 0) (F 1) := by
  have hp : ∀ t, (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
      (Manifold.FlatTorus.orientation 2) (F t) := fun t => by
    have h1 := Surface.homeomorphPreserves_of_isotopy (o := Manifold.FlatTorus.orientation 2)
      (F := fun s : I => (F 0).symm.trans (F s))
      (hF.comp (continuous_fst.prodMk ((F 0).symm.continuous.comp continuous_snd)))
      (Homeomorph.ext fun q => (F 0).apply_symm_apply q)
      (fun _ _ _ => BoundarylessManifold.isInteriorPoint) t
    have h2 := h0.trans_of_isInteriorPoint h1 fun _ _ => BoundarylessManifold.isInteriorPoint
    rwa [show (F 0).trans ((F 0).symm.trans (F t)) = F t from
      Homeomorph.ext fun q => congrArg (F t) ((F 0).symm_apply_apply q)] at h2
  refine ⟨⟨_root_.Equiv.refl _, Quot.mk _ ⟨F 0, isDiscHomeo_closedTorus (hp 0)⟩, 0⟩, ⟨_, rfl⟩,
    isDiscHomeo_closedTorus (hp 1), (Quot.sound ⟨⟨fun p => F p.1 p.2, hF⟩, fun _ => rfl,
      fun _ => rfl, fun t => ⟨⟨F t, isDiscHomeo_closedTorus (hp t)⟩, fun _ => rfl⟩⟩).symm⟩

/-! ### The morphism of the S-move -/

/-- The linear homeomorphism with an integer matrix of determinant one. -/
def linearHomeo (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2 :=
  (matrixDiffeo M).toHomeomorph

theorem linearHomeo_mul (M N : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    linearHomeo (M * N) = (linearHomeo N).trans (linearHomeo M) :=
  Homeomorph.ext fun q => matrixMap_mul M.1 N.1 q

theorem sameClass_refl {h : Manifold.FlatTorus 2 ≃ₜ Manifold.FlatTorus 2}
    (hh : (Manifold.FlatTorus.orientation 2).HomeomorphPreserves
      (Manifold.FlatTorus.orientation 2) h) : SameClass h h :=
  sameClass_of_family (F := fun _ => h) (h.continuous.comp continuous_snd) hh

theorem sameClass_linearHomeo (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    SameClass (linearHomeo M) (linearHomeo M) :=
  sameClass_refl (preserves_matrix M)

/-- The twist about the line `y = 1/2` moves to the shear. -/
theorem sameClass_longitudeTwist : SameClass longitudeTwist (linearHomeo dehnTwistMatrix) := by
  have h : SameClass (gapShift ((0 : I) : ℝ)) (gapShift ((1 : I) : ℝ)) :=
    sameClass_of_family (F := fun t : I => gapShift (t : ℝ))
      (continuous_coordPoint (((continuous_apply 0).comp continuous_snd).add
        ((AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_subtype_val.comp continuous_fst).mul
          ((continuous_stepGap (by norm_num) (by norm_num)).comp
            ((continuous_apply 1).comp continuous_snd)))))
        ((continuous_apply 1).comp continuous_snd))
      (by
        rw [show gapShift ((0 : I) : ℝ) = Homeomorph.refl _ from Homeomorph.ext fun q => by
          show coordPoint _ _ = q
          simp [coordPoint_eta]]
        exact Manifold.Orientation.homeomorphPreserves_id _)
  have h0 : gapShift ((0 : I) : ℝ) = Homeomorph.refl _ := Homeomorph.ext fun q => by
    show coordPoint _ _ = q
    simp [coordPoint_eta]
  have h2 := h.symm.comp (sameClass_linearHomeo dehnTwistMatrix)
  rw [h0] at h2
  rw [← gapShift_trans_matrix]
  exact h2

theorem linearHomeo_inv (M : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    linearHomeo M⁻¹ = (linearHomeo M).symm := by
  refine Homeomorph.ext fun q => (linearHomeo M).injective ?_
  rw [Homeomorph.apply_symm_apply]
  change ((linearHomeo M⁻¹).trans (linearHomeo M)) q = q
  rw [← linearHomeo_mul, mul_inv_cancel]
  exact matrixMap_one q

/-- The twist about the line `x = 1/2` moves to a linear map. -/
theorem sameClass_seamTwist : SameClass seamTwist
    (linearHomeo (turnMatrix * dehnTwistMatrix * turnMatrix⁻¹)) := by
  have h1 := sameClass_linearHomeo turnMatrix⁻¹
  have h2 := h1.comp (sameClass_longitudeTwist.comp (sameClass_linearHomeo turnMatrix))
  rw [linearHomeo_inv] at h2
  rw [linearHomeo_mul, linearHomeo_mul, linearHomeo_inv]
  exact h2

/-- The linear map of the matrix `-1` is the point reflection. -/
theorem linearHomeo_neg_one : linearHomeo (-1) = Homeomorph.neg (Manifold.FlatTorus 2) := by
  refine Homeomorph.ext fun q => funext fun i => ?_
  show ∑ j, (-1 : Matrix (Fin 2) (Fin 2) ℤ) i j • q j = -q i
  fin_cases i <;> simp [Fin.sum_univ_two]

/-- The half turn moves to the point reflection of the torus. -/
theorem sameClass_halfTurn : SameClass halfTurn (linearHomeo (-1)) := by
  obtain ⟨M, hM, h0, h1, h⟩ := exists_isotopy_halfTurn
  rw [linearHomeo_neg_one, ← h0, ← h1]
  exact sameClass_of_family hM (h 0)

/-- **In the torus without a hole the square of `t_a t_b t_a` is the half turn.** -/
theorem sameClass_sMap_sMap : SameClass (sMap.trans sMap) halfTurn := by
  have h := (sameClass_seamTwist.comp sameClass_longitudeTwist).comp sameClass_seamTwist
  have h2 := h.comp h
  simp only [← linearHomeo_mul] at h2
  have e : ∀ M, M = -1 → SameClass (sMap.trans sMap) (linearHomeo M) →
      SameClass (sMap.trans sMap) halfTurn := fun _ hM h => (hM ▸ h).trans sameClass_halfTurn.symm
  exact e _ (by decide) h2

end FurtherTheory.SMoveTorus

end
