/-
A perturbation without critical points on the flat three-torus, for every field.
-/
import Canon.Lemmas.MonopoleFloer.FlatTorus
import Canon.Lemmas.SeibergWitten.Direction
import Canon.MonopoleFloer.CriticalPoint

/-!
# Fields without critical points

For every field on the flat three-torus, with zeros or without, smooth or not, there is a
perturbation without critical points.

## Main definitions and results

* `MonopoleFloer.driftOf u`: the perturbation.
* `MonopoleFloer.jumpField`: a field without zeros that is not smooth.
-/

open scoped Manifold ContDiff
open Set Manifold Manifold.FlatTorus MeasureTheory SeibergWitten

noncomputable section

namespace MonopoleFloer

/-- The perturbation that makes the one-form of the gradient constant and not zero. -/
def driftOf (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) :
    Field (FlatTorus 3) → Field (FlatTorus 3) := fun x =>
  (fun y k => 1 - (gradient isLocalFrameOn_torus u 0 x).1 y k, 0)

/-- It has no critical points. -/
theorem isEmpty_criticalClass_driftOf (u : (x : FlatTorus 3) → TangentSpace (𝓡 3) x) :
    IsEmpty (CriticalClass isLocalFrameOn_torus u (driftOf u)) :=
  ⟨fun a => Quot.inductionOn a fun c => by
    have h : (gradient isLocalFrameOn_torus u (driftOf u) c.1.blowDown).1 0 0 = 0 :=
      congrFun (congrFun (congrArg Prod.fst c.2.2) 0) 0
    simp [gradient, driftOf] at h⟩

open Classical in
/-- The field that is the first of the frame at the origin and the second elsewhere. -/
def jumpField (x : FlatTorus 3) : TangentSpace (𝓡 3) x :=
  if x = 0 then torusFrame 0 x else torusFrame 1 x

/-- It has no zeros. -/
theorem jumpField_ne_zero (x : FlatTorus 3) : jumpField x ≠ 0 := by
  have h := isLocalFrameOn_torus.linearIndependent (mem_univ x)
  unfold jumpField
  split_ifs
  exacts [h.ne_zero 0, h.ne_zero 1]

/-- It is not smooth. -/
theorem not_contMDiff_jumpField :
    ¬ ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, jumpField x⟩ : TangentBundle (𝓡 3) (FlatTorus 3))) := by
  classical
  intro h
  have hd (x : FlatTorus 3) : direction isLocalFrameOn_torus jumpField x 0 =
      if x = 0 then 1 else 0 := by
    have h1 (i j : Fin 3) : isLocalFrameOn_torus.coeff i x (torusFrame j x) =
        if j = i then 1 else 0 := isLocalFrameOn_torus.coeff_self (mem_univ x) i j
    by_cases h0 : x = 0 <;> simp [direction, jumpField, h0, h1]
  have hc := (contMDiff_direction isLocalFrameOn_torus _ h jumpField_ne_zero).continuous
  have ho : IsOpen {(0 : FlatTorus 3)} := by
    convert (isOpen_compl_singleton (x := (0 : ℝ))).preimage ((continuous_apply 0).comp hc) using 1
    ext x
    simp [hd]
  have : ConnectedSpace (FlatTorus 3) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
  have : Nontrivial (FlatTorus 3) := by
    refine ⟨⟨0, fun _ => ((1 / 2 : ℝ) : UnitAddCircle), fun h => ?_⟩⟩
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 (congrFun h 0).symm
    have h1 : (2 * n : ℝ) = 1 := by
      rw [zsmul_one] at hn
      linarith
    exact absurd (show 2 * n = 1 by exact_mod_cast h1) (by omega)
  exact not_isOpen_singleton (0 : FlatTorus 3) ho

end MonopoleFloer
