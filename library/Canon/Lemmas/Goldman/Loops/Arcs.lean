/-
The arcs of a closed curve between two parameters and the classes of curves with insertions.
-/
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Arcs of a closed curve

Two parameters cut a closed curve into two arcs.  Loops based at the two points can be inserted
there, and the free class of the result is symmetric in the two insertions.

* `Goldman.arcTo`: the arc from one parameter to another in the positive direction.
* `Goldman.loopFrom_eq_arcTo_trans`: the two arcs make up the loop of the curve.
* `Goldman.insertClass`, `Goldman.insertClass_swap`: a curve with two loops inserted.
-/

open Set
open scoped Manifold ContDiff Real

noncomputable section

namespace Goldman

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The angle in `[0, 2π)` from `t` to `s` in the positive direction. -/
def argFrom (t s : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg ((t⁻¹ * s : Circle) : ℂ))

/-- The angle lies in `[0, 2π)`. -/
theorem argFrom_mem_Ico (t s : Circle) : argFrom t s ∈ Ico 0 (2 * π) := by
  simpa [argFrom] using toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg ((t⁻¹ * s : Circle) : ℂ))

/-- The angle leads from `t` to `s`. -/
theorem mul_exp_argFrom (t s : Circle) : t * Circle.exp (argFrom t s) = s := by
  have h : Circle.exp (argFrom t s) = t⁻¹ * s := by
    conv_rhs => rw [← Circle.exp_arg (t⁻¹ * s)]
    rw [Circle.exp_eq_exp]
    refine ⟨-toIcoDiv Real.two_pi_pos 0 (Complex.arg ((t⁻¹ * s : Circle) : ℂ)), ?_⟩
    rw [argFrom, toIcoMod, zsmul_eq_mul]
    push_cast
    ring
  rw [h, mul_inv_cancel_left]

/-- The angle is the only one in `[0, 2π)` that leads from `t` to `s`. -/
theorem argFrom_eq {t s : Circle} {u : ℝ} (hu : u ∈ Ico 0 (2 * π))
    (h : t * Circle.exp u = s) : argFrom t s = u := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (mul_left_cancel ((mul_exp_argFrom t s).trans h.symm))
  have ha := argFrom_mem_Ico t s
  have h1 : (-1 : ℝ) < m := by nlinarith [Real.two_pi_pos, ha.1, hu.2]
  have h2 : (m : ℝ) < 1 := by nlinarith [Real.two_pi_pos, ha.2, hu.1]
  have h1' : (-1 : ℤ) < m := by exact_mod_cast h1
  have h2' : m < 1 := by exact_mod_cast h2
  rw [hm, show m = 0 by omega]
  simp

/-- Two different parameters have angles adding to a full turn. -/
theorem argFrom_add_argFrom {t s : Circle} (h : s ≠ t) :
    argFrom t s + argFrom s t = 2 * π := by
  have ha := argFrom_mem_Ico t s
  have h0 : argFrom t s ≠ 0 := fun h0 => h (by rw [← mul_exp_argFrom t s, h0]; simp)
  rw [argFrom_eq (u := 2 * π - argFrom t s) (t := s) (s := t)
    ⟨by linarith [ha.2], by linarith [lt_of_le_of_ne ha.1 h0.symm]⟩ ?_]
  · ring
  · rw [show s * Circle.exp (2 * π - argFrom t s) =
      t * Circle.exp (argFrom t s) * Circle.exp (2 * π - argFrom t s) by rw [mul_exp_argFrom]]
    rw [mul_assoc, ← Circle.exp_add, add_sub_cancel, Circle.exp_two_pi, mul_one]

/-- The arc of a closed curve from `t` to `s` in the positive direction. -/
def arcTo (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t s : Circle) : Path (β t) (β s) where
  toFun r := β (t * Circle.exp (argFrom t s * r))
  continuous_toFun := β.contMDiff.continuous.comp (by fun_prop)
  source' := by simp
  target' := by simp [mul_exp_argFrom]

/-- The two arcs between different parameters make up the loop of the curve. -/
theorem loopFrom_eq_arcTo_trans (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) {t s : Circle} (h : s ≠ t) :
    Path.Homotopic.Quotient.mk (loopFrom β t) =
      (Path.Homotopic.Quotient.mk (arcTo β t s)).trans
        (Path.Homotopic.Quotient.mk (arcTo β s t)) := by
  set u := argFrom t s
  set L := lineMap β t
  let seg : ∀ a b : ℝ, Path a b := fun a b =>
    { toFun := fun r => a + (b - a) * r
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hhom : (seg 0 (2 * π)).Homotopic ((seg 0 u).trans (seg u (2 * π))) :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hs : β t = L 0 := by simp [L, lineMap]
  have ht : β t = L (2 * π) := by simp [L, lineMap, Circle.exp_two_pi]
  have e1 : loopFrom β t = ((seg 0 (2 * π)).map L.continuous).cast hs ht := by
    ext r
    simp [seg, L, lineMap, loopFrom]
    rfl
  have e2 : (arcTo β t s).trans (arcTo β s t) =
      (((seg 0 u).trans (seg u (2 * π))).map L.continuous).cast hs ht := by
    ext r
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · simp [seg, L, lineMap, arcTo, u]
    · have h2 : argFrom s t = 2 * π - u := by linarith [argFrom_add_argFrom h]
      simp only [seg, L, lineMap, arcTo, h2, Path.coe_mk', ContinuousMap.coe_mk]
      rw [Circle.exp_add, ← mul_assoc t, mul_exp_argFrom]
  rw [← Path.Homotopic.Quotient.mk_trans, e1, e2, Path.Homotopic.Quotient.eq]
  exact (hhom.map L).pathCast hs ht

/-- The loop at `s` moved to `t` along the arc. -/
theorem symm_arcTo_trans_loopFrom (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) {t s : Circle} (h : s ≠ t) :
    (Path.Homotopic.Quotient.mk (arcTo β t s)).symm.trans
        (Path.Homotopic.Quotient.mk (loopFrom β t)) =
      Path.Homotopic.Quotient.mk (arcTo β s t) := by
  rw [loopFrom_eq_arcTo_trans β h, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The free class of the curve with the loop `G` inserted at `t` and `H` inserted at `s`. -/
def insertClass (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t s : Circle)
    (G : Path.Homotopic.Quotient (β t) (β t)) (H : Path.Homotopic.Quotient (β s) (β s)) :
    FreeLoopClass S :=
  freeClassOf (((Path.Homotopic.Quotient.mk (arcTo β s t)).trans G).trans
    ((Path.Homotopic.Quotient.mk (arcTo β t s)).trans H))

/-- The class with two insertions does not depend on their order. -/
theorem insertClass_swap (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (t s : Circle)
    (G : Path.Homotopic.Quotient (β t) (β t)) (H : Path.Homotopic.Quotient (β s) (β s)) :
    insertClass β t s G H = insertClass β s t H G :=
  freeClassOf_trans_comm _ _

end Goldman

end
