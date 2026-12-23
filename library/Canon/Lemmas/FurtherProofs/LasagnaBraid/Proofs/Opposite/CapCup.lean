/-
The cup followed by a cap.
-/
import Canon.Lasagna.SphereProduct.Proofs.Shapes.Cup.Cap

/-!
# The cup followed by the cap

The cup followed by any cap with the return of the old strand is the zigzag, whose map is
injective.

## Main results

* `FurtherProofs.LasagnaBraid.Opposite.injective_totalMap_cap_comp_cup`
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Filter
open Lasagna Lasagna.Cup

noncomputable section

namespace FurtherProofs.LasagnaBraid.Opposite

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)} (P : Strand k) {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) (1 / 16))
  (hre : ∀ t, |t| ≤ β → (deriv (strandPoint P) t).re ≠ 0)

include hβ hre in
/-- **A cap after the cup is injective.** -/
theorem injective_totalMap_cap_comp_cup (A : Theory.{v} R N) {h : ℂ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hstep : ∀ t, h (strandPlace P t) = step β t)
    (hzero : ∀ a : Strand k, a.1 = P.1 → ∀ᶠ z in 𝓝 a.point, h z = 0)
    {D : Diagram (fun _ : Unit => cable T k) (cable T (addPair k P.1))}
    (hDb : ∀ x, (D.ball ()).toFun x = (2 / 3 : ℝ) • x)
    (hD : D.surface.HasShape T (cupShape P β))
    {C : Diagram (fun _ : Unit => cable T (addPair k P.1)) (cable T k)}
    (hCb : ∀ x, (C.ball ()).toFun x = (1 / 2 : ℝ) • x)
    (hC : C.surface.HasShape T (otherShape P (Icc (1 / 2) 1) ∪
      (Shape.arc P.1 (zigCurve P β) (signedIcc P.direction (-Real.pi) 0) ∪
        Shape.arc P.1 (zigCurve P β) (signedIcc P.direction Real.pi (2 * Real.pi))))) :
    Function.Injective (A.totalMap C ∘ₗ A.totalMap D) := by
  obtain ⟨-, Z, hZb, hZ, hZinj⟩ := exists_zigzagDiagram P hβ hre A T hh hstep hzero
  obtain ⟨hβ0, hβ'⟩ := id hβ
  have hπ := Real.pi_gt_three
  suffices e : A.totalMap Z = A.totalMap C ∘ₗ A.totalMap D by rwa [e] at hZinj
  refine A.totalMap_comp D C Z hDb hCb (fun x => by rw [hZb]; norm_num) hD hC hZ ?_
  have hconst : Shape.strands k (Shape.constPath k) (Icc (1 / 3) (1 / 2)) =
      otherShape P (Icc (1 / 3) (1 / 2)) ∪
        Shape.arc P.1 (zigCurve P β) (signedIcc P.direction (-(2 * Real.pi)) (-Real.pi)) := by
    rw [strands_eq_other P (Shape.constPath k) fun _ _ => rfl,
      arc_zigCurve_of_const P (by linarith) (fun t ht => strandPlace_of_outside P
        (.inl (by linarith [ht.2]))) fun t ht => by
        by_contra hle
        have := abs_le_of_deriv_height_nonpos hβ0 (not_lt.1 hle)
        linarith [(abs_le.1 this).1, ht.2]]
    rw [height, step_of_le hβ0 (by linarith), height, step_of_le hβ0 (by linarith)]
    rw [show 1 / 2 + (-(2 * Real.pi) + Real.pi - 2 * Real.pi * 0) / (6 * Real.pi) = 1 / 3 by
      field_simp; ring, show -Real.pi + Real.pi - 2 * Real.pi * 0 = 0 by ring, zero_div, add_zero]
    rfl
  have hother : otherShape P (Icc (1 / 3 : ℝ) 1) =
      otherShape P (Icc (1 / 3) (1 / 2)) ∪ otherShape P (Icc (1 / 2) 1) := by
    rw [otherShape, otherShape, otherShape, ← iUnion_union_distrib]
    refine iUnion_congr fun a => ?_
    rw [← iUnion_union_distrib]
    refine iUnion_congr fun _ => ?_
    rw [← Shape.graph_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
  have hfun : (fun u => ((1 / 2 : ℝ) * (cupCurve P β u).1, (cupCurve P β u).2)) = zigCurve P β :=
    funext fun u => Prod.ext (by simp [cupCurve]) rfl
  rw [cupShape, Shape.scale_union, Shape.scale_strands_const k (by norm_num),
    Shape.scale_arc _ _ _ _ ((contDiff_cupCurve P β).differentiable (by simp)), hfun, mul_one,
    show (1 / 2 : ℝ) * (2 / 3) = 1 / 3 by norm_num, hconst, hother]
  simp only [← signedIcc_union (σ := P.direction) (show -(2 * Real.pi) ≤ -Real.pi by linarith)
    (show -Real.pi ≤ 2 * Real.pi by linarith),
    ← signedIcc_union (σ := P.direction) (show -Real.pi ≤ (0 : ℝ) by linarith)
      (show (0 : ℝ) ≤ 2 * Real.pi by linarith),
    ← signedIcc_union (σ := P.direction) (show (0 : ℝ) ≤ Real.pi by linarith)
      (show Real.pi ≤ 2 * Real.pi by linarith), Shape.arc_union]
  ac_rfl

end FurtherProofs.LasagnaBraid.Opposite

end
