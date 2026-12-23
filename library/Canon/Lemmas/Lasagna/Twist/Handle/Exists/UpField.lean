/-
The upward field of a tube of a link of space.
-/
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Lemmas.Knot.TubeCoordinates

/-!
# The upward field of a tube

The images of the vector `I` of the disc make a smooth field on the open image of a tube of a link
of space.  It is transverse to every surface of space-time on which the disc coordinate is real.

## Main results

* `Knot.Tube.contDiffOn_upField`: the field is smooth.
* `Knot.Tube.upField_notMem_range`: it is nowhere tangent to such a surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- The differential of a tube is periodic. -/
theorem fderiv_apply_eq_of_apply_eq (T : Tube L) {i j : Fin n} {p q : ℝ × ℂ}
    (h : T i p = T j q) : fderiv ℝ (T i) p = fderiv ℝ (T j) q := by
  obtain ⟨rfl, hw, k, hk⟩ := T.injective (show T i (p.1, p.2) = T j (q.1, q.2) from h)
  have hp : p = q + ((k * (2 * Real.pi) : ℝ), (0 : ℂ)) := Prod.ext (by simp [← hk]) (by simp [hw])
  have hf : (fun x => T i (x + ((k * (2 * Real.pi) : ℝ), (0 : ℂ)))) = T i := by
    funext x
    show T i (x.1 + k * (2 * Real.pi), x.2 + 0) = T i (x.1, x.2)
    rw [add_zero]
    exact Function.Periodic.int_mul (f := fun t => T i (t, x.2)) (fun t => T.periodic i t x.2) k x.1
  conv_rhs => rw [← hf, fderiv_comp_add_right, ← hp]

/-- The image of the vector `I` of the disc at a point of a tube, and `0` outside it. -/
def upField (T : Tube L) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  open Classical in
  if h : ∃ i p, T i p = x then fderiv ℝ (T h.choose) h.choose_spec.choose (0, Complex.I) else 0

/-- The field at a point of a tube. -/
theorem upField_apply (T : Tube L) (i : Fin n) (p : ℝ × ℂ) :
    T.upField (T i p) = fderiv ℝ (T i) p (0, Complex.I) := by
  have h : ∃ j q, T j q = T i p := ⟨i, p, rfl⟩
  rw [upField, dif_pos h, T.fderiv_apply_eq_of_apply_eq h.choose_spec.choose_spec]

/-- The field is smooth on the image of the tube. -/
theorem contDiffOn_upField (T : Tube L) : ContDiffOn ℝ ∞ T.upField (⋃ i, range (T i)) := by
  intro x hx
  obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨g, -, hg, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self i) p) (T.mfderiv_self_bijective i p)
  refine ContDiffAt.contDiffWithinAt ?_
  refine ((((T.contDiff_apply i).fderiv_right (m := ∞) (by simp)).contDiffAt.comp _
    (contMDiffAt_iff_contDiffAt.1 hg)).clm_apply
      (contDiffAt_const (c := ((0 : ℝ), Complex.I)))).congr_of_eventuallyEq ?_
  filter_upwards [hgr] with y hy
  show T.upField y = fderiv ℝ (T i) (g y) (0, Complex.I)
  conv_lhs => rw [← hy]
  exact T.upField_apply i (g y)

/-- **The field is transverse** to a parametrized surface of space-time whose points lie on the
tube at real disc coordinates. -/
theorem upField_notMem_range (T : Tube L) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {χ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hreal : ∀ q ∈ V, ∃ i u w, (χ q).1 = T i (u, w) ∧ w.im = 0) {q : ℝ × ℝ} (hq : q ∈ V)
    (hd : DifferentiableAt ℝ χ q) :
    (T.upField (χ q).1, (0 : ℝ)) ∉
      LinearMap.range (fderiv ℝ χ q : ℝ × ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) := by
  rintro ⟨v, hv⟩
  obtain ⟨i, u, w, hp, -⟩ := hreal q hq
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => (T.discCoordE i x).im
  have hf : DifferentiableAt ℝ (T.discCoordE i) (χ q).1 := hp ▸
    ((T.contDiffOn_discCoordE i).contDiffAt ((T.isOpen_range i).mem_nhds
      (mem_range_self (u, w)))).differentiableAt (by simp)
  have hf' : HasFDerivAt f (Complex.imCLM.comp (fderiv ℝ (T.discCoordE i) (χ q).1)) (χ q).1 :=
    Complex.imCLM.hasFDerivAt.comp _ hf.hasFDerivAt
  have hcomp := HasFDerivAt.comp (f := fun r => (χ r).1) q hf' hd.hasFDerivAt.fst
  have hev : (f ∘ fun r => (χ r).1) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [hd.fst.continuousAt.preimage_mem_nhds
      ((T.isOpen_range i).mem_nhds (hp ▸ mem_range_self (u, w))), hV.mem_nhds hq] with r hr hrV
    obtain ⟨p, hp'⟩ := hr
    obtain ⟨j, u', w', he, him⟩ := hreal r hrV
    obtain ⟨rfl, -⟩ := T.injective (show T i (p.1, p.2) = T j (u', w') from hp'.trans he)
    show (T.discCoordE i (χ r).1).im = 0
    rw [he, T.discCoordE_apply, him]
  have h0 := hcomp.fderiv.symm.trans (hev.fderiv_eq.trans (fderiv_const_apply (0 : ℝ)))
  have h1 := DFunLike.congr_fun h0 v
  have hv1 : (fderiv ℝ χ q v).1 = fderiv ℝ (T i) (u, w) (0, Complex.I) :=
    (congrArg Prod.fst hv).trans (by rw [hp, T.upField_apply])
  simp [hv1, hp, T.fderiv_discCoordE_apply] at h1

end Knot.Tube

end
