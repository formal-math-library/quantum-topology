/-
The extended Hessian on the sections of the bundle of functions, forms and spinors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.SlicePairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialLinear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.Families
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily

/-!
# The extended Hessian on sections

The extended Hessian at a pair on the slice of a cylindrical end is an operator of Dirac type on the
sections of the bundle of functions, one-forms and spinors.  At a non-degenerate monopole it is
bounded below, as the linear theory of manifolds with cylindrical ends asks.

## Main results

* `FurtherProofs.MonopoleKnot.contMDiff_pairHessian`: the extended Hessian along smooth paths.
* `FurtherProofs.MonopoleKnot.SliceDatum.hessian_mk`: its value on a section.
* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isSliceOperator_hessian`: the lower bound.
* `FurtherProofs.MonopoleKnot.SliceDatum.hessian_eq`: its symbol.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory WithLp MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The extended Hessian takes smooth paths to smooth paths. -/
theorem contMDiff_pairHessian {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hq : IsSmoothMap q)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {c : ℝ → Y → ℝ}
    {z : ℝ → MonopoleFloer.Field Y}
    (hz : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × Y => ((pairHessian he u q x (c p.1, z p.1)).1 p.2,
        (pairHessian he u q x (c p.1, z p.1)).2.1 p.2,
          (pairHessian he u q x (c p.1, z p.1)).2.2 p.2) := by
  have hzs : IsSmoothFamily z := ⟨(contDiff_fst.comp contDiff_snd).comp_contMDiff hz,
    (contDiff_snd.comp contDiff_snd).comp_contMDiff hz⟩
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => c p.1 p.2 :=
    contDiff_fst.comp_contMDiff hz
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => spinorSMul (direction he u p.2) Complex.I (x.2 p.2) :=
    (contMDiff_spinorSMul hn (g := fun _ => Complex.I) contMDiff_const hx.2).comp contMDiff_snd
  have h2 : IsSmoothFamily fun t => fieldDerivative (gradient he u q) ![z t] x := by
    have h (t : ℝ) : (fun _ : Fin 1 => z t) = ![z t] := funext fun i => by fin_cases i; rfl
    simpa only [h] using isSmoothFamily_fieldDerivative (isSmoothMap_gradient hn hq)
      (h := fun _ : Fin 1 => z) (fun _ => hzs) (isSmoothFamily_const (P := ℝ) hx)
  have h3 (i : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × Y => (z p.1).1 p.2 i := contMDiff_pi_space.1 hzs.1 i
  refine ContMDiff.prodMk_space ((contMDiff_const.mul (ContMDiff.sum fun i _ =>
    (SeibergWitten.contMDiff_frameDeriv_family he i (F := fun t y => (z t).1 y i) (h3 i)).add
      (((contMDiff_frameDivergence he i).comp contMDiff_snd).mul (h3 i)))).add
        ((contDiff_inner (𝕜 := ℝ) (E := ℍ[ℝ]) (n := ∞)).contMDiff.comp
          (h1.prodMk_space hzs.2))) ((h2.1.add ?_).prodMk_space (h2.2.add (hc.smul h1)))
  exact contMDiff_pi_space.2 fun k => contMDiff_const.mul
    (SeibergWitten.contMDiff_frameDeriv_family he k hc)

open InstantonKnot

namespace SliceDatum

variable {D : SliceDatum} {x : MonopoleFloer.Field D.Slice}

private theorem hessian_sectionEquiv (hx : IsSmoothField x)
    (v : FrameFields D.isLocalFrameOn SpinorPair) : D.hessian hx (D.sectionEquiv v) =
      D.sectionEquiv (sliceOperator (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
        D.field_ne_zero) D.isTame.smooth hx v) :=
  congrArg (fun v => D.sectionEquiv (sliceOperator _ _ hx v)) (D.sectionEquiv.symm_apply_apply v)

/-- The value of the extended Hessian. -/
theorem hessian_mk (hx : IsSmoothField x) {w : Extended D.Slice} (hw : IsSmoothExtended w)
    (y : D.Slice) : D.hessian hx (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) y =
      D.toSection (pairHessian D.isLocalFrameOn D.field D.perturbation x w) y := by
  have h : D.sectionEquiv (.mk _ (extendedSection w) (contMDiff_extendedSection hw)) =
      .mk D.pairs (D.toSection w) (D.isSmooth_toSection hw) := DFunLike.ext _ _ fun y =>
    congrArg (D.toSection · y) (extendedSection.symm_apply_apply w)
  rw [← h, hessian_sectionEquiv]
  refine congrArg (D.toSection · y) ((extendedSection.symm_apply_apply _).trans ?_)
  exact congrArg (pairHessian _ _ _ x) (extendedSection.symm_apply_apply w)

/-- The extended Hessian is symmetric. -/
theorem isSymmetric_hessian (hx : IsSmoothField x) : (D.hessian hx).IsSymmetric := fun v w => by
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  obtain ⟨w, rfl⟩ := D.sectionEquiv.surjective w
  rw [hessian_sectionEquiv, hessian_sectionEquiv, D.sectionEquiv.inner_map_map,
    D.sectionEquiv.inner_map_map]
  exact isSymmetric_sliceOperator _ _ hx D.isGradientOf_functional v w

/-- The extended Hessian takes smooth paths to smooth paths. -/
theorem isSmooth_hessian_path (hx : IsSmoothField x) {u : ℝ × D.Slice → SlicePair}
    (hu : D.pairs.cylinder.IsSmooth u) :
    D.pairs.cylinder.IsSmooth fun p => D.hessian hx (hu.path p.1) p.2 := by
  obtain ⟨⟨c, z⟩, hc⟩ := D.pathEquiv.surjective fun p => slicePair.symm (u p)
  have h1 : D.spinc.pairs.IsSmooth (D.pathEquiv (c, z)) := by
    rw [hc]
    exact D.isParallel_slicePair.symm.isSmooth hu
  have h2 := (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).1 h1
  let r (t : ℝ) := pairHessian D.isLocalFrameOn D.field D.perturbation x (c t, z t)
  have h3 : D.spinc.pairs.IsSmooth (D.pathEquiv (fun t => (r t).1, fun t => (r t).2)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2 (contMDiff_pairHessian
      (contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
        D.isTame.smooth hx h2)
  have h4 (p : ℝ × D.Slice) : D.hessian hx (hu.path p.1) p.2 =
      slicePair (D.pathEquiv (fun t => (r t).1, fun t => (r t).2) p) := by
    have h5 := h2.comp (contMDiff_const.prodMk contMDiff_id :
      ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : D.Slice => (p.1, y))
    have h6 : IsSmoothExtended (c p.1, z p.1) := ⟨contDiff_fst.comp_contMDiff h5,
      (contDiff_fst.comp contDiff_snd).comp_contMDiff h5,
      (contDiff_snd.comp contDiff_snd).comp_contMDiff h5⟩
    have h7 : hu.path p.1 = .mk D.pairs (D.toSection (c p.1, z p.1)) (D.isSmooth_toSection h6) :=
      DFunLike.ext _ _ fun y => ((congrArg slicePair (congrFun hc (p.1, y))).trans
        (slicePair.apply_symm_apply _)).symm
    rw [h7, hessian_mk hx h6, D.slicePair_pathEquiv]
  simp only [h4]
  exact D.isParallel_slicePair.isSmooth h3

/-- **At a non-degenerate monopole** the extended Hessian is bounded below. -/
theorem exists_isSliceOperator_hessian
    (hx : IsMonopole D.isLocalFrameOn D.field D.perturbation x)
    (hN : IsNondegenerate D.isLocalFrameOn D.field D.perturbation (blowUp D.frame x)) :
    ∃ c > 0, IsSliceOperator (D.hessian hx.smooth) (D.hessian hx.smooth) c := by
  obtain ⟨C, hC⟩ := hx.exists_norm_le_sliceOperator D.contMDiff_field D.field_ne_zero D.isTame hN
  have hC1 : 0 < max C 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨(max C 1)⁻¹, inv_pos.2 hC1, (isNormalPair_of_isSymmetric (isSymmetric_hessian hx.smooth)
    fun v => ?_).isPathBounded (inv_pos.2 hC1).le, isSmooth_hessian_path hx.smooth,
    isSmooth_hessian_path hx.smooth⟩
  obtain ⟨v, rfl⟩ := D.sectionEquiv.surjective v
  rw [hessian_sectionEquiv, D.sectionEquiv.norm_map, D.sectionEquiv.norm_map, inv_mul_le_iff₀ hC1]
  exact (hC v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **The extended Hessian as an operator of Dirac type.** -/
theorem hessian_eq (hx : IsSmoothField x) {w : Extended D.Slice} (hw : IsSmoothExtended w)
    (y : D.Slice) : D.hessian hx (.mk D.pairs (D.toSection w) (D.isSmooth_toSection hw)) y =
      ∑ i, slicePair (pairSymbol i.succ (slicePair.symm (D.pairs.deriv i (D.toSection w) y))) +
        (slicePair (pairProduct (slicePair.symm (D.toSection (0, x) y))
          (slicePair.symm (D.toSection w y))) +
          D.toSection (0, fieldDerivative D.perturbation ![w.2] x) y) := by
  rw [hessian_mk hx hw]
  have hws : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
      fun p : ℝ × D.Slice => (w.1 p.2, w.2.1 p.2, w.2.2 p.2) :=
    (hw.1.prodMk_space (hw.2.1.prodMk_space hw.2.2)).comp contMDiff_snd
  have ht (t : ℝ) : timeDeriv 1 (fun _ : ℝ => w.2) t = 0 := by
    rw [timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  have h1 : D.spinc.linearisation (D.pathEquiv (0, fun _ => x))
      (D.pathEquiv (fun _ => w.1, fun _ => w.2)) (0, y) =
        D.pathEquiv (fun _ => (pairHessian D.isLocalFrameOn D.field 0 x w).1,
          fun _ => (pairHessian D.isLocalFrameOn D.field 0 x w).2) (0, y) := by
    have h := congrFun (linearisation_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (c := fun _ => w.1) (w := fun _ => w.2) hws (isSmoothFamily_const (P := ℝ) hx)) (0, y)
    simp only [ht, deriv_const, zero_add] at h
    exact h
  have hV : D.spinc.pairs.IsSmooth (D.pathEquiv (fun _ => w.1, fun _ => w.2)) :=
    (isSmooth_toPath D.isLocalFrameOn D.contMDiff_field D.field_ne_zero).2 hws
  have h2 (i : Fin 4) := D.isParallel_slicePair.deriv (hV.isDiffAt (0, y)) i
  have h3 : D.pairs.cylinder.IsSmooth fun p => D.toSection w p.2 :=
    (D.isSmooth_toSection hw).comp_snd
  have h4 : D.spinc.pairs.deriv 0 (D.pathEquiv (fun _ => w.1, fun _ => w.2)) (0, y) = 0 := by
    have h5 : D.pairs.cylinder.deriv 0 (fun p => D.toSection w p.2) (0, y) = 0 :=
      (MetricBundle.cylinder_deriv_zero (h3.isDiffAt (0, y))).trans
        (deriv_const (0 : ℝ) (D.toSection w y))
    exact slicePair.map_eq_zero_iff.1 ((h2 0).symm.trans h5)
  have h5 (i : Fin 3) : D.spinc.pairs.deriv i.succ (D.pathEquiv (fun _ => w.1, fun _ => w.2))
      (0, y) = slicePair.symm (D.pairs.deriv i (D.toSection w) y) := by
    refine (slicePair.symm_apply_eq.2 ?_).symm
    exact (MetricBundle.cylinder_deriv_succ (h3.isDiffAt (0, y)) i).symm.trans (h2 i.succ)
  have h6 : D.toSection (pairHessian D.isLocalFrameOn D.field D.perturbation x w) y =
      D.toSection (pairHessian D.isLocalFrameOn D.field 0 x w) y +
        D.toSection (0, fieldDerivative D.perturbation ![w.2] x) y := by
    rw [← Pi.add_apply, ← D.toSection_add]
    refine congrArg (D.toSection · y) (Prod.ext (add_zero _).symm ?_)
    simp only [pairHessian]
    rw [fieldDerivative_gradient_eq_add (contMDiff_direction D.isLocalFrameOn D.field
      D.contMDiff_field D.field_ne_zero) D.isTame.smooth hx hw.2]
    exact add_right_comm _ _ _
  have h7 (c : ℝ → D.Slice → ℝ) (z : ℝ → MonopoleFloer.Field D.Slice) (p : ℝ × D.Slice) :
      D.pathEquiv (c, z) p = slicePair.symm (D.toSection (c p.1, z p.1) p.2) :=
    (slicePair.symm_apply_apply _).symm
  have h8 := congrArg slicePair h1
  rw [SpincBundle.linearisation, Fin.sum_univ_succ, h4] at h8
  simp only [h5, h7, map_zero, zero_add, map_add, map_sum, slicePair.apply_symm_apply] at h8
  rw [h6, ← add_assoc]
  exact congrArg (· + _) h8.symm

end SliceDatum

end FurtherProofs.MonopoleKnot
