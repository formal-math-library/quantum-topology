/-
Paths of monopole configurations on a framed three-manifold as pairs on the cylinder.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.OfficialCylinder
import Canon.MonopoleFloer.Configuration

/-!
# Paths of configurations

A function on the cylinder over a framed three-manifold and a path of pairs of a one-form and a
spinor on the slice make up a one-form and a positive spinor on the cylinder.  The one-forms on the
slice are connections on the determinant line, so they are divided by two.

## Main definition

* `FurtherProofs.MonopoleKnot.toPath he hu h0 c z`: the pair on the cylinder.

## Main results

* `FurtherProofs.MonopoleKnot.bijective_toPath`: every pair is of this form.
* `FurtherProofs.MonopoleKnot.isSmooth_toPath`: smoothness.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The pair on the cylinder of the function `c` and the path `z`.  The function is the component of
the one-form in the direction of the line. -/
def toPath (c : ℝ → Y → ℝ) (z : ℝ → MonopoleFloer.Field Y) (p : ℝ × Y) : PairSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons (c p.1 p.2) fun i => (z p.1).1 p.2 i / 2),
    toSpinor he hu h0 (z p.1).2 p.2)

/-- Every pair on the cylinder is a function and a path. -/
theorem bijective_toPath : Function.Bijective
    fun w : (ℝ → Y → ℝ) × (ℝ → MonopoleFloer.Field Y) => toPath he hu h0 w.1 w.2 := by
  refine ⟨fun w w' h => ?_, fun v => ?_⟩
  · have h1 (t : ℝ) (y : Y) := congrFun h (t, y)
    have h2 (t : ℝ) (y : Y) (i : Fin 4) := congrArg (fun q : PairSpace => q.fst i) (h1 t y)
    refine Prod.ext (funext fun t => funext fun y => h2 t y 0) (funext fun t => Prod.ext
      (funext fun y => funext fun i => ?_) ((bijective_toSpinor he hu h0).injective
        (funext fun y => congrArg WithLp.snd (h1 t y))))
    have h3 : (w.2 t).1 y i / 2 = (w'.2 t).1 y i / 2 := h2 t y i.succ
    linarith
  · choose Φ hΦ using fun t : ℝ => (bijective_toSpinor he hu h0).surjective fun y => (v (t, y)).snd
    refine ⟨(fun t y => (v (t, y)).fst 0, fun t => (fun y i => 2 * (v (t, y)).fst i.succ, Φ t)),
      funext fun p => WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_)
        (congrFun (hΦ p.1) p.2))⟩
    refine Fin.cases rfl (fun i => ?_) i
    exact mul_div_cancel_left₀ _ two_ne_zero

/-- A form on the cylinder is smooth if its components are. -/
theorem isSmooth_forms_cylinder {a : ℝ × Y → PiLp 2 fun _ : Fin 4 => ℝ} :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.IsSmooth a ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞ a := by
  have h (k : Bool) : (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder
      ℝ).forms.read k a = a := funext fun p => forms_turn_cylinder he hu h0 k p (a p)
  refine ⟨fun ha p => ?_, fun ha k => (h k).symm ▸ ha.contMDiffOn⟩
  obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).toMetricFrame.cylinder.exists_mem_source p
  exact h b ▸ (ha b).contMDiffAt
    (((sliceCover he hu h0).toMetricFrame.cylinder.isOpen_source b).mem_nhds hb)

/-- A path of spinors is smooth as a section over the cylinder if it is smooth as a function. -/
theorem isSmooth_cylinder_toSpinor {Φ : ℝ → Y → ℍ[ℝ]} :
    (sliceSpinors he hu h0).toMetricBundle.cylinder.IsSmooth
        (fun p => toSpinor he hu h0 (Φ p.1) p.2) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => Φ p.1 p.2 := by
  set F := (sliceSpinors he hu h0).toMetricBundle
  set s := toSpinor he hu h0 1
  have hs : F.IsSmooth s := (isSmooth_toSpinor he hu h0).2 contMDiff_const
  have h1 {b : Bool} {p : ℝ × Y} (hb : p.2 ∈ (sliceCover he hu h0).source b) :
      F.turn b p.2 (toSpinor he hu h0 (Φ p.1) p.2) = Φ p.1 p.2 * F.read b s p.2 := by
    obtain ⟨r, -, hr⟩ := exists_toSpinor_eq he hu h0 p.2
    obtain ⟨z, hz⟩ := exists_sliceSpinors_turn_eq he hu h0 hb
    refine (hz _).trans (Eq.trans ?_ (congrArg (Φ p.1 p.2 * ·) (hz (s p.2))).symm)
    have h : s p.2 = r := (hr 1).trans (one_mul _)
    rw [hr, h, phase_apply, phase_apply, mul_assoc]
  have h2 (b : Bool) (y : Y) : F.read b s y * star (F.read b s y) = 1 := by
    have h : ‖F.read b s y‖ = 1 := ((F.turn b y).norm_map _).trans
      ((norm_toSpinor he hu h0).trans norm_one)
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, h, mul_one,
      Quaternion.coe_one]
  have h3 : ContDiff ℝ ∞ fun q : ℍ[ℝ] × ℍ[ℝ] => q.1 * q.2 := contDiff_fst.mul contDiff_snd
  refine ⟨fun h p => ?_, fun h (b : Bool) => ?_⟩
  · obtain ⟨(b : Bool), hb⟩ := (sliceCover he hu h0).exists_mem_source p.2
    have hm := ((sliceCover he hu h0).toMetricFrame.cylinder.isOpen_source b).mem_nhds hb
    refine (h3.comp_contMDiffAt (((h b).contMDiffAt hm).prodMk_space
      (SeibergWitten.starQuaternionCLM.contMDiff.contMDiffAt.comp p
        (((hs b).contMDiffAt (((sliceCover he hu h0).isOpen_source b).mem_nhds hb)).comp p
          contMDiffAt_snd)))).congr_of_eventuallyEq ?_
    filter_upwards [hm] with q hq
    refine Eq.trans ?_ (congrArg (· * star (F.read b s q.2)) (h1 hq)).symm
    rw [mul_assoc, h2, mul_one]
  · refine (h3.contMDiff.comp_contMDiffOn (h.contMDiffOn.prodMk_space
      ((hs b).comp contMDiff_snd.contMDiffOn fun _ hp => hp))).congr fun p hp => h1 hp

/-- **Smooth pairs** on the cylinder are smooth paths. -/
theorem isSmooth_toPath {c : ℝ → Y → ℝ} {z : ℝ → MonopoleFloer.Field Y} :
    ((MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.prod
        (cylinderSpinors he hu h0).plus).IsSmooth (toPath he hu h0 c z) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (Fin 3 → ℝ) × ℍ[ℝ]) ∞
        fun p : ℝ × Y => (c p.1 p.2, (z p.1).1 p.2, (z p.1).2 p.2) := by
  have h1 : (cylinderSpinors he hu h0).plus.IsSmooth (fun p => (toPath he hu h0 c z p).snd) ↔ _ :=
    isSmooth_cylinder_toSpinor he hu h0 (Φ := fun t => (z t).2)
  rw [MetricBundle.isSmooth_prod, h1, isSmooth_forms_cylinder he hu h0]
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
  · have h2 : ContDiff ℝ ∞ fun q : (PiLp 2 fun _ : Fin 4 => ℝ) × ℍ[ℝ] =>
        (q.1 0, (fun i : Fin 3 => 2 * q.1 i.succ), q.2) := by fun_prop
    refine (h2.comp_contMDiff (h.1.prodMk_space h.2)).congr fun p => ?_
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    exact (mul_div_cancel₀ _ two_ne_zero).symm
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => (WithLp.toLp 2
        (Fin.cons q.1 fun i => q.2.1 i / 2) : PiLp 2 fun _ : Fin 4 => ℝ) := by
      refine (contDiff_piLp 2).2 fun i => Fin.cases contDiff_fst (fun i => ?_) i
      exact ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).div_const 2
    exact h2.comp_contMDiff h
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] => q.2.2 := by fun_prop
    exact h2.comp_contMDiff h

end FurtherProofs.MonopoleKnot
