/-
Stated arcs around the vertex of the monogon.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.CornerArc
import Canon.Lemmas.Skein.DiagramClass.ReturnArch
import Canon.Lemmas.Skein.MonogonEndChart

/-!
# Arcs around the vertex of the monogon

The half-plane is a monogon with its vertex at infinity.  The standard curve goes around this vertex
and is covered by stated arcs with any two states.

## Main statements

* `FurtherTheorems.SLnQuantumTrace.isArcs_returnArch`: the standard curve is an arc.
* `FurtherTheorems.SLnQuantumTrace.exists_isSimpleArc_monogon`: the stated arcs over it.
-/

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnQuantumTrace

variable {n : ℕ}

/-- The standard curve is an arc of the half-plane. -/
theorem isArcs_returnArch : RiseArcs.IsArcs (𝓡∂ 2) fun _ : Fin 1 => arch fun t => 2 * t - 1 :=
  have h : 1 / 2 < |(0 : ℝ) - 1| := by norm_num
  { contMDiffOn := fun _ => VerticalArcTangle.contMDiffOn_curve (isTangleParam_returnArch h)
    velocity_ne_zero := fun _ _ ht =>
      VerticalArcTangle.mfderivWithin_curve_ne_zero (isTangleParam_returnArch h) ht
    injOn := fun _ _ _ _ _ e => injective_arch_returnCoord e
    mem_boundary_iff := fun _ _ ht =>
      VerticalArcTangle.curve_mem_boundary_iff (isTangleParam_returnArch h) ht }

/-- The chart at the vertex of the monogon exchanges the two ends of the standard curve. -/
theorem chart_halfPlanePt {s : ℝ} (hs : s ^ 2 = 1) :
    MonogonEnd.chart (halfPlanePt 0 s) = halfPlanePt 0 (-s) := by
  have hG : MonogonEnd.gauge (halfPlanePt 0 s).1 = 1 := by
    simp [MonogonEnd.gauge, halfPlanePt_val_zero, halfPlanePt_val_one, ← sq, hs]
  refine PuncturedHalfPlane.ext_val ?_ ?_
  · rw [MonogonEnd.chart_val_zero, hG]
    simp [halfPlanePt_val_zero]
  · rw [MonogonEnd.chart_val_one, hG]
    simp [halfPlanePt_val_one]

/-- Around the vertex of the monogon there is a stated arc with any two states. -/
theorem exists_isSimpleArc_monogon (i j : Fin n) :
    ∃ W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n,
      Prod.fst '' W.carrier = MonogonEnd.chart '' cornerCurve ∧
        W.IsSimpleArc {MonogonEnd.chart (halfPlanePt 0 (-1))}
          {MonogonEnd.chart (halfPlanePt 0 1)} i j := by
  have hs : RiseArcs.IsSeparated (𝓡∂ 2)
      (fun (_ : Fin 1) t => arch (fun t => 2 * t - 1) (1 - t)) (fun _ t => t) fun _ _ => False :=
    ⟨fun _ => by fun_prop, fun j j' h => absurd (Subsingleton.elim j j') h, fun _ _ h => h.elim,
      fun p q hpq _ e => hpq (Prod.ext (Subsingleton.elim _ _) (by
        revert e
        cases p.2 <;> cases q.2 <;> simp [endTime]))⟩
  refine ⟨RiseArcs.riseWeb (isArcs_reverse isArcs_returnArch) hs fun _ b => bif b then j else i,
    ?_, RiseArcs.isSimpleArc_riseWeb _ hs _ ?_ ?_⟩
  · rw [MonogonEnd.image_cornerCurve]
    refine Eq.trans ?_ image_arch
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, -⟩ | ⟨k, t, ht, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq rfl).1 hp
      exacts [i.elim0, ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, (FramedWeb.mem_carrier_iff_of_frames_eq rfl).2
        (Or.inr ⟨0, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩),
        congrArg (arch fun t => 2 * t - 1) (sub_sub_cancel 1 t)⟩
  · rw [sub_zero, arch_one_eq_halfPlanePt, chart_halfPlanePt (by norm_num), neg_neg,
      mem_singleton_iff]
  · rw [sub_self, arch_zero_eq_halfPlanePt, chart_halfPlanePt (by norm_num), mem_singleton_iff]

end FurtherTheorems.SLnQuantumTrace
