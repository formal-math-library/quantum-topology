/-
Functions of the holonomies of a path of connections in the time and the point of the disc.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.LoopVariation
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.CylinderTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Velocity

/-!
# Functions of holonomies along paths of connections

A cylinder function over a trivial part of an orbifold is the mean over the disc of a function of
the holonomies round the loops through a point.  Along a path of connections this function is
continuous in the time and the point, and its derivative in the time is the integrand of the
derivative of the cylinder function in the direction of the velocity of the path.

## Main definition

* `FurtherProofs.Orbifold.loopValue`: the function of the holonomies.

## Main results

* `FurtherProofs.Orbifold.contDiff_holonomy_path`: the holonomies are smooth in both.
* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.hasDerivAt_loopValue`: continuity and
  derivative.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form holonomy)
open FarTopology.InstantonClosed
open FurtherProofs.InstantonKnot (Plane pathVelocity)

noncomputable section

namespace FurtherProofs.Orbifold

section Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {A : ℝ → Form M} (hA : IsSmoothPath A) (hA' : ∀ t, InstantonFloer.Closed.IsConnection (A t))
include hA hA'

/-- The holonomies of a path of connections round a family of loops are smooth in the time and the
loop. -/
theorem contDiff_holonomy_path {q : ℝ × Plane → M}
    (hq : ContMDiff 𝓘(ℝ, ℝ × Plane) (𝓡 3) ∞ q) :
    ContDiff ℝ ∞ fun p : ℝ × Plane => holonomy e (A p.1) fun τ => q (τ, p.2) := by
  set G : ℝ × ℝ × Plane → ℍ[ℝ] := fun p =>
    InstantonFloer.Closed.loopPullback e q (A p.2.1) (p.1, p.2.2)
  have hG : ContDiff ℝ ∞ G := ContDiff.sum fun c _ =>
    ((InstantonFloer.Closed.contDiff_loopSpeed e hq c).comp
      (f := fun p : ℝ × ℝ × Plane => (p.1, p.2.2)) (by fun_prop)).smul
      (contMDiff_iff_contDiff.1 ((hA c).comp
        ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
          (hq.comp (ContDiff.contMDiff (f := fun p : ℝ × ℝ × Plane => (p.1, p.2.2))
            (by fun_prop))))))
  have hre (p : ℝ × ℝ × Plane) : (G p).re = 0 :=
    InstantonFloer.Closed.re_loopPullback e (hA' p.2.1) _
  refine (show (fun p : ℝ × Plane => holonomy e (A p.1) fun τ => q (τ, p.2)) =
    fun p => LinearTransport.transport 0 G (2 * Real.pi, p) from funext fun p => ?_) ▸
      (LinearTransport.contDiff_transport 0 hG).comp (by fun_prop)
  rw [InstantonFloer.Closed.holonomy_eq_transport e hq (hA' p.1) 0]
  have h1 := InstantonFloer.Closed.contDiff_loopPullback e hq (hA' p.1)
  have h2 := LinearTransport.eq_transport_mul 0 h1
    (InstantonFloer.Closed.re_loopPullback e (hA' p.1)) p.2 convex_univ (mem_univ 0)
    (u := fun r => LinearTransport.transport 0 G (r, p))
    (fun r _ => (LinearTransport.hasDerivAt_transport 0 hG r p).hasDerivWithinAt)
    (mem_univ (2 * Real.pi))
  rw [LinearTransport.transport_zero 0 hG hre p, mul_one] at h2
  exact h2.symm

/-- The derivative of a function of the holonomies along a path of connections. -/
theorem hasDerivAt_comp_holonomy (D : CylinderData M) (y : Plane) (t : ℝ) :
    HasDerivAt (fun t => D.h fun j => holonomy e (A t) fun τ => D.q j τ y)
      (discVariation e (A t) (formVelocity A t) D y) t := by
  set ψ : ℝ → ℝ := fun τ => 2 * Real.pi * τ
  have hψ : ContDiff ℝ ∞ ψ := by fun_prop
  have hc (j : Fin D.l) : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun τ => D.q j τ y :=
    (D.contMDiff_q j).comp (contDiff_id.prodMk contDiff_const).contMDiff
  have h1 (s : ℝ) (j : Fin D.l) : curveTransport e (A s) ((fun τ => D.q j τ y) ∘ ψ) 1 =
      curveTransport e (A s) (fun τ => D.q j τ y) (2 * Real.pi) := by
    rw [curveTransport_comp e (hc j) (hA' s) hψ]
    simp [ψ, curveTransport_zero e (hc j) (hA' s)]
  have h2 (j : Fin D.l) :
      curveVariation e (A t) (formVelocity A t) ((fun τ => D.q j τ y) ∘ ψ) 1 =
        curveVariation e (A t) (formVelocity A t) (fun τ => D.q j τ y) (2 * Real.pi) := by
    rw [curveVariation_comp e (hc j) (hA' t) (isConnection_formVelocity hA hA' t) hψ]
    simp [ψ, curveTransport_zero e (hc j) (hA' t), curveVariation_zero]
  have h3 := FurtherProofs.InstantonKnot.hasDerivAt_loop_time e
    (fun j => (hc j).comp hψ.contMDiff) D.contDiff_h hA hA' t
  simp only [loopVariation, h1, h2] at h3
  refine h3.congr_of_eventuallyEq (.of_forall fun s => congrArg D.h (funext fun j => ?_))
  exact InstantonFloer.Closed.holonomy_eq_of_isTransport e (fun i => (hA' s i).1.continuous)
    ((hc j).of_le (by simp)) ⟨curveTransport_zero e (hc j) (hA' s), fun τ _ =>
      (hasDerivAt_curveTransport e (hc j) (hA' s) τ).hasDerivWithinAt⟩

end Manifold

open OrbifoldSpace RegularPart

variable {X : Type*} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {F : QuaternionBundle T} {A₀ : Form U}

variable (e A₀) in
/-- The function of the holonomies of `A₀ + a` around the loops through `y`. -/
def loopValue (D : CylinderData U) (a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : Plane) : ℝ :=
  D.h fun j => holonomy e (A₀ + onPart U a) fun τ => D.q j τ y

/-- **Along a path of connections** the function of the holonomies is continuous in the time and the
point, with the integrand of the derivative of the cylinder function as derivative in the time. -/
theorem QuaternionBundle.IsPart.hasDerivAt_loopValue (h : F.IsPart e A₀) (D : CylinderData U)
    {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : F.IsConnectionPath a) :
    Continuous (fun p : ℝ × Plane => loopValue e A₀ D (a p.1) p.2) ∧
      ∀ t y, HasDerivAt (fun t => loopValue e A₀ D (a t) y)
        (discVariation e (A₀ + onPart U (a t)) (onPart U (pathVelocity a t)) D y) t := by
  have h1 : IsSmoothPath fun t => A₀ + onPart U (a t) := fun i =>
    ((h.isConnection i).1.comp contMDiff_snd).add (h.isSmoothPath_onPart ha i)
  have h2 (t : ℝ) := h.isConnection.add (h.isConnection_onPart (ha.isConnection t))
  have h3 (t : ℝ) : formVelocity (fun t => A₀ + onPart U (a t)) t = onPart U (pathVelocity a t) :=
    funext fun i => funext fun x => (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℍ[ℝ])
      i).hasFDerivAt.comp_hasDerivAt t (MetricBundle.hasDerivAt_cylinder
        (ha.isSmooth.isDiffAt (t, x.1.1))).differentiableAt.hasDerivAt).const_add (A₀ i x)).deriv
  refine ⟨?_, fun t y => ?_⟩
  · have h4 := continuous_pi fun j => (contDiff_holonomy_path e h1 h2 (D.contMDiff_q j)).continuous
    exact D.contDiff_h.continuous.comp h4
  · rw [← h3]
    exact hasDerivAt_comp_holonomy e h1 h2 D y t

end FurtherProofs.Orbifold
