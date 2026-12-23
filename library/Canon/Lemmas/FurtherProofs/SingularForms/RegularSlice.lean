/-
Admissible data of a link with an arc are regular over the orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines
import Canon.Lemmas.FurtherProofs.SingularForms.RegularPath

/-!
# Regular data over the orbifold of a link

The three-sphere with cone angle `π` along a link is an orbifold with a bundle.  The critical
connections of the perturbed Chern-Simons function over it are the critical points of the perturbed
functional of singular connections, and its trajectories are those of that functional.  So they are
non-degenerate and regular if these are.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isRegular`: the critical connections.
* `FurtherProofs.Orbifold.IsSphere.isOntoAlong`: the trajectories.
-/

open scoped Manifold Quaternion NNReal
open SingularInstanton Set

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
  [CompactSpace (Cover I X)] [MeasurableSpace X] [BorelSpace X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G : Gram} {A₀ : Form} {R : Gram} {r : X → ℍ[ℝ]}
  {f : Form → ℝ} {S : SliceTerm F}

/-- **Critical connections** over the orbifold are critical points. -/
theorem add_ofForm_mem_criticalSet (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : S.IsCritical a) :
    A₀ + ofForm V R r a ∈ criticalSet V G A₀ f := by
  have h1 := h.add_ofForm_mem ha.1
  refine ⟨h1, (h.isCritical_toForm_iff hS h1).1 ?_⟩
  rwa [add_sub_cancel_left, h.toForm_ofForm ha.1]

variable [CompactSpace X]

/-- **Non-degenerate critical points** are so over the orbifold. -/
theorem isRegular (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hf : ∀ β ∈ criticalSet V G A₀ f, HasInjectiveHessian V G A₀ f β) : S.IsRegular := by
  intro a ha
  have h1 := h.add_ofForm_mem_criticalSet hS ha
  have h2 {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (e : b = a) (hb : F.IsConnection b)
      (hi : ∀ u, S.hessian hb u = 0 → u = 0) : ∀ u, S.hessian ha.1 u = 0 → u = 0 := by
    subst e
    exact hi
  have h3 : toForm V R r F (A₀ + ofForm V R r a - A₀) = a := by
    rw [add_sub_cancel_left, h.toForm_ofForm ha.1]
  exact h2 h3 (h3.symm ▸ ha.1) ((h.hasInjectiveHessian_iff hS h1.1 _).1 (hf _ h1))

/-- **Regular trajectories** are so over the orbifold. -/
theorem isOntoAlong (h : IsSphere V G A₀ R F r) (hS : IsTermOf V R r G A₀ f S)
    (hf : ∀ α ∈ criticalSet V G A₀ f, ∀ β ∈ criticalSet V G A₀ f, ∀ A,
      IsFlowLine V G A₀ f α β A → IsRegularPath V G A₀ f A)
    {a : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : S.IsFlowLine univ a)
    {α β : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (hα : S.IsCritical α) (hβ : S.IsCritical β)
    (hl : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, p.1 ≤ 0 →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - α p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|)))
    (hr : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ p : ℝ × X, 0 ≤ p.1 →
      F.forms.cylinder.orderSize m (fun p => a p.1 p.2 - β p.2) p ≤
        C * ENNReal.ofReal (Real.exp (-δ * |p.1|))) : S.IsOntoAlong ha.isConnectionPath := by
  have hc := ha.isConnectionPath
  have h1 := hf _ (h.add_ofForm_mem_criticalSet hS hα) _ (h.add_ofForm_mem_criticalSet hS hβ) _
    (h.isFlowLine_ofForm hS ha hα.1 hβ.1 hl hr)
  have h2 {b : ℝ → X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (e : b = a) (hb : F.IsConnectionPath b)
      (hi : S.IsOntoAlong hb) : S.IsOntoAlong hc := by
    subst e
    exact hi
  have h3 : (fun t => toForm V R r F (A₀ + ofForm V R r (a t) - A₀)) = a := funext fun t => by
    rw [add_sub_cancel_left, h.toForm_ofForm (hc.isConnection t)]
  exact h2 h3 (h3.symm ▸ hc) ((h.isRegularPath_iff hS
    (fun t => h.add_ofForm_mem (hc.isConnection t)) _).1 h1)

end FurtherProofs.Orbifold.IsSphere
