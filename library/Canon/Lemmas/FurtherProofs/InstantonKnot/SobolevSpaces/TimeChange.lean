/-
Signs of transports over the weighted Sobolev spaces after a change of time.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.TransportAppend
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.SobolevSpaces.SectionMaps

/-!
# Transports after a change of time

The sign of a trajectory in the instanton complex is that of a transport of borders which lie late
and early.  After a change of time only one of the two borders in each pair stays far away.

## Main result

* `FurtherProofs.InstantonKnot.Official.isTransportSign_switchTime_iff`: the change of time.
-/

open scoped Manifold ContDiff
open Set InstantonWeb InstantonFloer.Admissible
open FloerAnalysis.Orientation (transport_append)
open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {A : BifoldAtlas 3 I M (∅ : Set M)}
  {g : BifoldMetric A} {P : BifoldBundle A} {w : Set M} {ξ : UnitField g}
  {π : InstantonWeb.Perturbation A univ w} {L : SpinLift P (univ \ (∅ ∪ w))}
  {C : EReal → FrameOneForm A} {b c f h : Border (FramePairPath A) (FramePairPath A)} {s : ℤ}

theorem isTestBorder_shift (hb : IsTestBorder P b) (r : ℝ) :
    IsTestBorder P (b.transport (shift r) (shift (-r))) :=
  (isSectionChange_shift P r).isTestBorder hb

theorem isTestBorder_join (hb : IsTestBorder P b) (hc : IsTestBorder P c) :
    IsTestBorder P (b.append c) := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  obtain ⟨m', n', ψ', Q', N'⟩ := c
  refine ⟨Fin.addCases (fun j => ?_) fun j => ?_, Fin.addCases (fun i => ?_) fun i => ?_⟩
  · exact (congrArg (· ∈ testSections P) (Fin.append_left ψ ψ' j)).mpr (hb.1 j)
  · exact (congrArg (· ∈ testSections P) (Fin.append_right ψ ψ' j)).mpr (hc.1 j)
  · exact (congrArg (· ∈ testForms A) (funext fun u => Fin.append_left (Q u) (Q' u) i)).mpr (hb.2 i)
  · exact (congrArg (· ∈ testForms A) (funext fun u => Fin.append_right (Q u) (Q' u) i)).mpr
      (hc.2 i)

private theorem transport_shift (b : Border (FramePairPath A) (FramePairPath A)) (r r' : ℝ) :
    (b.transport (shift r) (shift (-r))).transport (shift r') (shift (-r')) =
      b.transport (shift (r' + r)) (shift (-(r' + r))) := by
  obtain ⟨m, n, ψ, Q, N⟩ := b
  have h (r r' : ℝ) (u : FramePairPath A) : shift r (shift r' u) = shift (r + r') u :=
    funext fun t => congrArg u (by ring)
  simp only [Border.transport, h, neg_add_rev]
  rfl

variable [CompactSpace M]

/-- Transports of two borders, one after the other, are moved in time. -/
private theorem isTransportSign_shift {D D' : ℝ → ℝ → FramePairPath A → FramePairPath A}
    (e : ℝ → ℝ) (hD : ∀ T r u, D' T r (shift (e T) u) = shift (e T) (D T r u))
    (hb : IsTestBorder P b) (hc : IsTestBorder P c) (hf : IsTestBorder P f)
    (hh : IsTestBorder P h) {a₁ a₂ b₁ b₂ : ℝ → ℝ} (h₁ : ∀ T, e T + a₁ T = b₁ T)
    (h₂ : ∀ T, e T + a₂ T = b₂ T)
    (hs : IsTransportSign P D
      (fun T => (b.transport (shift (a₁ T)) (shift (-a₁ T))).append
        (f.transport (shift (a₂ T)) (shift (-a₂ T))))
      (fun T => (c.transport (shift (a₂ T)) (shift (-a₂ T))).append
        (h.transport (shift (a₁ T)) (shift (-a₁ T)))) s) :
    IsTransportSign P D'
      (fun T => (b.transport (shift (b₁ T)) (shift (-b₁ T))).append
        (f.transport (shift (b₂ T)) (shift (-b₂ T))))
      (fun T => (c.transport (shift (b₂ T)) (shift (-b₂ T))).append
        (h.transport (shift (b₁ T)) (shift (-b₁ T)))) s := by
  have h0 {b f : Border (FramePairPath A) (FramePairPath A)} (hb : IsTestBorder P b)
      (hf : IsTestBorder P f) (r r' : ℝ) : IsTestBorder P
        ((b.transport (shift r) (shift (-r))).append (f.transport (shift r') (shift (-r')))) :=
    isTestBorder_join (isTestBorder_shift hb r) (isTestBorder_shift hf r')
  obtain rfl : (fun T => e T + a₁ T) = b₁ := funext h₁
  obtain rfl : (fun T => e T + a₂ T) = b₂ := funext h₂
  have h1 := isTransportSign_transport (fun T => isSectionChange_shift P (e T))
    (fun T r u _ => hD T r u) (fun T => h0 hb hf _ _) (fun T => h0 hc hh _ _) hs
  simp only [transport_append] at h1
  simp only [← transport_shift]
  exact h1

/-- **The transport which gives the sign of a trajectory**, after a change of time. -/
theorem isTransportSign_switchTime_iff (hb : IsTestBorder P b) (hc : IsTestBorder P c)
    (hf : IsTestBorder P f) (hh : IsTestBorder P h) :
    IsTransportSign P (fun T r => pathOperator ξ π L
          (fun t => C (InstantonFloer.Admissible.switchTime T r t : ℝ))
          fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
        (fun T => (b.transport (shift T) (shift (-T))).append (f.transport (shift (-T)) (shift T)))
        (fun T => (c.transport (shift (-T)) (shift T)).append (h.transport (shift T) (shift (-T))))
        s ↔
      IsTransportSign P (fun T x => switchedOperator ξ π L C ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal))
        (fun T => (b.transport (shift 0) (shift (-0))).append
          (f.transport (shift (-(2 * T))) (shift (2 * T))))
        (fun T => (c.transport (shift (-(2 * T))) (shift (2 * T))).append
          (h.transport (shift 0) (shift (-0)))) s := by
  have h0 (T r : ℝ) (u : FramePairPath A) : pathOperator ξ π L
      (fun t => C (InstantonFloer.Admissible.switchTime T r t : ℝ))
        (fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
          (shift T u) = shift T (switchedOperator ξ π L C ((2 * T * (1 - r) : ℝ) : EReal)
            ((2 * T * r : ℝ) : EReal) u) := by
    rw [switchedOperator_coe, pathOperator_shift]
    simp only [InstantonFloer.Admissible.switchTime]
    congr 4 <;> exact funext fun t => by ring_nf
  have h1 (T : ℝ) (u : FramePairPath A) : shift T (shift (-T) u) = u :=
    (shiftEquiv T).apply_symm_apply u
  have h2 (T : ℝ) (u : FramePairPath A) : shift (-T) (shift T u) = u :=
    (shiftEquiv T).symm_apply_apply u
  constructor <;> intro hs
  · have h3 := isTransportSign_shift (b := b) (c := c) (f := f) (h := h) (s := s)
      (D := fun T r => pathOperator ξ π L
          (fun t => C (InstantonFloer.Admissible.switchTime T r t : ℝ))
          fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (D' := fun T x => switchedOperator ξ π L C ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal)) (a₁ := fun T => T) (a₂ := fun T => -T) (b₁ := fun T => 0)
      (b₂ := fun T => -(2 * T)) (fun T => -T) (fun T r u => ?_) hb hc hf hh (fun T => by ring)
        (fun T => by ring) (by simpa only [neg_neg] using hs)
    · simpa only [neg_neg] using h3
    · have h4 := h0 T r (shift (-T) u)
      rw [h1] at h4
      exact ((congrArg (shift (-T)) h4).trans (h2 T _)).symm
  · have h3 := isTransportSign_shift (b := b) (c := c) (f := f) (h := h) (s := s)
      (D' := fun T r => pathOperator ξ π L
          (fun t => C (InstantonFloer.Admissible.switchTime T r t : ℝ))
          fun t => Real.smoothTransition (-InstantonFloer.Admissible.switchTime (-T) r t))
      (D := fun T x => switchedOperator ξ π L C ((2 * T * (1 - x) : ℝ) : EReal)
          ((2 * T * x : ℝ) : EReal)) (b₁ := fun T => T) (b₂ := fun T => -T) (a₁ := fun T => 0)
      (a₂ := fun T => -(2 * T)) (fun T => T) h0 hb hc hf hh (fun T => by ring)
        (fun T => by ring) (by simpa only [neg_neg] using hs)
    simpa only [neg_neg] using h3

end FurtherProofs.InstantonKnot.Official
