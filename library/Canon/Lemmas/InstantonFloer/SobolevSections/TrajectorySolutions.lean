/-
Trajectories of the perturbed Chern-Simons functional are solutions of class `L²_k`.
-/
import Canon.Lemmas.InstantonFloer.SobolevSections.CylinderForms
import Canon.Lemmas.InstantonFloer.SobolevSections.JoiningConnection
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.GainingPaths
import Canon.Lemmas.FurtherProofs.SingularCobordism.DecayingSolutions
import Canon.Lemmas.FurtherProofs.SingularForms.LineTerm
import Canon.Lemmas.FurtherProofs.SingularSigns.PathTerms

/-!
# Trajectories as solutions of class `L²_k`

A trajectory of the perturbed Chern-Simons functional between non-degenerate critical points is a
smooth solution of the equation of anti-self-duality over the cylinder.  It tends exponentially to
its limits, so its difference from the connection which joins them is of class `L²_k` for every `k`.

## Main result

* `FurtherProofs.Orbifold.IsSphere.mem_cylinderSolutions`: **the trajectories.**
-/

open scoped Manifold Quaternion
open SingularInstanton Set
open FurtherProofs.InstantonKnot (pathForm readPath_productGram)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

variable {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)] {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ α β : Form} {r : N.Slice → ℍ[ℝ]} {f : Form → ℝ} {A : ℝ → Form} {k : ℕ}

/-- **Trajectories** are solutions of class `L²_k` over the cylinder. -/
theorem mem_cylinderSolutions (h : IsSphere V G A₀ R N.bundle r)
    (hf : IsTermOf V R r G A₀ f N.term) (hα : α ∈ criticalSet V G A₀ f)
    (hβ : β ∈ criticalSet V G A₀ f) (hA : IsFlowLine V G A₀ f α β A) (hk : 3 ≤ k) :
    (fun t => (0, A t)) ∈ cylinderSolutions V G A₀ f α β k := by
  have h0 := Supplements.isCobordism_cylinder h
  obtain ⟨b, hb, hbα, hbβ, hbr⟩ := h.exists_isConnectionPath_joining hα.1 hβ.1
  have hT := h.isTrajectory_toForm hf hα.1 hβ.1 hA
  let X : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hα.1).2 hα.2⟩
  let Y : {B // N.term.IsCritical B} := ⟨_, (h.isCritical_toForm_iff hf hβ.1).2 hβ.2⟩
  obtain ⟨hbc, L, hL⟩ := SliceDatum.pathForm_mem_constant (X := X) (Y := Y) hb hbα hbβ
  have hs := hT.isFlowLine
  refine h0.mem_sobolevSolutions N.cylinder (h.isPathTermOf_line hf) hbc hbr
    ⟨L, fun k y s t hs ht => (hL k s y hs).trans (hL k t y ht).symm⟩
    (a := pathForm fun t => toForm V R r N.bundle (A t - A₀))
    ⟨hs.isConnectionPath.isConnection_pathForm, fun i p => ?_⟩ (fun p hp => ?_)
    (SliceDatum.pathForm_sub_mem_decayingForms (X := X) (Y := Y) hT hb hbα hbβ)
    (fun w hw hc => h.mem_cylinderForms_iff.2 ⟨w, hw, hc, rfl⟩) (fun u hu => ?_) hk
  · rw [SliceTerm.line_toFun]
    exact hs.selfDualCurvature_add_eq_zero (mem_univ p.1) p.2 i
  · have h1 : ((fun t => (0, A t)) - (fun _ => (0, A₀)) : PairPath) p.1 = (0, A p.1 - A₀) :=
      Prod.ext (sub_zero _) rfl
    rw [readPath_productGram, h1]
    exact PiLp.ext (Fin.cases rfl fun i => congrArg (fun v => v i)
      (toForm_apply (F := N.bundle) (r := r) (A p.1 - A₀) hp))
  · obtain ⟨w, hw, hc, rfl⟩ := h.mem_cylinderForms_iff.1 hu
    exact ⟨w, hw, hc, fun x hx => (h0.readPath_ofPath hx).symm⟩

end FurtherProofs.Orbifold.IsSphere
