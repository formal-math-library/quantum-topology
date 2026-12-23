/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Clasper.TubeSurgery
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.LinkSupport

/-!
# The longitudes of the link of a surgery presentation

A surgery glues discs to the longitudes of the link, so the map of the manifold makes the longitudes
trivial in the target.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.exists_disc`: the longitudes bound in the target.
-/

open Set DefectTQFT FieldTheoryResults.SurgeryHQFT

universe v'

namespace FurtherTheory.GraphHQFT.SurgeryPresentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : GGraph X x} (Q : SurgeryPresentation P)

/-- Points of the graph are images of points off the link. -/
theorem support_subset : P.graph.support ⊆
    range fun y : Q.link.toSphere.complement => Q.surgery y := by
  have H (e : P.graph.Stratum) {q : ℝ × ℝ × ℝ} (hq : q ∈ box) : P.graph.thick e q ∈
      range fun y : Q.link.toSphere.complement => Q.surgery y :=
    ⟨⟨_, Q.surgery_mem.1 e q hq⟩, (Q.thick_eq e q hq).symm⟩
  rintro w (h | h) <;> simp only [mem_iUnion, mem_image] at h
  · obtain ⟨c, q, hq, rfl⟩ := h
    exact H (.inr c) ⟨hq.1, hq.2.1, by rw [hq.2.2]; norm_num⟩
  · obtain ⟨r, q, hq, rfl⟩ := h
    exact H (.inl r) ⟨by rw [hq.1]; norm_num, hq.2.1, by rw [hq.2.2]; norm_num⟩

/-- **The longitudes of the link are trivial in the target.** -/
theorem exists_disc (c : Fin Q.components) : ∃ r : ℝ, 0 < r ∧
    ∃ F : C(Metric.closedBall (0 : ℂ) r, X), ∀ θ : ℝ, ∃ h h',
      F ⟨r * Complex.exp (θ * Complex.I), h⟩ = Q.viewed ⟨Q.surgery (Q.tube c (θ, r)), h'⟩ := by
  obtain ⟨hT2, -, h, r, s, hg, -, -, hh, -, hcov, hdet, hglue, -, hcore⟩ := Q.isSurgeryMap
  have hr : r c = -1 := by
    have := hdet c
    simp at this
    omega
  have hopen : IsOpen ((fun w => h c (0, w)) ⁻¹' P.graph.supportᶜ) :=
    P.graph.isClosed_support.isOpen_compl.preimage ((hh c).continuous.comp (by fun_prop))
  have h0 : (0 : ℂ) ∈ (fun w => h c (0, w)) ⁻¹' P.graph.supportᶜ :=
    fun hm => hcore c 0 (Q.support_subset hm)
  obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds h0)
  refine ⟨ρ, hρ, Q.viewed.comp ⟨fun w => ⟨h c (0, w), hsub w.2⟩, ?_⟩, fun θ => ?_⟩
  · exact ((hh c).continuous.comp (by fun_prop)).subtype_mk _
  have hg' : Q.surgery (Q.tube c (θ, ρ)) = h c (0, ρ * Complex.exp (θ * Complex.I)) := by
    have := hglue c ⟨_, Q.tube.mem_complement c θ (Complex.ofReal_ne_zero.2 hρ.ne')⟩ 0
      (Real.log ρ) θ (by
        simp [← Complex.ofReal_exp, Real.exp_log hρ])
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hρ] at this
    exact this
  have hm : (ρ : ℂ) * Complex.exp (θ * Complex.I) ∈ Metric.closedBall (0 : ℂ) ρ := by
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hρ]
  exact ⟨hm, hg' ▸ hsub hm, congrArg Q.viewed (Subtype.ext hg'.symm)⟩

end FurtherTheory.GraphHQFT.SurgeryPresentation
