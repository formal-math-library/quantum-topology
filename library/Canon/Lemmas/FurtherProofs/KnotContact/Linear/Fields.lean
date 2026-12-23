/-
Vector fields of space with given values along a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotCone
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Frame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Vector fields along a knot extend to space

A smooth vector field along a knot is locally a function of a smooth extension of the parameter, so
it extends to a smooth vector field of space with compact support, which may be taken to be zero at
a point off the knot.

## Main results

* `KnotContact.exists_field`: the extension.
* `KnotContact.nonempty_linkField`: the fields of the global frame exist.
-/

open Set Metric
open scoped Manifold ContDiff

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- **Vector fields along a knot** extend to smooth vector fields of space with compact support that
are zero at a given point off the knot. -/
theorem exists_field (hp : ∀ s, K 0 s ≠ p) {f : ℝ → Space} (hf : ContDiff ℝ ∞ f)
    (hK : ∀ s t, K 0 s = K 0 t → f s = f t) :
    ∃ F : Space → Space, ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ (∀ s, F (K 0 s) = f s) ∧
      F p = 0 := by
  have hc : IsCompact (range (K 0)) :=
    (K.periodic 0).compact_of_continuous (by positivity) (K.contDiff 0).continuous
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball 0
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, Space) (n := ⊤)
    (t := fun q => {v : Space | (∀ s, K 0 s = q → v = f s) ∧ (q = p ∨ q ∉ ball 0 R → v = 0)})
    (fun q v hv w hw a b _ _ hab => ⟨fun s hs => by
      rw [hv.1 s hs, hw.1 s hs, ← add_smul, hab, one_smul], fun h => by
      rw [hv.2 h, hw.2 h, smul_zero, smul_zero, add_zero]⟩) fun q => by
    by_cases hq : q ∈ range (K 0)
    · obtain ⟨s₀, rfl⟩ := hq
      obtain ⟨σ, U, hU, hsU, hσ, -, -, hσK⟩ := Compactness.exists_smooth_parameter K s₀
      exact ⟨U ∩ ({p}ᶜ ∩ ball 0 R), (hU.inter (isOpen_compl_singleton.inter isOpen_ball)).mem_nhds
        ⟨hsU, hp s₀, hR ⟨s₀, rfl⟩⟩, f ∘ σ,
        (hf.comp_contDiffOn (hσ.mono inter_subset_left)).contMDiffOn,
        fun q hq => ⟨fun s hs => hK _ _ ((hσK q hq.1 ⟨s, hs⟩).trans hs.symm),
          fun h => (h.elim hq.2.1 fun h => h hq.2.2).elim⟩⟩
    · exact ⟨(range (K 0))ᶜ, hc.isClosed.isOpen_compl.mem_nhds hq, 0, contMDiffOn_const,
        fun q hq => ⟨fun s hs => (hq ⟨s, hs⟩).elim, fun _ => rfl⟩⟩
  exact ⟨F, F.contMDiff.contDiff, .intro (isCompact_closedBall 0 R) fun q hq =>
    (hF q).2 (.inr fun h => hq (ball_subset_closedBall h)), fun s => (hF _).1 s rfl,
    (hF p).2 (.inl rfl)⟩

/-- The unit tangent vector and the acceleration of a knot extend to space, the first one by zero at
a given point. -/
theorem nonempty_linkField (hp : ∀ s, K 0 s ≠ p) : Nonempty (LinkField K p) := by
  have h₁ : ContDiff ℝ ∞ (deriv (K 0)) := (contDiff_infty_iff_deriv.1 (K.contDiff 0)).2
  have hn : ContDiff ℝ ∞ fun s => ‖deriv (K 0) s‖ := h₁.norm ℝ (K.deriv_ne_zero 0)
  have h₀ : ∀ s, ‖deriv (K 0) s‖ ≠ 0 := fun s => norm_ne_zero_iff.2 (K.deriv_ne_zero 0 s)
  have hd {s t : ℝ} (h : K 0 s = K 0 t) :
      deriv (K 0) s = deriv (K 0) t ∧ deriv (deriv (K 0)) s = deriv (deriv (K 0)) t := by
    have hs := deriv_parameter K s
    rw [h] at hs
    exact ⟨hs.1.symm.trans (deriv_parameter K t).1, hs.2.symm.trans (deriv_parameter K t).2⟩
  obtain ⟨V, hV, hV', hVK, hVp⟩ := exists_field hp ((hn.inv h₀).smul h₁) fun s t h => by
    simp [(hd h).1]
  obtain ⟨W, hW, hW', hWK, -⟩ := exists_field hp
    (((hn.pow 2).inv fun s => pow_ne_zero 2 (h₀ s)).smul (contDiff_infty_iff_deriv.1 h₁).2)
    fun s t h => by simp [hd h]
  exact ⟨⟨V, W, hV, hW, hV', hW', hVK, hWK, hVp⟩⟩

end KnotContact

end
