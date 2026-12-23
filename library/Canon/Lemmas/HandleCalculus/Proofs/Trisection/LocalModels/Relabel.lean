/-
Relabelled stabilisations.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.LocalModels.Block

/-!
# Relabelling stabilisations

A cyclic relabelling of the three pieces carries stabilisations to stabilisations.

## Main results

* `HandleCalculus.IsStabilisation.succ`: this fact.
-/

noncomputable section

open Set Function Metric Topology HandleCalculus.Trisect
open scoped Manifold ContDiff

namespace HandleCalculus

theorem thirdTurn_eq_sectorTurn : ⇑thirdTurn = ⇑sectorTurn := funext fun x => by
  rw [thirdTurn_apply, sectorTurn_apply]
  ring_nf

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
  {o : Manifold.Orientation (𝓡 4) M} {T T' : Fin 3 → Set M}

/-- The cyclic relabelling of a stabilisation is a stabilisation. -/
theorem IsStabilisation.succ (h : IsStabilisation o T T') :
    IsStabilisation o (fun c => T (c + 1)) fun c => T' (c + 1) := by
  obtain ⟨i, T₀, φ, ψ, j, j₀, h0, hd⟩ := isStabilisation_iff.1 h
  have hk : (fun c => (Pi.single i 1 : Fin 3 → ℕ) (c + 1)) = Pi.single (i - 1) 1 := by
    funext c
    fin_cases i <;> fin_cases c <;> rfl
  have h0' : thirdTurn 0 = (0 : EuclideanSpace ℝ (Fin 4)) := map_zero _
  have hne : ∀ x, thirdTurn x = 0 ↔ x = 0 := fun x => map_eq_zero_iff _ thirdTurn.injective
  refine isStabilisation_iff.2 ⟨i - 1, fun c => T₀ (c + 1), φ ∘ thirdTurn, ψ ∘ thirdTurn, j, j₀,
    hk ▸ h0.succ, ?_⟩
  refine ⟨hd.left.succ, hd.right.succ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx => ?_,
    fun c => ?_⟩
  · obtain ⟨oE, h1, h2⟩ := hd.exists_orientation
    set oE' := _root_.Orientation.map _ thirdTurn.toLinearEquiv.symm oE
    have hL := Manifold.Orientation.preserves_ofModel_continuousLinearEquiv thirdTurn oE'
    rw [show _root_.Orientation.map _ thirdTurn.toLinearEquiv oE' = oE by
      simp only [oE', ← _root_.Orientation.map_symm]
      exact Equiv.apply_symm_apply _ _] at hL
    exact ⟨oE', h1.comp hL (hd.left.2.1.contMDiff.mdifferentiable (by simp))
      thirdTurn.differentiable.mdifferentiable,
      Manifold.Orientation.Preserves.comp h2 hL (hd.right.2.1.contMDiff.mdifferentiable (by simp))
      thirdTurn.differentiable.mdifferentiable⟩
  all_goals try simp only [comp_apply, h0']
  · exact hd.smooth
  · exact hd.injOn
  · exact hd.smooth₀
  · exact hd.injOn₀
  · exact hd.preserves
  · exact hd.preserves₀
  · exact hd.cover
  · rw [hd.overlap, show (fun a => φ (thirdTurn a)) = φ ∘ thirdTurn from rfl,
      image_comp φ thirdTurn]
    congr 2
    ext x
    exact ⟨fun hx => ⟨thirdTurn.symm x,
      fun e => hx ((thirdTurn.apply_symm_apply x).symm.trans ((hne _).2 e)),
      thirdTurn.apply_symm_apply x⟩, fun ⟨y, hy, e⟩ hx => hy ((hne y).1 (e.trans hx))⟩
  · rw [thirdTurn_eq_sectorTurn]
    rw [show sectorTurn (inv₄ x) = inv₄ (sectorTurn x) by
      rw [inv₄_eq_smul, inv₄_eq_smul, LinearIsometryEquiv.norm_map, map_smul]]
    exact hd.glue _ fun e => hx (sectorTurn.injective (e.trans (map_zero _).symm))
  · exact hd.pieces (c + 1)

end HandleCalculus

end
