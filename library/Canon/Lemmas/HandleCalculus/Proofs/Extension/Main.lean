/-
The induction on the number of handles.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Main.Transfer
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Punctured
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Step
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Straighten

/-!
# Induction on the handles

If every diffeomorphism of the boundary of the body without holes extends, the same holds for
every round configuration, and with holes non-separating spheres of the boundary are carried to
one another preserving orientations.

## Main results

* `HandleCalculus.IsRound.extends_of_zero`
-/

open Set Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

namespace IsRound

/-- The induction: with `m + 1` holes everything extends and spheres are transitive. -/
theorem extends_and_transitive
    (h0 : ∀ {c : Fin 0 → Plane} {r : ℝ} (h : IsRound c r)
      (φ : h.isDefining.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.isDefining.Carrier),
      Extends (SpunBody.incl h.isDefining) φ) :
    ∀ (m : ℕ) {c : Fin (m + 1) → Plane} {r : ℝ} (h : IsRound c r),
      (∀ φ, Extends (SpunBody.incl h.isDefining) φ) ∧
        ∃ o : Canon.ManifoldOrientation (𝓡 3) h.isDefining.Carrier, IsSphereTransitive o := by
  intro m
  induction m with
  | zero =>
    intro c r h
    obtain ⟨g, hg⟩ := exists_isCut 0
    obtain ⟨c₀, r₀, hc₀, -⟩ := exists_round_eq_height 0
    obtain ⟨A, hA⟩ := hg.exists_ambient hc₀
    obtain ⟨D, d, -, -, hd⟩ := SpunBody.exists_diffeomorph_of_ambient
      (h := hg.isDefining) (hg := hc₀.isDefining) A hA
    have : PreconnectedSpace (isDefining_step 0).Carrier :=
      (isRound_step 0).preconnectedSpace_carrier
    have := hc₀.preconnectedSpace_carrier
    have : PreconnectedSpace hg.isDefining.Carrier :=
      d.symm.surjective.denseRange.preconnectedSpace d.symm.continuous
    have : Nonempty hg.isDefining.Carrier := hc₀.nonempty_carrier.map d.symm
    obtain ⟨H, hH⟩ := hg.exists_handleStep
    have hstep := H.extends_of_punctured (SpunBody.isBoundaryMap_incl _)
      (SpunBody.isBoundaryMap_incl _) (SpunBody.boundaryOrientation (isDefining_step 0))
      (SpunBody.boundaryOrientation hg.isDefining)
      (extends_all_of_diffeomorph D d hd (h0 hc₀)) fun p => by
        obtain ⟨ι, hι, hιi, hιr⟩ := hc₀.exists_punctured (d p)
        refine ⟨d.symm ∘ ι, fun u => IsLocalDiffeomorphAt.comp _ _ (hι u)
          (d.symm.isLocalDiffeomorph _), d.symm.injective.comp hιi, ?_⟩
        rw [range_comp, hιr, image_compl_eq (f := d.symm) d.symm.bijective, image_singleton,
          d.symm_apply_apply]
    obtain ⟨B, hB⟩ := h.exists_ambient (isRound_step 0)
    obtain ⟨E, e, -, -, he⟩ := SpunBody.exists_diffeomorph_of_ambient
      (h := h.isDefining) (hg := isDefining_step 0) B hB
    exact ⟨extends_all_of_diffeomorph E e he hstep.1, hstep.2.exists_of_diffeomorph e⟩
  | succ m ih =>
    intro c r h
    obtain ⟨g, hg⟩ := exists_isCut (m + 1)
    obtain ⟨c₀, r₀, hc₀, -⟩ := exists_round_eq_height (m + 1)
    obtain ⟨A, hA⟩ := hg.exists_ambient hc₀
    obtain ⟨D, d, -, -, hd⟩ := SpunBody.exists_diffeomorph_of_ambient
      (h := hg.isDefining) (hg := hc₀.isDefining) A hA
    obtain ⟨hext, o, ho⟩ := ih hc₀
    obtain ⟨o', ho'⟩ := ho.exists_of_diffeomorph d
    have : PreconnectedSpace (isDefining_step (m + 1)).Carrier :=
      (isRound_step (m + 1)).preconnectedSpace_carrier
    have := hc₀.preconnectedSpace_carrier
    have : PreconnectedSpace hg.isDefining.Carrier :=
      d.symm.surjective.denseRange.preconnectedSpace d.symm.continuous
    have : Nonempty hg.isDefining.Carrier := hc₀.nonempty_carrier.map d.symm
    obtain ⟨H, hH⟩ := hg.exists_handleStep
    obtain ⟨Q, hQ, hQd, hQc⟩ := exists_mirror (m := m + 1) (Nat.le_add_left 1 m)
    rw [← hH] at hQd hQc
    have hstep := H.extends_of_transitive (SpunBody.isBoundaryMap_incl _)
      (SpunBody.isBoundaryMap_incl _) (SpunBody.boundaryOrientation (isDefining_step (m + 1)))
      o' (extends_all_of_diffeomorph D d hd hext) ho' hQ hQd hQc
    obtain ⟨B, hB⟩ := h.exists_ambient (isRound_step (m + 1))
    obtain ⟨E, e, -, -, he⟩ := SpunBody.exists_diffeomorph_of_ambient
      (h := h.isDefining) (hg := isDefining_step (m + 1)) B hB
    exact ⟨extends_all_of_diffeomorph E e he hstep.1, hstep.2.exists_of_diffeomorph e⟩

/-- If every diffeomorphism of the boundary extends for the body without holes, it does so for
every round configuration. -/
theorem extends_of_zero
    (h0 : ∀ {c : Fin 0 → Plane} {r : ℝ} (h : IsRound c r)
      (φ : h.isDefining.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.isDefining.Carrier),
      Extends (SpunBody.incl h.isDefining) φ)
    {k : ℕ} {c : Fin k → Plane} {r : ℝ} (h : IsRound c r)
    (φ : h.isDefining.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.isDefining.Carrier) :
    Extends (SpunBody.incl h.isDefining) φ := by
  cases k with
  | zero => exact h0 h φ
  | succ m => exact (extends_and_transitive h0 m h).1 φ

end IsRound

end HandleCalculus
