/-
Maps of pieces to the circle on all their copies in a side.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.MappedCopy

/-!
# Maps next to a side

Maps of pieces to the circle, such as sheets, give one map to the circle next to a side with copies
of these pieces: on each copy it is the map of the piece.

## Main definition and result

* `FurtherProofs.PropertyP.HasMapsOf`
* `FurtherProofs.PropertyP.HasCopiesOf.exists_map`
-/

noncomputable section

open Set Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}
  {E : N → ℂ} {A : Set (Σ P : PlacedPiece, P.space → ℂ)}

/-- Every component of the side `0 ≤ h` is a copy of a piece with a map in the class `A`, and the
map `χ` is this one there. -/
def HasMapsOf (A : Set (Σ P : PlacedPiece, P.space → ℂ)) (h : N → ℝ) (E χ : N → ℂ) : Prop :=
  ∀ y, 0 ≤ h y → ∃ p ∈ A, ∃ (W : TopologicalSpace.Opens p.1.space) (j : W → N) (a : ℝ),
    IsMappedCopy p.1.piece W j a h E ∧ y ∈ range j ∧
      ∀ x : W, (x : p.1.space) ∈ p.1.piece.side → χ (j x) = p.2 x

/-- **Maps next to the side.** -/
theorem HasCopiesOf.exists_map [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]
    (hc : HasCopiesOf (Sigma.fst '' A) h E) (T : TurnsOutside h E)
    (hA : ∀ p ∈ A, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ p.2 ∧ ∀ x ∈ p.1.piece.side, ‖p.2 x‖ = 1) :
    ∃ (U : Set N) (χ : N → ℂ), IsOpen U ∧ {x | 0 ≤ h x} ⊆ U ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ U ∧
      (∀ x ∈ U, ‖χ x‖ = 1) ∧ HasMapsOf A h E χ := by
  obtain ⟨f, hf, -, hfQ⟩ := exists_contMDiff_of_components (I := 𝓡 3) (F := ℂ)
    T.isCompactSide.isCompact.isClosed univ_mem (Q := fun C f => ∃ p ∈ A,
      ∃ (W : TopologicalSpace.Opens p.1.space) (j : W → N) (a : ℝ),
        IsMappedCopy p.1.piece W j a h E ∧ C = {y | 0 ≤ h y} ∩ range j ∧
          ∀ x : W, (x : p.1.space) ∈ p.1.piece.side → f (j x) = p.2 x)
    (fun y hy => by
      obtain ⟨P, -, W, j, a, H, hj⟩ := hc y hy
      rw [H.connectedComponentIn_eq hy hj]
      exact inter_mem_nhdsWithin _ (H.isOpen_range.mem_nhds hj))
    (by
      rintro _ f g hfg ⟨p, hp, W, j, a, H, rfl, hf⟩
      exact ⟨p, hp, W, j, a, H, rfl, fun x hx =>
        (hfg ⟨(H.nonneg_iff x).2 hx, mem_range_self x⟩).symm.trans (hf x hx)⟩)
    fun y hy => by
      obtain ⟨_, ⟨p, hp, rfl⟩, W, j, a, H, hj⟩ := hc y hy
      obtain ⟨f, hf, hfj⟩ := H.exists_comp_eq (hA p hp).1
      exact ⟨f, fun _ _ => ⟨univ, univ_mem, hf.contMDiffOn⟩, p, hp, W, j, a, H,
        H.connectedComponentIn_eq hy hj, hfj⟩
  have hQ : HasMapsOf A h E f := fun y hy => by
    obtain ⟨p, hp, W, j, a, H, hC, hf⟩ := hfQ y hy
    exact ⟨p, hp, W, j, a, H, (hC.subset (mem_connectedComponentIn hy)).2, hf⟩
  -- the norm is one on the side
  have h1 : ∀ y, 0 ≤ h y → ‖f y‖ = 1 := fun y hy => by
    obtain ⟨p, hp, W, j, a, H, ⟨x, rfl⟩, hf⟩ := hQ y hy
    have hx := (H.nonneg_iff x).1 hy
    rw [hf x hx, (hA p hp).2 _ hx]
  refine ⟨{x | f x ≠ 0}, fun x => ‖f x‖⁻¹ • f x, isOpen_ne_fun hf.continuous continuous_const,
    fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · simpa [h0] using h1 x hx
  · exact ((((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul
      contDiffAt_id).contMDiffAt.comp x (hf x)).contMDiffWithinAt
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · obtain ⟨p, hp, W, j, a, H, hj, hf⟩ := hQ y hy
    refine ⟨p, hp, W, j, a, H, hj, fun x hx => ?_⟩
    show ‖f (j x)‖⁻¹ • f (j x) = p.2 x
    rw [h1 _ ((H.nonneg_iff x).2 hx), inv_one, one_smul, hf x hx]

end FurtherProofs.PropertyP

end
