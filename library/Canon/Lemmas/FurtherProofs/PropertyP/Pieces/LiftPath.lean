/-
Paths lift to the covering on which two functions have square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Roots
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap

/-!
# Paths in coverings

A path in the manifold lifts to the covering, because a complex function without zeros has a square
root along a path.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.exists_joinedIn`: paths lift to the covering.
-/

open scoped Manifold ContDiff
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.IsLabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- A map to the covering is continuous if its projection and its square roots are. -/
theorem continuous_of_root {M : Type*} [TopologicalSpace M] {F : M → hA.piece hE he}
    (hF : Continuous fun x => hA.base hE he (F x))
    (hr : ∀ i, Continuous fun x => hA.root hE he i (F x)) : Continuous F := by
  have := sigmaCompactSpace_opens I U
  let t := hA.rootData.toPiece hE (isLocalFrameOn_restrict he U)
  have h1 : Continuous fun x => t.symm (F x) :=
    RootData.isClosedEmbedding_val.isInducing.continuous_iff.2 (Continuous.prodMk
      (Topology.IsInducing.subtypeVal.continuous_iff.2 hF) (continuous_pi hr))
  exact (t.continuous.comp h1).congr fun x => t.apply_symm_apply _

/-- **Paths lift to the covering.** -/
theorem exists_joinedIn {S : Set W} (hS : S ⊆ U) {x : hA.piece hE he} {w : W}
    (h : JoinedIn S (hA.base hE he x) w) :
    ∃ y, hA.base hE he y = w ∧ JoinedIn (hA.base hE he ⁻¹' S) x y := by
  obtain ⟨γ, hγ⟩ := h
  have hA0 (i : Fin 2) (s : unitInterval) : A i (γ s) ≠ 0 := hA.ne_zero i _ (hS (hγ s))
  have h1 (i : Fin 2) : ∃ r : unitInterval → ℂ, Continuous r ∧
      ∀ s, r s ^ 2 * A i (γ 0) = A i (γ s) := by
    have h2 : Continuous fun s => A i (γ s) := (hA.contMDiffOn i).continuousOn.comp_continuous
      γ.continuous fun s => hS (hγ s)
    obtain ⟨r, hr, hr'⟩ := exists_continuous_sq_mul_eq (W := unitInterval)
      (K := fun p => A i (γ (projIcc 0 1 zero_le_one (p.1 * p.2))))
      (h2.comp (continuous_projIcc.comp (by fun_prop))).continuousOn fun t _ s => hA0 i _
    refine ⟨r, hr, fun s => ?_⟩
    simpa using hr' s
  choose r hr hr' using h1
  have h0 (i : Fin 2) : r i 0 ^ 2 = 1 := mul_right_cancel₀ (hA0 i 0) ((hr' i 0).trans
    (one_mul _).symm)
  have h00 (i : Fin 2) : r i 0 ≠ 0 := fun h => by simpa [h] using h0 i
  have h2 (s : unitInterval) (i : Fin 2) : ((r i 0)⁻¹ * r i s * hA.root hE he i x) ^ 2 =
      A i (γ s) := by
    rw [mul_pow, mul_pow, root_sq, inv_pow, h0, inv_one, one_mul, ← hr' i s, γ.source]
  choose F hF hF' using fun s => exists_root_eq hA hE he (hS (hγ s)) (h2 s)
  have hFc : Continuous F := continuous_of_root (γ.continuous.congr fun s => (hF s).symm)
    fun i => (((hr i).const_mul _).mul_const _).congr fun s => (hF' s i).symm
  refine ⟨F 1, (hF 1).trans γ.target, ⟨⟨⟨F, hFc⟩, ?_, rfl⟩, fun s =>
    show hA.base hE he (F s) ∈ S from mem_of_eq_of_mem (hF s) (hγ s)⟩⟩
  refine ext ((hF 0).trans γ.source) fun i => (hF' 0 i).trans ?_
  rw [inv_mul_cancel₀ (h00 i), one_mul]

end FurtherProofs.PropertyP.IsLabelling
