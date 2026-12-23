/-
Coverings which are the same over an open set.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TurnedCover

/-!
# Coverings which are the same over an open set

Two coverings of open parts of one manifold are the same over an open set on which the functions
differ by squares.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.mfderiv_frame_eq`: a lifted map preserves the frame where
  the map does.
* `FurtherProofs.PropertyP.IsLabelling.exists_isPartOn`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP.IsLabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}

section Frame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ}

/-- A lifted map preserves the frame where the map does. -/
theorem mfderiv_frame_eq {f : hA.piece hE he → hA'.piece hE' he'} {g : W → W'}
    {x : hA.piece hE he} (hf : MDifferentiableAt (𝓡 4) (𝓡 4) f x)
    (hg : MDifferentiableAt I I' g (hA.base hE he x))
    (h : ∀ᶠ y in 𝓝 x, hA'.base hE' he' (f y) = g (hA.base hE he y)) {i : Fin 4}
    (hi : mfderiv I I' g (hA.base hE he x) (e i (hA.base hE he x)) = e' i (g (hA.base hE he x))) :
    mfderiv (𝓡 4) (𝓡 4) f x ((hA.piece hE he).frame i x) = (hA'.piece hE' he').frame i (f x) := by
  refine ((isLocalDiffeomorph_base (f x)).mfderivToContinuousLinearEquiv (by simp)).injective ?_
  refine (mfderiv_comp_apply x ((contMDiff_base _).mdifferentiableAt (by simp)) hf _).symm.trans ?_
  have h1 : mfderiv (𝓡 4) I' (hA'.base hE' he' ∘ f) x = mfderiv (𝓡 4) I' (g ∘ hA.base hE he) x :=
    Filter.EventuallyEq.mfderiv_eq h
  have h2 := (congrArg (fun B => B ((hA.piece hE he).frame i x)) h1).trans
    (mfderiv_comp_apply x hg ((contMDiff_base x).mdifferentiableAt (by simp)) _)
  rw [mfderiv_base_frame, hi] at h2
  exact h2.trans ((congrArg (fun y => (e' i y : E')) h.self_of_nhds.symm).trans
    (mfderiv_base_frame i (f x)).symm)

end Frame

/-- **Coverings are the same over an open set** on which the functions differ by squares. -/
theorem exists_isPartOn {A' : Fin 2 → W → ℂ} {U' V : Opens W} {hA' : IsLabelling I A' U'}
    (x₀ : hA'.piece hE he) (hV : V ≤ U) (hV' : V ≤ U') {r : Fin 2 → W → ℂ}
    (hr : ∀ i, ContinuousOn (r i) V) (h : ∀ i, ∀ w ∈ V, A' i w = r i w ^ 2 * A i w) :
    ∃ ι : hA.piece hE he → hA'.piece hE he, Piece.IsPartOn ι (hA.base hE he ⁻¹' V) ∧
      ∀ x, hA.base hE he x ∈ V → hA'.base hE he (ι x) = hA.base hE he x ∧
        ∀ i, mfderiv (𝓡 4) (𝓡 4) ι x ((hA.piece hE he).frame i x) =
          (hA'.piece hE he).frame i (ι x) := by
  have h0 : IsLabelling I A V :=
    ⟨fun i => (hA.contMDiffOn i).mono hV, fun i w hw => hA.ne_zero i w (hV hw)⟩
  have h1 : ∀ i, ∀ w ∈ V, A i (id w) = (1 : ℂ) ^ 2 * A i w := fun i w _ => by simp
  have h2 : ∀ w ∈ (V : Set W), ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧
      ∀ i, mfderiv I I id w (e i w) = ∑ j, B i j • e j (id w) := fun w _ => ⟨1, by simp, fun i => by
    rw [mfderiv_id]
    simp [Matrix.one_apply]⟩
  let α := map h0 hE he hA hE he (g := id) (fun _ h => hV h) h1
  let β := map h0 hE he hA' hE he (g := id) (fun _ h => hV' h) h
  have hα : Piece.IsPart α := isPart_map _ _ contMDiffOn_id (fun _ => continuousOn_const)
    (injOn_id _) h2
  have hβ : Piece.IsPart β := isPart_map _ _ contMDiffOn_id hr (injOn_id _) h2
  have hαr : range α = hA.base hE he ⁻¹' V := (range_map _ _).trans (by rw [image_id])
  let ι := Function.extend α β fun _ => x₀
  have hι : ∀ x, ι (α x) = β x := fun x => hα.injective.extend_apply _ _ x
  have h3 : Piece.IsPartOn ι (hA.base hE he ⁻¹' V) :=
    hαr ▸ Piece.isPartOn_range hα ((funext hι : ι ∘ α = β) ▸ hβ)
  have h4 : ∀ x, hA.base hE he x ∈ V → hA'.base hE he (ι x) = hA.base hE he x := fun x hx => by
    obtain ⟨y, rfl⟩ := hαr.superset hx
    rw [hι]
    exact (base_map _ _ y).trans (base_map _ _ y).symm
  refine ⟨ι, h3, fun x hx => ⟨h4 x hx, fun i => mfderiv_frame_eq (g := id)
    ((h3.contMDiffAt hx).mdifferentiableAt (by simp)) mdifferentiableAt_id
    (Filter.eventually_of_mem (h3.isOpen.mem_nhds hx) h4) ?_⟩⟩
  rw [mfderiv_id]
  rfl

end FurtherProofs.PropertyP.IsLabelling
