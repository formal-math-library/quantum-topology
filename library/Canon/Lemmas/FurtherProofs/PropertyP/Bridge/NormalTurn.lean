/-
The covering of the product of a surface and a disc with holes, with a turned frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedNeck

/-!
# Turned frames on coverings of discs with holes

If the stable frame of a surface is turned about the normal then the frame of the product with the
plane is turned about the plane.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.mfderiv_map_frame`: the derivative of a lifted map.
* `FurtherProofs.PropertyP.SurfaceNeck.exists_normalTurn`: the covering with the turned frame.
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology Matrix
open Set Function Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {n : Fin 3 → S → ℝ} {u : Fin 3 → (r : S) → TangentSpace (𝓡 2) r}

/-- The frame of the product with the plane is turned about the plane. -/
theorem stableFrame_turnedTangent (h : IsStableFrame (𝓡 2) n u) {ψ : S → ℂ} (i : Fin 4) (w : ℂ × S)
    (hψ : ‖ψ w.2‖ = 1) : stableFrame planeFrame n (turnedTangent n u ψ) i w =
      ∑ j, normalMatrix (normalField n w.2) (ψ w.2) i j • stableFrame planeFrame n u j w := by
  have hM := normalMatrix_eq_of (h.normal_mul_self w.2) hψ
  have hsum : ∀ {V : Type} [AddCommGroup V] (f : Fin 3 → V) (i : Fin 3),
      ∑ j, f j = f i + f (i + 1) + f (i + 2) := fun f i => by
    rw [Fin.sum_univ_three]
    fin_cases i
    exacts [rfl, by change _ = f 1 + f 2 + f 0; abel, by change _ = f 2 + f 0 + f 1; abel]
  let M : Matrix (Fin 4) (Fin 4) ℝ := normalMatrix (normalField n w.2) (ψ w.2)
  let v (k : Fin 3) : EuclideanSpace ℝ (Fin 2) := u k w.2
  rw [sum_smul_stableFrame]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h0 : M 0 0 = 1 ∧ ∀ k : Fin 3, M 0 k.succ = 0 := by
      refine ⟨by simp only [M, hM]; rfl, fun k => ?_⟩
      simp only [M, hM]
      fin_cases k <;> rfl
    refine Prod.ext ?_ ?_
    · change planeFrame 0 w.1 =
        M 0 0 • planeFrame 0 w.1 + (∑ k : Fin 3, M 0 k.succ * n k w.2) • planeFrame 1 w.1
      simp [h0]
    · change 0 = ∑ k : Fin 3, M 0 k.succ • v k
      simp [h0]
  · have h0 : M i.succ 0 = 0 ∧ M i.succ i.succ = (ψ w.2).re + (1 - (ψ w.2).re) * n i w.2 * n i w.2 ∧
        M i.succ (i + 1).succ =
          (1 - (ψ w.2).re) * n i w.2 * n (i + 1) w.2 - (ψ w.2).im * n (i + 2) w.2 ∧
        M i.succ (i + 2).succ =
          (1 - (ψ w.2).re) * n i w.2 * n (i + 2) w.2 + (ψ w.2).im * n (i + 1) w.2 := by
      simp only [M, hM]
      fin_cases i <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have h1 := (hsum _ i).symm.trans (h.sum_mul_self w.2)
    have h2 : n i w.2 • v i + n (i + 1) w.2 • v (i + 1) + n (i + 2) w.2 • v (i + 2) = 0 :=
      (hsum (fun k => n k w.2 • v k) i).symm.trans (h.sum_smul w.2)
    refine Prod.ext ?_ ?_
    · change n i w.2 • planeFrame 1 w.1 = M i.succ 0 • planeFrame 0 w.1 +
        (∑ k : Fin 3, M i.succ k.succ * n k w.2) • planeFrame 1 w.1
      rw [hsum _ i, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, zero_smul, zero_add]
      congr 1
      linear_combination -(1 - (ψ w.2).re) * n i w.2 * h1
    · have h3 : (ψ w.2).re • v i + (ψ w.2).im • (n (i + 1) w.2 • v (i + 2) -
          n (i + 2) w.2 • v (i + 1)) = ∑ k : Fin 3, M i.succ k.succ • v k := by
        rw [hsum _ i, h0.2.1, h0.2.2.1, h0.2.2.2]
        linear_combination (norm := module) -((1 - (ψ w.2).re) * n i w.2) • h2
      exact h3

end Frame

namespace IsLabelling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} {r : Fin 2 → W → ℂ}

/-- The derivative of a lifted map in the frames. -/
theorem mfderiv_map_frame (hg : MapsTo g U U') (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w)
    (hgs : ContMDiffOn I I' ∞ g U) (hrc : ∀ i, ContinuousOn (r i) U)
    {B : W → Matrix (Fin 4) (Fin 4) ℝ}
    (hB : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) = ∑ j, B w i j • e' j (g w)) (i : Fin 4)
    (x : hA.piece hE he) :
    mfderiv (𝓡 4) (𝓡 4) (map hA hE he hA' hE' he' hg hr) x ((hA.piece hE he).frame i x) =
      ∑ j, B (hA.base hE he x) i j •
        (hA'.piece hE' he').frame j (map hA hE he hA' hE' he' hg hr x) := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  exact RootData.mfderiv_pieceMap_frame _ (contMDiff_codRestrict hg hgs) (fun i =>
    continuousOn_iff_continuous_domRestrict.1 (hrc i)) (c := fun i j w => B w i j)
    (fun i w => (mfderiv_codRestrict hg hgs w _).trans (hB i w w.2)) i x

end IsLabelling

/-- **The covering with the turned frame** is the same one as before. -/
theorem SurfaceNeck.exists_normalTurn (K : SurfaceNeck) {m : ℕ} (c : Fin m → ℝ) {ψ : K → ℂ}
    (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ s, ‖ψ s‖ = 1) :
    ∃ τ : (K.reframe (K.isStableFrame.turned hψ hψ1)).disc c → K.disc c, Piece.IsPart τ ∧
      (∀ x, K.discBase c (τ x) = (K.reframe (K.isStableFrame.turned hψ hψ1)).discBase c x) ∧
      ∀ i x, mfderiv (𝓡 4) (𝓡 4) τ x
          (((K.reframe (K.isStableFrame.turned hψ hψ1)).disc c).frame i x) =
        ∑ j, normalMatrix (normalField K.normal (K.discBase c (τ x)).2)
          (ψ (K.discBase c (τ x)).2) i j • (K.disc c).frame j (τ x) := by
  have hK := K.isLabelling_disc c
  have he : IsLocalFrameOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (ℂ × EuclideanSpace ℝ (Fin 2)) ∞
      (stableFrame planeFrame K.normal (turnedTangent K.normal K.tangent ψ)) univ :=
    (K.reframe (K.isStableFrame.turned hψ hψ1)).isLocalFrameOn
  have hg : MapsTo id (K.discRegion c : Set (ℂ × K)) (K.discRegion c) := fun _ hp => hp
  have hr : ∀ i, ∀ w ∈ K.discRegion c, K.discLabel c i (id w) = 1 ^ 2 * K.discLabel c i w :=
    fun i w _ => by rw [one_pow, one_mul, id]
  have hid : ∀ i, ∀ w ∈ K.discRegion c, mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) id w
      (stableFrame planeFrame K.normal (turnedTangent K.normal K.tangent ψ) i w) =
        ∑ j, normalMatrix (normalField K.normal w.2) (ψ w.2) i j •
          stableFrame planeFrame K.normal K.tangent j (id w) := fun i w _ => by
    rw [mfderiv_id]
    exact stableFrame_turnedTangent K.isStableFrame i w (hψ1 w.2)
  have hdet : ∀ w : ℂ × K, 0 < (normalMatrix (normalField K.normal w.2) (ψ w.2)).det := fun w => by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (normalMatrix_mem
      (K.isStableFrame.normal_mul_self w.2) (hψ1 w.2))).2]
    exact one_pos
  let σ : hK.piece finrank_neck he → K.disc c := IsLabelling.map hK finrank_neck he hK finrank_neck
    K.isLocalFrameOn (r := fun _ _ => 1) hg hr
  have h1 : Piece.IsPart σ := IsLabelling.isPart_map hg hr contMDiffOn_id
    (fun _ => continuousOn_const) (injOn_id _) fun w hw => ⟨_, hdet w, fun i => hid i w hw⟩
  have h2 : ∀ x, K.discBase c (σ x) = hK.base finrank_neck he x := IsLabelling.base_map hg hr
  have h3 : ∀ i x, mfderiv (𝓡 4) (𝓡 4) σ x ((hK.piece finrank_neck he).frame i x) =
      ∑ j, normalMatrix (normalField K.normal (K.discBase c (σ x)).2)
        (ψ (K.discBase c (σ x)).2) i j • (K.disc c).frame j (σ x) := fun i x => by
    rw [h2]
    exact IsLabelling.mfderiv_map_frame hg hr contMDiffOn_id (fun _ => continuousOn_const)
      (B := fun w => normalMatrix (normalField K.normal w.2) (ψ w.2)) hid i x
  exact ⟨σ, h1, h2, h3⟩

end FurtherProofs.PropertyP
