/-
Isotopies lift to the coverings given by labels.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Double.FramePath
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap

/-!
# Isotopies of labels

An isotopy carries the covering given by some labels to the one given by others, if it carries the
labels to each other up to squares.  It respects all complex structures which are defined on the
base.

## Main result

* `FurtherProofs.PropertyP.IsLabelling.exists_isPart_of_isotopy`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w} {A₀ A₁ : Fin 2 → W → ℂ}
  {P₀ P₁ : Opens W} {φ ψ : ℝ × W → W}

/-- **Isotopies lift to coverings.** -/
theorem IsLabelling.exists_isPart_of_isotopy (hA₀ : IsLabelling I A₀ P₀) (hA₁ : IsLabelling I A₁ P₁)
    (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    (hφ : ContMDiff (𝓘(ℝ).prod I) I ∞ φ) (hψ : ∀ t, ContMDiff I I ∞ fun w => ψ (t, w))
    (hφ0 : ∀ w, φ (0, w) = w) (hφψ : ∀ t w, ψ (t, φ (t, w)) = w) (hψφ : ∀ w, φ (1, ψ (1, w)) = w)
    (hP : ∀ w, φ (1, w) ∈ P₁ ↔ w ∈ P₀)
    (hr : ∀ i, IsSquareTimes P₀ (A₀ i) fun w => A₁ i (φ (1, w))) :
    ∃ m : hA₀.piece hE he → hA₁.piece hE he, Piece.IsPart m ∧ Function.Surjective m ∧
      (∀ x, hA₁.base hE he (m x) = φ (1, hA₀.base hE he x)) ∧
      ∀ v : W → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ w, v w * v w = -1) →
        Piece.CarriesField m (fun x => v (hA₀.base hE he x)) fun x => v (hA₁.base hE he x) := by
  have hφt : ∀ t, ContMDiff I I ∞ fun w => φ (t, w) := fun t =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨B, hB, hB0, hB1, hBφ⟩ := CarriesFrame.of_isotopy he he hφ (fun i w => by
      refine (DFunLike.congr_fun ((hasMFDerivAt_id (I := I) w).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hφ0)).mfderiv (e i w)).trans ?_
      exact congrArg (fun w => (e i w : E)) (hφ0 w).symm)
    fun t w => Function.LeftInverse.injective (g := mfderiv I I (fun w => ψ (t, w)) (φ (t, w)))
      fun v => by
        have h2 := mfderiv_comp_apply w ((hψ t).mdifferentiableAt (by simp) :
          MDifferentiableAt I I (fun w => ψ (t, w)) (φ (t, w)))
          ((hφt t).mdifferentiableAt (by simp)) v
        rw [show (fun w => ψ (t, w)) ∘ (fun w => φ (t, w)) = id from funext (hφψ t),
          mfderiv_id] at h2
        exact h2.symm
  have hg : MapsTo (fun w => φ (1, w)) P₀ P₁ := fun w hw => (hP w).2 hw
  choose r hrc hr using hr
  have key := fun (v : W → ℍ[ℝ]) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ w, v w * v w = -1) =>
    isPart_and_carriesField_map (hA := hA₀) (hA' := hA₁) (hE := hE) (hE' := hE) (he := he)
      (he' := he) hg (fun i w hw => (hr i w hw).2) (hφt 1).contMDiffOn hrc
      (fun w _ w' _ h => (hφψ 1 w).symm.trans ((congrArg (fun w => ψ (1, w)) h).trans (hφψ 1 w')))
      (fun i j => (hB i j).contMDiffOn) (fun t w _ => hB0 _) (fun w _ => hB1 w)
      (fun i w _ => hBφ i w) (q := fun q => v (φ q)) (hv.comp hφ).contMDiffOn
      (fun t w _ => hv1 _) (s := v) (s' := v) (fun w _ => congrArg v (hφ0 w)) fun w _ => rfl
  refine ⟨map hA₀ hE he hA₁ hE he hg fun i w hw => (hr i w hw).2,
    (key (fun _ => Quaternion.ofComplex Complex.I) contMDiff_const fun _ => by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]).1, ?_, base_map hg _,
    fun v hv hv1 => (key v hv hv1).2⟩
  refine range_eq_univ.1 ((range_map hg _).trans (eq_univ_of_forall fun y => ?_))
  exact ⟨ψ (1, hA₁.base hE he y), (hP _).1 ((hψφ _).symm ▸ base_mem y), hψφ _⟩

end FurtherProofs.PropertyP
