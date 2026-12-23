/-
Homotopies lift to the covering on which two functions have square roots.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Roots
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.LiftMap

/-!
# Homotopies in coverings

A smooth homotopy in the manifold lifts to the covering if its first map does, and there is only one
lift.

## Main results

* `FurtherProofs.PropertyP.IsLabelling.eq_of_base_eq`: lifts are equal if they agree at one point.
* `FurtherProofs.PropertyP.IsLabelling.exists_homotopy`: homotopies lift to the covering.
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

/-- **Maps to the covering with the same projection** are equal if they agree at one point. -/
theorem eq_of_base_eq {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {φ ψ : Y → hA.piece hE he} (hφ : Continuous φ) (hψ : Continuous ψ)
    (h : ∀ y, hA.base hE he (φ y) = hA.base hE he (ψ y)) {y : Y} (hy : φ y = ψ y) : φ = ψ :=
  (T2Space.isSeparatedMap _).eq_of_comp_eq
    (isLocalDiffeomorph_base (hA := hA)).isLocalHomeomorph.isLocallyInjective hφ hψ (funext h) y hy

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- **Homotopies lift to the covering.**  The lift respects the group, and it does not move the
points which are not moved in the manifold. -/
theorem exists_homotopy {φ : M → hA.piece hE he} (hφ : ContMDiff J (𝓡 4) ∞ φ) {f : ℝ × M → W}
    (hf : ContMDiff (𝓘(ℝ).prod J) I ∞ f) (hfU : ∀ p, f p ∈ U)
    (h0 : ∀ x, f (0, x) = hA.base hE he (φ x)) :
    ∃ h : ℝ × M → hA.piece hE he, ContMDiff (𝓘(ℝ).prod J) (𝓡 4) ∞ h ∧ (∀ x, h (0, x) = φ x) ∧
      (∀ p, hA.base hE he (h p) = f p) ∧
      (∀ (g : Fin 2 → ℤˣ) x y, φ y = g • φ x → (∀ s, f (s, y) = f (s, x)) →
        ∀ s, h (s, y) = g • h (s, x)) ∧
      ∀ x, (∀ s, f (s, x) = f (0, x)) → ∀ s, h (s, x) = φ x := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun p => (hM.false p.2).elim, fun p => (hM.false p.2).elim, fun x => (hM.false x).elim,
      fun p => (hM.false p.2).elim, fun _ x => (hM.false x).elim, fun x => (hM.false x).elim⟩
  have := Nonempty.intro (φ x₀)
  have hA0 (i : Fin 2) (p : ℝ × M) : A i (f p) ≠ 0 := hA.ne_zero i _ (hfU p)
  have h1 (i : Fin 2) : ∃ r : ℝ × M → ℂ, Continuous r ∧
      ∀ p, r p ^ 2 * A i (f (0, p.2)) = A i (f p) := by
    obtain ⟨r, hr, hr'⟩ := exists_continuous_sq_mul_eq (W := ℝ × M)
      (K := fun p => A i (f (p.1 * p.2.1, p.2.2)))
      ((hA.contMDiffOn i).continuousOn.comp_continuous (hf.continuous.comp (by fun_prop))
        fun p => hfU _).continuousOn fun t _ p => hA0 i _
    exact ⟨r, hr, fun p => by simpa using hr' p⟩
  choose r hr hr' using h1
  have h2 (i : Fin 2) (x : M) : r i (0, x) ^ 2 = 1 :=
    mul_right_cancel₀ (hA0 i (0, x)) ((hr' i (0, x)).trans (one_mul _).symm)
  obtain ⟨h, hh, hh'⟩ := exists_lift (hA := hA) (hE := hE) (he := he) (J := 𝓘(ℝ).prod J) isOpen_univ
    hf.contMDiffOn (fun p _ => hfU p)
    (ρ := fun i p => r i (0, p.2) * r i p * hA.root hE he i (φ p.2))
    (fun i => (((hr i).comp (by fun_prop)).mul (hr i)).mul
      ((continuous_root i).comp (hφ.continuous.comp continuous_snd)) |>.continuousOn)
    fun i p _ => by rw [mul_pow, mul_pow, h2, one_mul, root_sq, ← h0, hr']
  have hb (p : ℝ × M) : hA.base hE he (h p) = f p := (hh' p trivial).1
  have h3 (x : M) : h (0, x) = φ x := by
    refine ext ((hb _).trans (h0 x)) fun i => ((hh' _ trivial).2 i).trans ?_
    rw [← sq, h2, one_mul]
  have hc (x : M) : Continuous fun s => h (s, x) :=
    (contMDiffOn_univ.1 hh).continuous.comp (by fun_prop)
  refine ⟨h, contMDiffOn_univ.1 hh, h3, hb, fun g x y hxy hf' => congrFun ?_, fun x hx =>
    congrFun ?_⟩
  · refine eq_of_base_eq (hc y) (((hA.piece hE he).isTwist.contMDiff_smul g).continuous.comp (hc x))
      (fun s => ?_) (y := 0) (by rw [h3, h3, hxy])
    rw [hb, hf', base_smul, hb]
  · exact eq_of_base_eq (hc x) continuous_const (fun s => by rw [hb, hx, h0]) (h3 x)

end FurtherProofs.PropertyP.IsLabelling
