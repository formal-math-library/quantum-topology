/-
Coverings whose branch loci are moved.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.MovedLabels
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.ZeroMotion

/-!
# Moving zeros

An open set less the zeros of a function has a covering on which this function has a square root.
If the function is moved so that zero remains a regular value and the zeros outside a compact set do
not move, then the last covering is the same as the first one, by a map which is the identity off
the compact set.

## Main result

* `FurtherProofs.PropertyP.IsLabelling.exists_isPart_of_path`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w} {A₀ A₁ : Fin 2 → W → ℂ}
  {P₀ P₁ : Opens W} {D K L : Set W} {a b : W → ℂ} {F : ℝ × W → ℂ}

/-- **Moving zeros.**  The first labels are the products of `a` with the functions of a path, the
second label is `b`. -/
theorem IsLabelling.exists_isPart_of_path (hA₀ : IsLabelling I A₀ P₀) (hA₁ : IsLabelling I A₁ P₁)
    (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ) (hD : IsOpen D)
    (ha : ContinuousOn a D) (ha0 : ∀ w ∈ D, a w ≠ 0) (hb : ContinuousOn b D)
    (hb0 : ∀ w ∈ D, b w ≠ 0) (hF : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ F (univ ×ˢ D))
    (hP₀ : ∀ w, w ∈ P₀ ↔ w ∈ D ∧ F (0, w) ≠ 0) (hP₁ : ∀ w, w ∈ P₁ ↔ w ∈ D ∧ F (1, w) ≠ 0)
    (h0 : ∀ w ∈ P₀, A₀ 0 w = a w * F (0, w) ∧ A₀ 1 w = b w)
    (h1 : ∀ w ∈ P₁, A₁ 0 w = a w * F (1, w) ∧ A₁ 1 w = b w)
    (hreg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ w ∈ K, F (t, w) = 0 →
      Function.Surjective (mfderiv I 𝓘(ℝ, ℂ) (fun w => F (t, w)) w))
    (hK : IsClosed K) (hKL : K ⊆ interior L) (hL : IsCompact L) (hLD : L ⊆ D)
    (hoff : ∀ w ∈ D, w ∉ K → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      F (s, w) = 0 → F (t, w) = 0) :
    ∃ m : hA₀.piece hE he → hA₁.piece hE he, Piece.IsPart m ∧ Function.Surjective m ∧
      (∀ x, (hA₀.base hE he x ∉ L ∨
          ∀ t ∈ Icc (0 : ℝ) 1, F (t, hA₀.base hE he x) = F (0, hA₀.base hE he x)) →
        hA₁.base hE he (m x) = hA₀.base hE he x) ∧
      (∀ x, hA₀.base hE he x ∈ L → hA₁.base hE he (m x) ∈ L) ∧
      ∀ v : W → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ v → (∀ w, v w * v w = -1) →
        Piece.CarriesField m (fun x => v (hA₀.base hE he x)) fun x => v (hA₁.base hE he x) := by
  let σ := Real.smoothTransition
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hσ' : ∀ t, σ t ∈ Ioo (-1 : ℝ) 2 := fun t =>
    ⟨by linarith [(hσ t).1], by linarith [(hσ t).2]⟩
  have hσs : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun q : ℝ × W => (σ q.1, q.2) :=
    (Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  let G : ℝ × W → ℂ := fun q => F (σ q.1, q.2)
  have hG : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℂ) ∞ G (univ ×ˢ D) :=
    hF.comp hσs.contMDiffOn fun q hq => ⟨mem_univ _, hq.2⟩
  obtain ⟨φ, ψ, hφ, hψ, hφ0, hφL, hφψ⟩ := exists_zeroMotion he hD hG
    (fun t p hp h => hreg (σ t) (hσ t) p hp h) hK hKL hL hLD
    fun s t p hp hpK h => hoff p hp hpK (σ s) (hσ s) (σ t) (hσ t) h
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one
  have hφs : ContMDiff (𝓘(ℝ).prod I) I ∞ fun q : ℝ × W => φ (σ q.1, q.2) := hφ.comp hσs
  have hG0 : ∀ p, G (0, p) = F (0, p) := fun p => congrArg (fun s => F (s, p)) hσ0
  have hG1 : ∀ p, G (σ 1, p) = F (1, p) := fun p => congrArg (fun s => F (s, p)) (by rw [hσ1, hσ1])
  have hφC : ∀ t, ∀ p ∈ P₀, φ (σ t, p) ∈ D ∧ G (σ t, φ (σ t, p)) ≠ 0 := fun t p hp => by
    obtain ⟨h2, h3⟩ := (hφψ (σ t) (hσ' t) p).2.2 ((hP₀ p).1 hp).1
    exact ⟨h2, fun h => ((hP₀ p).1 hp).2 ((hG0 p).symm.trans (h3.1 h))⟩
  have hg : ∀ p, φ (σ 1, p) ∈ P₁ ↔ p ∈ P₀ := fun p => by
    refine ⟨fun hp => ?_, fun hp => (hP₁ _).2 ⟨(hφC 1 p hp).1, fun h =>
      (hφC 1 p hp).2 ((hG1 _).trans h)⟩⟩
    obtain ⟨h2, h3⟩ := (hP₁ _).1 hp
    have hpD : p ∈ D := by
      by_contra h
      exact h ((congrArg (· ∈ D) (hφL p (.inl fun h' => h (hLD h')) _ (hσ' 1))).mp h2)
    exact (hP₀ p).2 ⟨hpD, fun h => h3 ((hG1 _).symm.trans
      (((hφψ _ (hσ' 1) p).2.2 hpD).2.2 ((hG0 p).trans h)))⟩
  have h2 : ContinuousOn (fun q : ℝ × W => φ (σ q.1, q.2)) (Icc 0 1 ×ˢ P₀) :=
    hφs.continuous.continuousOn
  have h2' : MapsTo (fun q : ℝ × W => φ (σ q.1, q.2)) (Icc 0 1 ×ˢ P₀) D := fun q hq =>
    (hφC q.1 q.2 hq.2).1
  have h3 : ContinuousOn (fun q : ℝ × W => G (σ q.1, φ (σ q.1, q.2))) (Icc 0 1 ×ˢ P₀) :=
    hG.continuousOn.comp ((hσs.continuous.fst.continuousOn).prodMk h2) fun q hq =>
      ⟨mem_univ _, h2' hq⟩
  have hr : ∀ i, IsSquareTimes P₀ (A₀ i) fun p => A₁ i (φ (σ 1, p)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨r, hr, h4⟩ := IsSquareTimes.of_homotopy (U := (P₀ : Set W))
        (K := fun q => a (φ (σ q.1, q.2)) * G (σ q.1, φ (σ q.1, q.2))) ((ha.comp h2 h2').mul h3)
        fun t _ p hp => mul_ne_zero (ha0 _ (hφC t p hp).1) (hφC t p hp).2
      refine ⟨r, hr, fun p hp => ⟨(h4 p hp).1, ?_⟩⟩
      have h5 := (h4 p hp).2
      simp only [hσ0, hφ0, hG0, hG1] at h5
      rw [(h0 p hp).1]
      exact (h1 _ ((hg p).2 hp)).1.trans h5
    · obtain ⟨r, hr, h4⟩ := IsSquareTimes.of_homotopy (U := (P₀ : Set W))
        (K := fun q => b (φ (σ q.1, q.2))) (hb.comp h2 h2') fun t _ p hp => hb0 _ (hφC t p hp).1
      refine ⟨r, hr, fun p hp => ⟨(h4 p hp).1, ?_⟩⟩
      have h5 := (h4 p hp).2
      simp only [hσ0, hφ0] at h5
      rw [(h0 p hp).2]
      exact (h1 _ ((hg p).2 hp)).2.trans h5
  obtain ⟨m, hm, hms, hmφ, hmv⟩ := hA₀.exists_isPart_of_isotopy hA₁ hE he
    (φ := fun q => φ (σ q.1, q.2)) (ψ := fun q => ψ (σ q.1, q.2)) hφs
    (fun t => (hψ.comp hσs).comp (contMDiff_const.prodMk contMDiff_id))
    (fun p => (congrArg (fun s => φ (s, p)) hσ0).trans (hφ0 p)) (fun t p => (hφψ _ (hσ' t) p).1)
    (fun p => (hφψ _ (hσ' 1) p).2.1) hg hr
  refine ⟨m, hm, hms, fun x hx => ?_, fun x hx => ?_, hmv⟩
  · refine (hmφ x).trans (hφL _ (hx.imp_right fun h t => ?_) _ (hσ' 1))
    exact (h _ (hσ t)).trans (h _ (hσ 0)).symm
  · by_contra h
    rw [hmφ] at h
    have h4 := (hφψ _ (hσ' 1) _).1.symm.trans (congrArg (fun p => ψ (σ 1, p))
      (hφL _ (.inl h) _ (hσ' 1)))
    exact h ((h4.trans (hφψ _ (hσ' 1) _).1).symm ▸ hx)

end FurtherProofs.PropertyP
