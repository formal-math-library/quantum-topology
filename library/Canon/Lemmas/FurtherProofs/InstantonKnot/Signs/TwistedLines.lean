/-
Coherent signs over a cylinder which are changed by one sign for each limit.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwistedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.NormalSigns

/-!
# Twisted signs

Coherent signs of operators over a cylinder may be multiplied by one sign for each limit.

## Main result

* `FurtherProofs.InstantonKnot.IsSignedLine.twist`: **twisted signs are coherent.**
-/

open scoped Manifold ContDiff Topology BoundedContinuousFunction
open Set Filter Manifold MeasureTheory UniformSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.AreLineSigns

open MetricFrame.End (laterPieces)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle Ψ.frame V} {F' : MetricBundle Ψ.frame.cylinder V'} {𝓛 𝓛' : Type*}
  {γ : Fin (n + 1) → V' →L[ℝ] W} {L : V' →L[ℝ] V} {L' : V →L[ℝ] W}
  {hF' : ∀ c, F'.IsIdentification F' (translate Ψ.Slice c)}
  {β : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
  {σ τ : 𝓛 → 𝓛 → BorderFunction F'.jets (Lp W 2 Ψ.frame.cylinder.volume)}
  (hσ : AreLineSigns γ L L' hF' β σ)

include hσ

omit [FiniteDimensional ℝ W] in
/-- Coherent signs for some of the limits. -/
theorem comp {β' : 𝓛' → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    {f : 𝓛' → 𝓛} (hf : ∀ s, β' s = β (f s)) :
    AreLineSigns γ L L' hF' β' fun s t => σ (f s) (f t) := by
  obtain rfl := funext hf
  exact ⟨fun s => hσ.isInvertible (f s), fun s t => hσ.orients (f s) (f t), fun r s t =>
    hσ.multiplies (f r) (f s) (f t)⟩

/-- Coherent signs may be changed by **one sign for each limit**. -/
theorem twist {ρ : 𝓛 → ℤ} (hρ : ∀ s, ρ s * ρ s = 1) :
    AreLineSigns γ L L' hF' β (twistedSigns ρ σ) where
  isInvertible := hσ.isInvertible
  orients s t := (hσ.orients s t).of_isMultiple (c := ρ s * ρ t) (fun _ _ _ _ _ => rfl) <| by
    rw [mul_mul_mul_comm, hρ, hρ, one_mul]
  multiplies r s t := by
    filter_upwards [hσ.multiplies r s t] with i hi
    have h (s t : 𝓛) : ρ s * ρ t * (ρ s * ρ t) = 1 := by
      rw [mul_mul_mul_comm, hρ, hρ, one_mul]
    have h1 := (MetricBundle.isGlueing_lineOperators hF' hσ.isInvertible i r s
      t).multiplies_of_isMultiple hi (c := ρ r * ρ t) (c₁ := ρ r * ρ s) (c₂ := ρ s * ρ t)
      (τ := twistedSigns ρ σ r t) (τ₁ := twistedSigns ρ σ r s) (τ₂ := twistedSigns ρ σ s t)
      (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (h r s) (h s t)
    have h2 : ρ r * ρ t * (ρ r * ρ s * (ρ s * ρ t)) = 1 := by
      linear_combination ρ t * ρ t * (ρ s * ρ s * hρ r + hρ s) + hρ t
    rwa [mul_one, h2] at h1

/-- **Coherent signs are unique** up to one sign for each limit. -/
theorem exists_isMultiple (hτ : AreLineSigns γ L L' hF' β τ) : ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧
    ∀ s t, IsMultiple (ρ s * ρ t) (F.lineOperators F' γ L L' (β s) (β t)) (σ s t) (τ s t) :=
  exists_isMultiple_mul (l := atTop) (Y := fun i : Ioi (0 : ℝ) => laterPieces W hF' i)
    (fun r s t => .of_forall fun i =>
      MetricBundle.isGlueing_lineOperators hF' hσ.isInvertible i r s t) hσ.orients hτ.orients
    hσ.multiplies hτ.multiplies

/-- **Isomorphisms change coherent signs** by one sign for each limit. -/
theorem exists_isMultiple_carried {f : 𝓛 → 𝓛} {a : F'.jets ≃L[ℝ] F'.jets}
    {b : Lp W 2 Ψ.frame.cylinder.volume ≃L[ℝ] Lp W 2 Ψ.frame.cylinder.volume}
    (hY : ∀ᶠ i : Ioi (0 : ℝ) in atTop, ∀ᶠ j in atTop, (laterPieces W hF' i j).IsCarried
      (laterPieces W hF' i j) a b (a.prodCongr a) (b.prodCongr b))
    (hf : ∀ s t, ∀ K ∈ F.lineOperators F' γ L L' (β s) (β t),
      b.toContinuousLinearMap ∘L K ∘L a.symm.toContinuousLinearMap ∈
        F.lineOperators F' γ L L' (β (f s)) (β (f t))) :
    ∃ ρ : 𝓛 → ℤ, (∀ s, ρ s * ρ s = 1) ∧ ∀ s t, IsMultiple (ρ s * ρ t)
      (F.lineOperators F' γ L L' (β s) (β t)) (σ s t) ((σ (f s) (f t)).carried a.symm b.symm) := by
  refine hσ.exists_isMultiple ⟨hσ.isInvertible, fun s t => ?_, fun r s t => ?_⟩
  · have h1 := (hσ.orients (f s) (f t)).carried (a := a.symm) (b := b.symm)
      (MetricBundle.isGlueing_lineOperators hF' hσ.isInvertible 0 (f s) (f s) (f t)).second
    exact ⟨fun hS hS' => h1.mul_eq_sign (hf s t _ hS) (hf s t _ hS')⟩
  · filter_upwards [hσ.multiplies (f r) (f s) (f t), hY] with i h1 h2
    have h3 := h1.carried (P := laterPieces W hF' i) (Q := laterPieces W hF' i) (a := a.symm)
      (b := b.symm) (a₁ := a.symm) (b₁ := b.symm) (a₂ := a.symm) (b₂ := b.symm)
      (h2.mono fun j hj => hj.symm)
    intro p₁ q₁ p₂ q₂ S₁ S₂ hS₁ hS₂ i₁ i₂
    obtain ⟨ε, hε, h4⟩ := h3 S₁ S₂ (hf r s _ hS₁) (hf s t _ hS₂) i₁ i₂
    exact ⟨ε, hε, h4.mono fun j hj T hT hTs => hj T (hf r t T hT) hTs⟩

end FurtherProofs.InstantonKnot.AreLineSigns
