/-
Complex borders of evolution equations have the sign one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.CoherentLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedPaths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexJets

/-!
# Complex borders on spaces of paths

A field of complex structures on the fibres of a bundle over a closed manifold acts on the paths of
sections.  If the operators over the slices are complex linear, then a complex border of the
evolution equation has the sign one for the complex signs over the cylinder.

## Main results

* `FurtherProofs.InstantonKnot.IsComplexField.jetsI_comp_jetsI`,
  `FurtherProofs.InstantonKnot.IsComplexField.lpI_comp_lpI`: the squares of the structures.
* `FurtherProofs.InstantonKnot.IsSquareSpace.hasSign_complexSigns`: the sign of complex borders.
-/

open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction
open MeasureTheory UniformSpace
open SingularInstanton (Border)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- Signs which differ by one sign are multiples of each other. -/
theorem IsMultiple.symm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {e : ℤ} {𝒟 : Set (E →L[ℝ] F)}
    {σ τ : BorderFunction E F} (h : IsMultiple e 𝒟 σ τ) (he : e * e = 1) :
    IsMultiple e 𝒟 τ σ := fun p q S hS i => by
  rw [h S hS i, ← mul_assoc, he, one_mul]

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {T : MetricFrame I M (n + 1)} {Ψ : T.End J}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle Ψ.frame V} {β : Fin n → V →L[ℝ] V} {𝓛 : Type*}
  {b : 𝓛 → Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}

/-- **Coherent signs exist** if the limits are invertible. -/
theorem exists_areLineSigns (hb : ∀ s, (F.evolution β (.const ℝ (b s))).IsInvertible) :
    ∃ σ, AreLineSigns (cylinderSymbol β) (.id ℝ V) (.id ℝ V) F.isIdentification_translate b σ := by
  have h1 (s : 𝓛) : (F.lineOperator F.cylinder (cylinderSymbol β) (.id ℝ V)
      (.id ℝ V) (.const ℝ (b s))).IsInvertible :=
    MetricBundle.evolution_eq_lineOperator (Ψ := Ψ) (F := F) β (.const ℝ (b s)) ▸ hb s
  obtain ⟨σ, hσ, hσ'⟩ := MetricBundle.exists_lineSigns
    F.isIdentification_translate h1 (χ := fun _ _ => 1) fun _ _ => one_mul 1
  exact ⟨σ, h1, hσ, hσ'⟩

/-- **Coherent signs are complex signs** up to one sign if the two limits are complex linear. -/
theorem AreLineSigns.exists_isMultiple_complexSigns
    {σ : 𝓛 → 𝓛 → BorderFunction F.cylinder.jets (Lp V 2 Ψ.frame.cylinder.volume)}
    (hσ : AreLineSigns (cylinderSymbol β) (.id ℝ V) (.id ℝ V) F.isIdentification_translate b σ)
    {A : F.cylinder.jets →L[ℝ] F.cylinder.jets}
    {A' : Lp V 2 Ψ.frame.cylinder.volume →L[ℝ] Lp V 2 Ψ.frame.cylinder.volume}
    {Y : Ψ.Slice → V →L[ℝ] V} (hA : ∀ u, F.cylinder.jetValue (A u) =ᵐ[Ψ.frame.cylinder.volume]
      fun p => Y p.2 (F.cylinder.jetValue u p))
    (hA' : ∀ f, A' f =ᵐ[Ψ.frame.cylinder.volume] fun p => Y p.2 (f p))
    (hAA : A ∘L A = -.id ℝ F.cylinder.jets) (hAA' : A' ∘L A' = -.id ℝ _) {C : Set 𝓛}
    (hC : ∀ s ∈ C, F.evolution β (.const ℝ (b s)) ∘L A = A' ∘L F.evolution β (.const ℝ (b s)))
    {s t : 𝓛} (hs : s ∈ C) (ht : t ∈ C) : ∃ e : ℤ, IsMultiple e
      (F.lineOperators F.cylinder (cylinderSymbol β) (.id ℝ V) (.id ℝ V) (b s) (b t))
        (complexSigns A A') (σ s t) := by
  simp only [MetricBundle.evolution_eq_lineOperator] at hC
  obtain ⟨ρ, hρ, h⟩ := MetricBundle.exists_isMultiple_complexSigns F.isIdentification_translate hA
    hA' hAA hAA' (β := fun s : C => b s) (fun s => hσ.isInvertible s) (fun s => hC s s.2)
      (σ := fun s t => σ s t) (fun s t => hσ.orients s t) fun r s t => hσ.multiplies r s t
  exact ⟨_, (h ⟨s, hs⟩ ⟨t, ht⟩).symm (by rw [mul_mul_mul_comm, hρ, hρ, one_mul])⟩

end Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {Y : N → V →L[ℝ] V} (hY : IsComplexField F β Y)

namespace IsComplexField

/-- The complex structure in terms of the time. -/
theorem coeFn_sliceEquiv_lpI (f : Lp V 2 T.cylinder.volume) :
    F.sliceEquiv (hY.lpI f) =ᵐ[volume] fun t => hY.term (F.sliceEquiv f t) :=
  F.coeFn_sliceEquiv_sliceTerm (.const ℝ hY.term) f

theorem lpI_comp_lpI : hY.lpI ∘L hY.lpI = -.id ℝ (Lp V 2 T.cylinder.volume) := by
  refine ContinuousLinearMap.ext fun f => F.sliceEquiv.injective (Lp.ext ?_)
  have h0 : F.sliceEquiv (-f) = -F.sliceEquiv f := map_neg _ f
  filter_upwards [hY.coeFn_sliceEquiv_lpI (hY.lpI f), hY.coeFn_sliceEquiv_lpI f,
    Lp.coeFn_neg (F.sliceEquiv f)] with t h1 h2 h3
  exact h1.trans ((congrArg hY.term h2).trans ((DFunLike.congr_fun hY.term_comp_term _).trans
    (h3.symm.trans (congrArg (fun g : Lp (Completion (SmoothSection F)) 2 volume => g t) h0.symm))))

theorem jetsI_comp_jetsI : hY.jetsI ∘L hY.jetsI = -.id ℝ F.cylinder.jets := by
  refine ContinuousLinearMap.ext fun K => F.cylinder.injective_jetValue ?_
  exact (hY.jetValue_jetsI _).trans ((congrArg hY.lpI (hY.jetValue_jetsI K)).trans
    ((DFunLike.congr_fun hY.lpI_comp_lpI _).trans (map_neg F.cylinder.jetValue K).symm))

/-- **Evolution operators** are complex linear if those over the slices are so. -/
theorem evolution_comp_jetsI (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)}
    (hb : ∀ t, hY.IsLinearTerm hβ (b t)) :
    F.evolution β b ∘L hY.jetsI = hY.lpI ∘L F.evolution β b := by
  have h := hY.evolution_jetsI (b := b) hβ hs hcl hb
  exact ContinuousLinearMap.ext h

end IsComplexField

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U₀ : Submodule ℝ X}
  {Φ : U₀ →ₗ[ℝ] ℝ → SmoothSection F} {φ : ℝ → ℝ}
  {b : ℝ →ᵇ Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F)} {D J : X → X}
  {Q₀ : Set (X → ℝ)} {c : Border X X}

/-- **Complex borders** of complex linear evolution equations have the sign one. -/
theorem IsSquareSpace.hasSign_complexSigns (h : IsSquareSpace Φ φ) (hφ : ContDiff ℝ ∞ φ)
    (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hb : ∀ t, hY.IsLinearTerm hβ (b t)) (hL : (F.evolution β b).IsFredholm)
    (hD : (h.weakSpaces hφ).Realises D (F.evolution β b))
    (hJ : ∀ u : U₀, ∃ v : U₀, v = J u ∧ ∀ t, Φ v t = hY.sections (Φ u t))
    (hc : c.IsComplexFraming D J J U₀ U₀ Q₀) :
    (h.weakSpaces hφ).HasSign (F.evolution β b) (complexSigns hY.jetsI hY.lpI) c 1 := by
  refine hD.hasSign_complexSigns hL hY.jetsI_comp_jetsI hY.lpI_comp_lpI
    (hY.evolution_comp_jetsI hβ hs hcl hb) hY.jetValue_jetsI (fun u => ?_) hc
  obtain ⟨v, hv, hv'⟩ := hJ u
  refine ⟨v, hv, F.sliceEquiv.injective (Lp.ext ?_)⟩
  filter_upwards [h.coeFn_sliceEquiv_value hφ v, h.coeFn_sliceEquiv_value hφ u,
    hY.coeFn_sliceEquiv_lpI ((h.weakSpaces hφ).value u)] with t h1 h2 h3
  rw [h1, h3, h2, map_smul, hY.term_coe, hv']

end FurtherProofs.InstantonKnot
