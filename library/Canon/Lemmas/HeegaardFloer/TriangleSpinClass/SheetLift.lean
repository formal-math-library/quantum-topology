/-
Sheets over a handlebody.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Lifts
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift
import Canon.Lemmas.HeegaardFloer.TriangleSpinClass.NormalField

/-!
# Sheets over a handlebody

A family of frames over a handlebody, or over its product with the interval, is a sheet: its complex
tangencies have a continuous positive normal with given values on a closed set, and this lifts to
spinors.

## Main results

* `FloerAnalysis.TriangleSpinClass.exists_isSheet_below`: sheets over a handlebody.
* `FloerAnalysis.TriangleSpinClass.exists_isSheet_prod`: sheets over its product with the interval.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis.SpinClass PoleDegree

noncomputable section

namespace FloerAnalysis.TriangleSpinClass

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A positive normal is not zero. -/
theorem IsNormal.ne_zero {x : X} {J : TangentSpace (𝓡∂ 4) x →L[ℝ] TangentSpace (𝓡∂ 4) x}
    {ℓ : ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) x} {n : ℝ × ℂ} (h : IsNormal J ℓ n) : n ≠ 0 := by
  rintro rfl
  exact h.1 0 (by rw [map_zero, map_zero])

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {w : ∀ q : M, TangentSpace (𝓡 3) q} {g : ℕ} {B : Set M}

/-- Vectors without zeros over a handlebody lift to spinors. -/
theorem exists_lift_below (F : LowerFlow w g) (hB : F.below = B) {n : B → ℝ × ℂ}
    (hn : Continuous n) (h0 : ∀ a, n a ≠ 0) :
    ∃ s : B → ℂ × ℂ, Continuous s ∧ ∀ a, IsSpinor (n a) (s a) ∧ s a ≠ 0 := by
  subst hB
  have he (a : F.below) : extend Subtype.val n 0 a.1 = n a :=
    Subtype.val_injective.extend_apply _ _ _
  obtain ⟨s, hs, h⟩ := FloerTheory.NegativeDefinite.exists_lift_below_of_continuousOn F
    (n := extend Subtype.val n 0)
    (continuousOn_iff_continuous_domRestrict.2 (hn.congr fun a => (he a).symm))
    fun q hq => (he ⟨q, hq⟩).trans_ne (h0 _)
  exact ⟨_, continuousOn_iff_continuous_domRestrict.1 hs, fun a => he a ▸ h a a.2⟩

/-- Vectors without zeros over the product of a handlebody with the interval lift to spinors. -/
theorem exists_lift_prod (F : LowerFlow w g) (hB : F.below = B) {n : B × unitInterval → ℝ × ℂ}
    (hn : Continuous n) (h0 : ∀ a, n a ≠ 0) :
    ∃ s : B × unitInterval → ℂ × ℂ, Continuous s ∧ ∀ a, IsSpinor (n a) (s a) ∧ s a ≠ 0 := by
  obtain ⟨s₁, hs₁, h₁⟩ := exists_lift_below F hB (hn.comp (Continuous.prodMk_left 0))
    fun a => h0 (a, 0)
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  let : PseudoMetricSpace M := TopologicalSpace.pseudoMetrizableSpacePseudoMetric M
  have : CompactSpace B := isCompact_iff_compactSpace.1 (hB ▸ F.isClosed_below.isCompact)
  let r : ℝ × B × unitInterval → B × unitInterval := fun p =>
    (p.2.1, unitInterval.symm (projIcc 0 1 zero_le_one p.1) * p.2.2)
  have hr : Continuous r := by fun_prop
  obtain ⟨s, hs, h, -⟩ := exists_lift_rel isCompact_univ (hn.comp hr).continuousOn
    (fun p _ => h0 (r p)) (hs₁.comp continuous_fst).continuousOn fun a _ => by
      simpa [r] using h₁ a.1
  exact ⟨s, continuousOn_univ.1 hs, fun a => by simpa [r] using h a trivial⟩

variable [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {S : AlmostComplexPair oX}

/-- **Sheets over a handlebody**, with given normals on a closed set. -/
theorem exists_isSheet_below (F : LowerFlow w g) (hB : F.below = B) {p : B → X}
    {ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)}
    (hℓ : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X))
    (hi : ∀ a, Injective (ℓ a)) (hp : ∀ a, p a ∉ S.punctures) {u : B → ℝ × ℂ} {K : Set B}
    (hK : IsClosed K) (hu : Continuous u) (huK : ∀ a ∈ K, IsNormal (S.J (p a)) (ℓ a) (u a)) :
    ∃ (n : B → ℝ × ℂ) (s : B → ℂ × ℂ), IsSheet S p ℓ n s ∧ EqOn n u K := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 (hB ▸ F.isClosed_below.isCompact)
  obtain ⟨n, hn, hn', hnK⟩ := exists_isNormal_eqOn hℓ hi hp hK hu huK
  obtain ⟨s, hs, h⟩ := exists_lift_below F hB hn fun a => (hn' a).ne_zero
  exact ⟨n, s, ⟨hℓ, hi, hp, hn, hn', hs, h⟩, hnK⟩

/-- **Sheets over the product of a handlebody with the interval**, with given normals on a closed
set. -/
theorem exists_isSheet_prod (F : LowerFlow w g) (hB : F.below = B) {p : B × unitInterval → X}
    {ℓ : ∀ a, ℝ × ℂ →L[ℝ] TangentSpace (𝓡∂ 4) (p a)}
    (hℓ : ∀ y, Continuous fun a => (⟨p a, ℓ a y⟩ : TangentBundle (𝓡∂ 4) X))
    (hi : ∀ a, Injective (ℓ a)) (hp : ∀ a, p a ∉ S.punctures) {u : B × unitInterval → ℝ × ℂ}
    {K : Set (B × unitInterval)} (hK : IsClosed K) (hu : Continuous u)
    (huK : ∀ a ∈ K, IsNormal (S.J (p a)) (ℓ a) (u a)) :
    ∃ (n : B × unitInterval → ℝ × ℂ) (s : B × unitInterval → ℂ × ℂ),
      IsSheet S p ℓ n s ∧ EqOn n u K := by
  have : CompactSpace B := isCompact_iff_compactSpace.1 (hB ▸ F.isClosed_below.isCompact)
  obtain ⟨n, hn, hn', hnK⟩ := exists_isNormal_eqOn hℓ hi hp hK hu huK
  obtain ⟨s, hs, h⟩ := exists_lift_prod F hB hn fun a => (hn' a).ne_zero
  exact ⟨n, s, ⟨hℓ, hi, hp, hn, hn', hs, h⟩, hnK⟩

end FloerAnalysis.TriangleSpinClass

end
