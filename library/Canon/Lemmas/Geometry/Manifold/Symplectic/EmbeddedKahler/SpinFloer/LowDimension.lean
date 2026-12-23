/-
Spin submanifolds that are compact and simply connected, and rigid strips, in dimension below two.
-/
import Canon.Lemmas.ComplementaryLemmas.SingleEndPoint
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Glue
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Geometry.Manifold.Symplectic.EmbeddedKahler.SpinFloer.Basic

/-!
# Dimensions below two

No compact simply connected manifold has dimension one.  In dimension zero no strip is rigid: the
operators have index zero, not one.

## Main results

* `SpinFloer.SpinSubmanifold.eq_zero_or_two_le`: the dimensions of compact simply connected
  submanifolds.
* `SpinFloer.signedCount_eq_zero`, `SpinFloer.stripCount_eq_zero`: dimension zero.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open scoped Manifold ContDiff

noncomputable section

namespace SpinFloer

/-- A compact Hausdorff manifold of dimension one is not simply connected. -/
theorem not_simplyConnectedSpace_of_dim_one (S : Type*) [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [T2Space S] [CompactSpace S] :
    ¬ SimplyConnectedSpace S := fun _ => by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 1)) S
  rcases OpenArc.nonempty_homeomorph_real_or_circle
    (ComplementaryLemmas.EndPoint.exists_isOpenEmbedding_real (S := S)) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact not_compactSpace_iff.2 inferInstance e.compactSpace
  · exact Circle.not_simplyConnectedSpace e.symm.toHomotopyEquiv.simplyConnectedSpace

variable {d : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- A compact simply connected submanifold has dimension zero or at least two. -/
theorem SpinSubmanifold.eq_zero_or_two_le [T2Space M] {T : Set M} (A : SpinSubmanifold d T)
    (hT : IsCompact T) [SimplyConnectedSpace T] : d = 0 ∨ 2 ≤ d := by
  by_contra! hd
  obtain rfl : d = 1 := by omega
  have he := A.isSmoothEmbedding.isEmbedding
  let e : A.S ≃ₜ T := he.toHomeomorph.trans (.setCongr A.range_eq)
  have := he.t2Space
  have := isCompact_iff_compactSpace.1 hT
  have := e.symm.compactSpace
  exact not_simplyConnectedSpace_of_dim_one A.S e.toHomotopyEquiv.simplyConnectedSpace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin 0 → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin 0 → ℂ) ∞ M] {T₀ T₁ : Set M}

/-- In dimension zero no operator has a framing with no unknown and one equation. -/
theorem not_isFraming_of_dim_zero {D : (ℝ × ℝ → Fin 0 → ℂ) → ℝ × ℝ → Fin 0 → ℂ}
    {b : StripBorder 0} (hm : b.m = 0) (hn : b.n = 1) :
    ¬ b.IsFraming D (stripSections 0) (stripTargets 0) (stripForms 0) := fun h => by
  have h := IsFraming.even_of_dim_zero rfl
    ⟨fun _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩ h
  simp [hm, hn] at h

/-- In dimension zero there are no rigid strips to count. -/
theorem signedCount_eq_zero {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) M)}
    (o : CoherentOrientation 𝒥 T₀ T₁) (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) M)
    (x y : ↥(T₀ ∩ T₁)) (P : WhitneyClass T₀ T₁ (x : M) y → Prop) :
    o.signedCount J x y P = 0 := by
  have h {φ : WhitneyClass T₀ T₁ (x : M) y} {O ε} : ¬ o.HasDiskSign J φ O ε := by
    rintro ⟨-, -, _, -, _, _, -, -, -, hm, hn, hb, -⟩
    exact not_isFraming_of_dim_zero hm hn hb
  simp [CoherentOrientation.signedCount, CoherentOrientation.diskSign, h]

/-- In dimension zero there are no rigid strips to count with the signs of spin structures. -/
theorem stripCount_eq_zero {A₀ : SpinSubmanifold 0 T₀} {A₁ : SpinSubmanifold 0 T₁} (c : Caps A₀ A₁)
    (sgn : (ℝ × ℝ → (Fin 0 → ℂ) →L[ℝ] (Fin 0 → ℂ)) → StripBorder 0 → ℤ)
    (J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) M) (x y : ↥(T₀ ∩ T₁)) : stripCount c sgn J x y = 0 := by
  have h {φ : WhitneyClass T₀ T₁ (x : M) y} {O ε} : ¬ HasStripSign c sgn J φ O ε := by
    rintro ⟨-, _, -, _, _, -, -, -, hm, hn, hb, -⟩
    exact not_isFraming_of_dim_zero hm hn hb
  simp [stripCount, stripSign, h]

end SpinFloer
