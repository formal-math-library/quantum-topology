/-
Paths regular at all discs are closed under conjugation.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.MINUS.RegularPath
import Canon.Lemmas.FloerAnalysis.Stab.GlueRegularRecentre
import Canon.Lemmas.HeegaardFloer.Conjugation.Eta
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularDiscs
import Canon.Lemmas.HeegaardFloer.RegularDiscCongr

/-!
# Regular paths under conjugation

Regularity of a disc depends on the path for `0 ≤ s ≤ 1` only.  So, when two paths are conjugate
along an antiholomorphic identification of surfaces that exchanges the two families of circles,
every non-constant disc of the one is regular exactly when every one of the other is.  For
conjugate diagrams with analytic data this is the regularity that the minus complex asks of a
path.

## Main results

* `HeegaardFloer.Conjugation.isRegularDisc_congr_path`: dependence on the path over `[0, 1]`.
* `HeegaardFloer.Conjugation.conjPath_eqOn_of_intertwinesPaths`: conjugate paths there.
* `HeegaardFloer.IsConjugateDiagram.isMinusRegular`: regular paths go to regular paths.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric FloerAnalysis MeasureTheory

noncomputable section

namespace HeegaardFloer.Conjugation

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d d' : ℕ}
  {h : S ≃ₜ S'}

/-- A path intertwined with the negative of the reversed second path is, over `[0, 1]`, the
conjugate of the first. -/
theorem conjPath_eqOn_of_intertwinesPaths (hh : IsAntiBiholomorphic h)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hJJ' : IntertwinesPaths h J fun r x => -J' (1 - r) x) :
    ∀ s ∈ Icc (0 : ℝ) 1, conjPath hh J s = J' s := by
  intro s hs
  obtain ⟨F, hF, hFJ⟩ := hJJ'
  obtain rfl : F = symHomeomorph h d :=
    funext fun t => ((carries_iff_eq h t (F t)).1 (hF t)).symm
  funext y
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective y
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := surjective_symDeriv hh x w
  refine (conjPath_symDeriv hh J s x v).trans ?_
  have e : symDeriv h x (J (1 - s) x v) =
      -(J' (1 - (1 - s)) (symHomeomorph h d x) (symDeriv h x v) : Fin d → ℂ) :=
    hFJ (1 - s) ⟨sub_nonneg.2 hs.2, sub_le_self _ hs.1⟩ x v
  refine (congrArg Neg.neg e).trans ((neg_neg _).trans ?_)
  rw [sub_sub_cancel]

/-- If every non-constant disc between points of the two tori is regular for a path, the same
holds for a conjugate path and the families exchanged by the identification of the surfaces. -/
theorem isRegularDisc_carries (hd : d = d') (hh : IsAntiBiholomorphic h) {a b : Fin d → Set S}
    {a' b' : Fin d' → Set S'} (τ σ : Fin d' ≃ Fin d) (hτ : ∀ i, a' i = h '' b (τ i))
    (hσ : ∀ i, b' i = h '' a (σ i)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hJJ' : IntertwinesPaths h J fun r x => -J' (1 - r) x)
    (hreg : ∀ x ∈ torus a ∩ torus b, ∀ y ∈ torus a ∩ torus b,
      ∀ (φ : WhitneyClass (torus a) (torus b) x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ,
        (∃ z, u z ≠ x) → TR.IsRegularDisc p J (torus a) (torus b) x y u) :
    ∀ x' ∈ torus a' ∩ torus b', ∀ y' ∈ torus a' ∩ torus b',
      ∀ (φ : WhitneyClass (torus a') (torus b') x' y'),
      ∀ u' ∈ moduliSpace 𝓘(ℝ, Fin d' → ℂ) J' (torus a') (torus b') x' y' φ,
        (∃ z, u' z ≠ x') → TR.IsRegularDisc p J' (torus a') (torus b') x' y' u' := by
  subst hd
  have hA : symHomeomorph h d '' torus b = torus a' := image_torus h hτ
  have hB : symHomeomorph h d '' torus a = torus b' := image_torus h hσ
  have hmA : ∀ z, symHomeomorph h d z ∈ torus a' ↔ z ∈ torus b := fun z => by
    rw [← hA, (symHomeomorph h d).injective.mem_set_image]
  have hmB : ∀ z, symHomeomorph h d z ∈ torus b' ↔ z ∈ torus a := fun z => by
    rw [← hB, (symHomeomorph h d).injective.mem_set_image]
  have heq := conjPath_eqOn_of_intertwinesPaths hh hJJ'
  have hint : IntertwinesConjugate (symDiffeomorph hh d) J J' := by
    intro r hr z v
    have e : J' (1 - r) (symHomeomorph h d z) (symDeriv h z v) =
        -(symDeriv h z (J r z v)) := by
      rw [← heq (1 - r) ⟨sub_nonneg.2 hr.2, sub_le_self _ hr.1⟩]
      refine (conjPath_symDeriv hh J (1 - r) z v).trans ?_
      rw [sub_sub_cancel]
    show symDeriv h z (J r z v) = -(J' (1 - r) (symHomeomorph h d z) (symDeriv h z v) : Fin d → ℂ)
    exact ((congrArg Neg.neg e).trans (neg_neg _)).symm
  intro x' hx' y' hy' φ u' hu' hne
  obtain ⟨x, rfl⟩ := (symHomeomorph h d).surjective x'
  obtain ⟨y, rfl⟩ := (symHomeomorph h d).surjective y'
  obtain ⟨u, rfl⟩ := (diskEquiv (symHomeomorph h d)).surjective u'
  obtain ⟨-, hw, -, hhol⟩ := hu'
  have hw' : IsWhitneyDisk (torus a) (torus b) x y u := by
    have h2 := isWhitneyDisk_conjDisk
      ((symHomeomorph h d).symm : C(SymmetricProductSpace S' d, SymmetricProductSpace S d))
      (mapsTo_symm _ hB) (mapsTo_symm _ hA) ((symHomeomorph h d).symm_apply_apply x)
      ((symHomeomorph h d).symm_apply_apply y) hw
    rwa [diskEquiv_apply, conjDisk_conjDisk] at h2
  have hhol' : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u :=
    (isHolomorphicDisk_conjDisk_iff hint).1 hhol
  have hxy : x ∈ torus a ∩ torus b ∧ y ∈ torus a ∩ torus b :=
    ⟨⟨(hmB x).1 hx'.2, (hmA x).1 hx'.1⟩, ⟨(hmB y).1 hy'.2, (hmA y).1 hy'.1⟩⟩
  have hne' : ∃ z, u z ≠ x := by
    obtain ⟨z, hz⟩ := hne
    exact ⟨reflect z, fun e => hz (congrArg (symHomeomorph h d) e)⟩
  exact isRegularDisc_congr_path heq (isRegularDisc_conjPath hh hmA hmB
    (hreg x hxy.1 y hxy.2 _ u ⟨hJ, hw', rfl, hhol'⟩ hne'))

end HeegaardFloer.Conjugation

namespace HeegaardFloer.IsConjugateDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {D D' : AnalyticDiagram o} {h : D.Surface ≃ₜ D'.Surface}

/-- **A path conjugate to a regular one is regular for the minus complex.** -/
theorem isMinusRegular (hh : IsConjugateDiagram D D' h) (hd : 0 < D.genus + 1 - 1)
    (hd' : 0 < D'.genus + 1 - 1) {p : ℝ≥0∞} [Fact (1 ≤ p)] {J : D.StructurePath}
    {J' : D'.StructurePath} (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (hJJ' : IntertwinesPaths h J fun r x => -J' (1 - r) x)
    (hreg : (AnalyticBridge.pointed D hd).IsMinusRegular p J) :
    (AnalyticBridge.pointed D' hd').IsMinusRegular p J' := by
  obtain ⟨τ, hτ⟩ := hh.exists_lower_equiv
  obtain ⟨σ, hσ⟩ := hh.exists_upper_equiv
  intro x y φ u hu hne
  exact Conjugation.isRegularDisc_carries (a := range ∘ D.lower) (b := range ∘ D.upper)
    (a' := range ∘ D'.lower) (b' := range ∘ D'.upper) (by rw [hh.1]) hh.isAntiBiholomorphic τ σ
    (fun i => hh.range_eq_image (hτ i)) (fun i => hh.range_eq_image (hσ i)) hJ hJJ'
    (fun x hx y hy φ u hu => hreg ⟨x, hx⟩ ⟨y, hy⟩ φ u hu) x.1 x.2 y.1 y.2 φ u hu hne

end HeegaardFloer.IsConjugateDiagram
