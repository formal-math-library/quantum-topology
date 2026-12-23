import Canon.Bridge.Proofs.Surface.DehnLickorish.Reduction
import Canon.Lemmas.BordismPresentation.ModularFunctor.HomeomorphPreservesAt
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Action.HumphriesHomeomorph
import Canon.Surface.Wajnryb.Proofs.HomeoConjugation
import Canon.Surface.Wajnryb.Proofs.Stabiliser.ModelGeneration

/-!
# The standard curves and Humphries systems

`Canon.StandardSurface.stdCurve` is one family of curves on the standard surface of genus `g`: rims
of the holes and ovals over the gaps in turn, and a circle round two holes.  The official notion
`Surface.IsHumphriesSystem` asks any family of curves to cross in Humphries' pattern.  The standard
family does so in every genus, and on a closed oriented surface every family that does is its image
under a homeomorphism, up to isotopy of the curves.

## Main results

* `Published2.Links.HumphriesSystem.isHumphriesSystem_stdCurve`: the standard curves form a system.
* `Published2.Links.HumphriesSystem.exists_isHumphriesSystem_iff`: up to isotopy there is no other.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Published2.Links.HumphriesSystem

open Canon.StandardSurface Surface
open Canon.HandlebodyProfile (Surface)

/-- The two curves of the standard torus cross once. -/
theorem crossOnce_stdCurve_one : CrossOnce (stdCurve 1 1) (stdCurve 1 2) := by
  rw [show 1 = 2 * 0 + 1 from rfl, stdCurve_odd, show 2 = 2 * 1 from rfl, stdCurve_even _ one_pos]
  exact (crossOnce_gapOval_rimCircle le_rfl one_pos one_pos (.inr rfl)).symm

/-- Each of two simple closed curves of the standard surface that cross once is non-separating. -/
theorem isNonseparatingCurve_of_crossOnce {g : ℕ} {a b : Set (Surface g)}
    (ha : IsSimpleClosedCurve a) (hb : IsSimpleClosedCurve b) (h : CrossOnce a b) :
    IsNonseparatingCurve a := by
  have := (closedOriented g).isOfType.connectedSpace
  refine ⟨ha, ?_, isPreconnected_compl_of_crossOnce (fun x => ?_) ha hb h⟩
  · obtain ⟨φ, -, -, hφ, -⟩ := h
    exact ⟨φ (0, 1), fun hm => one_ne_zero (hφ.subset hm : (1 : ℝ) = 0)⟩
  · obtain ⟨Φ, hx⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hx⟩

/-- **The standard curves form a Humphries system**, in every genus. -/
theorem isHumphriesSystem_stdCurve (g : ℕ) : IsHumphriesSystem g (stdCurve g) := by
  obtain rfl | rfl | hg : g = 0 ∨ g = 1 ∨ 2 ≤ g := by omega
  · exact ⟨by simp [humphriesIndices], by simp [humphriesIndices], by simp [humphriesIndices]⟩
  · have hmem : ∀ i ∈ humphriesIndices 1, i = 1 ∨ i = 2 := fun i hi => by
      simp only [humphriesIndices, Nat.not_ofNat_le_one, if_false, Finset.mem_Icc] at hi
      omega
    have h₁ : IsSimpleClosedCurve (stdCurve 1 1) := isSimpleClosedCurve_rimCircle 1 0
    have h₂ : IsSimpleClosedCurve (stdCurve 1 2) := isSimpleClosedCurve_gapOval le_rfl one_pos
    have hx := crossOnce_stdCurve_one
    refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_, fun i hi j hj hne hij => ?_⟩
    · rcases hmem i hi with rfl | rfl
      exacts [isNonseparatingCurve_of_crossOnce h₁ h₂ hx,
        isNonseparatingCurve_of_crossOnce h₂ h₁ hx.symm]
    · rcases hmem i hi with rfl | rfl <;> rcases hmem j hj with rfl | rfl
      exacts [absurd hij (by simp [humphriesMeets]), hx, hx.symm,
        absurd hij (by simp [humphriesMeets])]
    · refine absurd ?_ hij
      have := hmem i hi
      have := hmem j hj
      simp only [humphriesMeets]
      omega
  · exact Canon.StandardSurface.isHumphriesSystem_stdCurve hg

/-- A Humphries system of genus one is a chain of two curves. -/
theorem isCurveChain_of_genus_one {X : Type*} [TopologicalSpace X] {c : ℕ → Set X}
    (hc : IsHumphriesSystem 1 c) : IsCurveChain fun i : Fin (2 * 1) => c (i + 1) := by
  have hmem : ∀ i : Fin (2 * 1), (i : ℕ) + 1 ∈ humphriesIndices 1 := fun i => by
    simp only [humphriesIndices, Nat.not_ofNat_le_one, if_false, Finset.mem_Icc]
    omega
  exact ⟨fun i => (hc.isNonseparatingCurve _ (hmem i)).1,
    fun i j hij => hc.crossOnce _ (hmem i) _ (hmem j) (.inl ⟨by omega, by omega⟩),
    fun i j hij => by omega⟩

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {g : ℕ}

/-- Two Humphries systems on closed oriented surfaces of one genus are carried onto one another by
an orientation-preserving homeomorphism, each curve up to isotopy. -/
theorem exists_homeomorph (Sg : ClosedOriented S g) (Sg' : ClosedOriented S' g) {c : ℕ → Set S}
    {c' : ℕ → Set S'} (hc : IsHumphriesSystem g c) (hc' : IsHumphriesSystem g c') :
    ∃ h : S ≃ₜ S', Sg.orientation.HomeomorphPreserves Sg'.orientation h ∧
      ∀ i ∈ humphriesIndices g, IsotopicWithCompactSupport (h '' c i) (c' i) := by
  obtain rfl | rfl | hg : g = 0 ∨ g = 1 ∨ 2 ≤ g := by omega
  · obtain ⟨D, hD⟩ := Sg.exists_diffeomorph_preserves Sg'
    exact ⟨D.toHomeomorph,
      (BordismPresentation.ModularFunctor.preserves_iff_homeomorphPreserves D).1 hD,
      by simp [humphriesIndices]⟩
  · obtain ⟨h, hh, hi⟩ := Sg.exists_homeomorph_chain Sg' le_rfl (isCurveChain_of_genus_one hc)
      (isCurveChain_of_genus_one hc')
    refine ⟨h, hh, fun i hm => ?_⟩
    simp only [humphriesIndices, Nat.not_ofNat_le_one, if_false, Finset.mem_Icc] at hm
    rw [hi i hm.1 hm.2]
    exact .refl _
  · exact Sg.exists_homeomorph_humphries Sg' hg hc hc'

/-- **Humphries systems are the standard curves**: the families of subsets of a closed oriented
surface of genus `g` that are isotopic, curve by curve, to a Humphries system are those isotopic to
an image of the standard curves under an orientation-preserving homeomorphism. -/
theorem exists_isHumphriesSystem_iff (Sg : ClosedOriented S g) (c : ℕ → Set S) :
    (∃ a, IsHumphriesSystem g a ∧
        ∀ i ∈ humphriesIndices g, IsotopicWithCompactSupport (a i) (c i)) ↔
      ∃ h : Surface g ≃ₜ S, (closedOriented g).orientation.HomeomorphPreserves Sg.orientation h ∧
        ∀ i ∈ humphriesIndices g, IsotopicWithCompactSupport (h '' stdCurve g i) (c i) := by
  constructor
  · rintro ⟨a, ha, hac⟩
    obtain ⟨h, hh, hi⟩ := exists_homeomorph (closedOriented g) Sg (isHumphriesSystem_stdCurve g) ha
    exact ⟨h, hh, fun i hg => (hi i hg).trans (hac i hg)⟩
  · rintro ⟨h, -, hi⟩
    exact ⟨_, (isHumphriesSystem_stdCurve g).image h, hi⟩

end Published2.Links.HumphriesSystem

end
