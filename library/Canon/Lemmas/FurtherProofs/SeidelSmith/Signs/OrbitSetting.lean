/-
The setting of oriented spaces of orbits for a straight pair.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitSetting
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.OrbitChart
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.FlatCharts
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.NearbyClasses

/-!
# Oriented spaces of orbits for a straight pair

A tamed path for two closed straight subsets with framings gives the setting in which the orbits of
the discs of a class are oriented, and regular discs are small sections of chart families.

## Main results

* `SeidelSmith.IsStraightPair.isStraightJoining`: the path, constant in time.
* `SeidelSmith.IsStraightPair.isOrbitSetting`: the setting.
* `SeidelSmith.IsStraightPair.exists_small_regular_chart`: the chart families.
-/

open Set HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith.IsStraightPair

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {x y : X} (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
include hT hJ

/-- A tamed path has straightenings along both subsets. -/
theorem isStraightJoining (S : ℝ) : Continuation.IsStraightJoining Tα Tβ (fun _ => J) S :=
  ⟨hJ.isTamedJoining S, fun _ _ hz => hT.exists_straightening_fst hJ hz,
    fun _ _ hz => hT.exists_straightening_snd hJ hz⟩

/-- **The setting for orienting the orbits of a class.** -/
theorem isOrbitSetting (hα : IsClosed Tα) (hβ : IsClosed Tβ) {F : FramedTori (d := d) Tα Tβ}
    (hF : F.ExtendsLocally) {p : ℝ≥0∞} (hp : 2 < p) (hp' : p ≠ ⊤) (hx : x ∈ Tα ∩ Tβ)
    (hy : y ∈ Tα ∩ Tβ) (φ : WhitneyClass Tα Tβ x y) :
    FarFloer.Signs.IsOrbitSetting p F J 0 φ where
  two_lt := hp
  ne_top := hp'
  extendsLocally := hF
  straight := hT.isStraightJoining hJ 0
  eventually_class _ hu := eventually_whitneyClass_eq (hT.hasFlatCharts hα hβ) hu
  discs _ := fun ⟨_, hw, _, hu⟩ => hT.smooth_disc hJ hx hy hw hu

/-- The derivative of the equation at the section of a disc is the linearised equation. -/
theorem fderiv_equation {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}
    (hc : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R) {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    {ξ : StripSections d p} (hξ : IsSectionOf Φ ρ ξ u) :
    fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ = TR.linearisation Φ J ξ :=
  (GLUA.hasFDerivAt_stripMap_slice hp hp' (hT.isStripCoeff_const hJ hc (EuclideanSpace ℝ (Fin 0)))
    ⟨mem_univ _, hξ.1⟩).fderiv

/-- A regular disc of index `n` is a small section of a chart family in which the equation has
derivative onto with kernel of dimension `n`. -/
theorem exists_small_regular_chart [T2Space X] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) {u : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J x y u)
    {n : ℕ} (hreg : IsRegularOfIndex p Tα Tβ J x y u n) :
    ∃ Φ Ψ V W ρ R r, IsDiscChart Tα Tβ x y Φ Ψ V W ρ R ∧ 2 * r < ρ ∧
      ∃ ξ : StripSections d p, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
        Function.Surjective (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ).ker = n := by
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁⟩ :=
    hT.exists_sectionChart hJ p hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨hsm, hends⟩ :=
    hT.smooth_disc hJ hu.left_mem hu.right_mem hu.isWhitneyDisk hu.isHolomorphicDisk
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hu.isWhitneyDisk hsm hends hξ₁
  obtain ⟨hsurj, -, hdim⟩ := hreg _ _ _ _ _ _ hc ξ hξ
  have he := hT.fderiv_equation hJ hp hp' hc hξ
  exact ⟨Φ, Ψ, V, W, ρ, R, r, hc, hr, ξ, hξ, hsmall, he ▸ hsurj, he ▸ hdim⟩

end SeidelSmith.IsStraightPair
