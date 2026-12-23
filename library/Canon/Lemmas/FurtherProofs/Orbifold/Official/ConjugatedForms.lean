/-
Forms on bifold bundles of any dimension under isomorphisms.
-/
import Canon.InstantonFloer.Webs.Cobordism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CarriedPath
import Canon.Lemmas.FurtherProofs.Orbifold.Official.CovAdjoint

/-!
# Forms under isomorphisms of bundles

An isomorphism of bifold bundles acts on forms with values in the adjoint bundles by conjugation.
This commutes with the covariant operators.

## Main definition

* `FurtherProofs.Orbifold.Official.conjTwoForm`: two-forms under an isomorphism.

## Main results

* `FurtherProofs.Orbifold.Official.covCurl_conjForm`,
  `FurtherProofs.Orbifold.Official.covAdjoint_conjForm`: the covariant operators.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis GaugeAnalysis.BifoldConnection GaugeAnalysis.TwistedOrientation
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

noncomputable section

namespace FurtherProofs.Orbifold.Official

section Forms

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} {P Q : BifoldBundle A}
  {τ : FrameZeroForm A} {B B' : FrameOneForm A} {i : A.Index} {x : Coord n}

/-- A two-form conjugated by rotations of the frames. -/
def conjTwoForm (τ : FrameZeroForm A) (β : FrameTwoForm A) : FrameTwoForm A :=
  fun i x μ ν => τ i x * β i x μ ν * star (τ i x)

/-- An isomorphism of bundles conjugates two-forms of the first to two-forms of the second. -/
theorem isTwoForm_conjTwoForm (hτ : P.IsBundleIso Q τ) {β : FrameTwoForm A} (hβ : P.IsTwoForm β) :
    Q.IsTwoForm (conjTwoForm τ β) := by
  refine ⟨fun i μ ν => ((hτ.1 i).clm_comp (hβ.1 i μ ν)).clm_comp
      (contDiff_star.comp_contDiffOn (hτ.1 i)), fun i x hx => funext fun μ => funext fun ν => ?_,
    fun i x μ ν => ?_, fun i x μ ν => ?_, fun i j V ψ hψ r hr hf μ ν => ?_⟩
  · simp [conjTwoForm, hβ.2.1 i x hx]
  · simp only [conjTwoForm, star_mul, star_star, hβ.2.2.1 i x μ ν, mul_assoc, neg_mul_end3,
      mul_neg_end3]
  · simp only [conjTwoForm, hβ.2.2.2.1 i x μ ν, neg_mul_end3, mul_neg_end3]
  · have hi := hψ.2.1 hr
    have hc := (hψ.2.2.2.2 r hr).symm
    have hj : A.IsRegularPoint j (ψ r) := ⟨hψ.2.2.1 hr, not_not.1 fun h =>
      ((A.chart_mem_iff i r hi).1 (hc ▸ (A.chart_mem_iff j _ (hψ.2.2.1 hr)).2 h)) hf⟩
    have h1 : Q.transition i j r (ψ r) =
        τ j (ψ r) * P.transition i j r (ψ r) * star (τ i r) := by
      rw [← hτ.2.2 i j r (ψ r) ⟨hi, hf⟩ hj hc, mul_assoc,
        mul_star_of_isRotation (hτ.2.1 i r hi), mul_one]
    have h2 : ∑ a, ∑ b, (jacobian ψ r a μ * jacobian ψ r b ν) • conjTwoForm τ β j (ψ r) a b =
        τ j (ψ r) * (∑ a, ∑ b, (jacobian ψ r a μ * jacobian ψ r b ν) • β j (ψ r) a b) *
          star (τ j (ψ r)) := by
      simp only [conjTwoForm, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3]
    rw [h2, h1, conjTwoForm]
    simp only [mul_assoc]
    rw [← mul_assoc (star (τ j (ψ r))), (hτ.2.1 j _ hj.1).1, one_mul,
      ← mul_assoc (∑ a, ∑ b, _), hβ.2.2.2.2 i j V ψ hψ r hr hf μ ν, ← mul_assoc (star (τ i r)),
      (hτ.2.1 i r hi).1, one_mul]
    simp only [mul_assoc]

section

variable (hτ : P.IsBundleIso Q τ) (hx : x ∈ A.domain i)
include hτ hx

/-- The rotations of an isomorphism near a point of a chart. -/
private theorem eventually_isRotation :
    DifferentiableAt ℝ (τ i) x ∧ ∀ᶠ y in 𝓝 x, IsRotation (τ i y) :=
  ⟨((hτ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp),
    eventually_of_mem ((A.isOpen_domain i).mem_nhds hx) fun y hy => hτ.2.1 i y hy⟩

variable (hc : Carries τ B B')
include hc

/-- **The curvature** of corresponding connections. -/
theorem curvature_eq_conj (hB : P.IsConnection B) (hB' : Q.IsConnection B') (μ ν : Fin n) :
    curvature B' i x μ ν = τ i x * curvature B i x μ ν * star (τ i x) := by
  rw [← curvature_mul_of_carries hτ.1 hB.1 hB'.1 hc hx μ ν, mul_assoc,
    mul_star_of_isRotation (hτ.2.1 i x hx), mul_one]

variable {b : FrameOneForm A} (hb : P.IsOneForm b)
include hb

/-- **The covariant exterior derivative** at corresponding connections. -/
theorem covCurl_conjForm (μ ν : Fin n) :
    covCurl B' (conjForm τ b) i x μ ν = τ i x * covCurl B b i x μ ν * star (τ i x) := by
  obtain ⟨h1, h2⟩ := eventually_isRotation hτ hx
  have e (C a : FrameOneForm A) (κ η : Fin n) : covCurl C a i x κ η =
      covAt (C i) κ (fun y => a i y η) x - covAt (C i) η (fun y => a i y κ) x := by
    simp only [covCurl, covAt]
    abel
  have d (κ) : DifferentiableAt ℝ (fun y => b i y κ) x :=
    ((hb.1 i κ).contDiffAt ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  rw [e, e, mul_sub, sub_mul]
  exact congrArg₂ (· - ·) (covAt_conj h1 h2 (d ν) (hc i x hx μ)) (covAt_conj h1 h2 (d μ)
    (hc i x hx ν))

/-- **The adjoint of the covariant derivative** at corresponding connections. -/
theorem covAdjoint_conjForm (g : BifoldMetric A) :
    covAdjoint g B' (conjForm τ b) i x = τ i x * covAdjoint g B b i x * star (τ i x) := by
  obtain ⟨h1, h2⟩ := eventually_isRotation hτ hx
  have e (κ) : raised g (conjForm τ b) i κ = fun y => τ i y * raised g b i κ y * star (τ i y) :=
    funext fun y => by
      simp only [raised, conjForm, Finset.mul_sum, Finset.sum_mul, mul_smul_end3, smul_mul_end3]
  have d (κ) : DifferentiableAt ℝ (raised g b i κ) x :=
    ((contDiffOn_raised (g := g) hb i κ).contDiffAt
      ((A.isOpen_domain i).mem_nhds hx)).differentiableAt (by simp)
  show -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, covAt (B' i) κ (raised g (conjForm τ b) i κ) x) =
    τ i x * -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ κ, covAt (B i) κ (raised g b i κ) x) *
      star (τ i x)
  simp only [e, covAt_conj h1 h2 (d _) (hc i x hx _), mul_neg_end3, neg_mul_end3, Finset.mul_sum,
    Finset.sum_mul, mul_smul_end3, smul_mul_end3]

end

end Forms

/-- **The self-dual part** of a conjugated two-form. -/
theorem selfDualPart_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S : Set (ℝ × M)} {A : BifoldAtlas 4 (𝓘(ℝ, ℝ).prod I) (ℝ × M) S}
    (g : BifoldMetric A) {β β' : FrameTwoForm A} {i : A.Index} {x : Coord 4} {T : End3}
    (h : ∀ μ ν, β' i x μ ν = T * β i x μ ν * star T) (μ ν : Fin 4) :
    selfDualPart g β' i x μ ν = T * selfDualPart g β i x μ ν * star T := by
  simp only [selfDualPart, starFour, h, Finset.mul_sum, Finset.sum_mul, mul_smul_end3,
    smul_mul_end3, mul_add, add_mul]

end FurtherProofs.Orbifold.Official
