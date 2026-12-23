/-
The elliptic estimates of the operators over the cylinder over the three-sphere.
-/
import Canon.InstantonFloer.Orientation.TrajectorySign
import Canon.Lemmas.FurtherNotions.ProductSolutions.Sections
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.EndNeck
import Canon.Lemmas.FurtherProofs.SingularCobordism.GradientNorm
import Canon.Lemmas.FurtherProofs.SingularForms.CylinderCobordism

/-!
# Elliptic estimates over the cylinder over the three-sphere

The three-sphere with a metric which has cone angle `π` along a link is an orbifold.  Elliptic
operators over the cylinder over it and the covariant derivative bound each other on smooth sections
with compact support over the complement of the link and the arc.

## Main result

* `FurtherProofs.Orbifold.IsSphere.exists_le_of_isClosure`: **the elliptic estimates**.
-/

open scoped Manifold Quaternion NNReal
open SingularInstanton MeasureTheory
open SingularInstanton.SobolevData (IsClosure)
open FurtherProofs.InstantonKnot (ImaginaryForm consForm imaginaryPair readPair
  readPath_productGram)

namespace FurtherProofs.Orbifold.IsSphere

set_option maxSynthPendingDepth 3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram}
  {A₀ : Form} {r : X → ℍ[ℝ]}

/-- **The elliptic estimates** over the cylinder. -/
theorem exists_le_of_isClosure (h : IsSphere V G A₀ R F r) {ε : ℝ}
    {A : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε
      (Lp (ImaginaryForm 4) 2 T.cylinder.volume)}
    (hA : ∀ u ∈ A.space, ∀ y, A.Is u y ↔ ∀ᵐ p ∂T.cylinder.volume,
      (imaginaryPair (y p)).1 = Real.exp (ε * p.1) • readPair R r (ofClass u p.1) p.2)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {B : (cylinderData V G).SquareSpace (fun u t => pairNorm G (u t)) ε Z} {D : PairPath → PairPath}
    {L : F.cylinder.imaginaryForms.jets →L[ℝ] Z}
    (hD : IsClosure A B F.cylinder.imaginaryForms.jetValue D L) :
    let S := cylinderData V G
    let G₁ : Gram4 := fun _ x => productGram (G x)
    ∃ C : ℝ≥0, ∀ φ ∈ S.testSections,
      S.normSq S.valueNorm ε (toClass (D φ)) ≤
        C * (S.normSq S.norm ε (toClass φ) + S.gradientEnergy G₁ (fun _ => (0, A₀)) ε φ) ∧
      S.gradientEnergy G₁ (fun _ => (0, A₀)) ε φ ≤
        C * (S.normSq S.norm ε (toClass φ) + S.normSq S.valueNorm ε (toClass (D φ))) := by
  have h0 := Supplements.isCobordism_cylinder h
  have hr : T.cylinder.IsExponent fun p : ℝ × X => p.1 := by
    simpa only [one_mul] using (T.isNeckTime_cylinder (mul_one 1)).isExponent
  obtain ⟨P, hP, h1⟩ := h0.exists_gradient hr ε
  refine hD.exists_le hP fun φ hφ J hJ => Eq.trans ?_ (h1 hφ ?_)
  · simp only [SobolevData.gradientEnergy, cylinderData, cobordismSpaces,
      SingularCube.det_productGram]
  · filter_upwards [(hA _ hJ.mem _).1 hJ, h0.readPath_ofClass_toClass hφ] with p e1 e2
    rw [← e2, readPath_productGram, ← map_smul]
    exact ((consForm 3 ℍ[ℝ]).apply_symm_apply _).symm.trans (congrArg (consForm 3 ℍ[ℝ]) e1)

end FurtherProofs.Orbifold.IsSphere
