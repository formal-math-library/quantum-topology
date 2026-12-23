/-
The index of a class of Whitney triangles is the index of its Cauchy-Riemann operators.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerApplications.Signs.Triangle.NormalForm.TriangleIndex
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.ZeroMapTransport
import Canon.Lemmas.FurtherNotions.TriangleIndex.GaugeIndex

/-!
# The triangle index is a Fredholm index

A representative of a class of Whitney triangles is a map of the triangle in the class with a frame
along it that is real on the three tori, and gives a Cauchy-Riemann operator on the sections that
are real on the three edges and decay at the three corners.  This operator has finite dimensional
kernel and cokernel, and its index is the integer `μ` with `IsTriangleIndex`, whatever the
representative and the family of almost complex structures.

The operator is joined to that of the complex structure `i`, which in a gauge is a normal form
whose index is counted by the half turns in the angles of the gauge.  The same count gives the
rotation of the tangent spaces of the tori around the triangle.

## Main results

* `FurtherNotions.TriangleIndex.exists_framing_index`: the index in a gauge.
* `FurtherNotions.TriangleIndex.isTriangleIndex_iff_index_of_framedTriple`: **the index theorem** for
  tori with common frames.
* `FurtherNotions.TriangleIndex.isTriangleIndex_iff_index_of_tamed`: the case of tori without a common
  point.
* `FurtherNotions.TriangleIndex.isTriangleIndex_iff_index_nearlySymmetric`: the case of the families
  whose holomorphic triangles are counted.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily SingularInstanton FloerAnalysis.Orientation
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs
open FarFloer.ContactIndependence (IsOverTriangle triangleSections triangleTargets triangleForms
  triangleOperator)
open FarTopology.InstantonClosed.Cylinder (restrictMap index_eq_of_isFraming)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherNotions.TriangleIndex

variable {d : ℕ}

section Gauge

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {r : StripRep d X}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {F : FramedTriple (d := d) Tα Tβ Tγ}

/-- **The index in a gauge.** The operator of a representative has a framing whose number of
equations less its number of unknowns is the count of half turns in the angles of a gauge along the
representative for the complex structure `i`. -/
theorem exists_framing_index (hF : F.ExtendsLocally) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) :
    ∃ (k : ℤ) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (b : StripBorder d),
      IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G ∧
      b.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
        (triangleForms d) ∧
      (b.n : ℤ) - b.m = ∑ i, ⌊shiftEnd k (F.ac.angle v) i / π⌋ - ∑ i, ⌊F.ab.angle x i / π⌋ -
        ∑ i, ⌊F.bc.angle y i / π⌋ - d := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  have hr₀ := hK.isOverTriangle_scaled hr m0
  have hc₀ := isComplexFamily_scaledFamily_zero K
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0)
    (Jbc := fun _ => K 0) (Jac := fun _ => K 0) hF hr₀ hc₀
  have hL := hK.continuousOn_triangleFieldMap_scaled hF hr
  have hR : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ =>
    (hK.scaled hτ).realises hF (hK.isOverTriangle_scaled hr hτ)
  have hfred : ∀ τ ∈ Icc (0 : ℝ) 1, _ := fun τ hτ =>
    (hK.scaled hτ).isFredholm hF (hK.isOverTriangle_scaled hr hτ)
  obtain ⟨f, hf⟩ := (triangleSpaces d).exists_framing (hR 0 m0) (hfred 0 m0)
  obtain ⟨b, hb⟩ := (triangleSpaces d).exists_framing (hR 1 m1) (hfred 1 m1)
  have e := (triangleSpaces d).index_eq_of_continuousOn hR hfred hL m0 m1
  rw [(triangleSpaces d).index_eq_of_isFraming (hR 0 m0) (hfred 0 m0) hf,
    (triangleSpaces d).index_eq_of_isFraming (hR 1 m1) (hfred 1 m1) hb] at e
  refine ⟨k, G, b, hG, ?_, ?_⟩
  · rwa [hK.triangleOperator_scaled_one hr] at hb
  · obtain ⟨ga, gb, gc⟩ := isGeneric_corners (F := F) hr₀ k
    have hS := hG.isTrianglePotential hr₀ hc₀
    rw [← e, ← index_triangleModelMap ga gb gc hS,
      (triangleSpaces d).index_eq_of_isFraming (realises_triangleModelMap ga gb gc hS)
        (isFredholm_triangleModelMap hS ga gb gc) (hG.isTriangleFraming hr₀ hc₀ hf)]
    rfl

end Gauge

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c : Fin d → Circle → S} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  {x y v : SymmetricProductSpace S d} {r : StripRep d (SymmetricProductSpace S d)}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}

/-- **The index theorem for framed tori.** For a class of Whitney triangles of three crossing
families of smooth circles whose tori have common frames, the Cauchy-Riemann operator of every
representative has finite dimensional kernel and cokernel, and the Maslov index of the class is its
index. -/
theorem isTriangleIndex_iff_index_of_framedTriple (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    {F : FramedTriple (d := d) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))}
    (hF : F.ExtendsLocally)
    (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
    (hr : IsOverTriangle r K ψ) :
    ∃ D : triangleSectionSubmodule d →ₗ[ℝ] triangleTargetSubmodule d,
      (∀ ξ, (D ξ : ℝ × ℝ → Fin d → ℂ) = triangleOperator r K ξ) ∧
      FiniteDimensional ℝ D.ker ∧ FiniteDimensional ℝ (triangleTargetSubmodule d ⧸ D.range) ∧
      ∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ D.index = μ := by
  obtain ⟨k, G, f, hG, hf, hindex⟩ := exists_framing_index hF hK hr
  have hmaps : ∀ ξ ∈ triangleSectionSubmodule d, triangleOperator r K ξ ∈
      triangleTargetSubmodule d := fun ξ hξ => (hK.realises hF hr).mapsTo ⟨ξ, hξ⟩
  obtain ⟨hker, hcoker, hD⟩ := index_eq_of_isFraming (isLinearMap_triangleOperator r K) hmaps hf
  refine ⟨restrictMap (isLinearMap_triangleOperator r K) hmaps, fun _ => rfl, hker, hcoker, ?_⟩
  have hcount := fun μ => triangleIndex_eq_floor (μ := μ) ha hb hc hab hbc hac has hbs hcs
    (hK.isOverTriangle_scaled hr (left_mem_Icc.2 zero_le_one))
    (isComplexFamily_scaledFamily_zero K) hG
  obtain ⟨ν, hν, -⟩ := Polygon.existsUnique_isTriangleIndex ha hb hc hab hbc hac ψ
  have he : (restrictMap (isLinearMap_triangleOperator r K) hmaps).index = ν :=
    hD.trans (hindex.trans (hcount ν hν).symm)
  exact fun μ => ⟨fun h => he.trans ((hcount ν hν).trans (hcount μ h).symm),
    fun h => h ▸ he ▸ hν⟩

/-- **The index theorem.** For a class of Whitney triangles of three crossing families of smooth
circles without a common point of their tori, the Cauchy-Riemann operator of every representative
has finite dimensional kernel and cokernel, and the Maslov index of the class is its index. -/
theorem isTriangleIndex_iff_index_of_tamed (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅)
    (hK : IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K)
    (hr : IsOverTriangle r K ψ) :
    ∃ D : triangleSectionSubmodule d →ₗ[ℝ] triangleTargetSubmodule d,
      (∀ ξ, (D ξ : ℝ × ℝ → Fin d → ℂ) = triangleOperator r K ξ) ∧
      FiniteDimensional ℝ D.ker ∧ FiniteDimensional ℝ (triangleTargetSubmodule d ⧸ D.range) ∧
      ∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ D.index = μ := by
  obtain ⟨F, hF⟩ := exists_framedTriple ha hb hc hab hbc hac has hbs hcs hno
  exact isTriangleIndex_iff_index_of_framedTriple ha hb hc hab hbc hac has hbs hcs hF hK hr

/-- **The families whose holomorphic triangles are counted.** For a family of nearly symmetric
structures over the triangle the Maslov index of a class is the index of the Cauchy-Riemann operator
of every representative. -/
theorem isTriangleIndex_iff_index_nearlySymmetric (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hno : torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅) {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {T : ℝ}
    (hK : IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K)
    (hr : IsOverTriangle r K ψ) :
    ∃ D : triangleSectionSubmodule d →ₗ[ℝ] triangleTargetSubmodule d,
      (∀ ξ, (D ξ : ℝ × ℝ → Fin d → ℂ) = triangleOperator r K ξ) ∧
      FiniteDimensional ℝ D.ker ∧ FiniteDimensional ℝ (triangleTargetSubmodule d ⧸ D.range) ∧
      ∀ μ, IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ μ ↔ D.index = μ :=
  isTriangleIndex_iff_index_of_tamed ha hb hc hab hbc hac has hbs hcs hno
    (isTamedTriangleFamily_of_isTriangleFamily ha hb hc has hbs hcs hK) hr

end FurtherNotions.TriangleIndex
