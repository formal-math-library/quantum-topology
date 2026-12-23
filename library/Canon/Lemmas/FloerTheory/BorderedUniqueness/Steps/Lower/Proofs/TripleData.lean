/-
Lemmas only: data of the glued triple of a half slide.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Proofs.GluedTripleData

/-!
# Data of a half slide

A family over the triangle on the right scales to a family of the glued triple of a half slide
for data inside those given at its second and third vertex.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.exists_lowerTripleData`: the data.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withTriple)
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Data of a half slide.**  A family of the right pieces scales to one of the glued triple of a
half, for data inside two given ones with the same marks. -/
theorem exists_lowerTripleData {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}
    (h : IsLowerTriple b b') {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hw : gluedBasepoint L H ∈ M)
    (hoff : Disjoint M (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper))
    (hmeet : ∀ p ∉ ⋃ j, ⋃ k, range (h.glued.curve j k),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ k, range (h.glued.curve j k))ᶜ p)
    {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V)
    (hVM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : (gluedBased L H).Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {P : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hP : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (P k))
    (hPK : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ p ∈ points z, p ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, P k s z v = Complex.I • v)
    {T : ℝ} {a₁ a₂ a₃ : Fin H.genus → Set (gluedBased L H).Surface}
    {KR : EndomorphismFamily 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hKR : IsTriangleFamily (S := (gluedBased L H).Surface) a₁ a₂ a₃ M V g (P 0) (P 1) (P 2) T KR)
    (hKRK : ∀ z ∈ puncturedTriangle, ∀ y : SymmetricProductSpace (gluedBased L H).Surface H.genus,
      (∃ p ∈ points y, p ∉ rightCore L H) → ∀ v : Fin H.genus → ℂ, KR z y v = Complex.I • v)
    {χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk ''
      {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁)
    (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
    (hV₁M : ∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0)
    (E : AnalyticData h.source) (E' : AnalyticData h.target)
    (hE : E.marked = M) (hE' : E'.marked = M) :
    let Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun k =>
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (P k)
    let F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun z =>
      blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (KR z)
    ∃ Δ : MultiAnalyticData h.glued,
      Δ.marked = M ∧ Δ.nearDiagonal ⊆ E.nearDiagonal ∧ Δ.nearDiagonal ⊆ E'.nearDiagonal ∧
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Q k)) ∧
      IsTriangleFamily (range ∘ h.glued.curve 0) (range ∘ h.glued.curve 1)
        (range ∘ h.glued.curve 2)
        Δ.marked Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) T F := by
  obtain ⟨-, -, hEo, hEd, hEM, -⟩ := E.isData
  obtain ⟨-, -, hEo', hEd', hEM', -⟩ := E'.isData
  exact exists_gluedTripleData_of_families hM hw hoff hmeet hVo hV hVM hg hP hPK hKR hKRK
    hχ hχI hV₁o hV₁ hV₁C hV₁M hχ0 hEo hEo' hEd hEd' (hE ▸ hEM) (hE' ▸ hEM')

end FloerTheory.BorderedUniqueness.Lower

end
