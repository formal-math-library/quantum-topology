/-
Lemmas only: a family of the right pieces scales to one of a triple of the glued diagram.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerApplications.Based.MultiData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.MarkedData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.ScaledFamily

/-!
# Data of a triple of the glued diagram

For any three crossing families of the glued diagram, a family over the triangle on the right
scales to a family of their triple for data with given marks, inside any two given open sets that
hold the diagonal and the tuples with a mark.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedTripleData_of_families`: the data.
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

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- **Data of a glued triple.**  A family of the right pieces scales to one of the triple of any
three families of the glued diagram, for data with the marks inside two given open sets about the
diagonal and the tuples with a mark. -/
theorem exists_gluedTripleData_of_families
    {a b c : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {ha : IsDiagramFamily (gluedBased L H) a} {hb : IsDiagramFamily (gluedBased L H) b}
    {hc : IsDiagramFamily (gluedBased L H) c}
    {hab : CurveFamily.Crosses (S := (gluedBased L H).Surface) a b}
    {hbc : CurveFamily.Crosses (S := (gluedBased L H).Surface) b c}
    {hac : CurveFamily.Crosses (S := (gluedBased L H).Surface) a c}
    {h3 : circleSet a ∩ circleSet b ∩ circleSet c = ∅}
    {M : Set (GluedSurface L H)} (hM : M.Finite) (hw : gluedBasepoint L H ∈ M)
    (hoff : Disjoint M (circleSet a ∪ circleSet b ∪ circleSet c))
    (hmeet : ∀ p ∉ ⋃ j, ⋃ k, range ((withTriple ha hb hc hab hbc hac h3).curve j k),
      ∃ z ∈ M, z ∈ connectedComponentIn
        (⋃ j, ⋃ k, range ((withTriple ha hb hc hab hbc hac h3).curve j k))ᶜ p)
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
    {Ω Ω' : Set (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)}
    (hEo : IsOpen Ω) (hEo' : IsOpen Ω')
    (hEd : SymmetricProductSpace.mk ''
      {p : Fin (gluedBased L H).d → (gluedBased L H).Surface | ¬ Injective p} ⊆ Ω)
    (hEd' : SymmetricProductSpace.mk ''
      {p : Fin (gluedBased L H).d → (gluedBased L H).Surface | ¬ Injective p} ⊆ Ω')
    (hEM : SymmetricProductSpace.mk ''
      {p : Fin (gluedBased L H).d → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ Ω)
    (hEM' : SymmetricProductSpace.mk ''
      {p : Fin (gluedBased L H).d → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ Ω') :
    let Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun k =>
      blockPath (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (P k)
    let F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
        (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d) := fun z =>
      blockMap (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
        (disjoint_leftPart_rightPart L H) χ (KR z)
    ∃ Δ : MultiAnalyticData (withTriple ha hb hc hab hbc hac h3),
      Δ.marked = M ∧ Δ.nearDiagonal ⊆ Ω ∧ Δ.nearDiagonal ⊆ Ω' ∧
      (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (Q k)) ∧
      IsTriangleFamily
        (range ∘ (withTriple ha hb hc hab hbc hac h3).curve 0)
        (range ∘ (withTriple ha hb hc hab hbc hac h3).curve 1)
        (range ∘ (withTriple ha hb hc hab hbc hac h3).curve 2)
        Δ.marked Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) T F := by
  intro Q F
  obtain ⟨hC, hK⟩ := isCompact_cores (L := L) (H := H)
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  set G := blockNearDiagonal (S := GluedSurface L H) (isOpen_leftPart L H) (isOpen_rightPart L H)
    (disjoint_leftPart_rightPart L H) (leftCore L H) (rightCore L H) V₁ V with hG
  have hGo : IsOpen G := isOpen_blockNearDiagonal _ _ _ hC hCU hK hKW hV₁o hVo
  have hGd : SymmetricProductSpace.mk ''
      {p : Fin (L.genus + H.genus) → GluedSurface L H | ¬ Injective p} ⊆ G :=
    diagonal_subset_blockNearDiagonal _ _ _ hCU hKW hV hV₁
  have hGM : SymmetricProductSpace.mk ''
      {p : Fin (L.genus + H.genus) → GluedSurface L H | ∃ k, p k ∈ M} ⊆ G :=
    divisor_subset_blockNearDiagonal _ _ _ hCU hKW hV₁M fun y _ ⟨p, hp, hpM⟩ => by
      obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective y
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      exact hVM ⟨r, ⟨k, hpM⟩, rfl⟩
  obtain ⟨Δ, hΔM, hΔg, hΔO⟩ := exists_multiData_marked
    (withTriple ha hb hc hab hbc hac h3) hM
    (by rintro _ ⟨_, rfl⟩; exact hw)
    (disjoint_left.2 fun z hz hzc => by
      obtain ⟨j, k, hk⟩ := mem_iUnion₂.1 hzc
      refine disjoint_left.1 hoff hz ?_
      fin_cases j
      exacts [.inl (.inl (mem_iUnion.2 ⟨k, hk⟩)), .inl (.inr (mem_iUnion.2 ⟨k, hk⟩)),
        .inr (mem_iUnion.2 ⟨k, hk⟩)])
    hmeet g hg ((hGo.inter hEo).inter hEo') (subset_inter (subset_inter hGd hEd) hEd')
    (subset_inter (subset_inter hGM hEM) hEM')
  obtain ⟨_, hJΔ⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨-, -, -, hΔd, -⟩ := (hJΔ 0 1).1
  have hχC : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → χ x = 0 := fun x hx => hχ0 x (hV₁C x hx)
  have hoL : IsOpen (X := (gluedBased L H).Surface) (leftPart L H) := isOpen_leftPart L H
  have hoR : IsOpen (X := (gluedBased L H).Surface) (rightPart L H) := isOpen_rightPart L H
  have hC' : IsCompact (X := (gluedBased L H).Surface) (leftCore L H) := hC
  have hK' : IsCompact (X := (gluedBased L H).Surface) (rightCore L H) := hK
  refine ⟨Δ, hΔM, fun z hz => (hΔO hz).1.2, fun z hz => (hΔO hz).2, fun k => ?_, ?_⟩
  · rw [hΔg]
    exact isNearlySymmetricPathFor_of_subset hΔd (fun z hz => (hΔO hz).1.1)
      (isNearlySymmetricPathFor_blockPath hoL hoR (disjoint_leftPart_rightPart L H) hC' hCU hK' hKW
        hg hV (hP k) (hPK k) hχ hχI hχC hV₁ hχ0)
  · rw [hΔg]
    exact isTriangleFamily_blockMap hoL hoR (disjoint_leftPart_rightPart L H) hC' hCU hK' hKW hg hV
      (fun z hz => (hKR.2.1 z hz).1.2) hKRK hχ hχI hχC hV₁ hχ0 hKR (fun z hz => (hΔO hz).1.1)
      (hΔg ▸ (hJΔ 0 1).1) (hΔg ▸ (hJΔ 1 2).1)

end FloerTheory.BorderedUniqueness

end
