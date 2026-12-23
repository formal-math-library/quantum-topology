import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.MirrorSigns.Reflection.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Conjugation.ConjugateGenerator

/-!
# Signed counts on the conjugate diagram

A system of orientations of a diagram is mirrored along the reflection of the strip and carried by
the antiholomorphic identification of the symmetric products to a system of the conjugate diagram.
At conjugate paths its signed counts are those of the diagram, up to signs of the generators that
change along the counts.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.MirrorSigns.exists_orientations_conjugate`: the signed
  counts.
-/

open scoped Manifold ContDiff

open Set HeegaardFloer HeegaardFloer.Conjugation
  FurtherProofs.DInvariant.HeegaardFloer.Conjugation HeegaardFloer.ModuliTransport
  HeegaardFloer.NearlySymmetricTransport FloerAnalysis

open FarFloer.Signs (swapPoint)

open FurtherProofs.DInvariant.FarFloer.Sutured (classImage intersectionImage)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.MirrorSigns

/-- The mirrored image of a class is its conjugate class. -/
theorem mirrorClass_classImage {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d : ℕ} {h : S ≃ₜ S'} {a b : Fin d → Set S} {a' b' : Fin d → Set S'}
    (H : IsConjugateCurves h a b a' b') {x y : SymmetricProductSpace S d}
    (φ : WhitneyClass (torus a) (torus b) x y) :
    mirrorClass (classImage (Φ := symDiffeomorph H.anti d) H.image_lower H.image_upper rfl rfl φ) =
      H.classEquiv x y φ := by
  induction φ using Quot.ind with
  | _ u => exact congrArg (Quot.mk _) (Subtype.ext (ContinuousMap.ext fun _ => rfl))

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The signed counts of the conjugate diagram** at the conjugate paths are those of the diagram
up to signs of the sources, which change along the counts. -/
theorem exists_orientations_conjugate (D : AnalyticDiagram o) (or : D.Orientations) :
    ∃ (or' : (conjugateDiagram D).Orientations) (u : D.Generator → ℤˣ),
      ∀ J : D.StructurePath,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J →
        ∀ (x y : (conjugateDiagram D).Generator) (G : Set D.Generator)
          (G' : Set (conjugateDiagram D).Generator) (hx : x ∈ G') (hy : y ∈ G')
          (hx' : (conjugateGenerator D).symm x ∈ G) (hy' : (conjugateGenerator D).symm y ∈ G)
          (n : ℤ),
          integralCoefficients or' (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) G'
              ⟨x, hx⟩ ⟨y, hy⟩ n =
            (u ((conjugateGenerator D).symm x) : ℤ) *
              integralCoefficients or J G ⟨_, hx'⟩ ⟨_, hy'⟩ n ∧
          (integralCoefficients or J G ⟨_, hx'⟩ ⟨_, hy'⟩ n ≠ 0 →
            u ((conjugateGenerator D).symm y) = -u ((conjugateGenerator D).symm x)) := by
  classical
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  have hh := isAntiBiholomorphic_conjugateHomeomorph D
  have H := (isConjugateCurves_conjugateDiagram D).symm
  have T := isConjugateTriple_conjugateDiagram D
  set 𝒥 := {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
  set 𝒦 := {K : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (conjugateDiagram D).Surface (D.genus + 1 - 1)) |
    IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk (S := (conjugateDiagram D).Surface) (d := D.genus + 1 - 1))
      (conjugateDiagram D).nearDiagonal (conjugateDiagram D).metric K}
  have h𝒥 : ∀ J ∈ 𝒥,
      Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J :=
    fun _ hJ => D.isTamedPath hJ
  have h' : MapsTo mirrorPath {K | mirrorPath K ∈ 𝒥} 𝒥 := fun _ hK => hK
  set Ψ := symDiffeomorph H.anti (D.genus + 1 - 1)
  set P : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (conjugateDiagram D).Surface (D.genus + 1 - 1)) →
      EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct := transport Ψ
  have hP : MapsTo P 𝒦 {K | mirrorPath K ∈ 𝒥} := fun _ hK =>
    T.symm.isNearlySymmetricPathFor_conjPath hK
  have hPc : ContinuousOn P 𝒦 := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine ((continuous_mirrorPath.comp ((continuous_conjPath H.anti).comp
      (Continuous.subtype_mk continuous_subtype_val fun K : ↥𝒦 => K.2.1))).congr fun K => ?_)
    exact mirrorPath_mirrorPath (transport Ψ K.1)
  obtain ⟨u, hu⟩ := exists_signs_signedCount_mirroredOrientation or hF h𝒥 h'
  set or₂ := FarFloer.Sutured.pullbackOrientation (d := D.genus + 1 - 1) (Φ := Ψ) H.image_lower
    H.image_upper hP hPc (fun K _ => intertwines_transport Ψ K) (mirroredOrientation or hF h𝒥 h')
  refine ⟨or₂, u, fun J hJ x y G G' hx hy hx' hy' n => ?_⟩
  have hJ' : conjPath hh J ∈ 𝒦 := T.isNearlySymmetricPathFor_conjPath hJ
  have hPJ : transport Ψ (conjPath hh J) = mirrorPath J :=
    (mirrorPath_mirrorPath _).symm.trans (congrArg mirrorPath (conjPath_symm_conjPath hh J))
  set P₁ := fun φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      ((conjugateGenerator D).symm x : D.SymProduct) ((conjugateGenerator D).symm y) =>
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n
  set P₂ := fun φ : WhitneyClass (torus (range ∘ (conjugateDiagram D).lower))
      (torus (range ∘ (conjugateDiagram D).upper)) (x : (conjugateDiagram D).SymProduct) y =>
    AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ (conjugateDiagram D).lower) (range ∘ (conjugateDiagram D).upper)
      (conjugateDiagram D).basepoint φ n
  set P' := fun χ => P₂ ((classImage (Φ := Ψ) H.image_lower H.image_upper
    (x := (x : (conjugateDiagram D).SymProduct)) (y := (y : (conjugateDiagram D).SymProduct))
    rfl rfl).symm χ)
  have hiff : ∀ φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      ((conjugateGenerator D).symm x : D.SymProduct) ((conjugateGenerator D).symm y),
      P' (mirrorClass φ) ↔ P₁ φ := fun φ => by
    set ψ := (classImage (Φ := Ψ) H.image_lower H.image_upper
      (x := (x : (conjugateDiagram D).SymProduct)) (y := (y : (conjugateDiagram D).SymProduct))
      rfl rfl).symm (mirrorClass φ)
    have e : H.classEquiv (x : (conjugateDiagram D).SymProduct)
        (y : (conjugateDiagram D).SymProduct) ψ = φ := by
      rw [← mirrorClass_classImage H ψ]
      refine (congrArg mirrorClass (Equiv.apply_symm_apply _ _)).trans ?_
      exact mirrorClass_mirrorClass φ
    show P₂ ψ ↔ P₁ φ
    rw [← e]
    exact and_congr
      (forall_congr' fun μ => iff_congr (hasClassMaslovIndex_classEquiv_iff H ψ μ).symm Iff.rfl)
      (forall_congr' fun k => iff_congr ((hasClassMultiplicity_classEquiv_iff H
        (conjugateDiagram D).basepoint ψ k).symm.trans (by
          rw [show (conjugateHomeomorph D).symm (conjugateDiagram D).basepoint = D.basepoint from
            (conjugateHomeomorph D).symm_apply_apply D.basepoint]
          rfl)) Iff.rfl)
  obtain ⟨h₁, h₂⟩ := hu J hJ ((congrArg (· ∈ 𝒥) (mirrorPath_mirrorPath J)).mpr hJ)
    ((conjugateGenerator D).symm x) ((conjugateGenerator D).symm y) P₁ P' hiff
  have h₃ := FarFloer.Sutured.signedCount_pullback H.image_lower H.image_upper hP hPc
    (fun K _ => intertwines_transport Ψ K) (mirroredOrientation or hF h𝒥 h') (x := x) (y := y)
    hJ' (C := P₂) (C' := P') fun φ => iff_of_eq (congrArg P₂ (Equiv.symm_apply_apply _ φ))
  rw [show P (conjPath hh J) = mirrorPath J from hPJ] at h₃
  simp only [integralCoefficients, integralCoefficients.model,
    AnalyticDiagram.integralHomology.count]
  split_ifs with hn
  · exact ⟨(mul_zero _).symm, fun h0 => absurd rfl h0⟩
  exact ⟨h₃.symm.trans h₁, h₂⟩

end FurtherProofs.DInvariant.FloerTheory.MirrorSigns

end
