/-
Models of slides compare minus complexes at good paths.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.HandleslideModels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.BandModels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Moves.Proofs.SlideTopDegree

/-!
# Models of slides at good paths

The first top generator of the model of a slide is a cycle at generic paths, has periodic classes
of all jumps and lies at the top corners of its base, so has the greatest degree.  So, once the
parities vanish and the triangles count into the minus complexes for generic families, the models
of slides compare the minus complexes of good paths.

## Main results

* `FloerAnalysis.MinusMoves.hasMinusModels_isGood`: the models at good paths.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

/-- **Models of slides at good paths**, given models on bases whose first top has periodic classes
of all jumps and lies at the top corners, the laws of the parity and the triangles that count into
the minus complexes for generic families. -/
theorem hasMinusModels_isGood
    (hmodels : ∀ (D D' : PointedDiagram) (z : Finset D.Surface) (z' : Finset D'.Surface)
      (e : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface),
      (∀ p ∈ z, ∀ i, p ∉ range (D.lower i) ∪ range (D.upper i)) →
      D.IsAdmissible → D'.IsAdmissible → e '' range D.w = range D'.w →
      e '' (z : Set D.Surface) = (z' : Set D'.Surface) →
      range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower) →
      IsSmoothHandleslide (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i) D'.upper →
      ∃ (B : HS.SlideBase D' (range D'.w ∪ (z' : Set D'.Surface))) (η : ℝ)
        (a : Fin D'.d → Circle → D'.Surface)
        (hc : ∀ i, Isotopy.IsDiagramFamily D' (B.families a η i))
        (hx : ∀ i j, i ≠ j → CurveFamily.Crosses (B.families a η i) (B.families a η j))
        (h3 : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ∀ m m' m'',
          range (B.families a η i m) ∩ range (B.families a η j m') ∩
            range (B.families a η l m'') = ∅),
        η ∈ Ioc 0 (1 / 16) ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.lower i) a ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) (fun i => e ∘ D.upper i)
          B.coreCurve ∧
        IsSmoothCircleIsotopy (range D'.w ∪ (z' : Set D'.Surface)) D'.upper B.slidFamily ∧
        (HS.familiesQuadruple D' (B.families a η) hc hx h3).IsAdmissible ∧
        ∀ Δ : MultiAnalyticData (HS.familiesQuadruple D' (B.families a η) hc hx h3),
          ∃ O θ θ' θ'', HS.QuadrupleModel Δ z' O θ θ' θ'' ∧
            HS.HasPrescribedJumps (HS.familiesQuadruple D' (B.families a η) hc hx h3) θ ∧
            ∃ top, B.IsTopCorners top ∧ θ.1 = SymmetricProductSpace.mk top)
    (hS : MinusParity.SystemInputs)
    (hends : ∀ (M : MultiDiagram 4) (hk : M.k = 1) (m : Fin M.k) (q : M.Surface)
      (θ : M.Generator 1 2), M.IsAdmissible →
      DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 1 (by decide)) →
      DoublyPointed.IsValid (DoublyPointed.ofPair M m hk q 0 2 (by decide)) →
      HS.HasPrescribedJumps M θ →
      IsTopOfDegree M θ → ∀ Δ : MultiAnalyticData M,
        Δ.HoldsForGenericPaths fun J => Δ.HoldsForGenericTriangleFamilies J fun K _ =>
          MinusTriangle.Ends (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
            (J 0 1) (J 1 2) (J 0 2) (K 0 1 2) (fun _ : Fin 1 => M.w m)) :
    HasMinusModels DoublyPointed.IsGood := by
  intro P Q e hP hQ hw hez hl hu
  obtain ⟨B, η, a, hc, hx, h3, hη, h₀, h₁, h₂, hadm, hmodel⟩ := hmodels P.D Q.D {P.z} {Q.z} e
    (fun p hp i hi => by
      obtain rfl := Finset.mem_singleton.1 hp
      exact hP.mem_offCurves (hi.imp (fun h => mem_iUnion.2 ⟨i, h⟩) fun h => mem_iUnion.2 ⟨i, h⟩))
    hP.isAdmissible hQ.isAdmissible hw (by simpa using hez) hl (by simpa using hu)
  simp only [Finset.coe_singleton] at h₀ h₁ h₂
  refine ⟨B.families a η, hc, hx, h3, h₀, h₁, h₂, hadm, fun Δ => ?_⟩
  obtain ⟨O, θ, θ', θ'', M, hjumps, top, htop, hθ⟩ := hmodel Δ
  refine ⟨O, θ, θ', θ'', M, ?_⟩
  have hdis : Pairwise fun i j => Disjoint (range (e ∘ P.D.lower i)) (range (e ∘ P.D.lower j)) :=
    fun i j hij => by
      simp only [range_comp]
      exact disjoint_image_of_injective e.injective (P.D.lower_disjoint hij)
  let F := HS.familiesQuadruple Q.D (B.families a η) hc hx h3
  have hiP : P.D.IsIsotopic {P.z} (F.pair 0 1 (by decide)) {Q.z} := ⟨e, hw, hez, h₀, h₁⟩
  have hiQ : Q.D.IsIsotopic {Q.z} (F.pair 0 2 (by decide)) {Q.z} :=
    ⟨Diffeomorph.refl 𝓘(ℂ) Q.D.Surface ∞, image_id _, image_id _,
      HS.isSmoothCircleIsotopy_of_range_eq_left h₀ hl.symm hdis Q.D.lower_disjoint, h₂⟩
  have v₁ := (DoublyPointed.isValid_iff_of_isIsotopic
    (Q := DoublyPointed.ofPair F Q.m Q.k_eq_one Q.z 0 1 (by decide)) hiP).1 hP
  have v₂ := (DoublyPointed.isValid_iff_of_isIsotopic
    (Q := DoublyPointed.ofPair F Q.m Q.k_eq_one Q.z 0 2 (by decide)) hiQ).1 hQ
  have htop' := B.isTopOfDegree_of_isTopCorners hη subset_union_left hc hx h3 htop hθ
  exact hasTriangleEquivalence_of_top Q.k_eq_one v₁ v₂
    (fun i k h => M.notMem Q.z (Finset.mem_singleton_self _)
      (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, h⟩⟩))
    hjumps Δ M.cycle₁₂
    htop' (hends F Q.k_eq_one Q.m Q.z θ hadm v₁ v₂ hjumps htop' Δ)
    (DoublyPointed.IsGood.differential_comp_self_of_systems hS)

end FurtherProofs.RationalSurgery.FloerAnalysis.MinusMoves

end
