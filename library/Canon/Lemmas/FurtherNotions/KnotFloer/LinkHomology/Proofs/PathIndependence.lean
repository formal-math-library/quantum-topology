/-
Lemmas only: the bigraded homology of the discs off both basepoints does not depend on the path.
-/
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FurtherNotions.KnotFloer.CyclesModBoundaries
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.BijectiveMap
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.Proofs.SamePathBidegrees
import Canon.FurtherNotions.KnotFloer.HatHomology
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FurtherNotions.SignedKnotFloer.CountedClass

/-!
# Independence of the path in every bidegree

On an admissible diagram with two basepoints and gradings, two generic paths give the same homology
of the discs that avoid both basepoints, in every bidegree and over every ring: the continuation map
counts solutions of index zero.

## Main results

* `FurtherNotions.KnotFloer.exists_generic_piece_linearEquiv`.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FarFloer.Signs FurtherNotions.SignedKnotFloer
open AnalyticDiagram.integralHomology (IsCounted)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

section Pointed

variable {D : PointedDiagram} {z : Finset D.Surface} {N : D.Generator → ℤ × ℤ}

/-- **Independence of the path over every ring.** -/
theorem nonempty_supportedHomology_linearEquiv_of_paths (A : AnalyticData D) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    (hz : ∀ q ∈ z, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀) (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (hN : IsBigrading D z N) {R : Type*} [CommRing R]
    {δ₀ δ₁ : (D.Generator →₀ R) →ₗ[R] (D.Generator →₀ R)}
    (hδ₀ : ∀ x y, δ₀ (single x 1) y = (blockedDifferential z o J₀ (single x 1) y : R))
    (hδ₁ : ∀ x y, δ₁ (single x 1) y = (blockedDifferential z o J₁ (single x 1) y : R)) (b : ℤ × ℤ) :
    Nonempty (supportedHomology δ₀ {x | N x = b} {x | N x = b + (1, 0)} ≃ₗ[R]
      supportedHomology δ₁ {x | N x = b} {x | N x = b + (1, 0)}) := by
  obtain ⟨f, hclass, hcomm, hbij⟩ :=
    exists_bijective_continuation z A hp hp' hadm hz hJ₀ hr₀ hJ₁ hr₁ o
  have h := nonempty_supportedHomology_linearEquiv_of_bijective (N := N) (N' := N) (c := 0)
    (hN.blockedDifferential_single_mem o J₀) (hN.blockedDifferential_single_mem o J₁)
    (fun x y hy => by
      rw [Finset.mem_coe, mem_support_iff] at hy
      obtain ⟨φ, hμ, hw, hφ⟩ := hclass x y hy
      exact ((hN.eq_add hμ (fun i => (hw i 0).2 rfl) hφ).trans (add_zero _)).symm.trans
        (add_zero _).symm) hcomm hbij hδ₀ hδ₁ b
  rwa [add_zero] at h

end Pointed

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o)
  (hd : 0 < D.genus + 1 - 1) {z : D.Surface} {M A : D.Generator → ℤ}

/-- The gradings of a diagram with two basepoints are a bigrading of the pointed diagram. -/
theorem isBigrading_pointed
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) :
    IsBigrading (AnalyticBridge.pointed D hd) {z} fun x => (M x, A x) := by
  refine ⟨?_, fun x y φ c n hc hn => ?_⟩
  · rintro x y _ ⟨φ, μ, nw, hμ, hn, rfl⟩
    rw [maslovDifference]
    exact (h.1 x y φ μ (nw (0 : Fin 1)) hμ (hn (0 : Fin 1))).trans (by simp)
  · rw [Finset.sum_singleton]
    exact h.2 x y φ c (n z) (hc (0 : Fin 1)) (hn z (Finset.mem_singleton_self z))

/-- The entries of the differential are the signed numbers of the discs off both basepoints. -/
theorem differential_single_apply (or : D.Orientations) (J : D.StructurePath) (R : Type*)
    [CommRing R] (x y : D.Generator) :
    IsHatHomology.differential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint z J (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R (single x 1) y =
      (blockedDifferential (D := AnalyticBridge.pointed D hd) {z} or J (single x 1) y : R) := by
  have := AnalyticBridge.finite_generator D
  refine (linearCombination_finsum_single_apply _ x y).trans (congrArg _ (Eq.trans ?_
    (blockedDifferential_single_apply (D := AnalyticBridge.pointed D hd) (z := {z}) or J x
      y).symm))
  refine (finsum_congr fun φ => @finsum_eq_if _ _ _ (Classical.propDecidable _) _).trans
    (congrArg (CoherentOrientation.signedCount or J x y) (funext fun φ => propext ?_))
  obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := AnalyticBridge.pointed D hd) φ
  refine ⟨fun h => ⟨fun ν hν => (h.1.1 ν).1 hν, fun i => ?_, fun p hp => ?_⟩, fun h' => ?_⟩
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact h.1.2
  · obtain rfl := Finset.mem_singleton.1 hp
    exact h.2.2
  · have hν : ∀ ν, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ ν ↔ ν = 1 := fun ν =>
      ⟨h'.1 ν, fun hν => hν ▸ h'.1 μ hμ ▸ hμ⟩
    exact ⟨⟨hν, h'.2.1 (0 : Fin 1)⟩, hν, h'.2.2 z (Finset.mem_singleton_self z)⟩

include hd in
/-- **Independence of the path.**  Generic paths give the same homology in every bidegree, for all
gradings, every system of orientations and every ring. -/
theorem exists_generic_piece_linearEquiv (hD : D.IsAdmissible)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) :
    ∃ P, D.HoldsForGenericPath P ∧ ∀ J J', P J → P J' → ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      ∀ (or : D.Orientations) (R : Type) [CommRing R] (e i : ℤ),
        Nonempty (IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J
            (fun _ _ φ O => CoherentOrientation.diskSign or J φ O) R) M A e i ≃ₗ[R]
          IsHatHomology.piece (IsHatHomology.differential SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint z J'
            (fun _ _ φ O => CoherentOrientation.diskSign or J' φ O) R) M A e i) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hDa : (AnalyticBridge.pointed D hd).IsAdmissible := by
    rw [PointedDiagram.isAdmissible_ofComplex_iff, range_const]
    exact hD
  let 𝒟 := AnalyticBridge.data D hd
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := by simp
  have hreg := 𝒟.holdsForGenericPath_isHatRegular hp hp'
  refine ⟨_, AnalyticBridge.holdsForGenericPath_of_data D hd
    (𝒟.toNearlySymmetricData.holdsForGenericPath_isPath_and hreg),
    fun J J' hJ hJ' M A h or R _ e i => ?_⟩
  have key := nonempty_supportedHomology_linearEquiv_of_paths (z := ({z} : Finset D.Surface)) 𝒟 hp
    hp' hDa (fun q hq => Finset.mem_singleton.1 hq ▸ hz) hJ.1 hJ.2 hJ'.1 hJ'.2 or
    (isBigrading_pointed D hd h) (differential_single_apply D hd or J R)
    (differential_single_apply D hd or J' R) (e, i)
  have hs : ∀ d : ℤ, {x | (M x, A x) = (d, i)} = {x | M x = d ∧ A x = i} := fun d =>
    Set.ext fun _ => Prod.mk_inj
  rw [Prod.mk_add_mk, add_zero, hs, hs] at key
  exact key

end FurtherNotions.KnotFloer

end
