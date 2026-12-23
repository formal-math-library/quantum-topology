/-
Lemmas only: the degrees of the homology of the discs off a basepoint do not depend on the path.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.Grid.Proofs.KnotComplexOfCopy
import Canon.Lemmas.FurtherNotions.KnotFloer.LinkHomology.Proofs.PathIndependence
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.TopDegree
import Canon.Lemmas.Sutured.ModTwoReduction

/-!
# Independence of the path for the degrees of the homology

On an admissible diagram two generic paths give hat complexes over the field with two elements whose
homologies live in the same degrees.  The same holds at a second basepoint.

## Main results

* `FurtherNotions.KnotFloer.classDegrees_hatDifferential_eq`: on pointed diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FarFloer.Signs FurtherNotions.SignedKnotFloer
open FurtherNotions.LinkKnotFloer
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A bijective chain map that keeps the degrees keeps the degrees of the homology. -/
theorem classDegrees_eq_of_bijective {G G' : Type*} {M : G → ℤ} {M' : G' → ℤ}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    {f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (hf : ∀ x, f (single x 1) ∈ supported (ZMod 2) (ZMod 2) {y | M' y = M x + 0})
    (hcomm : f ∘ₗ d = d' ∘ₗ f) (hbij : Bijective f) : classDegrees d M = classDegrees d' M' := by
  have hc := LinearMap.congr_fun hcomm
  simp only [LinearMap.comp_apply] at hc
  have hrange : ∀ c, f c ∈ LinearMap.range d' ↔ c ∈ LinearMap.range d := fun c => by
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨u, rfl⟩ := hbij.2 w
      exact ⟨u, hbij.1 ((hc u).trans hw)⟩
    · rintro ⟨u, rfl⟩
      exact ⟨f u, (hc u).symm⟩
  ext e
  constructor
  · rintro ⟨c, hce, hdc, hb⟩
    refine ⟨f c, ?_, (hc c).symm.trans ((congrArg f hdc).trans (map_zero f)),
      fun h => hb ((hrange c).1 h)⟩
    simpa using apply_mem_supported_of_homogeneous hf hce
  · rintro ⟨c', hce, hdc, hb⟩
    obtain ⟨c, rfl⟩ := hbij.2 c'
    refine ⟨c, ?_, hbij.1 ((hc c).trans (hdc.trans (map_zero f).symm)),
      fun h => hb ((hrange c).2 h)⟩
    have h := supportedPart_of_homogeneous hf e c
    rw [add_zero, supportedPart_eq_self hce] at h
    exact hbij.1 h ▸ supportedPart_mem _ c

variable {D : PointedDiagram} {M : D.Generator → ℤ}

/-- The signed count of the discs off the basepoints reduces modulo two to the hat differential. -/
theorem intCast_blockedDifferential (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : A.IsPath J) (hr : D.IsHatRegular p J)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (x y : D.Generator) :
    D.hatDifferential J (single x 1) y = (blockedDifferential ∅ o J (single x 1) y : ZMod 2) := by
  have := D.finite_generator
  have hfree : ∀ φ, IsBlockedClass D ∅ x y φ →
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 := fun φ hφ => by
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ
    exact ⟨hφ.2.1, hφ.1 μ hμ ▸ hμ⟩
  rw [blockedDifferential_single_apply]
  refine (linearCombination_finsum_single_apply _ x y).trans (Eq.trans ?_
    (o.intCast_signedCount_eq_diskCount J x y (IsBlockedClass D ∅ x y) (fun φ hφ => (hfree φ hφ).2)
      ((A.finite_classes_of_isPath hJ hadm x y 1).subset fun φ hφ =>
        ⟨(hfree φ hφ.1).1, (hfree φ hφ.1).2, hφ.2⟩)
      (fun φ hφ => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hr (hfree φ hφ).1
        (hfree φ hφ).2) fun φ hφ O hO => ?_).symm)
  · congr 1
    funext φ
    refine propext ⟨fun h => ⟨h.1, fun i => (h.2 i).1, by simp⟩, fun h => ⟨h.1, fun i =>
      ⟨h.2.1 i, h.2.1 i⟩⟩⟩
  · refine diskSign_eq_one_or_of_isRegularDisc A hp hp' (fun _ h => h) o hJ (hfree φ hφ).2
      (fun u hu => hr x y φ (hfree φ hφ).1 u hu ?_) hO
    obtain ⟨c, c', hc⟩ := GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses x.2 (hfree φ hφ).2 one_ne_zero hu.2.choose
        hu.2.choose_spec.1
    by_contra! h
    exact hc ((h c).trans (h c').symm)

/-- **Independence of the path for the degrees of the homology.** -/
theorem classDegrees_hatDifferential_eq (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤) (hadm : D.IsAdmissible)
    {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ₀ : A.IsPath J₀) (hr₀ : D.IsHatRegular p J₀) (hJ₁ : A.IsPath J₁) (hr₁ : D.IsHatRegular p J₁)
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ D.lower)) (torus (range ∘ D.upper)))
    (hM : ∀ x y m, D.HasDegreeDifference x y m → M x - M y = m) :
    classDegrees (D.hatDifferential J₀) M = classDegrees (D.hatDifferential J₁) M := by
  obtain ⟨f, hclass, hcomm, hbij⟩ := exists_bijective_continuation ∅ A hp hp' hadm (by simp) hJ₀ hr₀
    hJ₁ hr₁ o
  have key : ∀ {J}, A.IsPath J → D.IsHatRegular p J →
      D.hatDifferential J = extendedMap (ZMod 2) (blockedDifferential ∅ o J) := fun hJ hr =>
    eq_extendedMap fun x y => (intCast_blockedDifferential A hp hp' hadm hJ hr o x y).trans
      (eq_intCast (algebraMap ℤ (ZMod 2)) _).symm
  rw [key hJ₀ hr₀, key hJ₁ hr₁]
  refine classDegrees_eq_of_bijective (f := extendedMap (ZMod 2) f)
    (fun x => extendedMap_single_mem fun y hy => ?_) (by
      rw [← extendedMap_comp, ← extendedMap_comp, hcomm]) (bijective_extendedMap hbij)
  obtain ⟨φ, hμ, hw, -⟩ := hclass x y (mem_support_iff.1 hy)
  have h := hM x y 0 ⟨φ, 0, fun _ => 0, hμ, fun i => (hw i 0).2 rfl, by simp [maslovDifference]⟩
  change M y = M x + 0
  omega

end FurtherNotions.KnotFloer

end
