/-
Lemmas only: interchanging the families of circles keeps the selected partners.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedPart

/-!
# Interchanged families and selected generators

Turning the classes of the discs exchanges their ends, so a set of generators closed under the hat
classes stays closed on the interchanged diagram.  For the reversed path a system turned gives on
such a set the transposed counts up to signs of the sources, so the same group.  Hence selected
partners of two interchanged diagrams give selected partners of the diagrams themselves, and the
slides of one family give those of the other.

## Main results

* `FarFloer.Sutured.IsClassClosed.swap`: closed sets of the interchanged diagram.
* `FarFloer.Sutured.exists_turned_hatGroupOn_addEquiv`: one diagram.
* `FarFloer.Sutured.hasSelectedPartners_of_dual`: two diagrams.
-/

open Set Function Finsupp HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Based
open FarFloer.Signs (revPath revPath_revPath swapPoint turnedOrientation
  isNearlySymmetricPathFor_revPath)
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram}

/-- A closed set of the interchanged diagram is one of the diagram, with the generators read in
the other order. -/
theorem IsClassClosed.swap {S : Set D.Generator} (hS : IsClassClosed S) :
    IsClassClosed (D := D.dual) ((swapPoint _ _).symm ⁻¹' S : Set D.dual.Generator) := by
  intro x y φ hφ
  exact (hS _ _ _ ((isHatClass_classEquiv_iff (D := D.dual) φ).2 hφ)).symm

/-- **A system turned, on selected generators.**  A system of the interchanged diagram gives one of
the diagram, chosen before the sets, with the same group on every closed set for the reversed
path, where its count squares to zero. -/
theorem exists_turned_hatGroupOn_addEquiv (A : AnalyticData D) (o : Systems (dualData A)) :
    ∃ o' : Systems A, ∀ S : Set D.Generator, IsClassClosed S → ∀ J, A.IsPath J →
      hatSigned o (revPath J) ∘ₗ hatSigned o (revPath J) = 0 →
        Nonempty (hatGroupOn o' J S ≃+
          hatGroupOn o (revPath J) ((swapPoint _ _).symm ⁻¹' S : Set D.dual.Generator)) := by
  classical
  let E := D.dual
  obtain ⟨F, hF⟩ := exists_framedTori E.isCurveFamily_lower E.isCurveFamily_upper E.transverse
    (fun k => contMDiff_circle_angle (E.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (E.upper_isSmoothEmbedding k))
  have h' : MapsTo revPath {K | A.IsPath K} {K | (dualData A).IsPath K} := fun K hK =>
    isNearlySymmetricPathFor_revPath hK
  have h𝒥 : ∀ K ∈ {K | (dualData A).IsPath K}, IsTamedPath (torus (range ∘ E.lower))
      (torus (range ∘ E.upper)) K := fun K hK => isTamedPath_of_isPath hK
  obtain ⟨s, hs⟩ := Signs.exists_signs_signedCount_turnedOrientation o hF h𝒥 h'
  refine ⟨turnedOrientation o hF h𝒥 h', fun S hS J hJ hsq => ?_⟩
  have := E.finite_generator
  let S' : Set E.Generator := (swapPoint _ _).symm ⁻¹' S
  let g : ↥S ≃ ↥S' :=
    { toFun := fun x => ⟨swapPoint _ _ x.1, by simp [S']⟩
      invFun := fun x => ⟨(swapPoint _ _).symm x.1, x.2⟩
      left_inv := fun x => Subtype.ext ((swapPoint _ _).symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext ((swapPoint _ _).apply_symm_apply x.1) }
  have := Finite.of_equiv _ g.symm
  have := Fintype.ofFinite ↥S
  have := Fintype.ofFinite ↥S'
  have hS' : IsClassClosed (D := E) S' := hS.swap
  have hrev : revPath (revPath J) = J := revPath_revPath J
  have hent := fun x y : E.Generator =>
    hs (revPath J) (h' hJ) (hrev.symm ▸ hJ) x y (IsHatClass E x y)
      (IsHatClass D (swapPoint _ _ y) (swapPoint _ _ x))
      fun φ => isHatClass_classEquiv_iff (D := E) φ
  have hd : ∀ x y : ↥S', o.signedDifferential (revPath J) (IsHatClass E) S' (single x 1) y =
      o.signedCount (revPath J) x.1 y.1 (IsHatClass E x.1 y.1) := fun x y => by
    simp [CoherentOrientation.signedDifferential, FarFloer.finsum_single_apply]
  -- the count on the set squares to zero
  have hsq' : ∀ v, o.signedDifferential (revPath J) (IsHatClass E) S'
      (o.signedDifferential (revPath J) (IsHatClass E) S' v) = 0 := by
    let i : (↥S' →₀ ℤ) →ₗ[ℤ] (↥(univ : Set E.Generator) →₀ ℤ) :=
      Finsupp.lmapDomain ℤ ℤ fun x => ⟨x.1, mem_univ _⟩
    have hinj : Injective fun x : ↥S' => (⟨x.1, mem_univ _⟩ : ↥(univ : Set E.Generator)) :=
      fun x y h => Subtype.ext (congrArg (Subtype.val : ↥(univ : Set E.Generator) → E.Generator) h)
    have hi : hatSigned o (revPath J) ∘ₗ i =
        i ∘ₗ o.signedDifferential (revPath J) (IsHatClass E) S' := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
      simp only [i, LinearMap.comp_apply, lsingle_apply, lmapDomain_apply, mapDomain_single]
      rw [hatSigned_single]
      by_cases hy : y.1 ∈ S'
      · rw [show y = (fun z : ↥S' => (⟨z.1, mem_univ _⟩ : ↥(univ : Set E.Generator))) ⟨y.1, hy⟩
          from rfl, mapDomain_apply hinj, hd]
      · rw [mapDomain_of_notMem_range _ y (by rintro ⟨z, rfl⟩; exact hy z.2)]
        exact hS'.signedCount_eq_zero o _ fun h => hy (h.1 x.2)
    intro v
    refine mapDomain_injective hinj ((?_ : i _ = i 0))
    rw [← LinearMap.comp_apply i, ← hi, LinearMap.comp_apply, ← LinearMap.comp_apply i, ← hi,
      LinearMap.comp_apply, map_zero]
    exact LinearMap.congr_fun hsq _
  refine Signs.nonempty_homology_addEquiv_of_transpose g (fun x => s x.1) hsq'
    (fun x y hne => (hent x.1 y.1).2 (by rwa [← hd])) fun x y => ?_
  have h := (hent (g x).1 (g y).1).1
  rw [hrev] at h
  rw [hd, show (turnedOrientation o hF h𝒥 h').signedDifferential J (IsHatClass D) S (single y 1) x =
    (turnedOrientation o hF h𝒥 h').signedCount J y.1 x.1 (IsHatClass D y.1 x.1) from by
      simp [CoherentOrientation.signedDifferential, FarFloer.finsum_single_apply]]
  exact h

/-- Selected partners of the interchanged diagrams give selected partners. -/
theorem hasSelectedPartners_of_dual {P Q : BasedDiagram} (hP : HasHatSquareZero P.dual)
    (hQ : HasHatSquareZero Q) {S : Set P.Generator} {S' : Set Q.Generator} (hS : IsClassClosed S)
    (hS' : IsClassClosed S')
    (h : HasSelectedPartners P.dual Q.dual ((swapPoint _ _).symm ⁻¹' S : Set P.dual.Generator)
      ((swapPoint _ _).symm ⁻¹' S' : Set Q.dual.Generator)) :
    HasSelectedPartners P Q S S' := by
  intro A A' o'
  obtain ⟨od', hod'⟩ := exists_turned_hatGroupOn_addEquiv (D := Q.dual) (dualData A') o'
  obtain ⟨od, hd⟩ := h (dualData A) (dualData A') od'
  obtain ⟨o, ho⟩ := exists_turned_hatGroupOn_addEquiv A od
  have hd' := Duality.holdsForGenericPath_reverse (h := A'.exists_isNearlySymmetric) hd
  refine ⟨o, NearlySymmetricData.HoldsForGenericPath.mono
    (NearlySymmetricData.HoldsForGenericPath.and hd' (hQ A')).and_isPath
    fun J' ⟨⟨hJ', hsq'⟩, hJ'p⟩ => ?_⟩
  refine NearlySymmetricData.HoldsForGenericPath.mono
    (show A.HoldsForGenericPath _ from Duality.holdsForGenericPath_reverse
      (NearlySymmetricData.HoldsForGenericPath.and hJ'
        (NearlySymmetricData.HoldsForGenericPath.mono (hP (dualData A)) fun _ h =>
          h od))).and_isPath
    fun J ⟨⟨⟨e⟩, hsqJ⟩, hJp⟩ => ?_
  obtain ⟨e₁⟩ := ho S hS J hJp hsqJ
  have e₂ := hod' ((swapPoint _ _).symm ⁻¹' S' : Set Q.dual.Generator) hS'.swap (revPath J')
    (isNearlySymmetricPathFor_revPath hJ'p)
    ((congrArg (fun K => hatSigned o' K ∘ₗ hatSigned o' K = 0) (revPath_revPath J')).mpr
      (hsq' o'))
  obtain ⟨e₂⟩ := (congrArg (fun K => Nonempty (_ ≃+ hatGroupOn o' K S'))
    (revPath_revPath J')).mp e₂
  exact ⟨e₂.symm.trans (e.trans e₁.symm)⟩

end FarFloer.Sutured

end
