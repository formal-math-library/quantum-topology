/-
Selected partners from triangular maps at single pairs of paths.
-/
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedComplex
import Canon.Lemmas.FloerTheory.SuturedRefined.SelectedGroups

/-!
# Selected partners from pairs of paths

The group of a set of generators closed under the hat classes is the homology of the part of the
signed hat differential on it.  So a triangular chain map at one pair of paths gives isomorphic
groups for sets that correspond, and two diagrams with such sets have selected partners as soon as
each system of the second has one of the first with such pairs in any two generic sets of paths.

## Main results

* `FarFloer.Sutured.IsClassClosed.isClosedUnder_hatSigned`: closed sets of the hat differential.
* `FarFloer.Sutured.nonempty_hatGroupOn_equiv_part`: the group is that of the part.
* `FarFloer.Sutured.nonempty_hatGroupOn_equiv_of_triangular`: triangular maps.
* `FarFloer.Sutured.hasSelectedPartners_of_pairs`: partners from pairs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FarFloer.Based
open Finsupp (single)

noncomputable section

namespace FarFloer.Sutured

variable {D : BasedDiagram} {A : AnalyticData D} (o : Systems A)
  (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))

/-- The entries of the signed hat differential are the signed counts. -/
theorem hatSigned_single (x y : ↥(univ : Set D.Generator)) :
    hatSigned o J (single x 1) y = o.signedCount J x.1 y.1 (IsHatClass D x.1 y.1) := by
  have := D.finite_generator
  have := Fintype.ofFinite ↥(univ : Set D.Generator)
  simp [hatSigned, CoherentOrientation.signedDifferential, FarFloer.finsum_single_apply]

/-- Between a generator of a closed set and one outside nothing is counted. -/
theorem IsClassClosed.signedCount_eq_zero {S : Set D.Generator} (hS : IsClassClosed S)
    {x y : D.Generator} (h : ¬ (x ∈ S ↔ y ∈ S)) :
    o.signedCount J x y (IsHatClass D x y) = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h (hS x y φ hφ)

/-- A set closed under the hat classes is closed under the signed hat differential. -/
theorem IsClassClosed.isClosedUnder_hatSigned {S : Set D.Generator} (hS : IsClassClosed S) :
    IsClosedUnder (hatSigned o J) (Subtype.val ⁻¹' S) := fun x y hxy =>
  by_contra fun h => hxy <| (hatSigned_single o J x y).trans (hS.signedCount_eq_zero o J h)

/-- **The group of a set is that of the part of the signed hat differential.** -/
theorem nonempty_hatGroupOn_equiv_part (S : Set D.Generator) :
    Nonempty (hatGroupOn o J S ≃+ FarFloer.CyclesModBoundaries (restrictMap
      (Subtype.val ⁻¹' S : Set ↥(univ : Set D.Generator))
      (Subtype.val ⁻¹' S) (hatSigned o J))) := by
  have := D.finite_generator
  have := Fintype.ofFinite ↥S
  let T : Set ↥(univ : Set D.Generator) := Subtype.val ⁻¹' S
  let i : ↥S ≃ ↥T :=
    { toFun := fun x => ⟨⟨x.1, trivial⟩, x.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L := Finsupp.domLCongr (R := ℤ) (M := ℤ) i
  have hcomm : L.toLinearMap ∘ₗ o.signedDifferential J (IsHatClass D) S =
      restrictMap T T (hatSigned o J) ∘ₗ L.toLinearMap := by
    refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
    simp only [L, LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      Finsupp.domLCongr_single, restrictMap_single]
    rw [hatSigned_single]
    simp only [Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
      CoherentOrientation.signedDifferential, Finsupp.linearCombination_single, one_smul,
      FarFloer.finsum_single_apply]
    rfl
  obtain ⟨e⟩ := Signs.nonempty_linearEquiv_of_bijective_homology hcomm
    (fun a _ ⟨b, hb⟩ => ⟨L.symm b, L.injective (by
      rw [← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, L.apply_symm_apply, hb, LinearEquiv.coe_coe])⟩)
    fun b hb => ⟨L.symm b, L.injective (by
        rw [map_zero, ← LinearEquiv.coe_coe, ← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
          LinearEquiv.coe_coe, L.apply_symm_apply, hb]),
      by rw [LinearEquiv.coe_coe, L.apply_symm_apply, sub_self]; exact zero_mem _⟩
  exact ⟨e.toAddEquiv⟩

variable {P Q : BasedDiagram} {AP : AnalyticData P} {AQ : AnalyticData Q} {oP : Systems AP}
  {oQ : Systems AQ}
  {JP : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
  {JQ : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
  {F : (↥(univ : Set Q.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set P.Generator) →₀ ℤ)}
  {S : Set P.Generator} {S' : Set Q.Generator}

/-- **A triangular map.**  A chain map with units along a bijection of the generators that
carries one closed set to the other gives their groups. -/
theorem nonempty_hatGroupOn_equiv_of_triangular
    (hF : F ∘ₗ hatSigned oQ JQ = hatSigned oP JP ∘ₗ F)
    (e : ↥(univ : Set Q.Generator) ≃ ↥(univ : Set P.Generator))
    (unit : ∀ x, IsUnit (F (single x 1) (e x)))
    (acyclic : ∀ x, ¬ Relation.TransGen (fun x y => x ≠ y ∧ F (single x 1) (e y) ≠ 0) x x)
    (hS : IsClassClosed S) (hS' : IsClassClosed S') (he : ∀ x, x.1 ∈ S' ↔ (e x).1 ∈ S) :
    Nonempty (hatGroupOn oQ JQ S' ≃+ hatGroupOn oP JP S) := by
  have := Q.finite_generator
  obtain ⟨a⟩ := nonempty_hatGroupOn_equiv_part oQ JQ S'
  obtain ⟨b⟩ := nonempty_hatGroupOn_equiv_part oP JP S
  obtain ⟨g⟩ := nonempty_equiv_restrict_of_triangular hF e unit acyclic
    (hS'.isClosedUnder_hatSigned oQ JQ) (hS.isClosedUnder_hatSigned oP JP) he
  exact ⟨(a.trans g.toAddEquiv).trans b.symm⟩

/-- **Partners from pairs.**  When the sets have themselves as partners and each system of the
second diagram for fixed data has one of the first, chosen before the paths, with isomorphic
groups at some pair of paths in any two generic sets, the sets are partners for all data. -/
theorem hasSelectedPartners_of_pairs (hP : HasSelectedPartners P P S S)
    (hQ : HasSelectedPartners Q Q S' S') (A : AnalyticData P) (A' : AnalyticData Q)
    (h : ∀ o' : Systems A', ∃ o : Systems A, ∀ Good Good', A.HoldsForGenericPath Good →
      A'.HoldsForGenericPath Good' →
        ∃ J J', Good J ∧ Good' J' ∧ Nonempty (hatGroupOn o' J' S' ≃+ hatGroupOn o J S)) :
    HasSelectedPartners P Q S S' := fun B B' u' => by
  obtain ⟨o', hu'⟩ := hQ A' B' u'
  obtain ⟨o, ho⟩ := h o'
  obtain ⟨u, hu⟩ := hP B A o
  refine ⟨u, NearlySymmetricData.HoldsForGenericPath.mono hu' fun K' hK' => ?_⟩
  obtain ⟨J, J', hJ, ⟨e'⟩, ⟨f⟩⟩ := ho _ _ hu hK'
  exact NearlySymmetricData.HoldsForGenericPath.mono hJ fun K ⟨e⟩ => ⟨(e'.trans f).trans e⟩

end FarFloer.Sutured

end
