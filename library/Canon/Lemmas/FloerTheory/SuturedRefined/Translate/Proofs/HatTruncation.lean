/-
Lemmas only: chain maps of signed hat complexes cut down to generator sets closed under classes.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Pair
import Canon.Lemmas.FloerTheory.SuturedRefined.Truncation

/-!
# Hat chain maps on closed sets of generators

A set of generators that no hat class leaves is closed for the signed hat count of every system
and path.  A chain map between two hat complexes, cut down along two such sets, keeps the entries
between corresponding generators and has no others, and when it is bijective in homology the
complexes on the two sets have the same homology.

## Main results

* `FarFloer.Sutured.exists_hatTruncation`: the map cut down, and the homologies on the sets.
-/

open scoped Manifold ContDiff
open Set Finsupp HeegaardFloer

noncomputable section

namespace FarFloer.Sutured

open Based

/-- A non-zero entry of the signed hat count has a hat class. -/
theorem exists_isHatClass_of_hatSigned_ne_zero {P : BasedDiagram} {A : AnalyticData P}
    (o : Systems A) (J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
    {x y : ↥(univ : Set P.Generator)} (h : hatSigned o J (single x 1) y ≠ 0) :
    ∃ φ, IsHatClass P x.1 y.1 φ := by
  rw [hatSigned_single_apply] at h
  by_contra hno
  push Not at hno
  exact h (finsum_eq_zero_of_forall_eq_zero fun φ => if_neg (hno φ))

/-- The entries of the signed hat count on a set of generators. -/
theorem signedDifferential_single_apply {P : BasedDiagram} {A : AnalyticData P} (o : Systems A)
    (J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
    (S : Set P.Generator) (x y : ↥S) :
    o.signedDifferential J (IsHatClass P) S (single x 1) y =
      o.signedCount J x.1 y.1 (IsHatClass P x.1 y.1) := by
  classical
  have := P.finite_generator
  have := Fintype.ofFinite ↥S
  simp [CoherentOrientation.signedDifferential, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, single_apply]

/-- **A hat chain map cut down to closed sets.**  For sets that no hat class leaves it stays a
chain map, keeps its entries between generators in both sets or in neither, has no others, and
when it is bijective in homology the homologies on the sets are isomorphic. -/
theorem exists_hatTruncation {P P' : BasedDiagram} {A : AnalyticData P} {A' : AnalyticData P'}
    (o : Systems A) (o' : Systems A')
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin P'.d → ℂ) (SymmetricProductSpace P'.Surface P'.d)}
    {F : (↥(univ : Set P'.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set P.Generator) →₀ ℤ)}
    (hF : F ∘ₗ hatSigned o' J' = hatSigned o J ∘ₗ F) {S : Set P.Generator}
    {S' : Set P'.Generator}
    (hS : ∀ x y φ, IsHatClass P x y φ → (x ∈ S ↔ y ∈ S))
    (hS' : ∀ x y φ, IsHatClass P' x y φ → (x ∈ S' ↔ y ∈ S')) :
    ∃ F' : (↥(univ : Set P'.Generator) →₀ ℤ) →ₗ[ℤ] (↥(univ : Set P.Generator) →₀ ℤ),
      F' ∘ₗ hatSigned o' J' = hatSigned o J ∘ₗ F' ∧
      (∀ x y, (x.1 ∈ S' ↔ y.1 ∈ S) → F' (single x 1) y = F (single x 1) y) ∧
      (∀ x y, F' (single x 1) y ≠ 0 → F (single x 1) y ≠ 0) ∧
      (((∀ a, hatSigned o' J' a = 0 → F' a ∈ LinearMap.range (hatSigned o J) →
            a ∈ LinearMap.range (hatSigned o' J')) ∧
          ∀ b, hatSigned o J b = 0 → ∃ a, hatSigned o' J' a = 0 ∧
            b - F' a ∈ LinearMap.range (hatSigned o J)) →
        Nonempty (o'.signedHomology J' (IsHatClass P') S' ≃+
          o.signedHomology J (IsHatClass P) S)) := by
  classical
  let c : ∀ {R : BasedDiagram} (U : Set R.Generator),
      ↥(Subtype.val ⁻¹' U : Set ↥(univ : Set R.Generator)) ≃ ↥U := fun {R} U =>
    { toFun := fun x => ⟨x.1.1, x.2⟩
      invFun := fun x => ⟨⟨x.1, mem_univ _⟩, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let L : ∀ {R : BasedDiagram} (U : Set R.Generator),
      (↥(Subtype.val ⁻¹' U : Set ↥(univ : Set R.Generator)) →₀ ℤ) ≃ₗ[ℤ] (↥U →₀ ℤ) :=
    fun U => Finsupp.domLCongr (c U)
  obtain ⟨F', hF', hsame, hsub, hbij⟩ := exists_truncation hF
    (S := Subtype.val ⁻¹' S') (S' := Subtype.val ⁻¹' S)
    (dS := (L S').symm.toLinearMap ∘ₗ o'.signedDifferential J' (IsHatClass P') S' ∘ₗ
      (L S').toLinearMap)
    (dS' := (L S).symm.toLinearMap ∘ₗ o.signedDifferential J (IsHatClass P) S ∘ₗ
      (L S).toLinearMap)
    (fun x x' h => let ⟨φ, hφ⟩ := exists_isHatClass_of_hatSigned_ne_zero o' J' h; hS' _ _ φ hφ)
    (fun x x' h => let ⟨φ, hφ⟩ := exists_isHatClass_of_hatSigned_ne_zero o J h; hS _ _ φ hφ)
    (fun x x' => by simp [L, c, signedDifferential_single_apply])
    (fun x x' => by simp [L, c, signedDifferential_single_apply])
  refine ⟨F', hF', hsame, hsub, fun h => ?_⟩
  obtain ⟨G, hG, hi, hs⟩ := hbij h
  have hG' : ∀ a, G ((L S').symm (o'.signedDifferential J' (IsHatClass P') S' a)) =
      (L S).symm (o.signedDifferential J (IsHatClass P) S ((L S) (G ((L S').symm a)))) :=
        fun a => by
    simpa using LinearMap.congr_fun hG ((L S').symm a)
  obtain ⟨f⟩ := Signs.nonempty_linearEquiv_of_bijective_homology
    (f := (L S).toLinearMap ∘ₗ G ∘ₗ (L S').symm.toLinearMap)
    (d := o'.signedDifferential J' (IsHatClass P') S')
    (d' := o.signedDifferential J (IsHatClass P) S)
    (LinearMap.ext fun a => by simp [hG'])
    (fun a ha ⟨b, hb⟩ => by
      obtain ⟨v, hv⟩ := hi ((L S').symm a) (by simp [ha]) ⟨(L S).symm b, by simp [hb]⟩
      exact ⟨(L S') v, (L S').symm.injective (by simpa using hv)⟩)
    fun b hb => by
      obtain ⟨a, ha, v, hv⟩ := hs ((L S).symm b) (by simp [hb])
      refine ⟨(L S') a, (L S').symm.injective (by simpa using ha), (L S) v, ?_⟩
      exact (L S).symm.injective (by simpa using hv)
  exact ⟨f.toAddEquiv⟩

end FarFloer.Sutured

end
