import Canon.Lemmas.GeometricCanonicalBasis.Comparison.Olivier
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtale
import Mathlib.AlgebraicGeometry.Sites.Proetale

/-!
# Coverings of strictly local rings

A weakly étale morphism to the spectrum of a strictly local ring has a section if its image contains
the closed point. So every covering sieve of such a spectrum in the pro-étale site of a scheme
contains the identity.
-/

universe u

open CategoryTheory AlgebraicGeometry StatementNotions

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {R : Type u} [CommRing R] [IsLocalRing R] [HasEtaleSections R]

/-- A weakly étale morphism to the spectrum of a strictly local ring has a section if its image
contains the closed point. -/
theorem exists_section_of_closedPoint {V : Scheme.{u}} (g : V ⟶ Spec (.of R)) [WeaklyEtale g]
    (v : V) (hv : g v = IsLocalRing.closedPoint R) : ∃ s : Spec (.of R) ⟶ V, s ≫ g = 𝟙 _ := by
  wlog hV : IsAffine V generalizing V
  · obtain ⟨W, hW, h, -⟩ := exists_isAffineOpen_mem_and_subset (x := v) (U := ⊤) trivial
    obtain ⟨s, hs⟩ := this (W.ι ≫ g) ⟨v, h⟩ hv hW
    exact ⟨s ≫ W.ι, by simpa using hs⟩
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (V.isoSpec.inv ≫ g)
  algebraize [φ.hom]
  have : Algebra.WeaklyEtale R Γ(V, ⊤) := by
    rw [← weaklyEtale_SpecMap_iff]
    change WeaklyEtale (Spec.map φ)
    rw [hφ]
    infer_instance
  let P : PrimeSpectrum Γ(V, ⊤) := V.isoSpec.hom v
  have : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal R) := ⟨by
    have h : Spec.map φ (V.isoSpec.hom v) = IsLocalRing.closedPoint R := by
      rw [hφ]
      simpa using hv
    exact congrArg PrimeSpectrum.asIdeal h.symm⟩
  have := HasEtaleSections.faithfullyFlat_of_liesOver R P.asIdeal
  obtain ⟨σ⟩ := WeaklyEtale.nonempty_algHom R Γ(V, ⊤)
  refine ⟨Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ V.isoSpec.inv, ?_⟩
  rw [Category.assoc, ← hφ, ← Spec.map_comp]
  refine (congrArg Spec.map ?_).trans (Spec.map_id _)
  ext r
  exact σ.commutes r

set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve of the spectrum of a strictly local ring contains the identity. -/
theorem eq_top_of_mem_topology_of_isLocalRing {X : Scheme.{u}} (f : Spec (.of R) ⟶ X)
    [WeaklyEtale f] {S : Sieve (Scheme.ProEt.mk f)} (hS : S ∈ Scheme.ProEt.topology X (.mk f)) :
    S = ⊤ := by
  have : (Scheme.ProEt.precoverage X).IsStableUnderComposition := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage X).IsStableUnderBaseChange := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage X).HasIsos := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  obtain ⟨T, hT, hTS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hS
  obtain ⟨ι, V, g, rfl⟩ := T.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hT
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hT
  obtain ⟨h₁, h₂⟩ := (Scheme.ofArrows_mem_precoverage_iff _).1
    (Scheme.propQCPrecoverage_le_precoverage _ hT)
  obtain ⟨i, x, hx⟩ := h₁ (IsLocalRing.closedPoint R)
  have : WeaklyEtale (g i).left := h₂ i
  obtain ⟨s, hs⟩ := exists_section_of_closedPoint (g i).left x hx
  have hg : (g i).left ≫ f = (V i).hom := Over.w (g i).hom
  let σ : Scheme.ProEt.mk f ⟶ V i := MorphismProperty.Over.homMk s
    ((congrArg (s ≫ ·) hg.symm).trans (by rw [reassoc_of% hs]; rfl)) trivial
  refine Sieve.id_mem_iff_eq_top.1 ?_
  have := S.downward_closed (hTS _ _ ⟨i⟩) σ
  rwa [show σ ≫ g i = 𝟙 _ from (Scheme.ProEt.forget X ⋙ Over.forget X).map_injective hs] at this

end ComparisonTheorems.GeometricCanonicalBasis
