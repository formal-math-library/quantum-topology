import Canon.Lemmas.Supplements.WebsterWilliamson.FiniteAtlas
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.SmoothSpace

/-!
# The charts of smooth quotient stacks

Let the space of a quotient stack be smooth. Then the schemes with a smooth map to the quotient
stack are smooth.

## Main results

* `WebsterWilliamson.QuotientStack.HasSmoothSpace.smooth`
-/

open AlgebraicGeometry CategoryTheory Supplements.WebsterWilliamson Opposite

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k] {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A]

/-- Locally, the points of a smooth space come from smooth algebras. -/
theorem HasSmoothSpace.exists_mapPoint_eq (hS : S.HasSmoothSpace) (x : S.Points A)
    (P : PrimeSpectrum A) : ∃ b ∉ P.asIdeal, ∃ (C : CommAlgCat.{0} k) (_ : Algebra.Smooth k C)
      (y : S.Points C) (u : C →ₐ[k] Localization.Away b),
        mapPoint u y = mapPoint (IsScalarTower.toAlgHom k A (Localization.Away b)) x := by
  obtain ⟨X, hX, ⟨e⟩⟩ := hS
  obtain ⟨y, rfl⟩ := (schemePoint e (A := .of k A)).surjective x
  let i := X.left.affineCover.idx (y.left P)
  let U : Over (Spec (.of k)) := Over.mk (X.left.affineCover.f i ≫ X.hom)
  obtain ⟨⟨C⟩, ⟨a⟩⟩ := essImage_algSpec.2 (inferInstanceAs (IsAffine (X.left.affineCover.X i)) :
    IsAffine U.left)
  have : IsIso a.hom.left := inferInstanceAs (IsIso ((Over.forget _).map a.hom))
  have h : Smooth ((algSpec (.of k)).obj (op C)).hom := by
    rw [← Over.w a.hom]
    exact inferInstanceAs (Smooth (a.hom.left ≫ X.left.affineCover.f i ≫ X.hom))
  let j : (algSpec (.of k)).obj (op C) ⟶ X := a.hom ≫ (Over.homMk (X.left.affineCover.f i) : U ⟶ X)
  have : IsOpenImmersion j.left :=
    inferInstanceAs (IsOpenImmersion (a.hom.left ≫ X.left.affineCover.f i))
  have hi : y.left P ∈ Set.range j.left := by
    obtain ⟨v, hv⟩ := X.left.affineCover.covers (y.left P)
    obtain ⟨w, rfl⟩ := a.hom.left.surjective v
    exact ⟨w, hv⟩
  obtain ⟨_, ⟨b, rfl⟩, hb, hb'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := P)
      (u := y.left ⁻¹' Set.range j.left) hi
        (j.left.isOpenEmbedding.isOpen_range.preimage y.left.continuous)
  let l := IsScalarTower.toAlgHom k A (Localization.Away b)
  have hl := PrimeSpectrum.localization_away_comap_range (Localization.Away b) b
  obtain ⟨g, hg⟩ := exists_map_comp_eq (A := C) (B := .of k (Localization.Away b)) (j := j)
    (y := (algSpec (.of k)).map (CommAlgCat.ofHom l).op ≫ y) (by
      rintro _ ⟨z, rfl⟩
      exact hb' (hl.le ⟨z, rfl⟩))
  exact ⟨b, hb, C, RingHom.smooth_algebraMap.1 (HasRingHomProperty.Spec_iff.1 h), schemePoint e j,
    g.hom, (mapPoint_schemePoint e g.hom j).trans ((congrArg (schemePoint e) hg).trans
      (mapPoint_schemePoint e (A := .of k A) l y).symm)⟩

/-- A scheme of finite type with a smooth map to the quotient of a smooth space is smooth. -/
theorem HasSmoothSpace.smooth (hS : S.HasSmoothSpace) [Algebra.FiniteType k A] {x : S.Points A}
    (hx : IsSmooth x) : Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A := .of_finiteType.1 inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun P ↦ ?_), this⟩
  obtain ⟨b, hb, C, _, y, u, hu⟩ := hS.exists_mapPoint_eq x P
  refine Algebra.basicOpen_subset_smoothLocus_iff.2 ?_ (show P ∈ PrimeSpectrum.basicOpen b from hb)
  have hx' := hx.mapPoint (IsScalarTower.toAlgHom k A (Localization.Away b))
    (RingHom.formallyEtale_algebraMap.2 (.of_isLocalization (.powers b)))
  refine Algebra.FormallySmooth.of_comp_surjective fun D _ _ J hJ f ↦ ?_
  obtain ⟨h, hh⟩ := Algebra.FormallySmooth.comp_surjective k C J hJ (f.comp u)
  obtain ⟨f', -, hf, -⟩ := hx' D J hJ (mapPoint h y) f 1 (by
    rw [one_smul, ← hu, ← mapPoint_comp, ← mapPoint_comp, hh])
  exact ⟨f', hf⟩

end WebsterWilliamson.QuotientStack
