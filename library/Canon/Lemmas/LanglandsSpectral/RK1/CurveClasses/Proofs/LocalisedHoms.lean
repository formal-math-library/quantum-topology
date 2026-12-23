import Canon.Bridge.Proofs.InfinityCat.DerivedStable.LocalizationShift
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.KProjective

/-!
# Maps in a localisation of complexes out of a K-projective complex

A localisation of complexes of an abelian category at quasi-isomorphisms, read in the homotopy
category of a stable infinity-category, is additive; maps out of a K-projective complex are
homotopy classes of chain maps, and maps between objects placed in one degree come from the
abelian category.

See more: Spaltenstein, *Resolutions of unbounded complexes*, Proposition 1.4.

## Main results

* `LanglandsSpectral.CurveClasses.additive_of_isLocalizationAt`
* `exists_map_eq_of_isKProjective`, `map_eq_map_iff_of_isKProjective`
* `exists_map_single_eq`, `map_single_injective`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat InfinityFoundations
open SSet.Truncated (mapHomotopyCategory)

namespace LanglandsSpectral.CurveClasses

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] {C : SSet.{u + 1}} [Quasicategory C]
  {L : nerve (CochainComplex A ℤ) ⟶ C}
  (hL : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) L)
  [Preadditive (hoFunctor.obj C)] {H : CochainComplex A ℤ ⥤ hoFunctor.obj C}
  (hH : nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map L) = H)

include hL hH in
/-- The localisation is the derived category, additively. -/
theorem exists_derived_factor [HasDerivedCategory.{u + 1} A] :
    ∃ E : DerivedCategory A ≌ hoFunctor.obj C,
      Nonempty (DerivedCategory.Q ⋙ E.functor ≅ H) ∧ E.functor.Additive := by
  obtain ⟨E, ⟨θ⟩, hE⟩ := exists_derived_equivalence_of_isLocalizationAt hL
  exact ⟨E, ⟨θ ≪≫ eqToIso hH⟩, hE⟩

include hL hH in
/-- The functor of the localisation is additive. -/
theorem additive_of_isLocalizationAt : H.Additive := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, hE⟩ := exists_derived_factor hL hH
  exact Functor.additive_of_iso θ

include hL hH in
/-- The functor of the localisation inverts quasi-isomorphisms. -/
theorem isIso_map_of_quasiIso {X Y : CochainComplex A ℤ} (f : X ⟶ Y) [QuasiIso f] :
    IsIso (H.map f) := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, -⟩ := exists_derived_factor hL hH
  exact (NatIso.isIso_map_iff θ f).1
    (inferInstanceAs (IsIso (E.functor.map (DerivedCategory.Q.map f))))

include hL hH in
/-- **Every map out of a K-projective complex is that of a chain map.** -/
theorem exists_map_eq_of_isKProjective {P X : CochainComplex A ℤ} [P.IsKProjective]
    (f : H.obj P ⟶ H.obj X) : ∃ φ : P ⟶ X, H.map φ = f := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, -⟩ := exists_derived_factor hL hH
  let g : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj X :=
    E.functor.preimage (θ.hom.app P ≫ f ≫ θ.inv.app X)
  let e := DerivedCategory.quotientCompQhIso A
  obtain ⟨ψ, hψ⟩ := (CochainComplex.IsKProjective.Qh_map_bijective P
    ((HomotopyCategory.quotient _ _).obj X)).2 (e.hom.app P ≫ g ≫ e.inv.app X)
  obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient A (ComplexShape.up ℤ)).map_surjective ψ
  refine ⟨φ, ?_⟩
  have hg : DerivedCategory.Q.map φ = g := by
    rw [← cancel_epi (e.hom.app P), ← DerivedCategory.quotientCompQhIso_hom_naturality]
    rw [hψ]
    simp [e]
  rw [← cancel_epi (θ.hom.app P), ← θ.hom.naturality φ, Functor.comp_map, hg,
    Functor.map_preimage]
  simp

include hL hH in
/-- **Chain maps out of a K-projective complex agree exactly when homotopic.** -/
theorem map_eq_map_iff_of_isKProjective {P X : CochainComplex A ℤ} [P.IsKProjective]
    (φ ψ : P ⟶ X) : H.map φ = H.map ψ ↔ Nonempty (Homotopy φ ψ) := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, -⟩ := exists_derived_factor hL hH
  let e := DerivedCategory.quotientCompQhIso A
  have hQ : H.map φ = H.map ψ ↔ DerivedCategory.Q.map φ = DerivedCategory.Q.map ψ := by
    rw [← cancel_epi (θ.hom.app P), ← θ.hom.naturality φ, ← θ.hom.naturality ψ, cancel_mono]
    exact E.functor.map_injective_iff _ _
  rw [hQ, ← cancel_epi (e.hom.app P), ← DerivedCategory.quotientCompQhIso_hom_naturality,
    ← DerivedCategory.quotientCompQhIso_hom_naturality, cancel_mono]
  exact ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _
      ((CochainComplex.IsKProjective.Qh_map_bijective P _).1 h)⟩,
    fun ⟨h⟩ => congrArg _ (HomotopyCategory.eq_of_homotopy _ _ h)⟩

include hL hH in
/-- **Maps between objects in one degree come from the abelian category.** -/
theorem exists_map_single_eq {M N : A} (n : ℤ)
    (f : H.obj ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj M) ⟶
      H.obj ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj N)) :
    ∃ φ : M ⟶ N, H.map ((HomologicalComplex.single A (ComplexShape.up ℤ) n).map φ) = f := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, -⟩ := exists_derived_factor hL hH
  let S := HomologicalComplex.single A (ComplexShape.up ℤ) n
  let g : (DerivedCategory.singleFunctor A n).obj M ⟶ (DerivedCategory.singleFunctor A n).obj N :=
    E.functor.preimage (θ.hom.app (S.obj M) ≫ f ≫ θ.inv.app (S.obj N))
  obtain ⟨φ, hφ⟩ := (DerivedCategory.singleFunctor A n).map_surjective g
  refine ⟨φ, ?_⟩
  have hg : DerivedCategory.Q.map (S.map φ) = g := hφ
  rw [← cancel_epi (θ.hom.app (S.obj M)), ← θ.hom.naturality, Functor.comp_map, hg]
  refine (congrArg (· ≫ θ.hom.app (S.obj N)) (E.functor.map_preimage _)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (θ.inv_hom_id_app _)).trans (Category.comp_id _))))

include hL hH in
/-- **Maps between objects in one degree are kept apart.** -/
theorem map_single_injective {M N : A} (n : ℤ) {φ ψ : M ⟶ N}
    (h : H.map ((HomologicalComplex.single A (ComplexShape.up ℤ) n).map φ) =
      H.map ((HomologicalComplex.single A (ComplexShape.up ℤ) n).map ψ)) : φ = ψ := by
  let := HasDerivedCategory.standard A
  obtain ⟨E, ⟨θ⟩, -⟩ := exists_derived_factor hL hH
  refine (DerivedCategory.singleFunctor A n).map_injective (E.functor.map_injective ?_)
  refine (cancel_mono (θ.hom.app ((HomologicalComplex.single A (ComplexShape.up ℤ) n).obj N))).1 ?_
  exact (θ.hom.naturality _).trans ((congrArg (CategoryStruct.comp _) h).trans
    (θ.hom.naturality _).symm)

end LanglandsSpectral.CurveClasses

end
