/-
Complex varieties are the reduced separated schemes of finite type over the complex numbers.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Morphisms
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Scheme.Structure

/-!
# Complex varieties and schemes

Every complex variety is that of the complex points of a reduced separated scheme of finite type
over `ℂ`.  The regular maps between such varieties are the morphisms of the schemes, so the scheme is
unique up to a unique isomorphism.

## Main results

* `FurtherNotions.ComplexVariety.exists_scheme_of_complexVariety`: the scheme of a complex variety.
* `FurtherNotions.ComplexVariety.isRegularMap_ofScheme_iff_existsUnique`: regular maps are morphisms.
* `FurtherNotions.ComplexVariety.existsUnique_schemeIso`: the scheme is unique.
-/

open CategoryTheory AlgebraicGeometry
open FurtherTheory.AnalyticPoints (map)

namespace FurtherNotions.ComplexVariety

variable {M : Type} [TopologicalSpace M]

/-- **Complex varieties are the reduced separated schemes of finite type over `ℂ`**: every complex
variety is that of the complex points of such a scheme, with the classical topology. -/
theorem exists_scheme_of_complexVariety (X : ComplexVariety M) :
    ∃ (S : Over (Spec (CommRingCat.of ℂ))) (_ : IsReduced S.left) (_ : IsSeparated S.hom)
      (_ : LocallyOfFiniteType S.hom) (_ : QuasiCompact S.hom) (e : M ≃ₜ analyticPoints S),
      ∀ z x, (ofScheme S).IsRegularAt z (e x) ↔ X.IsRegularAt (z ∘ e) x :=
  ⟨toScheme X, inferInstance, inferInstance, inferInstance, inferInstance, pointsHomeomorph X,
    fun _ _ => isRegularAt_ofScheme.trans isSectionAt_toPoint_iff⟩

variable {S T : Over (Spec (CommRingCat.of ℂ))} [IsReduced S.left] [IsSeparated S.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated T.hom] [LocallyOfFiniteType T.hom]
  [QuasiCompact T.hom]

/-- **The regular maps between the complex points of two schemes are the morphisms**, when the first
scheme is reduced. -/
theorem isRegularMap_ofScheme_iff_existsUnique {ε : analyticPoints S → analyticPoints T} :
    (ofScheme S).IsRegularMap (ofScheme T) (fun p => (ε p : OnePoint (analyticPoints T))) ↔
      ∃! g : S ⟶ T, map g = ε := by
  rw [isRegularMap_iff]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨g, hg⟩ := exists_map_eq (ε := ε) fun p z hz =>
      isRegularAt_ofScheme.1 (h p (ε p) rfl (fun y => y.elim 0 z) (isRegularAt_ofScheme.2 hz))
    exact ⟨g, hg, fun g' hg' => map_injective (hg'.trans hg.symm)⟩
  · rintro ⟨g, rfl, -⟩ p q hpq z hz
    obtain rfl := OnePoint.coe_injective hpq
    exact isRegularAt_ofScheme.2 (IsSectionAt.comp_map g (isRegularAt_ofScheme.1 hz))

/-- Schemes with the same complex variety have a morphism between them. -/
theorem exists_hom_of_isRegularAt_iff {X : ComplexVariety M} {e : M ≃ₜ analyticPoints S}
    {e' : M ≃ₜ analyticPoints T}
    (h : ∀ z x, (ofScheme S).IsRegularAt z (e x) ↔ X.IsRegularAt (z ∘ e) x)
    (h' : ∀ z x, (ofScheme T).IsRegularAt z (e' x) ↔ X.IsRegularAt (z ∘ e') x) :
    ∃ g : S ⟶ T, ∀ x, map g (e x) = e' x := by
  simp only [isRegularAt_ofScheme] at h h'
  obtain ⟨g, hg⟩ := exists_map_eq (ε := e' ∘ e.symm) fun p z hz => by
    obtain ⟨x, rfl⟩ := e.surjective p
    rw [Function.comp_apply, e.symm_apply_apply, h'] at hz
    rw [h]
    convert hz using 1
    exact funext fun y => congrArg (fun x => z (e' x)) (e.symm_apply_apply y)
  exact ⟨g, fun x => (congrFun hg (e x)).trans (congrArg e' (e.symm_apply_apply x))⟩

/-- **The scheme of a complex variety is unique** up to a unique isomorphism. -/
theorem existsUnique_schemeIso [IsReduced T.left] {X : ComplexVariety M}
    {e : M ≃ₜ analyticPoints S} {e' : M ≃ₜ analyticPoints T}
    (h : ∀ z x, (ofScheme S).IsRegularAt z (e x) ↔ X.IsRegularAt (z ∘ e) x)
    (h' : ∀ z x, (ofScheme T).IsRegularAt z (e' x) ↔ X.IsRegularAt (z ∘ e') x) :
    ∃! f : S ≅ T, ∀ x, map f.hom (e x) = e' x := by
  have hcomp {A B C : Over (Spec (CommRingCat.of ℂ))} (f : A ⟶ B) (g : B ⟶ C) (p) :
      map (f ≫ g) p = map g (map f p) := Subtype.ext (Category.assoc _ _ _).symm
  have hid {A : Over (Spec (CommRingCat.of ℂ))} (p) : map (𝟙 A) p = p :=
    Subtype.ext (Category.comp_id _)
  obtain ⟨g, hg⟩ := exists_hom_of_isRegularAt_iff h h'
  obtain ⟨g', hg'⟩ := exists_hom_of_isRegularAt_iff h' h
  refine ⟨⟨g, g', map_injective (funext fun p => ?_), map_injective (funext fun p => ?_)⟩, hg,
    fun f hf => Iso.ext (map_injective (funext fun p => ?_))⟩
  · obtain ⟨x, rfl⟩ := e.surjective p
    simp only [hcomp, hid, hg, hg']
  · obtain ⟨x, rfl⟩ := e'.surjective p
    simp only [hcomp, hid, hg, hg']
  · obtain ⟨x, rfl⟩ := e.surjective p
    exact (hf x).trans (hg x).symm

end FurtherNotions.ComplexVariety
