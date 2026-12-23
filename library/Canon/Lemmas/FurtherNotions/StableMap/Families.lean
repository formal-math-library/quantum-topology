import Canon.AlgebraicGeometry.GromovWitten.StableMap
import Canon.Lemmas.GopakumarVafa.TautologicalCohomology.FreeChart
import Canon.Lemmas.FurtherNotions.StableMap.Genus
import Canon.Lemmas.FurtherNotions.StableMap.Rank

/-!
# Families of stable maps

## Main results

* `FurtherNotions.StableMap.isStableMap_iso_comp_iff`: an isomorphism of the domain does not change
  whether a map is stable.
* `FurtherNotions.StableMap.isStableMap_fibre_iff`: any model of a fibre can be used.
* `FurtherNotions.StableMap.isStableFamily_iff_isStableMap`: the families over a point.
* `FurtherNotions.StableMap.isStableFamily_baseChange`: the inverse image of a family.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Limits StatementNotions.GromovWitten GromovWitten

namespace FurtherNotions.StableMap

section Isomorphism

variable {C C' : Scheme.{0}} {φ : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}

/-- An isomorphism of the domain of a stable map gives a stable map. -/
theorem isStableMap_iso_comp (h : IsStableMap φ g d) (e : C' ≅ C) :
    IsStableMap (e.hom ≫ φ) g d where
  isProper := by
    have := h.isProper
    rw [Category.assoc]
    infer_instance
  connectedSpace := by
    have := h.connectedSpace
    exact (e.schemeIsoToHomeo).symm.surjective.connectedSpace e.schemeIsoToHomeo.symm.continuous
  exists_etale x := by
    obtain ⟨U, i, j, _, _, ⟨u, hu⟩, hw⟩ := h.exists_etale (e.hom x)
    refine ⟨U, i ≫ e.inv, j, inferInstance, inferInstance, ⟨u, ?_⟩, ?_⟩
    · rw [Scheme.Hom.comp_apply, hu]
      simp
    · simpa using hw
  genus := by
    intro _ _
    let : HasDerivedCategory.{1} C.Modules := HasDerivedCategory.standard _
    have := h.isProper
    rw [Category.assoc, finrank_cohomology_of_iso, h.genus]
  degree η hη := by
    have := h.isProper
    have := isIntegral_projectiveLine ℂ hη
    have : IsProper φ := .of_comp φ (projectiveLine ℂ).hom
    rw [finrank_iso_comp, h.degree η hη]
  finite_automorphisms := by
    have := h.finite_automorphisms
    refine .of_injective (fun a => (⟨e.symm ≪≫ a.1 ≪≫ e, ?_⟩ : {a : C ≅ C // a.hom ≫ φ = φ}))
      fun a b hab => ?_
    · simpa using congrArg (e.inv ≫ ·) a.2
    · have := congrArg (fun c => e ≪≫ c.1 ≪≫ e.symm) hab
      exact Subtype.ext (by simpa using this)

/-- **Stability does not depend on the domain up to isomorphism.** -/
theorem isStableMap_iso_comp_iff (e : C' ≅ C) :
    IsStableMap (e.hom ≫ φ) g d ↔ IsStableMap φ g d :=
  ⟨fun h => by simpa using isStableMap_iso_comp h e.symm, fun h => isStableMap_iso_comp h e⟩

end Isomorphism

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ}

omit [Algebra ℂ A] in
/-- The fibre of a family is stable if a scheme isomorphic to it is. -/
theorem isStableMap_fibre_iff {B : Type} [CommRing B] {σ : A →+* B} {X : Scheme.{0}} {i : X ⟶ C}
    {q : X ⟶ Spec (CommRingCat.of B)}
    (h : IsPullback i q π (Spec.map (CommRingCat.ofHom σ))) :
    IsStableMap (pullback.fst π (Spec.map (CommRingCat.ofHom σ)) ≫ f) g d ↔
      IsStableMap (i ≫ f) g d := by
  rw [← isStableMap_iso_comp_iff h.isoPullback, h.isoPullback_hom_fst_assoc]

/-- **A family over a point is a stable map.** -/
theorem isStableFamily_iff_isStableMap {φ : C ⟶ (projectiveLine ℂ).left} :
    IsStableFamily (A := ℂ) (φ ≫ (projectiveLine ℂ).hom) φ g d ↔ IsStableMap φ g d := by
  have hid : Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = 𝟙 _ := Spec.map_id _
  have key (p : ℂ →ₐ[ℂ] ℂ) : IsStableMap (pullback.fst (φ ≫ (projectiveLine ℂ).hom)
      (Spec.map (CommRingCat.ofHom (p : ℂ →+* ℂ))) ≫ φ) g d ↔ IsStableMap φ g d := by
    have hp : (p : ℂ →+* ℂ) = algebraMap ℂ ℂ := RingHom.ext p.commutes
    have h : IsPullback (𝟙 C) (φ ≫ (projectiveLine ℂ).hom) (φ ≫ (projectiveLine ℂ).hom)
        (Spec.map (CommRingCat.ofHom (p : ℂ →+* ℂ))) := by
      rw [hp, hid]
      exact .of_horiz_isIso ⟨by simp⟩
    rw [isStableMap_fibre_iff h, Category.id_comp]
  refine ⟨fun h => (key (AlgHom.id ℂ ℂ)).1 (h.isStableMap _), fun h => ?_⟩
  have := h.isProper
  exact ⟨inferInstance, inferInstance, inferInstance, by rw [hid, Category.comp_id],
    fun p => (key p).2 h⟩

/-- **The inverse image of a family of stable maps.** -/
theorem isStableFamily_baseChange (h : IsStableFamily π f g d) {B : Type} [CommRing B] [Algebra ℂ B]
    [Algebra.FiniteType ℂ B] (a : A →ₐ[ℂ] B) {C' : Scheme.{0}} {i : C' ⟶ C}
    {π' : C' ⟶ Spec (CommRingCat.of B)}
    (hsq : IsPullback i π' π (Spec.map (CommRingCat.ofHom (a : A →+* B)))) :
    IsStableFamily π' (i ≫ f) g d where
  finiteType := inferInstance
  isProper := MorphismProperty.of_isPullback hsq h.isProper
  flat := MorphismProperty.of_isPullback hsq h.flat
  comp_hom := by
    rw [Category.assoc, h.comp_hom, hsq.w_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      AlgHom.comp_algebraMap]
  isStableMap p := by
    have h' := (IsPullback.of_hasPullback π'
      (Spec.map (CommRingCat.ofHom (p : B →+* ℂ)))).paste_horiz hsq
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp] at h'
    simpa using (isStableMap_fibre_iff h').1 (h.isStableMap (p.comp a))

end FurtherNotions.StableMap
