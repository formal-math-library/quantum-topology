import Canon.Lemmas.GeometricCanonicalBasis.GoodDescent
import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLinePoints

/-!
# The complement of a section of a projective line

The complement of a section of a projective line over `S` is an affine line near every point of `S`.
Hence a complex on `S` does not change under inverse and direct image along this complement if this
is so for the affine lines over the open subschemes of `S`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S U P : Scheme.{u}} {f : P ⟶ S} (L : ProjectiveLine f)
  {s : S ⟶ P} (hs : s ≫ f = 𝟙 S) {v : U ⟶ P} [IsOpenImmersion v]
  (h : IsCompl (Set.range s) (Set.range v))

include L hs h

/-- The complement of a section of a projective line is an affine line near every point of the
base. -/
theorem ProjectiveLine.exists_isPullback_of_isCompl (x : S) :
    ∃ (T : Scheme.{u}) (g : T ⟶ S) (g' : 𝔸(PUnit.{u + 1}; T) ⟶ U), IsOpenImmersion g ∧
      QuasiCompact g ∧ x ∈ Set.range g ∧ IsPullback g' (𝔸(PUnit.{u + 1}; T) ↘ T) (v ≫ f) g := by
  wlog hx : s x ∈ Set.range L.z generalizing L
  · exact this L.symm
      ((L.range_union ▸ Set.mem_univ (s x) : s x ∈ Set.range L.z ∪ Set.range L.w).resolve_left hx)
  have := L.isProper
  have : QuasiCompact L.z := by
    have : QuasiCompact (L.z ≫ f) := L.z_comp ▸ inferInstance
    exact .of_comp L.z f
  have sq := IsPullback.of_hasPullback s L.z
  set g := pullback.fst s L.z
  have hg : (g ≫ s) ≫ f = g := by rw [Category.assoc, hs, Category.comp_id]
  have sq₁ : IsPullback (pullback.fst f g) (pullback.snd f g) f ((g ≫ s) ≫ f) :=
    hg.symm ▸ .of_hasPullback f g
  obtain ⟨L', hL'⟩ := L.exists_infty_eq_lift (v := g ≫ s) (.inl (by
    rintro _ ⟨t, rfl⟩
    exact ⟨pullback.snd s L.z t, congr($sq.w.symm t)⟩)) sq₁
  have h₁ : L'.infty ≫ pullback.fst f g = g ≫ s := by rw [hL', sq₁.lift_fst]
  rw [hg] at sq₁
  have sq₂ : IsPullback g L'.infty s (pullback.fst f g) := by
    refine .of_bot ?_ h₁.symm sq₁
    rw [L'.infty_comp, hs]
    exact .of_vert_isIso ⟨by simp⟩
  have sq₃ := IsPullback.of_hasPullback v (pullback.fst f g)
  let e := IsOpenImmersion.isoOfRangeEq L'.z (pullback.snd v (pullback.fst f g))
    (L'.isCompl_range.right_unique (isCompl_of_isPullback sq₂ sq₃ h))
  refine ⟨_, g, e.hom ≫ pullback.fst v (pullback.fst f g), inferInstance, inferInstance, ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨t, ht, -⟩ := Scheme.exists_preimage_of_isPullback sq x y hy.symm
    exact ⟨t, ht⟩
  · have h₂ : e.inv ≫ L'.z = pullback.snd v (pullback.fst f g) :=
      IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
    rw [← L'.z_comp]
    exact (sq₃.paste_vert sq₁).of_iso e.symm (.refl _) (.refl _) (.refl _) (by simp)
      (by simp [reassoc_of% h₂]) (by simp) (by simp)

namespace AdicComplex

/-- The complement of a section of a projective line does not change complexes that affine lines do
not change. -/
theorem isIso_unit_of_section {K : AdicComplex ℓ S}
    (hK : ∀ {T : Scheme.{u}} (g : T ⟶ S) [IsOpenImmersion g],
      IsIso ((pullbackPushforwardAdjunction ℓ (𝔸(PUnit.{u + 1}; T) ↘ T)).unit.app
        ((pullback ℓ g).obj K))) :
    IsIso ((pullbackPushforwardAdjunction ℓ (v ≫ f)).unit.app K) := by
  refine isIso_of_forall_exists _ fun x ↦ ?_
  obtain ⟨T, g, g', _, _, hx, sq⟩ := L.exists_isPullback_of_isCompl hs h x
  have := isIso_baseChange_of_isOpenImmersion sq ((pullback ℓ (v ≫ f)).obj K)
  exact ⟨T, g, ‹_›, hx, (isIso_map_unit_iff sq.w K).2 (hK g)⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
