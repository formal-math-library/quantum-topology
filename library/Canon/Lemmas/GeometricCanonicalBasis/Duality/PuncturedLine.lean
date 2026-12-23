import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveLinePoints
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The punctured affine line

The part of the affine line over a scheme `S` where the coordinate is invertible is the complement
of the zero section, and it is the product of `S` with the spectrum of the Laurent polynomials.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry LaurentPolynomial

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {S V W : Scheme.{u}} {A : CommRingCat.{u}} {k : Type u} [Field k]

/-- The ring homomorphism given by a morphism to an affine scheme. -/
def ringHomOfHom (b : W ⟶ Spec A) : A ⟶ Γ(W, ⊤) := (Scheme.ΓSpecIso A).inv ≫ b.appTop

/-- Naturality in the source. -/
theorem ringHomOfHom_comp (g : V ⟶ W) (b : W ⟶ Spec A) :
    ringHomOfHom (g ≫ b) = ringHomOfHom b ≫ g.appTop := by
  simp [ringHomOfHom]

/-- Naturality in the ring. -/
theorem ringHomOfHom_comp_SpecMap {B : CommRingCat.{u}} (φ : B ⟶ A) (b : W ⟶ Spec A) :
    ringHomOfHom (b ≫ Spec.map φ) = φ ≫ ringHomOfHom b := by
  simp [ringHomOfHom]

/-- A morphism to an affine scheme is determined by the map that it induces on global sections. -/
theorem ringHomOfHom_injective : Function.Injective (ringHomOfHom : (W ⟶ Spec A) → _) :=
  fun _ _ h ↦ ext_of_isAffine ((cancel_epi _).1 h)

/-- Morphisms to the punctured line over `k` are determined by the structure over `k` and the
coordinate. -/
theorem hom_laurent_ext {b b' : W ⟶ Spec (.of k[T;T⁻¹])}
    (h : b ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) =
      b' ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))
    (h' : ringHomOfHom b (T 1 : k[T;T⁻¹]) = ringHomOfHom b' (T 1 : k[T;T⁻¹])) : b = b' := by
  refine ringHomOfHom_injective (CommRingCat.hom_ext
    (IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial k))
      (Polynomial.ringHom_ext (fun a ↦ ?_) ?_)))
  · have := congrArg ringHomOfHom h
    rw [ringHomOfHom_comp_SpecMap, ringHomOfHom_comp_SpecMap] at this
    simpa using ConcreteCategory.congr_hom this a
  · simpa using h'

/-- There is a morphism to the punctured line over `k` with given structure over `k` and given
invertible coordinate. -/
theorem exists_hom_laurent (a : W ⟶ Spec (.of k)) {t : Γ(W, ⊤)} (ht : IsUnit t) :
    ∃ b : W ⟶ Spec (.of k[T;T⁻¹]),
      b ≫ Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])) = a ∧
        ringHomOfHom b (T 1 : k[T;T⁻¹]) = t := by
  obtain ⟨t, rfl⟩ := ht
  let φ : CommRingCat.of k[T;T⁻¹] ⟶ Γ(W, ⊤) :=
    CommRingCat.ofHom (eval₂ (ringHomOfHom a).hom t)
  have h : ringHomOfHom (W.toSpecΓ ≫ Spec.map φ) = φ := by simp [ringHomOfHom]
  refine ⟨W.toSpecΓ ≫ Spec.map φ, ringHomOfHom_injective ?_, ?_⟩
  · rw [ringHomOfHom_comp_SpecMap, h]
    ext x
    exact eval₂_C _ _ _
  · rw [h]
    exact (eval₂_T _ _ _).trans (by simp)

/-- The part of the affine line over `S` where the coordinate is invertible is the product of `S`
with the punctured line. -/
theorem exists_isPullback_laurent (s : S ⟶ Spec (.of k)) (j : V ⟶ 𝔸(PUnit.{u + 1}; S))
    [IsOpenImmersion j]
    (hj : Set.range j = (Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit) : Set _)) :
    ∃ y : V ⟶ Spec (.of k[T;T⁻¹]), IsPullback (j ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) y s
      (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹]))) := by
  obtain ⟨y, hy, hy'⟩ := exists_hom_laurent ((j ≫ 𝔸(PUnit.{u + 1}; S) ↘ S) ≫ s)
    (isUnit_appTop_ι hj.le)
  have key {W : Scheme.{u}} (m : W ⟶ V) : m ≫ j = affinePoint (m ≫ j ≫ 𝔸(PUnit.{u + 1}; S) ↘ S)
      (ringHomOfHom (m ≫ y) (T 1 : k[T;T⁻¹])) := by
    rw [ringHomOfHom_comp, CommRingCat.comp_apply, hy', ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, ← Category.assoc]
    exact eq_affinePoint _
  have h (c : PullbackCone s (Spec.map (CommRingCat.ofHom (algebraMap k k[T;T⁻¹])))) :
      ∃ l : c.pt ⟶ V, l ≫ j ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = c.fst ∧ l ≫ y = c.snd := by
    have ht : IsUnit (ringHomOfHom c.snd (T 1 : k[T;T⁻¹])) :=
      (isUnit_T 1).map (ringHomOfHom c.snd).hom
    rw [← affinePoint_appTop c.fst (ringHomOfHom c.snd (T 1 : k[T;T⁻¹]))] at ht
    obtain ⟨l, hl⟩ : ∃ l, l ≫ j = affinePoint c.fst (ringHomOfHom c.snd (T 1 : k[T;T⁻¹])) :=
      ⟨_, IsOpenImmersion.lift_fac j _ ((range_subset_of_isUnit ht).trans hj.ge)⟩
    have h₁ : l ≫ j ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = c.fst := by
      rw [← Category.assoc, hl, AffineSpace.homOfVector_over]
    refine ⟨l, h₁, hom_laurent_ext ?_ ?_⟩
    · rw [Category.assoc, hy, ← Category.assoc, h₁, c.condition]
    · have h₂ := hl.symm.trans (key l)
      rw [h₁] at h₂
      exact (affinePoint_injective h₂).symm
  choose l hl hl' using h
  refine ⟨y, ⟨⟨hy.symm⟩, ⟨PullbackCone.IsLimit.mk _ l hl hl' fun c m h₁ h₂ ↦ ?_⟩⟩⟩
  rw [← cancel_mono j, key, key, h₁, h₂, hl, hl']

/-- The zero section of the affine line is the complement of the punctured line. -/
theorem isCompl_range_zero (j : V ⟶ 𝔸(PUnit.{u + 1}; S))
    (hj : Set.range j = (Scheme.basicOpen _ (AffineSpace.coord S PUnit.unit) : Set _)) :
    IsCompl (Set.range (affinePoint (𝟙 S) 0)) (Set.range j) := by
  obtain ⟨P, f, ⟨L⟩⟩ := exists_projectiveLine S
  have h := L.isCompl_range.preimage L.w
  have h₁ : L.w ⁻¹' Set.range L.z = Set.range j :=
    (SetLike.ext'_iff.1 L.symm.preimage_opensRange).trans hj.symm
  have h₂ : L.w ⁻¹' Set.range L.infty = Set.range (affinePoint (𝟙 S) 0) := by
    rw [ProjectiveLine.infty, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    exact Set.preimage_image_eq _ L.w.isOpenEmbedding.injective
  rwa [h₁, h₂] at h

end ComparisonTheorems.GeometricCanonicalBasis
