import Canon.Lemmas.GeometricCanonicalBasis.ConstantClasses
import Canon.Lemmas.GeometricCanonicalBasis.Duality.ProductUnit
import Canon.Lemmas.GeometricCanonicalBasis.IsContractible
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.WeaklyEtaleBaseChange
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence

/-!
# Homotopic morphisms and the constant sheaf

Let `k` be an algebraically closed field in which the prime `ℓ` is invertible. Morphisms of schemes
over `k` that are homotopic, with the affine line in the place of the interval, have the same effect
on cohomology classes and on direct images of constant sheaves. So the direct image of the constant
sheaf along a morphism that is contractible locally on the base is the constant sheaf.

## Main results

* `AdicComplex.directMap_eq_of_homotopy`: homotopic morphisms and direct images.
* `AdicComplex.isIso_constantUnit_of_isContractible`: the direct image along a morphism that is
  contractible locally on the base.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial StatementNotions.EtaleCohomology

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The projection of the affine line over a scheme over `k` is a base change of the affine line
over `k`. -/
theorem exists_isPullback_line {k : Type u} [CommRing k] {X : Scheme.{u}} (t : X ⟶ Spec (.of k)) :
    ∃ q, IsPullback (𝔸(PUnit.{u + 1}; X) ↘ X) q t
      (Spec.map (CommRingCat.ofHom (algebraMap k k[X]))) := by
  let a := MvPolynomial.uniqueAlgEquiv k PUnit.{u + 1}
  let e := AffineSpace.SpecIso PUnit.{u + 1} (.of k) ≪≫
    Scheme.Spec.mapIso a.toRingEquiv.toCommRingCatIso.symm.op
  have h : CommRingCat.ofHom (algebraMap k k[X]) =
      CommRingCat.ofHom MvPolynomial.C ≫ a.toRingEquiv.toCommRingCatIso.hom :=
    CommRingCat.hom_ext (RingHom.ext fun x ↦ (a.commutes x).symm)
  refine ⟨AffineSpace.map _ t ≫ e.hom, (AffineSpace.isPullback_map t).flip.of_iso (.refl _)
    (.refl _) e (.refl _) (by simp) (by simp) (by simp) ?_⟩
  rw [Iso.refl_hom, Category.comp_id, ← Iso.inv_comp_eq, h, Spec.map_comp]
  simp [e]

namespace AdicComplex

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S X Y X' Y' : Scheme.{u}} {m : ℤ}

section Section

/-- The direct image of the constant sheaf along the identity is the constant sheaf. -/
theorem isIso_constantUnit_id : IsIso (constantUnit ℓ (𝟙 X)) := by
  have : IsIso (constantUnit ℓ (𝟙 X) ≫ (pushforwardId ℓ).hom.app (constant ℓ X)) := by
    rw [constantUnit_id]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((pushforwardId ℓ).hom.app (constant ℓ X))

/-- If the direct image of the constant sheaf along `f` is the constant sheaf, then `f` induces
isomorphisms of direct images. -/
theorem isIso_directMap {p : X ⟶ S} {q : Y ⟶ S} (f : Y ⟶ X) (w : f ≫ p = q)
    [IsIso (constantUnit ℓ f)] : IsIso (directMap (ℓ := ℓ) f w) := by
  unfold directMap
  infer_instance

/-- If the direct image of the constant sheaf along `f` is the constant sheaf, then every class is
the inverse image of one class along `f`. -/
theorem bijective_pullbackClass (f : Y ⟶ X) [IsIso (constantUnit ℓ f)] :
    Function.Bijective (pullbackClass (ℓ := ℓ) (m := m) f) := by
  refine ⟨fun c d h ↦ ?_, fun e ↦ ⟨constantUnit ℓ f ≫ e.map (pushforward ℓ f) ≫
    (shiftFunctor _ m).map (inv (constantUnit ℓ f)), eq_of_constantUnit_comp_map_eq f ?_⟩⟩
  · rw [← cancel_mono ((shiftFunctor _ m).map (constantUnit ℓ f)),
      ← constantUnit_comp_map_pullbackClass, h, constantUnit_comp_map_pullbackClass]
  · rw [constantUnit_comp_map_pullbackClass, Category.assoc, Category.assoc, ← Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

variable {f : Y ⟶ X} [IsIso (constantUnit ℓ f)] {s t : X ⟶ Y} (hs : s ≫ f = 𝟙 X) (ht : t ≫ f = 𝟙 X)

include hs ht

/-- Two sections of a morphism `f` induce the same map of classes if the direct image of the
constant sheaf along `f` is the constant sheaf. -/
theorem pullbackClass_eq_of_comp_eq_id (c : ShiftedHom (constant ℓ Y) (constant ℓ Y) m) :
    pullbackClass s c = pullbackClass t c := by
  obtain ⟨d, rfl⟩ := (bijective_pullbackClass f).2 c
  rw [pullbackClass_comp, pullbackClass_comp, hs, ht]

/-- Two sections of a morphism `f` over `S` induce the same morphism of direct images if the direct
image of the constant sheaf along `f` is the constant sheaf. -/
theorem directMap_eq_of_comp_eq_id {p : Y ⟶ S} {q : X ⟶ S} (w : f ≫ q = p) (ws : s ≫ p = q)
    (wt : t ≫ p = q) : directMap (ℓ := ℓ) s ws = directMap t wt := by
  have := isIso_directMap (ℓ := ℓ) f w
  rw [← cancel_epi (directMap (ℓ := ℓ) f w), directMap_comp f w s ws hs (Category.id_comp q),
    directMap_comp f w t wt ht (Category.id_comp q)]

end Section

section Homotopy

variable {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)

include hℓ

attribute [local instance] ULift.algebra' in
/-- The direct image of the constant sheaf along a base change of the projection of an affine
line. -/
theorem isIso_constantUnit_of_isPullback_line (t : X ⟶ Spec (.of k)) {g' : Y' ⟶ Y}
    {f' : Y' ⟶ 𝔸(PUnit.{u + 1}; X)} {f : Y ⟶ X}
    (sq : IsPullback g' f' f (𝔸(PUnit.{u + 1}; X) ↘ X)) : IsIso (constantUnit ℓ g') := by
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  obtain ⟨J⟩ := exists_unitsResolution (ULift.{u} ℤ)
  obtain ⟨q, sq'⟩ := exists_isPullback_line t
  exact isIso_constantUnit_of_isPullback J
    (fun A ↦ (J.restrictScalars k).isTorsionEquiv_includeLeft_polynomial hℓ A) (sq.paste_vert sq')

/-- The direct image of the constant sheaf along the projection of an affine line. -/
theorem isIso_constantUnit_line (t : X ⟶ Spec (.of k)) :
    IsIso (constantUnit ℓ (𝔸(PUnit.{u + 1}; X) ↘ X)) :=
  isIso_constantUnit_of_isPullback_line hℓ t .of_id_snd

variable (y : Y ⟶ Spec (.of k)) {f g : Y ⟶ X} {H : 𝔸(PUnit.{u + 1}; Y) ⟶ X}
  (h₁ : AffineSpace.homOfVector (𝟙 Y) 1 ≫ H = f) (h₀ : AffineSpace.homOfVector (𝟙 Y) 0 ≫ H = g)

include y h₁ h₀

/-- Morphisms that are homotopic over `S` induce the same morphism of direct images. -/
theorem directMap_eq_of_homotopy {p : X ⟶ S} {q : Y ⟶ S}
    (w : H ≫ p = (𝔸(PUnit.{u + 1}; Y) ↘ Y) ≫ q) (wf : f ≫ p = q) (wg : g ≫ p = q) :
    directMap (ℓ := ℓ) f wf = directMap g wg := by
  have := isIso_constantUnit_line hℓ y
  have h (v : PUnit → Γ(Y, ⊤)) :
      AffineSpace.homOfVector (𝟙 Y) v ≫ (𝔸(PUnit.{u + 1}; Y) ↘ Y) ≫ q = q := by
    rw [AffineSpace.homOfVector_over_assoc, Category.id_comp]
  rw [← directMap_comp H w _ (h 1) h₁ wf, ← directMap_comp H w _ (h 0) h₀ wg,
    directMap_eq_of_comp_eq_id (AffineSpace.homOfVector_over _ _) (AffineSpace.homOfVector_over _ _)
      rfl (h 1) (h 0)]

end Homotopy

/-- The direct image of the constant sheaf along a contractible morphism. -/
theorem IsContractible.isIso_constantUnit {k : Type u} [Field k] [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    (x : X ⟶ Spec (.of k)) {a : Y ⟶ X} (ha : IsContractible a) : IsIso (constantUnit ℓ a) := by
  obtain ⟨s, H, hs, hH, h₁, h₀⟩ := ha
  have wa : a ≫ 𝟙 X = a := Category.comp_id a
  have w : (a ≫ s) ≫ a = a := by rw [Category.assoc, hs, Category.comp_id]
  have h : directMap (ℓ := ℓ) s hs ≫ directMap a wa = 𝟙 _ := by
    rw [directMap_comp s hs a wa rfl w, ← directMap_id (Category.id_comp a)]
    exact (directMap_eq_of_homotopy hℓ (a ≫ x) h₁ h₀ hH _ _).symm
  have : IsIso (directMap (ℓ := ℓ) a wa) := ⟨directMap s hs, by
    rw [directMap_comp a wa s hs hs (Category.comp_id _), directMap_id], h⟩
  have := isIso_constantUnit_id (ℓ := ℓ) (X := X)
  rw [← constantUnit_directMap a wa]
  infer_instance

section Local

/-- The direct image of the constant sheaf and weakly étale base changes. -/
theorem isIso_map_constantUnit_iff {g' : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'} {g : X' ⟶ X}
    [WeaklyEtale g] (sq : IsPullback g' f' f g) :
    IsIso ((pullback ℓ g).map (constantUnit ℓ f)) ↔ IsIso (constantUnit ℓ f') := by
  have := isIso_baseChange_of_weaklyEtale sq (constant ℓ Y)
  rw [← isIso_comp_left_iff (pullbackConstantIso ℓ g).hom (constantUnit ℓ f'),
    ← map_constantUnit_comp_baseChange sq.w, isIso_comp_right_iff]

/-- Whether the direct image of the constant sheaf is the constant sheaf can be checked near every
point. -/
theorem isIso_constantUnit_of_forall_exists (f : Y ⟶ X)
    (h : ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ IsIso (constantUnit ℓ (f ∣_ V))) :
    IsIso (constantUnit ℓ f) := by
  refine isIso_of_forall_exists _ fun x ↦ ?_
  obtain ⟨V, hx, hV⟩ := h x
  exact ⟨V, V.ι, inferInstance, by simpa using hx,
    (isIso_map_constantUnit_iff (isPullback_morphismRestrict f V).flip).2 hV⟩

end Local

/-- The direct image of the constant sheaf along a morphism that is contractible locally on the
base. -/
theorem isIso_constantUnit_of_isContractible {k : Type u} [Field k] [IsAlgClosed k]
    (hℓ : (ℓ : k) ≠ 0) (x : X ⟶ Spec (.of k)) (a : Y ⟶ X)
    (h : ∀ p : X, ∃ V : X.Opens, p ∈ V ∧ IsContractible (a ∣_ V)) : IsIso (constantUnit ℓ a) :=
  isIso_constantUnit_of_forall_exists a fun p ↦
    let ⟨V, hp, hV⟩ := h p
    ⟨V, hp, hV.isIso_constantUnit hℓ (V.ι ≫ x)⟩

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
