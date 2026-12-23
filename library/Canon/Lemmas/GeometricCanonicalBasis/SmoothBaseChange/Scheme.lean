/-
Smooth base change for the constant sheaf.
-/
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.AffineBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.ConstantSections
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Smooth base change for schemes

Derived direct images of constant sheaves commute with smooth base change, over an algebraically
closed field in which `ℓ` is invertible.

## Main results

* `AdicComplex.isIso_constantUnit_of_smooth`: the constant sheaf and germs of smooth morphisms.
* `AdicComplex.isIso_baseChange_constant_of_smooth`: smooth base change for the constant sheaf.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open Algebra.TensorProduct (includeLeft)

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- Weakly étale morphisms give weakly étale homomorphisms between rings of functions on affine open
subschemes. -/
theorem weaklyEtale_appLE {S V : Scheme.{u}} (s : V ⟶ S) [WeaklyEtale s] {T : S.Opens}
    {W : V.Opens} (hT : IsAffineOpen T) (hW : IsAffineOpen W) (h : W ≤ s ⁻¹ᵁ T) :
    WeaklyEtale (Spec.map (s.appLE T W h)) := by
  have : WeaklyEtale (Spec.map (s.appLE T W h) ≫ hT.fromSpec) := by
    rw [hT.SpecMap_appLE_fromSpec s hW h]
    infer_instance
  exact .of_comp _ hT.fromSpec

/-- Let `V` be weakly étale over a smooth scheme over `U`, where `U` and `V` are affine. Locally the
functions on `V` are a weakly étale algebra over a smooth algebra over the functions on `U`. -/
theorem exists_smooth_of_isMaximal {U S V : Scheme.{u}} [IsAffine U] [IsAffine V] (s : V ⟶ S)
    [WeaklyEtale s] (r : S ⟶ U) [Smooth r] [Algebra Γ(U, ⊤) Γ(V, ⊤)]
    (h : algebraMap Γ(U, ⊤) Γ(V, ⊤) = (s ≫ r).appTop.hom) (q : Ideal Γ(V, ⊤)) (hq : q.IsMaximal) :
    ∃ c ∉ q, ∃ (C R : Type u) (_ : CommRing C) (_ : CommRing R) (_ : Algebra Γ(V, ⊤) C)
      (_ : Algebra Γ(U, ⊤) C) (_ : Algebra Γ(U, ⊤) R) (_ : Algebra R C),
      IsScalarTower Γ(U, ⊤) Γ(V, ⊤) C ∧ IsScalarTower Γ(U, ⊤) R C ∧ IsLocalization.Away c C ∧
        Algebra.Smooth Γ(U, ⊤) R ∧ Algebra.WeaklyEtale R C := by
  let x : V := (isAffineOpen_top V).fromSpec ⟨q, hq.isPrime⟩
  obtain ⟨T, hT, hxT, -⟩ := exists_isAffineOpen_mem_and_subset (x := s x) (U := ⊤) trivial
  obtain ⟨c, hc, hxc⟩ := (isAffineOpen_top V).exists_basicOpen_le
    (V := s ⁻¹ᵁ T) ⟨x, hxT⟩ trivial
  let W := V.basicOpen c
  let : Algebra Γ(U, ⊤) Γ(V, W) := ((s ≫ r).appLE ⊤ W le_top).hom.toAlgebra
  let : Algebra Γ(U, ⊤) Γ(S, T) := (r.appLE ⊤ T le_top).hom.toAlgebra
  let : Algebra Γ(S, T) Γ(V, W) := (s.appLE T W hc).hom.toAlgebra
  refine ⟨c, ((isAffineOpen_top V).fromSpec_preimage_basicOpen c).le hxc, Γ(V, W), Γ(S, T),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq' ?_, .of_algebraMap_eq' ?_, inferInstance,
    r.smooth_appLE (isAffineOpen_top U) hT le_top, (weaklyEtale_SpecMap_iff _ _).1
      (weaklyEtale_appLE s hT ((isAffineOpen_top V).basicOpen c) hc)⟩
  · rw [h]
    rfl
  · exact congrArg CommRingCat.Hom.hom (Scheme.Hom.appLE_comp_appLE s r _ _ _ _ _).symm

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k] [NeZero (ℓ : k)]

namespace AdicComplex

/-- Let `V` be weakly étale over a smooth scheme over `U`, where `U` and `V` are affine schemes with
split étale covers, such that `V ⟶ U` gives a local homomorphism of rings and all idempotent
functions on `V` come from `U`. Over every scheme over `U` the constant sheaf is the derived direct
image of the constant sheaf on the base change of `V`. -/
theorem isIso_constantUnit_of_smooth {U V S U' V' : Scheme.{u}} [IsAffine U] [IsAffine V]
    (π : U ⟶ Spec (.of k)) (s : V ⟶ S) [WeaklyEtale s] (r : S ⟶ U) [Smooth r]
    (h : IsGermHom (s ≫ r).appTop.hom) {q : V' ⟶ U'} {p' : V' ⟶ V} {p : U' ⟶ U}
    (sq : IsPullback q p' p (s ≫ r)) : IsIso (constantUnit ℓ q) := by
  refine isIso_of_forall_isIso_sections _ fun W hW ↦ ?_
  suffices IsIso (sectionsMap (constantUnit ℓ q) (𝟙 ((proEtBaseChange q).obj W))) from
    (isIso_comp_right_iff _ _).1 this
  let W' := (proEtBaseChange q).obj W
  have sq₁ : IsPullback (proEtBaseChangeFst q W) W'.hom W.hom q := .of_hasPullback _ _
  have sq₂ : IsPullback (proEtBaseChangeFst q W) (W'.hom ≫ p') (W.hom ≫ p) (s ≫ r) :=
    (sq₁.flip.paste_horiz sq.flip).flip
  have hW' : IsAffine W'.left := .of_isPullback sq₂
  let : Algebra k Γ(U, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ π.appTop).hom.toAlgebra
  let : Algebra Γ(U, ⊤) Γ(V, ⊤) := (s ≫ r).appTop.hom.toAlgebra
  let : Algebra Γ(U, ⊤) Γ(W.left, ⊤) := (W.hom ≫ p).appTop.hom.toAlgebra
  let : Algebra Γ(V, ⊤) Γ(W'.left, ⊤) := (W'.hom ≫ p').appTop.hom.toAlgebra
  let : Algebra Γ(W.left, ⊤) Γ(W'.left, ⊤) := (proEtBaseChangeFst q W).appTop.hom.toAlgebra
  let : Algebra Γ(U, ⊤) Γ(W'.left, ⊤) :=
    ((algebraMap Γ(W.left, ⊤) Γ(W'.left, ⊤)).comp (algebraMap Γ(U, ⊤) Γ(W.left, ⊤))).toAlgebra
  let : Algebra k Γ(W.left, ⊤) :=
    ((algebraMap Γ(U, ⊤) Γ(W.left, ⊤)).comp (algebraMap k Γ(U, ⊤))).toAlgebra
  have : IsScalarTower k Γ(U, ⊤) Γ(W.left, ⊤) := .of_algebraMap_eq' rfl
  have : IsScalarTower Γ(U, ⊤) Γ(W.left, ⊤) Γ(W'.left, ⊤) := .of_algebraMap_eq' rfl
  have h₁ := isPushout_appTop_of_isPullback sq₂
  have : IsScalarTower Γ(U, ⊤) Γ(V, ⊤) Γ(W'.left, ⊤) :=
    .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h₁.w)
  have : Algebra.IsPushout Γ(U, ⊤) Γ(W.left, ⊤) Γ(V, ⊤) Γ(W'.left, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.1 h₁
  have := h.hasEtaleSections_left
  have := h.hasEtaleSections_right
  have : IsLocalHom (algebraMap Γ(U, ⊤) Γ(V, ⊤)) := h.isLocalHom
  refine isIso_sectionsMap_constantUnit_of_isTorsionEquiv hW hW' (p ≫ π)
    (φ := (includeLeft : Γ(W.left, ⊤) →ₐ[k] Γ(W.left, ⊤) ⊗[Γ(U, ⊤)] Γ(V, ⊤))) (fun J ↦ ?_) (.refl _)
    (Algebra.IsPushout.equiv Γ(U, ⊤) Γ(W.left, ⊤) Γ(V, ⊤) Γ(W'.left, ⊤)).toRingEquiv fun a ↦ ?_
  · exact isTorsionEquiv_includeLeft_of_smooth J (NeZero.ne _) Γ(U, ⊤) Γ(V, ⊤) h.exists_map_eq
      (exists_smooth_of_isMaximal s r rfl) Γ(W.left, ⊤)
  · exact ((Algebra.IsPushout.equiv Γ(U, ⊤) Γ(W.left, ⊤) Γ(V, ⊤) Γ(W'.left, ⊤)).commutes a).trans
      (congrArg (fun f ↦ f.appTop.hom a) (Category.id_comp (proEtBaseChangeFst q W))).symm

/-- **Smooth base change** for the constant sheaf on schemes over an algebraically closed field in
which `ℓ` is invertible. -/
theorem isIso_baseChange_constant_of_smooth {X Y X' Y' : Scheme.{u}} {g' : Y' ⟶ Y} {f : Y ⟶ X}
    {f' : Y' ⟶ X'} {g : X' ⟶ X} [Smooth g] (π : X ⟶ Spec (.of k)) (sq : IsPullback g' f' f g) :
    IsIso ((baseChange sq.w).app (constant ℓ Y)) := by
  rw [← isIso_comp_right_iff _ ((pushforward ℓ f').map (pullbackConstantIso ℓ g').hom),
    ← homEquiv_symm_pushforwardSquareIso]
  refine isIso_homEquiv_symm_of_isGermPair _ fun V U v hv ↦ ?_
  have := hv.isAffine_left
  have := hv.isAffine_right
  have : Smooth (proEtBaseChangeFst g U) := inferInstanceAs (Smooth (pullback.fst U.hom g))
  obtain ⟨v', hv'⟩ := exists_isPullback_proEtBaseChange sq v
  let U' := (proEtBaseChange f).obj U
  let V' := (proEtBaseChange f').obj V
  let q : V'.left ⟶ U'.left := v'.left ≫ proEtBaseChangeFst g' U'
  have : IsIso (constantUnit ℓ q) := isIso_constantUnit_of_smooth (U := U.left) (U.hom ≫ π) v.left
    (proEtBaseChangeFst g U) hv.isGermHom hv'
  let u {X : Scheme.{u}} (U : X.ProEt) : (proEtMap U.hom).obj (.mk (𝟙 U.left)) ≅ U :=
    MorphismProperty.Over.isoMk (Iso.refl _) rfl
  obtain ⟨w, hw⟩ : ∃ w : (proEtMap V'.hom).obj (.mk (𝟙 V'.left)) ⟶
      (proEtBaseChange g').obj ((proEtMap U'.hom).obj (.mk (𝟙 U'.left))),
        w.left ≫ proEtBaseChangeFst g' _ = q :=
    ⟨proEtLift g' q ((congrArg (q ≫ ·) (Category.id_comp U'.hom)).trans
      ((comp_proEtBaseChangeFst_hom g' v').trans (congrArg (· ≫ g') (Category.id_comp _)).symm)),
        proEtLift_fst g' _ _⟩
  refine (isIso_sectionsMap_square_iff sq.w (constantUnit ℓ g') v (u := (u U').hom) (v' := w)
    (u' := (u V').hom) ?_).2 (isIso_sectionsMap_constantUnit_of_isIso w hw)
  rw [hw]
  exact (congrArg (q ≫ ·) (Category.id_comp _)).trans
    (hv'.w.trans (congrArg (· ≫ _) (Category.id_comp _)).symm)

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
