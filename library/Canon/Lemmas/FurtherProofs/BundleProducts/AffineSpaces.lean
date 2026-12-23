import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.Lemmas.FurtherProofs.BundleProducts.Basic
import Canon.Lemmas.StatementNotions.AmpleGenerator.AffineGenerator
import Canon.Lemmas.StatementNotions.RankOne

/-!
# Line bundles over affine spaces

Line bundles on affine space over a field are trivial and invertible functions are constant, so a
generator is given by its value at a point.

## Main results

* `AlgebraicGeometry.nonempty_iso_affineSpace_of_isLimit`: products of affine spaces.
* `AlgebraicGeometry.StackModule.existsUnique_isGenerator`: generators over affine spaces.
-/

universe u v w

open CategoryTheory Limits StatementNotions MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry.Scheme.Modules hiding pullback
open scoped TensorProduct

namespace AlgebraicGeometry

variable {k : Type u} [Field k]

/-- A product of affine spaces is an affine space. -/
theorem nonempty_iso_affineSpace_of_isLimit {X X₁ X₂ : Over (Spec (CommRingCat.of k))} {f : X ⟶ X₁}
    {g : X ⟶ X₂} (h : IsLimit (BinaryFan.mk f g)) {n m : ℕ}
    (e₁ : X₁ ≅ (Spec (.of (MvPolynomial (Fin n) k))).asOver (Spec (.of k)))
    (e₂ : X₂ ≅ (Spec (.of (MvPolynomial (Fin m) k))).asOver (Spec (.of k))) :
    Nonempty (X ≅ (Spec (.of (MvPolynomial (Fin (n + m)) k))).asOver (Spec (.of k))) := by
  let A (i : ℕ) : CommAlgCat k := .of k (MvPolynomial (Fin i) k)
  let e : MvPolynomial (Fin (n + m)) k ≃ₐ[k] MvPolynomial (Fin n) k ⊗[k] MvPolynomial (Fin m) k :=
    ((MvPolynomial.tensorEquivSum k (Fin n) (Fin m) k).restrictScalars k).trans
      (MvPolynomial.renameEquiv k finSumFinEquiv) |>.symm
  let φ : A (n + m) ≅ A n ⊗ A m := CommAlgCat.isoMk e
  have : (algSpec (CommRingCat.of k)).Monoidal := braidedAlgSpec.toMonoidal
  exact ⟨h.conePointUniqueUpToIso (tensorProductIsBinaryProduct X₁ X₂) ≪≫ (e₁ ⊗ᵢ e₂) ≪≫
    Functor.Monoidal.μIso (algSpec (CommRingCat.of k)) (op (A n)) (op (A m)) ≪≫
      (algSpec (CommRingCat.of k)).mapIso φ.op⟩

variable {S : Over (Spec (CommRingCat.of k))} {σ : Type}
  (e : S ≅ (Spec (.of (MvPolynomial σ k))).asOver (Spec (.of k)))

include e

/-- Invertible functions on affine space are constant. -/
theorem exists_appTop_eq_of_isUnit {u : Γ(S.left, ⊤)} (hu : IsUnit u) :
    ∃ c, S.hom.appTop c = u := by
  let A := CommRingCat.of (MvPolynomial σ k)
  let φ : A ≅ Γ(S.left, ⊤) :=
    (Scheme.ΓSpecIso A).symm ≪≫ Scheme.Γ.mapIso ((Over.forget _).mapIso e).op
  have h := hu.map φ.inv.hom
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced] at h
  obtain ⟨c, hc⟩ : ∃ c, MvPolynomial.C c = φ.inv u :=
    ⟨_, (MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 h.2).symm⟩
  refine ⟨(Scheme.ΓSpecIso (.of k)).inv c, ?_⟩
  have h1 : (Scheme.ΓSpecIso (.of k)).inv ≫ S.hom.appTop =
      CommRingCat.ofHom (algebraMap k A) ≫ φ.hom := by
    rw [← Over.w e.hom, Scheme.Hom.comp_appTop]
    exact (Scheme.ΓSpecIso_inv_naturality_assoc _ _).symm
  refine (ConcreteCategory.congr_hom h1 c).trans ((congrArg φ.hom hc).trans ?_)
  exact congr($(φ.inv_hom_id) u)

/-- An invertible module on affine space has a generator. -/
theorem exists_isGenerator_of_affineSpace {M : S.left.Modules} (hM : M.IsInvertible) :
    ∃ s : Γ(M, ⊤), IsGenerator M s := by
  let i : S.left ≅ Spec (.of (MvPolynomial σ k)) := (Over.forget _).mapIso e
  have : IsAffine S.left := .of_isIso i.hom
  let φ : MvPolynomial σ k ≃+* Γ(S.left, ⊤) :=
    ((Scheme.ΓSpecIso (.of (MvPolynomial σ k))).symm ≪≫
      Scheme.Γ.mapIso i.op).commRingCatIsoToRingEquiv
  have := φ.symm.toMulEquiv.isDomain (MvPolynomial σ k)
  have := φ.toMulEquiv.uniqueFactorizationMonoid inferInstance
  exact exists_isGenerator hM (isAffineOpen_top _)

omit e

/-- Constant functions have constant inverse images. -/
theorem appTop_hom_apply {S T : Over (Spec (CommRingCat.of k))} (f : S ⟶ T)
    (c : Γ(Spec (CommRingCat.of k), ⊤)) :
    f.left.appTop (T.hom.appTop c) = S.hom.appTop c := by
  rw [← Over.w f, Scheme.Hom.comp_appTop]
  rfl

/-- The functions on a point. -/
theorem bijective_appTop_hom {S : Over (Spec (CommRingCat.of k))} (hS : IsIso S.hom) :
    Function.Bijective S.hom.appTop := by
  let q : S.left ⟶ Spec (.of k) := S.hom
  have : IsIso q := hS
  have : IsIso q.appTop := inferInstanceAs (IsIso (q.app ⊤))
  exact ConcreteCategory.bijective_of_isIso q.appTop

/-- Invertible functions on a point. -/
theorem exists_isUnit_appTop_eq {S : Over (Spec (CommRingCat.of k))} (hS : IsIso S.hom)
    {a : Γ(S.left, ⊤)} (ha : IsUnit a) : ∃ c, IsUnit c ∧ S.hom.appTop c = a := by
  have h := bijective_appTop_hom hS
  obtain ⟨c, rfl⟩ := h.2 a
  exact ⟨c, (MulEquiv.isUnit_map (MulEquiv.ofBijective S.hom.appTop.hom h)).1 ha, rfl⟩

variable {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over (Spec (CommRingCat.of k))} {M : StackModule p}

/-- **A generator over affine space is given by its value at a point.** -/
theorem StackModule.existsUnique_isGenerator (hM : M.IsLineBundle) {o z : Y} (g : o ⟶ z)
    (ho : IsIso (p.obj o).hom) {σ : Type}
    (hz : Nonempty (p.obj z ≅ (Spec (.of (MvPolynomial σ k))).asOver (Spec (.of k))))
    {ε : Γ(M.obj o, ⊤)} (hε : IsGenerator (M.obj o) ε) :
    ∃! s, IsGenerator (M.obj z) s ∧ restrictSection M g s = ε := by
  obtain ⟨e⟩ := hz
  obtain ⟨s₀, hs₀⟩ := exists_isGenerator_of_affineSpace e
    (StatementNotions.isInvertible_of_rank_one (hM.isLocallyFree z))
  obtain ⟨a, ha, has⟩ := (isGenerator_restrictSection hM g hs₀).exists_isUnit_smul hε
  obtain ⟨c, hc, rfl⟩ := exists_isUnit_appTop_eq ho ha
  refine ⟨(p.obj z).hom.appTop c • s₀, ⟨hs₀.smul (hc.map (p.obj z).hom.appTop.hom), ?_⟩, ?_⟩
  · rw [restrictSection_smul, appTop_hom_apply, has]
  · rintro s ⟨hs, hsε⟩
    obtain ⟨u, hu, rfl⟩ := hs₀.exists_isUnit_smul hs
    obtain ⟨d, rfl⟩ := exists_appTop_eq_of_isUnit e hu
    rw [restrictSection_smul, appTop_hom_apply] at hsε
    congr 2
    refine (bijective_appTop_hom ho).1 ((isGenerator_restrictSection hM g hs₀ ⊤ le_rfl).1 ?_)
    dsimp only
    rw [res_self]
    exact hsε.trans has.symm

end AlgebraicGeometry
