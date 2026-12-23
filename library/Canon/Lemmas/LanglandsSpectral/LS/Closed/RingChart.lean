import Canon.Lemmas.LanglandsSpectral.LS.Closed.KernelBaseChange
import Canon.Lemmas.LanglandsSpectral.LS.Closed.SquareZeroGenerator
import Canon.Lemmas.LanglandsSpectral.LS.ResidueDuality

/-!
# Charts of a curve after base change to a ring

Over the preimage of an affine open of a curve in its base change to a ring `T`, the functions on
the neighbourhood of the diagonal that vanish on the diagonal are the differentials over `T`, and
the one-forms with values in an associated bundle have frames near every point of a family over
any parameters.

## Main results

* `LanglandsSpectral.exists_isFormsMap_preimage`.
* `LanglandsSpectral.hasFormFrames_family`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood DerivedGeometry
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (constants)
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

namespace LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {T : Type u} [CommRing T] [Algebra k T]

omit [IsSeparated X.hom] in
/-- Whiskering with `S` is the base change along the projection. -/
theorem isPullback_whiskerRight {A B : Over (Spec (CommRingCat.of k))} (g : A ⟶ B)
    (S : Over (Spec (CommRingCat.of k))) :
    IsPullback (CartesianMonoidalCategory.fst A S).left (g ▷ S).left g.left
      (CartesianMonoidalCategory.fst B S).left := by
  refine IsPullback.of_bot ?_ (congrArg CommaMorphism.left (whiskerRight_fst g S)).symm
    (IsPullback.of_hasPullback B.hom S.hom)
  have h : (g ▷ S).left ≫ pullback.snd B.hom S.hom = pullback.snd A.hom S.hom :=
    congrArg CommaMorphism.left (whiskerRight_snd g S)
  rw [h, Over.w]
  exact IsPullback.of_hasPullback A.hom S.hom

/-- **Over the preimage of an affine open in the base change to a ring `T`, the differentials
over `T` are the functions on the neighbourhood vanishing on the diagonal.** -/
theorem exists_isFormsMap_preimage {W₀ : X.left.Opens} (hW₀ : IsAffineOpen W₀)
    {W : (X ⊗ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k T)))).left.Opens}
    (hW' : W = (CartesianMonoidalCategory.fst X _).left ⁻¹ᵁ W₀) :
    let S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k T)))
    letI := (baseScalars (CartesianMonoidalCategory.snd X S).left W).toAlgebra
    ∃ θ : Ω[Γ((X ⊗ S).left, W)⁄T] →+
        Γ((firstOver X ⊗ S).left, (firstFst X ▷ S).left ⁻¹ᵁ W), IsFormsMap θ := by
  subst hW'
  intro S
  let W := (CartesianMonoidalCategory.fst X S).left ⁻¹ᵁ W₀
  let π := (CartesianMonoidalCategory.fst X S).left
  let f := (CartesianMonoidalCategory.snd X S).left
  have hπ : IsPullback π f X.hom (Spec.map (CommRingCat.ofHom (algebraMap k T))) :=
    IsPullback.of_hasPullback _ _
  have hW : IsAffineOpen W := isAffineOpen_preimage (Y := Over.mk f) π hπ hW₀
  let V := (firstFst X).left ⁻¹ᵁ W₀
  let U := (firstFst X ▷ S).left ⁻¹ᵁ W
  have hV : IsAffineOpen V := isAffineOpen_firstNeighbourhood hW₀
  have hV₁ : V ≤ (firstSnd X).left ⁻¹ᵁ W₀ := (preimage_fst_eq_snd X.hom 1 W₀).le
  have hV₀ : W₀ ≤ (firstDiag X).left ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, firstDiag_firstFst]
    exact le_rfl
  have hH := isPullback_whiskerRight (firstFst X) S
  have hle : U ≤ (CartesianMonoidalCategory.fst (firstOver X) S).left ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hH.w, Scheme.Hom.comp_preimage]
  let pA := ((firstFst X).left.appLE _ _ (le_refl V)).hom
  let πB := (π.app W₀).hom
  let pB := ((firstFst X ▷ S).left.appLE _ _ (le_refl U)).hom
  let jC := ((CartesianMonoidalCategory.fst (firstOver X) S).left.appLE _ _ hle).hom
  have H : ∀ (D : (firstOver X ⊗ S).left.Opens)
      (_ : D = (CartesianMonoidalCategory.fst (firstOver X) S).left ⁻¹ᵁ V ⊓ U) (i₁ : D ≤ U)
      (i₂ : D ≤ (CartesianMonoidalCategory.fst (firstOver X) S).left ⁻¹ᵁ V),
      IsPushout (π.app W₀) ((firstFst X).left.appLE W₀ V le_rfl)
        ((firstFst X ▷ S).left.appLE W D i₁)
        ((CartesianMonoidalCategory.fst (firstOver X) S).left.appLE V D i₂) := by
    rintro D rfl _ _
    rw [Scheme.Hom.app_eq_appLE π]
    exact (Scheme.Modules.isPushout_inf_preimage_of_isPullback hH
      hV hW hW₀ le_rfl le_rfl).flip
  have hpush := H U (inf_eq_right.2 hle).symm le_rfl hle
  let _ : Algebra k Γ((X ⊗ S).left, W) := groundAlgebra k (Over.mk f) W
  let _ := (baseScalars f W).toAlgebra
  let _ := πB.toAlgebra
  let _ := pA.toAlgebra
  let _ := pB.toAlgebra
  let _ := jC.toAlgebra
  let _ : Algebra Γ(X.left, W₀) Γ((firstOver X ⊗ S).left, U) := (pB.comp πB).toAlgebra
  have : IsScalarTower k T Γ((X ⊗ S).left, W) := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k Γ(X.left, W₀) Γ((X ⊗ S).left, W) :=
    .of_algebraMap_eq fun c => (app_algebraMap (Y := Over.mk f) π hπ W₀ c).symm
  have : Algebra.IsPushout k T Γ(X.left, W₀) Γ((X ⊗ S).left, W) :=
    isPushout_sections (Y := Over.mk f) π hπ hW₀
  have hπB : ∀ a, (π.appLE _ _ (le_refl W)).hom a = πB a := fun a =>
    (ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE π (U := W₀)) a).symm
  have : IsScalarTower Γ(X.left, W₀) Γ((X ⊗ S).left, W) Γ((firstOver X ⊗ S).left, U) :=
    .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(X.left, W₀) Γ((firstOver X).left, V) Γ((firstOver X ⊗ S).left, U) :=
    .of_algebraMap_eq fun a => ConcreteCategory.congr_hom hpush.w a
  have : Algebra.IsPushout Γ(X.left, W₀) Γ((X ⊗ S).left, W) Γ((firstOver X).left, V)
      Γ((firstOver X ⊗ S).left, U) :=
    CommRingCat.isPushout_iff_isPushout.1 hpush
  obtain ⟨θ₀, hi, h0, hs, hsq, hsmul, hD⟩ := exists_kaehlerSections X.hom hW₀ V rfl
    hV₁ hV₀
  let θ₁ : Ω[Γ(X.left, W₀)⁄k] →+ Γ((firstOver X).left, V) := θ₀
  let θA : Ω[Γ(X.left, W₀)⁄k] →ₗ[Γ(X.left, W₀)] Γ((firstOver X).left, V) :=
    { toFun := θ₁, map_add' := map_add θ₁
      map_smul' := fun a η => (hsmul a η).trans (Algebra.smul_def a (θ₁ η)).symm }
  let δA : Γ((firstOver X).left, V) →ₐ[Γ(X.left, W₀)] Γ(X.left, W₀) :=
    { ((firstDiag X).left.appLE _ _ hV₀).hom with
      commutes' := appLE_appLE_section (congrArg CommaMorphism.left (firstDiag_firstFst X))
        le_rfl hV₀ }
  let qA := ((firstSnd X).left.appLE _ _ hV₁).hom
  let δ := ((firstDiag X ▷ S).left.appLE _ _ (le_firstDiag_preimage W)).hom
  let q := ((firstSnd X ▷ S).left.appLE _ _ (preimage_firstSnd_whisker W)).hom
  obtain ⟨θ, hθi, hθ0, hθs, hθsq, hθsmul, hθD⟩ := exists_kernelHom_baseChange (T := T)
    (B := Γ((X ⊗ S).left, W)) (P := Γ((firstOver X ⊗ S).left, U)) θA hi δA h0 hs
    (fun η η' => hsq _ _ (h0 η) (h0 η')) qA hD δ
    (appLE_appLE_section (congrArg CommaMorphism.left firstDiag_whisker_fst) le_rfl
      (le_firstDiag_preimage W))
    (fun c => by
      refine (appLE_appLE_of_eq (congrArg CommaMorphism.left (whiskerRight_fst (firstDiag X) S))
        hle (le_firstDiag_preimage W) (fun _ hz => hV₀ hz) c).trans ?_
      exact (appLE_appLE_of_eq rfl hV₀ le_rfl _ c).symm.trans (hπB _))
    q
    (fun a => by
      have h' : U ≤ ((CartesianMonoidalCategory.fst (firstOver X) S) ≫ firstSnd X).left ⁻¹ᵁ W₀ :=
        fun _ hz => hV₁ (hle hz)
      exact (congrArg q (hπB a)).symm.trans ((appLE_appLE_of_eq
        (congrArg CommaMorphism.left (whiskerRight_fst (firstSnd X) S)) le_rfl
        (preimage_firstSnd_whisker W) h' a).trans
        (appLE_appLE_of_eq rfl hV₁ hle h' a).symm))
    (fun r => by
      let r' : Γ(S.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of T)).inv r
      have h' : U ≤ (CartesianMonoidalCategory.snd (firstOver X) S).left ⁻¹ᵁ ⊤ := le_top
      exact (appLE_appLE_of_eq (congrArg CommaMorphism.left (whiskerRight_snd (firstSnd X) S))
        le_top (preimage_firstSnd_whisker W) h' r').trans
        (appLE_appLE_of_eq (congrArg CommaMorphism.left (whiskerRight_snd (firstFst X) S))
          le_top le_rfl h' r').symm)
  exact ⟨θ, hθi, hθ0, hθs, hθsq, hθsmul, hθD⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The one-forms of a family on a curve have frames near every point**, whatever the
parameters. -/
theorem hasFormFrames_family [SmoothOfRelativeDimension 1 X.hom]
    {S : Over (Spec (CommRingCat.of k))}
    (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S))
    (V : FDComod.{u, u} k H) : HasFormFrames P V := fun x => by
  let π := (CartesianMonoidalCategory.fst X S).left
  obtain ⟨U₁, e, hx₁, he⟩ := P.exists_spanning V x
  obtain ⟨U, hxU, hU, ⟨b⟩⟩ := CurveBridge.exists_omegaChart X.hom (π x)
  have h₀ : U ≤ (firstDiag X).left ⁻¹ᵁ (firstFst X).left ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, firstDiag_firstFst]
    exact le_rfl
  obtain ⟨θ, hi, h0, hs, hsq, hsmul, -⟩ := exists_kaehlerSections X.hom hU _ rfl
    (preimage_fst_eq_snd X.hom 1 U).le h₀
  let _ := (constants X.hom U).toAlgebra
  have hb := bijective_squareZero_of_basis ((firstFst X).left.appLE _ _ le_rfl).hom
    ((firstDiag X).left.appLE _ _ h₀).hom
    (appLE_appLE_section (congrArg CommaMorphism.left (firstDiag_firstFst X)) le_rfl h₀)
    θ hi h0 hs hsmul b
  obtain ⟨g, hg⟩ := exists_generator_of_isPullback (δ := (firstDiag X).left)
    (δ' := (firstDiag X ▷ S).left)
    (isPullback_whiskerRight (firstFst X) S)
    (congrArg CommaMorphism.left firstDiag_whisker_fst)
    (congrArg CommaMorphism.left (whiskerRight_fst (firstDiag X) S)) hU
    (isAffineOpen_firstNeighbourhood hU) h₀ (hsq _ _ (h0 _) (h0 _)) (h0 _) hb
  have hgen : IsFormGenerator X S g := hg
  exact ⟨U₁ ⊓ π ⁻¹ᵁ U, ⟨hx₁, hxU⟩, ⟨_, he.res inf_le_left⟩, _, hgen.res inf_le_right⟩

end LanglandsSpectral

end
