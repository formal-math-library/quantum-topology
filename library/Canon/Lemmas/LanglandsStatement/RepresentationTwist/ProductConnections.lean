/-
Connections on torsors of a product of two groups.
-/
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedSystems
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.ProductTorsors

/-!
# Connections on torsors of a product of two groups

Let the homomorphisms `π₁`, `π₂` identify a group with the product of two groups.  Then a torsor of
the group is the fibre product of its two parts, the torsors which it induces along `π₁` and `π₂`,
and connections on the parts give one on the torsor.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.ofParts`: the connection with two given parts.

## Main results

* `AlgebraicGeometry.SchemeTorsor.IsInducing.existsUnique_mapOver`: maps of torsors of a product are
  pairs of maps of their parts.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
  AlgebraicGeometry.Scheme.diagonalNeighbourhood LanglandsTheory.BunPicard

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G₁ G₂ : Over B} [GrpObj G] [GrpObj G₁] [GrpObj G₂] {π₁ : G ⟶ G₁}
  {π₂ : G ⟶ G₂} {Y Y' N N' : Over B} {R : SchemeTorsor G Y} {P : SchemeTorsor G₁ Y}
  {Q : SchemeTorsor G₂ Y} {t₁ : R.tot ⟶ P.tot} {t₂ : R.tot ⟶ Q.tot} {R' : SchemeTorsor G Y'}
  {P' : SchemeTorsor G₁ Y'} {Q' : SchemeTorsor G₂ Y'} {t₁' : R'.tot ⟶ P'.tot}
  {t₂' : R'.tot ⟶ Q'.tot}

namespace IsInducing

/-- The inclusion of a torsor in an inverse image over a section restricts to induced torsors. -/
@[reassoc]
theorem sectionLift_pull (h₁ : IsInducing π₁ t₁) {d : Y ⟶ N} {p : N ⟶ Y} (hp : d ≫ p = 𝟙 Y) :
    R.sectionLift d p hp ≫ h₁.pull p = t₁ ≫ P.sectionLift d p hp := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [Category.assoc, pull_fst, sectionLift_fst_assoc, Category.assoc, sectionLift_fst,
      Category.comp_id]
  · rw [Category.assoc, pull_proj, sectionLift_proj, Category.assoc, sectionLift_proj,
      reassoc_of% h₁.proj]

/-- Composites of maps to induced torsors. -/
theorem comp (h₁ : IsInducing π₁ t₁) {π : G₁ ⟶ G₂} {t : P.tot ⟶ Q.tot} (h : IsInducing π t) :
    IsInducing (π₁ ≫ π) (t₁ ≫ t) where
  proj := by rw [Category.assoc, h.proj, h₁.proj]
  act := by
    rw [reassoc_of% h₁.act, h.act, comp_lift_assoc]
    simp

/-- Composites of maps of inverse images. -/
theorem pull_comp (h₁ : IsInducing π₁ t₁) {π : G₁ ⟶ G₂} {t : P.tot ⟶ Q.tot} (h : IsInducing π t)
    (h₂ : IsInducing π₂ (t₁ ≫ t)) (p : N ⟶ Y) : h₁.pull p ≫ h.pull p = h₂.pull p := by
  refine (Q.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [Category.assoc, pull_fst, pull_fst_assoc, pull_fst]
  · rw [Category.assoc, pull_proj, pull_proj, pull_proj]

variable [IsMonHom π₁] [IsMonHom π₂] [IsIso (lift π₁ π₂)]

/-- **A torsor of a product of two groups is the fibre product of its two parts.** -/
theorem isPullback (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) :
    IsPullback t₁ t₂ P.proj Q.proj := by
  have := isMonHom_lift π₁ π₂
  have w : t₁ ≫ P.proj = t₂ ≫ Q.proj := h₁.proj.trans h₂.proj.symm
  let φ : R ⟶ ofGroupIso (P.prod Q) (lift π₁ π₂) :=
    { hom := (P.isPullback_prodFst Q).lift _ _ w
      hom_proj := by
        change _ ≫ P.prodFst Q ≫ P.proj = _
        rw [IsPullback.lift_fst_assoc, h₁.proj]
      act_hom := by
        rw [ofGroupIso_act]
        change R.act ≫ _ = lift (fst R.tot G ≫ _) (snd R.tot G) ≫
          lift (fst (P.prod Q).tot G) (snd (P.prod Q).tot G ≫ lift π₁ π₂) ≫ (P.prod Q).act
        apply (P.isPullback_prodFst Q).hom_ext
        · simp [h₁.act, act_prodFst, comp_lift_assoc]
        · simp [h₂.act, act_prodSnd, comp_lift_assoc] }
  exact IsPullback.of_iso_pullback ⟨w⟩ (@asIso _ _ _ _ φ.hom (isIso_hom φ))
    (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)

/-- **Maps of torsors of a product are pairs of maps of their parts.** -/
theorem existsUnique_mapOver (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂)
    (h₁' : IsInducing π₁ t₁') (h₂' : IsInducing π₂ t₂') {f : Y' ⟶ Y} (m₁ : MapOver f P' P)
    (m₂ : MapOver f Q' Q) :
    ∃! m : MapOver f R' R, m.hom ≫ t₁ = t₁' ≫ m₁.hom ∧ m.hom ≫ t₂ = t₂' ≫ m₂.hom := by
  have hP := h₁.isPullback h₂
  let q := hP.lift (t₁' ≫ m₁.hom) (t₂' ≫ m₂.hom)
    (by rw [Category.assoc, Category.assoc, m₁.isPullback.w, m₂.isPullback.w,
      reassoc_of% h₁'.proj, reassoc_of% h₂'.proj])
  have hq : q ≫ R.proj = R'.proj ≫ f := by
    rw [← h₁.proj, IsPullback.lift_fst_assoc, Category.assoc, m₁.isPullback.w,
      reassoc_of% h₁'.proj]
  have ha : R'.act ≫ q = lift (fst R'.tot G ≫ q) (snd R'.tot G) ≫ R.act := by
    apply hP.hom_ext
    · simp [q, reassoc_of% h₁'.act, h₁.act, m₁.act_hom, comp_lift_assoc]
    · simp [q, reassoc_of% h₂'.act, h₂.act, m₂.act_hom, comp_lift_assoc]
  refine ⟨⟨q, isPullback_of_equivariant q hq ha, ha⟩, ⟨hP.lift_fst _ _ _, hP.lift_snd _ _ _⟩,
    fun m ⟨e₁, e₂⟩ ↦ MapOver.ext (hP.hom_ext ?_ ?_)⟩
  · exact e₁.trans (hP.lift_fst _ _ _).symm
  · exact e₂.trans (hP.lift_snd _ _ _).symm

/-- The map of torsors of a product given by maps of their parts. -/
def mapOver (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) (h₁' : IsInducing π₁ t₁')
    (h₂' : IsInducing π₂ t₂') {f : Y' ⟶ Y} (m₁ : MapOver f P' P) (m₂ : MapOver f Q' Q) :
    MapOver f R' R :=
  (h₁.existsUnique_mapOver h₂ h₁' h₂' m₁ m₂).choose

section

variable (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) (h₁' : IsInducing π₁ t₁')
  (h₂' : IsInducing π₂ t₂') {f : Y' ⟶ Y} (m₁ : MapOver f P' P) (m₂ : MapOver f Q' Q)

theorem mapOver_fst : (h₁.mapOver h₂ h₁' h₂' m₁ m₂).hom ≫ t₁ = t₁' ≫ m₁.hom :=
  (h₁.existsUnique_mapOver h₂ h₁' h₂' m₁ m₂).choose_spec.1.1

theorem mapOver_snd : (h₁.mapOver h₂ h₁' h₂' m₁ m₂).hom ≫ t₂ = t₂' ≫ m₂.hom :=
  (h₁.existsUnique_mapOver h₂ h₁' h₂' m₁ m₂).choose_spec.1.2

end

/-- The identification of inverse images of a torsor of a product given by identifications of those
of its parts. -/
def pullIso (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) {p₂ p₁ : N ⟶ Y}
    (e₁ : P.pullback p₂ ≅ P.pullback p₁) (e₂ : Q.pullback p₂ ≅ Q.pullback p₁) :
    R.pullback p₂ ≅ R.pullback p₁ :=
  ((h₁.isInducing_pull p₁).mapOver (h₂.isInducing_pull p₁) (h₁.isInducing_pull p₂)
    (h₂.isInducing_pull p₂) (.ofIso e₁) (.ofIso e₂)).toIso rfl

section

variable (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) {p₂ p₁ : N ⟶ Y}
  (e₁ : P.pullback p₂ ≅ P.pullback p₁) (e₂ : Q.pullback p₂ ≅ Q.pullback p₁)

@[reassoc]
theorem pullIso_fst : (h₁.pullIso h₂ e₁ e₂).hom.hom ≫ h₁.pull p₁ = h₁.pull p₂ ≫ e₁.hom.hom :=
  mapOver_fst _ _ _ _ _ _

@[reassoc]
theorem pullIso_snd : (h₁.pullIso h₂ e₁ e₂).hom.hom ≫ h₂.pull p₁ = h₂.pull p₂ ≫ e₂.hom.hom :=
  mapOver_snd _ _ _ _ _ _

end

/-- The identifications of a torsor of a product go to those of a second one with the same parts. -/
theorem pullIso_pull (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) {H : Over B} [GrpObj H]
    {φ : H ⟶ G} {φ₁ : H ⟶ G₁} {φ₂ : H ⟶ G₂} [IsMonHom φ₁] [IsMonHom φ₂] [IsIso (lift φ₁ φ₂)]
    {T : SchemeTorsor H Y} {s : T.tot ⟶ R.tot} (h : IsInducing φ s)
    (h₁' : IsInducing φ₁ (s ≫ t₁)) (h₂' : IsInducing φ₂ (s ≫ t₂)) {p₂ p₁ : N ⟶ Y}
    (e₁ : P.pullback p₂ ≅ P.pullback p₁) (e₂ : Q.pullback p₂ ≅ Q.pullback p₁) :
    (h₁'.pullIso h₂' e₁ e₂).hom.hom ≫ h.pull p₁ = h.pull p₂ ≫ (h₁.pullIso h₂ e₁ e₂).hom.hom := by
  refine ((h₁.isInducing_pull p₁).isPullback (h₂.isInducing_pull p₁)).hom_ext ?_ ?_
  · rw [Category.assoc, h.pull_comp h₁ h₁', pullIso_fst, Category.assoc, pullIso_fst,
      ← h.pull_comp h₁ h₁', Category.assoc]
  · rw [Category.assoc, h.pull_comp h₂ h₂', pullIso_snd, Category.assoc, pullIso_snd,
      ← h.pull_comp h₂ h₂', Category.assoc]

/-- It is the identity on a section if those of the parts are. -/
theorem isIdOnSection_pullIso (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) {d : Y ⟶ N}
    {p₂ p₁ : N ⟶ Y} {hp₂ : d ≫ p₂ = 𝟙 Y} {hp₁ : d ≫ p₁ = 𝟙 Y}
    {e₁ : P.pullback p₂ ≅ P.pullback p₁} {e₂ : Q.pullback p₂ ≅ Q.pullback p₁}
    (he₁ : P.IsIdOnSection d p₂ p₁ hp₂ hp₁ e₁) (he₂ : Q.IsIdOnSection d p₂ p₁ hp₂ hp₁ e₂) :
    R.IsIdOnSection d p₂ p₁ hp₂ hp₁ (h₁.pullIso h₂ e₁ e₂) := by
  refine ((h₁.isInducing_pull p₁).isPullback (h₂.isInducing_pull p₁)).hom_ext ?_ ?_
  · rw [Category.assoc, pullIso_fst, sectionLift_pull_assoc, sectionLift_pull]
    exact congrArg (t₁ ≫ ·) he₁
  · rw [Category.assoc, pullIso_snd, sectionLift_pull_assoc, sectionLift_pull]
    exact congrArg (t₂ ≫ ·) he₂

/-- Maps of torsors of a product commute with identifications of their inverse images if the maps of
their parts do. -/
theorem commutes_pullIso (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) (h₁' : IsInducing π₁ t₁')
    (h₂' : IsInducing π₂ t₂') {f : Y' ⟶ Y} {m : MapOver f R' R} {m₁ : MapOver f P' P}
    {m₂ : MapOver f Q' Q} (hm₁ : m.hom ≫ t₁ = t₁' ≫ m₁.hom) (hm₂ : m.hom ≫ t₂ = t₂' ≫ m₂.hom)
    {p₂' p₁' : N' ⟶ Y'} {p₂ p₁ : N ⟶ Y} {g : N' ⟶ N} {w₂ : g ≫ p₂ = p₂' ≫ f}
    {w₁ : g ≫ p₁ = p₁' ≫ f} {e₁' : P'.pullback p₂' ≅ P'.pullback p₁'}
    {e₂' : Q'.pullback p₂' ≅ Q'.pullback p₁'} {e₁ : P.pullback p₂ ≅ P.pullback p₁}
    {e₂ : Q.pullback p₂ ≅ Q.pullback p₁} (hc₁ : m₁.Commutes g w₂ w₁ e₁' e₁)
    (hc₂ : m₂.Commutes g w₂ w₁ e₂' e₂) :
    m.Commutes g w₂ w₁ (h₁'.pullIso h₂' e₁' e₂') (h₁.pullIso h₂ e₁ e₂) := by
  refine ((h₁.isInducing_pull p₁).isPullback (h₂.isInducing_pull p₁)).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, ← pull_comp_pulledBack h₁' h₁ hm₁.symm, pullIso_fst,
      pullIso_fst_assoc, ← reassoc_of% pull_comp_pulledBack h₁' h₁ hm₁.symm]
    exact congrArg (_ ≫ ·) hc₁
  · rw [Category.assoc, Category.assoc, ← pull_comp_pulledBack h₂' h₂ hm₂.symm, pullIso_snd,
      pullIso_snd_assoc, ← reassoc_of% pull_comp_pulledBack h₂' h₂ hm₂.symm]
    exact congrArg (_ ≫ ·) hc₂

/-- The connection on a torsor of a product given by connections on its parts. -/
def _root_.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.ofParts {X S : Over B}
    [IsSeparated X.hom] {R : SchemeTorsor G (X ⊗ S)} {P : SchemeTorsor G₁ (X ⊗ S)}
    {Q : SchemeTorsor G₂ (X ⊗ S)} {t₁ : R.tot ⟶ P.tot} {t₂ : R.tot ⟶ Q.tot}
    (h₁ : IsInducing π₁ t₁) (h₂ : IsInducing π₂ t₂) (c₁ : P.ConnectionAlongFst)
    (c₂ : Q.ConnectionAlongFst) : R.ConnectionAlongFst where
  iso := h₁.pullIso h₂ c₁.iso c₂.iso
  iso_diag := h₁.isIdOnSection_pullIso h₂ c₁.iso_diag c₂.iso_diag

end IsInducing

end AlgebraicGeometry.SchemeTorsor

end
