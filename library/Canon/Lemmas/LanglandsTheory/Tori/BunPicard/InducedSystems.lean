/-
Torsors with connection induced along homomorphisms of groups.
-/
import Canon.ClassicalLanglands.ConnectionFamily
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack

/-!
# Local systems induced along a homomorphism of groups

A connection on a torsor induces one on the torsor induced along a homomorphism of groups, and this
is natural in the torsor.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.IsInducing`: maps from a torsor to an induced one.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.induced`: the connection on an induced torsor.
* `ClassicalLanglands.LocalSystemPoint.induced`: the functor on torsors with connection.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite AlgebraicGeometry
  AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.Scheme.diagonalNeighbourhood
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (π : G ⟶ G') {Y Y' N N' : Over B}

/-- The map `t` from a torsor to one that it induces along a homomorphism of groups. -/
structure IsInducing {P : SchemeTorsor G Y} {P' : SchemeTorsor G' Y} (t : P.tot ⟶ P'.tot) :
    Prop where
  proj : t ≫ P'.proj = P.proj
  act : P.act ≫ t = lift (fst P.tot G ≫ t) (snd P.tot G ≫ π) ≫ P'.act

/-- The inclusion of a torsor in its inverse image is equivariant. -/
theorem act_sectionLift (P : SchemeTorsor G Y) (d : Y ⟶ N) (p : N ⟶ Y) (h : d ≫ p = 𝟙 Y) :
    P.act ≫ P.sectionLift d p h =
      lift (fst P.tot G ≫ P.sectionLift d p h) (snd P.tot G) ≫ (P.pullback p).act := by
  refine (P.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [Category.assoc, sectionLift_fst, Category.comp_id, Category.assoc, act_pullbackFst,
      comp_lift_assoc, lift_fst_assoc, Category.assoc, sectionLift_fst, Category.comp_id, lift_snd,
      lift_fst_snd, Category.id_comp]
  · rw [Category.assoc, sectionLift_proj, Category.assoc, act_proj, lift_fst_assoc, Category.assoc,
      sectionLift_proj, reassoc_of% P.act_proj]

variable {π} {P : SchemeTorsor G Y} {Q : SchemeTorsor G Y'} {P' : SchemeTorsor G' Y}
  {Q' : SchemeTorsor G' Y'} {t : P.tot ⟶ P'.tot} {s : Q.tot ⟶ Q'.tot}

namespace IsInducing

/-- Equivariant maps from an induced torsor are determined on the torsor. -/
theorem hom_ext (hs : IsInducing π s) {F : SchemeTorsor G' Y} {q : Y' ⟶ Y} {θ θ' : Q'.tot ⟶ F.tot}
    (h₁ : θ ≫ F.proj = Q'.proj ≫ q)
    (h₂ : Q'.act ≫ θ = lift (fst Q'.tot G' ≫ θ) (snd Q'.tot G') ≫ F.act)
    (h₁' : θ' ≫ F.proj = Q'.proj ≫ q)
    (h₂' : Q'.act ≫ θ' = lift (fst Q'.tot G' ≫ θ') (snd Q'.tot G') ≫ F.act)
    (h : s ≫ θ = s ≫ θ') : θ = θ' := by
  refine (existsUnique_induced_desc π s hs.proj hs.act (q := q) (s ≫ θ) ?_ ?_).unique
    ⟨rfl, h₁, h₂⟩ ⟨h.symm, h₁', h₂'⟩
  · rw [Category.assoc, h₁, reassoc_of% hs.proj]
  · rw [reassoc_of% hs.act, h₂, comp_lift_assoc]
    simp

/-- Maps of torsors extend to the induced torsors. -/
theorem existsUnique_hom {Q₁ : SchemeTorsor G Y'} {Q₁' : SchemeTorsor G' Y'}
    {s₁ : Q₁.tot ⟶ Q₁'.tot} (hs : IsInducing π s) (hs₁ : IsInducing π s₁) (e : Q ⟶ Q₁) :
    ∃! e' : Q' ⟶ Q₁', s ≫ e'.hom = e.hom ≫ s₁ := by
  obtain ⟨θ, ⟨h₁, h₂, h₃⟩, hu⟩ := existsUnique_induced_desc π s hs.proj hs.act (q := 𝟙 Y')
    (e.hom ≫ s₁) (by rw [Category.assoc, hs₁.proj, e.hom_proj, Category.comp_id])
    (by
      rw [reassoc_of% e.act_hom, hs₁.act, comp_lift_assoc]
      simp)
  exact ⟨⟨θ, h₂.trans (Category.comp_id _), h₃⟩, h₁, fun θ' h ↦
    SchemeTorsor.hom_ext (hu θ'.hom ⟨h, θ'.hom_proj.trans (Category.comp_id _).symm, θ'.act_hom⟩)⟩

/-- The isomorphism of induced torsors which an isomorphism of torsors gives. -/
def iso {Q₁ : SchemeTorsor G Y'} {Q₁' : SchemeTorsor G' Y'} {s₁ : Q₁.tot ⟶ Q₁'.tot}
    (hs : IsInducing π s) (hs₁ : IsInducing π s₁) (e : Q ≅ Q₁) : Q' ≅ Q₁' where
  hom := (hs.existsUnique_hom hs₁ e.hom).choose
  inv := (hs₁.existsUnique_hom hs e.inv).choose
  hom_inv_id := (hs.existsUnique_hom hs (𝟙 Q)).unique
    (by
      rw [comp_hom, reassoc_of% (hs.existsUnique_hom hs₁ e.hom).choose_spec.1,
        (hs₁.existsUnique_hom hs e.inv).choose_spec.1, ← reassoc_of% comp_hom e.hom e.inv,
        e.hom_inv_id])
    (by simp)
  inv_hom_id := (hs₁.existsUnique_hom hs₁ (𝟙 Q₁)).unique
    (by
      rw [comp_hom, reassoc_of% (hs₁.existsUnique_hom hs e.inv).choose_spec.1,
        (hs.existsUnique_hom hs₁ e.hom).choose_spec.1, ← reassoc_of% comp_hom e.inv e.hom,
        e.inv_hom_id])
    (by simp)

@[reassoc]
theorem comp_iso_hom {Q₁ : SchemeTorsor G Y'} {Q₁' : SchemeTorsor G' Y'} {s₁ : Q₁.tot ⟶ Q₁'.tot}
    (hs : IsInducing π s) (hs₁ : IsInducing π s₁) (e : Q ≅ Q₁) :
    s ≫ (hs.iso hs₁ e).hom.hom = e.hom.hom ≫ s₁ :=
  (hs.existsUnique_hom hs₁ e.hom).choose_spec.1

/-- The map of inverse images. -/
def pull (ht : IsInducing π t) (p : N ⟶ Y) : (P.pullback p).tot ⟶ (P'.pullback p).tot :=
  (P'.isPullback_pullbackFst p).lift (P.pullbackFst p ≫ t) (P.pullback p).proj
    (by rw [Category.assoc, ht.proj, P.pullbackFst_proj])

@[reassoc (attr := simp)]
theorem pull_fst (ht : IsInducing π t) (p : N ⟶ Y) :
    ht.pull p ≫ P'.pullbackFst p = P.pullbackFst p ≫ t :=
  IsPullback.lift_fst _ _ _ _

@[reassoc (attr := simp)]
theorem pull_proj (ht : IsInducing π t) (p : N ⟶ Y) :
    ht.pull p ≫ (P'.pullback p).proj = (P.pullback p).proj :=
  IsPullback.lift_snd _ _ _ _

/-- Inverse images of induced torsors are induced. -/
theorem isInducing_pull (ht : IsInducing π t) (p : N ⟶ Y) : IsInducing π (ht.pull p) where
  proj := ht.pull_proj p
  act := by
    refine (P'.isPullback_pullbackFst p).hom_ext ?_ ?_
    · rw [Category.assoc, pull_fst, reassoc_of% P.act_pullbackFst p, ht.act, Category.assoc,
        act_pullbackFst, comp_lift_assoc, comp_lift_assoc]
      simp
    · rw [Category.assoc, pull_proj, act_proj, Category.assoc, act_proj, lift_fst_assoc,
        Category.assoc, pull_proj]

/-- Maps of inverse images of induced torsors extend those of inverse images. -/
theorem pull_comp_pulledBack (hs : IsInducing π s) (ht : IsInducing π t) {f : Y' ⟶ Y}
    {m : MapOver f Q P} {m' : MapOver f Q' P'} (h : s ≫ m'.hom = m.hom ≫ t) (p' : N' ⟶ Y')
    (p : N ⟶ Y) (g : N' ⟶ N) (w : g ≫ p = p' ≫ f) :
    hs.pull p' ≫ (m'.pulledBack p' p g w).hom = (m.pulledBack p' p g w).hom ≫ ht.pull p := by
  refine (P'.isPullback_pullbackFst p).hom_ext ?_ ?_
  · rw [Category.assoc, MapOver.pulledBack_fst, pull_fst_assoc, h, Category.assoc, pull_fst,
      MapOver.pulledBack_fst_assoc]
  · rw [Category.assoc, MapOver.pulledBack_proj, pull_proj_assoc, Category.assoc, pull_proj,
      MapOver.pulledBack_proj]

/-- Induced identifications of inverse images are the identity on a section if the given ones
are. -/
theorem isIdOnSection_iso (ht : IsInducing π t) {d : Y ⟶ N} {p₂ p₁ : N ⟶ Y} {h₂ : d ≫ p₂ = 𝟙 Y}
    {h₁ : d ≫ p₁ = 𝟙 Y} {e : P.pullback p₂ ≅ P.pullback p₁} (h : P.IsIdOnSection d p₂ p₁ h₂ h₁ e) :
    P'.IsIdOnSection d p₂ p₁ h₂ h₁ ((ht.isInducing_pull p₂).iso (ht.isInducing_pull p₁) e) := by
  have key {p : N ⟶ Y} (hp : d ≫ p = 𝟙 Y) :
      t ≫ P'.sectionLift d p hp = P.sectionLift d p hp ≫ ht.pull p := by
    refine (P'.isPullback_pullbackFst p).hom_ext ?_ ?_
    · rw [Category.assoc, sectionLift_fst, Category.comp_id, Category.assoc, pull_fst,
        sectionLift_fst_assoc]
    · rw [Category.assoc, sectionLift_proj, reassoc_of% ht.proj, Category.assoc, pull_proj,
        sectionLift_proj]
  refine ht.hom_ext (q := d) ?_ ?_ (sectionLift_proj _ _ _ _) (act_sectionLift _ _ _ _) ?_
  · rw [Category.assoc, Hom.hom_proj, sectionLift_proj]
  · rw [reassoc_of% act_sectionLift P' d p₂ h₂, Hom.act_hom, comp_lift_assoc]
    simp
  · rw [reassoc_of% key h₂, comp_iso_hom, ← Category.assoc, key h₁]
    exact congrArg (· ≫ _) h

/-- Maps of induced torsors commute with the induced identifications. -/
theorem commutes_iso (hs : IsInducing π s) (ht : IsInducing π t) {f : Y' ⟶ Y}
    {m : MapOver f Q P} {m' : MapOver f Q' P'} (h : s ≫ m'.hom = m.hom ≫ t) {p₂' p₁' : N' ⟶ Y'}
    {p₂ p₁ : N ⟶ Y} {g : N' ⟶ N} {w₂ : g ≫ p₂ = p₂' ≫ f} {w₁ : g ≫ p₁ = p₁' ≫ f}
    {e' : Q.pullback p₂' ≅ Q.pullback p₁'} {e : P.pullback p₂ ≅ P.pullback p₁}
    (hm : m.Commutes g w₂ w₁ e' e) :
    m'.Commutes g w₂ w₁ ((hs.isInducing_pull p₂').iso (hs.isInducing_pull p₁') e')
      ((ht.isInducing_pull p₂).iso (ht.isInducing_pull p₁) e) := by
  refine (hs.isInducing_pull p₂').hom_ext (q := g) ?_ ?_ ?_ ?_ ?_
  · rw [Category.assoc, MapOver.pulledBack_proj, reassoc_of% Hom.hom_proj]
  · rw [reassoc_of% Hom.act_hom, MapOver.act_hom, comp_lift_assoc]
    simp
  · rw [Category.assoc, Hom.hom_proj, MapOver.pulledBack_proj]
  · rw [reassoc_of% MapOver.act_hom, Hom.act_hom, comp_lift_assoc]
    simp
  · rw [comp_iso_hom_assoc, pull_comp_pulledBack hs ht h, reassoc_of% pull_comp_pulledBack hs ht h,
      comp_iso_hom]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hm).trans (Category.assoc _ _ _))

end IsInducing

end AlgebraicGeometry.SchemeTorsor

section Systems

open LanglandsTheory.BunPicard

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom]

/-- The torsor induced along a homomorphism is induced. -/
theorem LanglandsTheory.BunPicard.isInducing_toInducedAlong {Y : Over B} (P : SchemeTorsor G Y) :
    IsInducing π (toInducedAlong π P) :=
  ⟨toInducedAlong_proj π P, act_toInducedAlong π P⟩

/-- The connection on the induced torsor. -/
def AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.induced {X S : Over B} [IsSeparated X.hom]
    {P : SchemeTorsor G (X ⊗ S)} (C : P.ConnectionAlongFst) :
    (inducedAlong π P).ConnectionAlongFst where
  iso := ((isInducing_toInducedAlong π P).isInducing_pull _).iso
    ((isInducing_toInducedAlong π P).isInducing_pull _) C.iso
  iso_diag := (isInducing_toInducedAlong π P).isIdOnSection_iso C.iso_diag

end Systems

namespace ClassicalLanglands.LocalSystemPoint

open LanglandsTheory.BunPicard

variable {k : CommRingCat.{u}} (X : Over (Spec k)) [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {G G' : Over (Spec k)}
  [GrpObj G] [GrpObj G'] (π : G ⟶ G') [IsMonHom π] [IsAffineHom G'.hom] [Flat G'.hom]
  [LocallyOfFinitePresentation G'.hom]

/-- **Torsors with connection induced along a homomorphism of groups.** -/
def induced : LocalSystemPoint X G ⥤ LocalSystemPoint X G' where
  obj A := ⟨(inducedFunctor X π).obj A.toBunPoint, A.connection.induced π⟩
  map m := ⟨(inducedFunctor X π).map m.toBunHom,
    (isInducing_toInducedAlong π _).commutes_iso (isInducing_toInducedAlong π _)
      (toInducedAlong_inducedMapOver _) m.comm⟩
  map_id A := Hom.ext ((inducedFunctor X π).map_id A.toBunPoint)
  map_comp m n := Hom.ext ((inducedFunctor X π).map_comp m.toBunHom n.toBunHom)

end ClassicalLanglands.LocalSystemPoint

end
