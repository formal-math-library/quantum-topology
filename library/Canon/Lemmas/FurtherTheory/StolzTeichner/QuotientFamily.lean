import Canon.FurtherTheory.StolzTeichner.SuperPlane
import Canon.Lemmas.FurtherTheory.StolzTeichner.Quotient

/-!
# Quotients of families of super Euclidean surfaces

Let a group act on a family of super Euclidean surfaces by isometries over the parameters, freely
and properly discontinuously.  The quotient is a family of super Euclidean surfaces.

## Main definitions

* `FurtherTheory.CSManifold.Covering.planeChart`: coordinates on a small open set as coordinates on
  its image in the quotient.
* `FurtherTheory.CSManifold.Covering.IsIsometric.family`: the quotient family.
* `FurtherTheory.CSManifold.Covering.IsIsometric.isometry`: isometries of quotient families.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.CSManifold

namespace Covering

variable {P S T : CSManifold.{u}} {G : Type u} [Group G] {X : Type u} [TopologicalSpace X]
  [T2Space X] (c : Covering P G X) {B : Opens P.space}

theorem hasValue_fromSmall (hB : c.IsSmall B) {a : P.functions B} {x : P.space} (hx : x ∈ B)
    {w : ℂ} : c.quotient.HasValue (c.fromSmall hB a) (c.proj x) w ↔ P.HasValue a x w := by
  have h : ∀ w, c.quotient.HasValue (c.fromSmall hB a) (c.proj x) w → P.HasValue a x w :=
      fun w hw => by
    have := (hasValue_restrict_iff c.le_over_image hx).2 (hw.pullback c.toQuotient)
    rwa [(c.fromSmall_eq_iff hB (a := a)).1 rfl]
  obtain ⟨w', hw'⟩ := exists_hasValue (M := c.quotient)
    (show c.proj x ∈ c.image B from ⟨x, hx, rfl⟩) (c.fromSmall hB a)
  exact ⟨h w, fun hw => (h w' hw').unique hx hw ▸ hw'⟩

/-- Coordinates on a small open set as coordinates on its image in the quotient. -/
def planeChart (C : PlaneChart P) (hC : c.IsSmall C.domain) : PlaneChart c.quotient :=
  ⟨c.image C.domain,
    { z := c.fromSmall hC C.coords.z
      zbar := c.fromSmall hC C.coords.zbar
      θ := c.fromSmall hC C.coords.θ
      parity_z := ((c.fromSmall hC).map_parity _).symm.trans (congrArg _ C.coords.parity_z)
      parity_zbar := ((c.fromSmall hC).map_parity _).symm.trans (congrArg _ C.coords.parity_zbar)
      parity_θ := ((c.fromSmall hC).map_parity _).symm.trans
        ((congrArg _ C.coords.parity_θ).trans (map_neg _ _))
      conj := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨w, hw, hw'⟩ := C.coords.conj x hx
        exact ⟨w, (c.hasValue_fromSmall hC hx).2 hw, (c.hasValue_fromSmall hC hx).2 hw'⟩ }⟩

theorem pullback_fromSmall_eq_iff (hB : c.IsSmall B) {f : Hom T P} (hf : ∀ t, f t ∈ B)
    {a : P.functions B} {b : T.functions ⊤} :
    (c.toQuotient.comp f).pullback (c.image B) (c.fromSmall hB a) = T.restrict le_top b ↔
      f.pullback B a = T.restrict le_top b := by
  have h : f.pullback B a = T.restrict (OrderHomClass.mono (Opens.comap f.toContinuousMap)
      c.le_over_image) ((c.toQuotient.comp f).pullback (c.image B) (c.fromSmall hB a)) := by
    conv_lhs => rw [(c.fromSmall_eq_iff hB (a := a)).1 rfl]
    exact f.pullback_restrict _ _
  refine ⟨fun e => h.trans ((congrArg _ e).trans (T.restrict_restrict _ _ _)), fun e => ?_⟩
  have h' : Opens.comap (c.toQuotient.comp f).toContinuousMap (c.image B) ≤
      Opens.comap f.toContinuousMap B := fun t _ => hf t
  refine Eq.trans ?_ ((congrArg (T.restrict h') (h.symm.trans e)).trans (T.restrict_restrict _ _ _))
  exact ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)).symm

theorem pullback_planeChart_eq_iff {C : PlaneChart P} (hC : c.IsSmall C.domain) {f : Hom T P}
    (hf : ∀ t, f t ∈ C.domain) {m : PlanePoint T ⊤} :
    (c.planeChart C hC).coords.pullback (c.toQuotient.comp f) = m.restrict le_top ↔
      C.coords.pullback f = m.restrict le_top := by
  rw [PlanePoint.ext_iff, PlanePoint.ext_iff]
  exact and_congr (c.pullback_fromSmall_eq_iff hC hf)
    (and_congr (c.pullback_fromSmall_eq_iff hC hf) (c.pullback_fromSmall_eq_iff hC hf))

/-- Charts of a covering are charts of the quotient. -/
theorem isOpenEmbedding_planeChart (p : Hom c.quotient S) {C : PlaneChart P}
    (hC : c.IsSmall C.domain) (h : C.IsOpenEmbedding (p.comp c.toQuotient)) :
    (c.planeChart C hC).IsOpenEmbedding p := by
  obtain ⟨O, hO, h₁, h₂⟩ := h
  refine ⟨O, hO, ?_, fun T f m hm => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (h₁ x hx).imp fun w hw => ⟨(c.hasValue_fromSmall hC hx).2 hw.1, hw.2⟩
  · obtain ⟨g, ⟨hg, hgf, hgm⟩, hu⟩ := h₂ T f m hm
    refine ⟨c.toQuotient.comp g, ⟨fun t => ⟨_, hg t, rfl⟩, hgf,
      (c.pullback_planeChart_eq_iff hC hg).2 hgm⟩, fun g' ⟨hg', hgf', hgm'⟩ => ?_⟩
    obtain ⟨g₁, hg₁, rfl⟩ := c.exists_lift hC g' hg'
    rw [hu g₁ ⟨hg₁, hgf', (c.pullback_planeChart_eq_iff hC hg₁).1 hgm'⟩]

section Isometry

variable {P' : CSManifold.{u}} {G' : Type u} [Group G'] {X' : Type u} [TopologicalSpace X']
  [T2Space X'] (c' : Covering P' G' X') {F : Hom c.quotient c'.quotient} {φ : Hom P P'}
  (hφ : F.comp c.toQuotient = c'.toQuotient.comp φ)

include hφ

theorem smallEquiv_pullback_fromSmall {B' : Opens P'.space} (hB' : c'.IsSmall B')
    {W : Opens P.space} (hW : c.IsSmall W) (h : W ≤ Opens.comap φ.toContinuousMap B')
    (h' : c.image W ≤ Opens.comap F.toContinuousMap (c'.image B')) (a : P'.functions B') :
    c.smallEquiv hW (c.quotient.restrict h' (F.pullback _ (c'.fromSmall hB' a))) =
      P.restrict h (φ.pullback B' a) := by
  have e : a = P'.restrict c'.le_over_image (c'.fromSmall hB' a).1 :=
    (c'.fromSmall_eq_iff hB').1 rfl
  refine Eq.trans ?_ (congrArg (fun a => P.restrict h (φ.pullback B' a)) e).symm
  have e' : c.smallEquiv hW (c.quotient.restrict h' (F.pullback _ (c'.fromSmall hB' a))) =
      P.restrict (c.le_over_image.trans (c.over_mono h'))
        ((F.comp c.toQuotient).pullback (c'.image B') (c'.fromSmall hB' a)) :=
    P.restrict_restrict c.le_over_image (c.over_mono h') _
  refine e'.trans ((congrArg _ (Hom.pullback_congr hφ _ _)).trans ?_)
  refine (P.restrict_restrict _ _ _).trans (Eq.trans ?_ (congrArg _ (φ.pullback_restrict _ _)).symm)
  exact (P.restrict_restrict _ _ _).symm

/-- Isometries of the plane between charts of coverings are isometries between the charts of the
quotients. -/
theorem sends_planeChart (p : Hom c.quotient S) {C : PlaneChart P} (hC : c.IsSmall C.domain)
    {C' : PlaneChart P'} (hC' : c'.IsSmall C'.domain) {V : Opens S.space} {g : PlaneIsometry S V}
    {W : Opens P.space} (h₁ : W ≤ C.domain) (h₂ : W ≤ Opens.comap φ.toContinuousMap C'.domain)
    (hV : W ≤ Opens.comap (p.comp c.toQuotient).toContinuousMap V)
    (hs : g.Sends (p.comp c.toQuotient) hV (C.coords.restrict h₁)
      ((C'.pullback φ).coords.restrict h₂)) (k₁ : c.image W ≤ c.image C.domain)
    (k₂ : c.image W ≤ Opens.comap F.toContinuousMap (c'.image C'.domain))
    (kV : c.image W ≤ Opens.comap p.toContinuousMap V) :
    g.Sends p kV ((c.planeChart C hC).coords.restrict k₁)
      (((c'.planeChart C' hC').pullback F).coords.restrict k₂) := by
  have hW := hC.mono h₁
  have h₃ : ∀ a, c.smallEquiv hW (c.restrict k₁ (c.fromSmall hC a)) = P.restrict h₁ a :=
    fun a => ((congrArg _ (c.restrict_fromSmall hC h₁ a)).trans
      ((c.smallEquiv hW).apply_symm_apply _))
  have h₄ := c.smallEquiv_pullback_fromSmall c' hφ hC' hW h₂
  have h₅ : ∀ a, c.smallEquiv hW (c.quotient.restrict kV (p.pullback V a)) =
      P.restrict hV ((p.comp c.toQuotient).pullback V a) := fun a =>
    P.restrict_restrict c.le_over_image (c.over_mono kV) _
  have h₆ : ∀ a (b : c.quotient.functions (c.image W)),
      c.smallEquiv hW (c.quotient.restrict kV (p.pullback V a) * b) =
        P.restrict hV ((p.comp c.toQuotient).pullback V a) * c.smallEquiv hW b := fun a b =>
    (map_mul _ _ _).trans (congrArg (· * _) (h₅ a))
  have h₇ : ∀ a (b : c.quotient.functions (c.image W)),
      c.smallEquiv hW (c.quotient.restrict kV (p.pullback V a) ^ 2 * b) =
        P.restrict hV ((p.comp c.toQuotient).pullback V a) ^ 2 * c.smallEquiv hW b := fun a b =>
    (map_mul _ _ _).trans (congrArg (· * _) ((map_pow _ _ _).trans (congrArg (· ^ 2) (h₅ a))))
  refine PlanePoint.ext
    ((c.smallEquiv hW).injective ((h₄ _ _).trans ((congrArg PlanePoint.z hs).trans ?_)))
    ((c.smallEquiv hW).injective ((h₄ _ _).trans ((congrArg PlanePoint.zbar hs).trans ?_)))
    ((c.smallEquiv hW).injective ((h₄ _ _).trans ((congrArg PlanePoint.θ hs).trans ?_)))
  · refine Eq.trans ?_ (map_add (c.smallEquiv hW) _ _).symm
    exact congrArg₂ (· + ·) (h₅ _).symm ((h₇ _ _).trans (congrArg _ (h₃ _))).symm
  · refine Eq.trans ?_ ((map_add (c.smallEquiv hW) _ _).trans
      (congrArg (· + _) (map_add (c.smallEquiv hW) _ _))).symm
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h₅ _).symm
      ((h₇ _ _).trans (congrArg _ (h₃ _))).symm)
        ((h₆ _ _).trans (congrArg _ ((h₆ _ _).trans (congrArg _ (h₃ _))))).symm
  · refine Eq.trans ?_ (map_add (c.smallEquiv hW) _ _).symm
    exact congrArg₂ (· + ·) (h₅ _).symm ((h₆ _ _).trans (congrArg _ (h₃ _))).symm

theorem image_le_comap {W : Opens P.space} {B' : Opens P'.space}
    (h : W ≤ Opens.comap φ.toContinuousMap B') :
    c.image W ≤ Opens.comap F.toContinuousMap (c'.image B') := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨φ x, h hx, congrArg (fun f : Hom P c'.quotient => f x) hφ.symm⟩

/-- A morphism of quotients is an isometry if it comes from an isometry. -/
theorem isometricAt_planeChart (p : Hom c.quotient S) {C : PlaneChart P} (hC : c.IsSmall C.domain)
    {C' : PlaneChart P'} (hC' : c'.IsSmall C'.domain) {x : P.space}
    (h : PlaneChart.IsometricAt (p.comp c.toQuotient) C (C'.pullback φ) x) :
    PlaneChart.IsometricAt p (c.planeChart C hC) ((c'.planeChart C' hC').pullback F)
      (c.proj x) := by
  obtain ⟨V, g, W, h₁, h₂, hV, hx, hs⟩ := h
  have hV' : c.image W ≤ Opens.comap p.toContinuousMap V := by
    rintro _ ⟨x, hx, rfl⟩
    exact hV hx
  exact ⟨V, g, c.image W, c.image_mono h₁, c.image_le_comap c' hφ h₂, hV', ⟨x, hx, rfl⟩,
    c.sends_planeChart c' hφ p hC hC' h₁ h₂ hV hs _ _ _⟩

end Isometry

theorem toQuotient_comp_act (g : G) : c.toQuotient.comp (c.act g) = c.toQuotient :=
  Hom.ext_onGlobal fun a => (P.restrict_restrict _ (c.over_le g ⊤) _).symm.trans
    (congrArg (P.restrict (map_top (Opens.comap c.proj)).ge) (a.2 g))

end Covering

variable {S' S : CSManifold.{u}} {G' G : Type u} [Group G'] [Group G] {X' X : Type u}
  [TopologicalSpace X'] [TopologicalSpace X] {Y' : EuclideanFamily S'} {Y : EuclideanFamily S}

/-- The group acts on a family of super Euclidean surfaces by isometries over the parameters, and
the domains of the charts are small. -/
structure Covering.IsIsometric (c : Covering Y.total G X) : Prop where
  isSmall : ∀ C ∈ Y.atlas, c.IsSmall C.domain
  exists_isometry : ∀ g, ∃ φ : EuclideanFamily.Isometry (.id S) Y Y, φ.map = c.act g

namespace Covering.IsIsometric

variable {c' : Covering Y'.total G' X'} {c : Covering Y.total G X}

theorem proj_comp (h : c.IsIsometric) (g : G) : Y.proj.comp (c.act g) = Y.proj := by
  obtain ⟨φ, hφ⟩ := h.exists_isometry g
  exact hφ ▸ φ.proj_comp

variable [T2Space X'] [T2Space X]

/-- The quotient of a family of super Euclidean surfaces by isometries over the parameters. -/
def family (h : c.IsIsometric) : EuclideanFamily S where
  total := c.quotient
  proj := c.desc Y.proj h.proj_comp
  atlas := {D | ∃ (C : PlaneChart Y.total) (hC : C ∈ Y.atlas), c.planeChart C (h.isSmall C hC) = D}
  isOpenEmbedding := by
    rintro _ ⟨C, hC, rfl⟩
    exact c.isOpenEmbedding_planeChart _ _ ((c.desc_comp Y.proj h.proj_comp).symm ▸
      Y.isOpenEmbedding C hC)
  exists_chart y := by
    obtain ⟨x, rfl⟩ := c.surjective_proj y
    obtain ⟨C, hC, hx⟩ := Y.exists_chart x
    exact ⟨_, ⟨C, hC, rfl⟩, x, hx, rfl⟩
  isometricAt := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ _ ⟨x, hx, rfl⟩ hx'
    obtain ⟨g, hg⟩ := c.proj_mem_image_iff.1 hx'
    obtain ⟨φ, hφ⟩ := h.exists_isometry g
    refine c.isometricAt_planeChart c (F := .id _) (φ := c.act g) (c.toQuotient_comp_act g).symm
      (c.desc Y.proj h.proj_comp) (h.isSmall C hC) (h.isSmall C' hC') ?_
    rw [c.desc_comp, ← hφ]
    exact φ.isometricAt C hC C' hC' x hx (hφ ▸ hg)

/-- An isometry of quotient families given by an isometry of the families. -/
def isometry {f : Hom S' S} (h' : c'.IsIsometric) (h : c.IsIsometric) (φ : Hom Y'.total Y.total)
    (hφ : ∀ g, (c.toQuotient.comp φ).comp (c'.act g) = c.toQuotient.comp φ)
    (hi : ∀ g, ∃ ψ : EuclideanFamily.Isometry f Y' Y, ψ.map = (c.act g).comp φ) :
    EuclideanFamily.Isometry f h'.family h.family where
  map := c'.desc (c.toQuotient.comp φ) hφ
  proj_comp := c'.hom_ext (by
    obtain ⟨ψ, hψ⟩ := hi 1
    have h₁ := congrArg (Hom.comp (c.desc Y.proj h.proj_comp))
      (c'.desc_comp (c.toQuotient.comp φ) hφ)
    have h₂ := congrArg (Hom.comp · φ) (c.desc_comp Y.proj h.proj_comp)
    have h₃ := congrArg f.comp (c'.desc_comp Y'.proj h'.proj_comp)
    have h₄ := congrArg (Hom.comp · φ) (h.proj_comp 1)
    exact h₁.trans (h₂.trans (h₄.symm.trans ((congrArg Y.proj.comp hψ.symm).trans
      (ψ.proj_comp.trans h₃.symm)))))
  isometricAt := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨C', hC', rfl⟩ _ ⟨x, hx, rfl⟩ hx'
    have e := congrArg (fun f : Hom Y'.total c.quotient => f x)
      (c'.desc_comp (c.toQuotient.comp φ) hφ)
    obtain ⟨g, hg⟩ := c.proj_mem_image_iff.1 (show c.proj (φ x) ∈ c.image C'.domain from e ▸ hx')
    obtain ⟨ψ, hψ⟩ := hi g
    refine c'.isometricAt_planeChart c (φ := (c.act g).comp φ) ((c'.desc_comp _ hφ).trans
      (congrArg (Hom.comp · φ) (c.toQuotient_comp_act g)).symm)
      (c'.desc Y'.proj h'.proj_comp) (h'.isSmall C hC) (h.isSmall C' hC') ?_
    rw [c'.desc_comp, ← hψ]
    exact ψ.isometricAt C hC C' hC' x hx (hψ ▸ hg)

end Covering.IsIsometric

end FurtherTheory.CSManifold

end
