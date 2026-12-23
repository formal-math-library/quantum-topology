/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.Descent.StackLine

/-!
# Frames of line bundles on a stack

A frame of a line bundle on a stack at an object `a` is a generator there.  Its inverse images
along two maps to `a` differ by a unit, and these units form a frame cocycle.  On a stack with a
smooth surjection from a scheme the cocycle determines the line bundle.

## Main definitions

* `AlgebraicGeometry.StackModule.pullSection`: inverse images of sections along a map.
* `AlgebraicGeometry.FrameCocycle.IsFrame c L e`: a generator that changes by the cocycle.
-/

universe u v w

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry

open Functor.IsFiberedInGroupoids StatementNotions
open Scheme.Modules hiding pullback

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {p : Y ⥤ Over B} {a : Y}

/-- The values of a global function. -/
theorem Scheme.value_top {T X : Scheme.{u}} (x : T ⟶ X) (h : ⊤ ≤ x ⁻¹ᵁ ⊤) (f : Γ(X, ⊤)) :
    x.value h f = x.appTop f :=
  ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE x).symm f

/-- Isomorphisms take generators to generators. -/
theorem Scheme.Modules.IsGenerator.map {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}
    {e : Γ(M, U)} (he : IsGenerator M e) (φ : M ⟶ N) [IsIso φ] : IsGenerator N (φ.app U e) := by
  intro V hV
  have : IsIso (φ.app V) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance V
  convert (ConcreteCategory.bijective_of_isIso (φ.app V)).comp (he V hV) using 1
  funext r
  exact (congrArg (r • ·) (res_app φ hV e)).trans (φ.app_smul r _).symm

/-- A multiple of a generator determines the factor. -/
theorem Scheme.Modules.IsGenerator.smul_injective {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    {e : Γ(M, U)} (he : IsGenerator M e) {r s : Γ(X, U)} (h : r • e = s • e) : r = s :=
  (he U le_rfl).1 (by simpa only [res_self] using h)

namespace StackModule

variable (L : StackModule p) {y' y : Y} (f : y' ⟶ y)

/-- The inverse image of a section along a map of the stack. -/
def pullSection {U : (p.obj y).left.Opens} {V : (p.obj y').left.Opens}
    (h : V ≤ (p.map f).left ⁻¹ᵁ U) : Γ(L.obj y, U) →+ Γ(L.obj y', V) :=
  ((L.map f).app V).hom.comp (pullbackSectionHom (p.map f).left (L.obj y) h)

variable {L f} {U : (p.obj y).left.Opens} {V : (p.obj y').left.Opens}
  (h : V ≤ (p.map f).left ⁻¹ᵁ U)

/-- Equal maps have the same inverse images. -/
theorem pullSection_congr {g : y' ⟶ y} (e : f = g) (h' : V ≤ (p.map g).left ⁻¹ᵁ U)
    (s : Γ(L.obj y, U)) : L.pullSection f h s = L.pullSection g h' s := by
  subst e
  rfl

/-- The inverse image of a multiple. -/
theorem pullSection_smul (r : Γ((p.obj y).left, U)) (s : Γ(L.obj y, U)) :
    L.pullSection f h (r • s) = (p.map f).left.appLE U V h r • L.pullSection f h s :=
  (congrArg ((L.map f).app V) (pullbackSection_smul _ _ r s)).trans (Hom.app_smul _ _ _)

/-- The inverse image of a restriction. -/
theorem pullSection_res {U' : (p.obj y).left.Opens} (hU : U ≤ U') (s : Γ(L.obj y, U')) :
    L.pullSection f h ((L.obj y).res hU s) =
      L.pullSection f (h.trans ((p.map f).left.preimage_mono hU)) s :=
  congrArg ((L.map f).app V) (pullbackSection_res _ h hU s)

/-- The restriction of an inverse image. -/
theorem res_pullSection {V' : (p.obj y').left.Opens} (hV : V' ≤ V) (s : Γ(L.obj y, U)) :
    (L.obj y').res hV (L.pullSection f h s) = L.pullSection f (hV.trans h) s :=
  (res_app _ hV _).trans (congrArg ((L.map f).app V') (res_pullbackSection _ h hV s))

/-- The restriction of the inverse image of a global section. -/
theorem res_restrictSection (V : (p.obj y').left.Opens) (s : Γ(L.obj y, ⊤)) :
    (L.obj y').res le_top (restrictSection L f s) = L.pullSection (V := V) f le_top s :=
  res_pullSection (f := f) (V := ⊤) le_rfl le_top s

/-- The inverse image along a composite. -/
theorem pullSection_comp (hL : L.IsLineBundle) {y'' : Y} {g : y'' ⟶ y'} {k : y'' ⟶ y}
    (e : k = g ≫ f) {W : (p.obj y'').left.Opens} (hW : W ≤ (p.map g).left ⁻¹ᵁ V)
    (hk : W ≤ (p.map k).left ⁻¹ᵁ U) (s : Γ(L.obj y, U)) :
    L.pullSection k hk s = L.pullSection g hW (L.pullSection f h s) :=
  map_comp_app hL g f e h hW hk s

/-- The inverse images of generators are generators. -/
theorem isGenerator_pullSection (hL : L.IsLineBundle) {s : Γ(L.obj y, U)}
    (hs : IsGenerator (L.obj y) s) : IsGenerator (L.obj y') (L.pullSection f h s) :=
  (hs.pullbackSection_of_le _ (StatementNotions.isInvertible_of_rank_one
    (hL.isLocallyFree y)).isQuasicoherent h).map (L.map f)

end StackModule

namespace FrameCocycle

variable [p.IsFiberedInGroupoids] {b y : Y} (c : FrameCocycle p a) (s : b ⟶ y) (t : b ⟶ a)

/-- Two points of the base of `b` over one point of the base of `y` come from two maps to `b` that
agree at `y`. -/
theorem exists_lifts {T : Scheme.{u}} (x x' : T ⟶ (p.obj b).left)
    (h : x ≫ (p.map s).left = x' ≫ (p.map s).left) :
    ∃ (z : Y) (ε : (p.obj z).left ⟶ T) (_ : IsIso ε) (f g : z ⟶ b), f ≫ s = g ≫ s ∧
      (p.map f).left = ε ≫ x ∧ (p.map g).left = ε ≫ x' := by
  let R : Over B := Over.mk (x ≫ (p.obj b).hom)
  let k : R ⟶ p.obj b := Over.homMk x
  let k' : R ⟶ p.obj b := Over.homMk x' (by
    change x' ≫ _ = x ≫ _
    rw [← Over.w (p.map s), ← Category.assoc, ← h, Category.assoc])
  let ε : p.obj (restrict p b k) ⟶ R := eqToHom (restrict_obj p b k)
  obtain ⟨g, ⟨hg, hgs⟩, -⟩ := existsUnique_lift (p := p) s (restrictMap p b k ≫ s) (ε ≫ k') (by
    rw [p.map_comp, map_restrictMap, Category.assoc, Category.assoc]
    exact congrArg (ε ≫ ·) (Over.OverMorphism.ext h.symm))
  have : IsIso ε := inferInstanceAs (IsIso (eqToHom _))
  exact ⟨_, ε.left, inferInstanceAs (IsIso ((Over.forget B).map ε)), restrictMap p b k, g, hgs.symm,
    congrArg CommaMorphism.left (map_restrictMap p b k), congrArg CommaMorphism.left hg⟩

variable {s t} in
/-- The functions that change by the unit cocycle of a map are those that change by the units of
any two maps. -/
theorem mem_sections_of_lifts {U : (p.obj y).left.Opens} {F : Γ((p.obj b).left, _ ⁻¹ᵁ U)}
    (h : ∀ {z : Y} (f g : z ⟶ b) (_ : f ≫ s = g ≫ s)
      (hf : ⊤ ≤ (p.map f).left ⁻¹ᵁ (p.map s).left ⁻¹ᵁ U)
      (hg : ⊤ ≤ (p.map g).left ⁻¹ᵁ (p.map s).left ⁻¹ᵁ U),
      (p.map f).left.value hf F = c.unit (f ≫ t) (g ≫ t) * (p.map g).left.value hg F) :
    F ∈ (c.unitCocycle s t).sections U := by
  intro T x x' hxx' hx hx'
  obtain ⟨z, ε, hε, f, g, hfg, hf, hg⟩ := exists_lifts s x x' hxx'
  have hεx := Scheme.top_le_of_comp hx ε
  have hεx' := Scheme.top_le_of_comp hx' ε
  have h1 := h f g hfg (hf ▸ hεx) (hg ▸ hεx')
  rw [Scheme.value_congr hf _ hεx, Scheme.value_congr hg _ hεx', ← c.unitCocycle_unit s t f g hfg,
    (c.unitCocycle s t).unit_congr hf hg _ (by rw [Category.assoc, hxx', Category.assoc]),
    ← (c.unitCocycle s t).map_unit ε x x' hxx', ← Scheme.appTop_value _ _ hx,
    ← Scheme.appTop_value _ _ hx', ← map_mul] at h1
  have : IsIso ε.appTop := inferInstanceAs (IsIso (Scheme.Γ.map ε.op))
  exact (ConcreteCategory.bijective_of_isIso ε.appTop).1 h1

/-- A generator `e` at `a` is a **frame** with cocycle `c` if its inverse images along two maps to
`a` differ by the unit of the maps. -/
structure IsFrame (L : StackModule p) (e : Γ(L.obj a, ⊤)) : Prop where
  /-- The section is a generator. -/
  isGenerator : IsGenerator (L.obj a) e
  /-- It changes by the units. -/
  restrict_eq {z : Y} (f g : z ⟶ a) :
    restrictSection L g e = (c.unit f g).val • restrictSection L f e

namespace IsFrame

variable {c} {L : StackModule p} {e : Γ(L.obj a, ⊤)} (h : c.IsFrame L e) (hL : L.IsLineBundle)
  {U : (p.obj y).left.Opens}

include h hL

/-- A section has one coordinate in the frame, a function that changes by the units. -/
theorem existsUnique_coord (x : Γ(L.obj y, U)) : ∃! F : (c.unitCocycle s t).sections U,
    F.1 • (L.obj b).res le_top (restrictSection L t e) = L.pullSection s le_rfl x := by
  have hgen := isGenerator_restrictSection hL t h.isGenerator
  obtain ⟨F, hF⟩ := (hgen _ le_top).2 (L.pullSection s le_rfl x)
  refine ⟨⟨F, c.mem_sections_of_lifts fun {z} f g hfg hf hg => ?_⟩, hF, fun F' hF' =>
    Subtype.ext ((hgen _ le_top).1 (hF'.trans hF.symm))⟩
  have key (k : z ⟶ b) (hk : ⊤ ≤ (p.map k).left ⁻¹ᵁ (p.map s).left ⁻¹ᵁ U)
      (hk' : ⊤ ≤ (p.map (k ≫ s)).left ⁻¹ᵁ U) : L.pullSection (k ≫ s) hk' x =
        (p.map k).left.value hk F • restrictSection L (k ≫ t) e := by
    rw [StackModule.pullSection_comp le_rfl hL rfl hk hk', ← hF, StackModule.pullSection_smul,
      StackModule.pullSection_res, restrictSection_comp k hL]
    rfl
  have hfs : ⊤ ≤ (p.map (f ≫ s)).left ⁻¹ᵁ U := by
    rw [p.map_comp]
    exact hf
  have h1 := (key f hf hfs).symm.trans ((StackModule.pullSection_congr hfs hfg _ x).trans
    (key g hg (hfg ▸ hfs)))
  rw [h.restrict_eq (f ≫ t) (g ≫ t), smul_smul, mul_comm] at h1
  exact (isGenerator_restrictSection hL (f ≫ t) h.isGenerator).smul_injective h1

/-- The coordinate of a section in the frame. -/
def coord (x : Γ(L.obj y, U)) : (c.unitCocycle s t).sections U :=
  (h.existsUnique_coord s t hL x).choose

/-- The inverse image of a section is the multiple of the frame by its coordinate. -/
theorem coord_smul (x : Γ(L.obj y, U)) :
    (h.coord s t hL x).1 • (L.obj b).res le_top (restrictSection L t e) =
      L.pullSection s le_rfl x :=
  (h.existsUnique_coord s t hL x).choose_spec.1

variable {s t} in
/-- The coordinate is determined by the inverse image. -/
theorem coord_eq {x : Γ(L.obj y, U)} {F : (c.unitCocycle s t).sections U}
    (hF : F.1 • (L.obj b).res le_top (restrictSection L t e) = L.pullSection s le_rfl x) :
    h.coord s t hL x = F :=
  ((h.existsUnique_coord s t hL x).choose_spec.2 F hF).symm

variable {s t} in
/-- The coordinate of a global section. -/
theorem coord_top_eq_iff {x : Γ(L.obj y, ⊤)} {F : (c.unitCocycle s t).sections ⊤} :
    h.coord s t hL x = F ↔
      (show Γ((p.obj b).left, ⊤) from F.1) • restrictSection L t e = restrictSection L s x := by
  have h1 (F : (c.unitCocycle s t).sections ⊤) : (show Γ((p.obj b).left, ⊤) from F.1) •
      (L.obj b).res (le_refl ⊤) (restrictSection L t e) =
        (show Γ((p.obj b).left, ⊤) from F.1) • restrictSection L t e := by
    rw [res_self]
  refine ⟨fun h' => ?_, fun h' => h.coord_eq hL ((h1 F).trans h')⟩
  subst h'
  exact (h1 _).symm.trans (h.coord_smul s t hL x)

/-- The coordinate of a sum. -/
theorem coord_add (x x' : Γ(L.obj y, U)) :
    h.coord s t hL (x + x') = h.coord s t hL x + h.coord s t hL x' :=
  h.coord_eq hL ((add_smul _ _ _).trans (by rw [h.coord_smul, h.coord_smul, map_add]))

/-- The coordinate of a restriction. -/
theorem coord_res {V : (p.obj y).left.Opens} (i : V ≤ U) (x : Γ(L.obj y, U)) :
    h.coord s t hL ((L.obj y).res i x) = (c.unitCocycle s t).restrict i (h.coord s t hL x) :=
  h.coord_eq hL (by
    have h1 := congrArg ((L.obj b).res ((p.map s).left.preimage_mono i)) (h.coord_smul s t hL x)
    rw [res_smul, res_res, StackModule.res_pullSection] at h1
    rw [StackModule.pullSection_res]
    exact h1)

/-- The coordinate of a multiple. -/
theorem coord_smul_right (r : Γ((p.obj y).left, U)) (x : Γ(L.obj y, U)) :
    h.coord s t hL (r • x) = r • h.coord s t hL x :=
  h.coord_eq hL (by
    rw [StackModule.pullSection_smul, ← h.coord_smul s t hL x, Scheme.UnitCocycle.smul_val,
      mul_smul, Scheme.Hom.app_eq_appLE])

/-- The coordinates in the frame, as a map of modules. -/
def toLine : L.obj y ⟶ (c.unitCocycle s t).line :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun x : Γ(L.obj y, U.unop) => h.coord s t hL x) (h.coord_add s t hL))
      naturality := fun U V i => by
        ext x
        exact h.coord_res s t hL i.unop.le x }
    fun U r x => h.coord_smul_right s t hL r x⟩

/-- The map of modules takes a section to its coordinate. -/
theorem toLine_app (x : Γ(L.obj y, U)) :
    (h.toLine s t hL).app U x = (c.unitCocycle s t).toSection (h.coord s t hL x) :=
  rfl

/-- **The coordinates in the frame are an isomorphism.** -/
theorem isIso_toLine [Flat (p.map s).left] [Surjective (p.map s).left]
    [LocallyOfFinitePresentation (p.map s).left] : IsIso (h.toLine s t hL) := by
  refine Scheme.Modules.isIso_of_isGenerator _ fun x => ?_
  obtain ⟨U, hx, g, hg⟩ :=
    (StatementNotions.isInvertible_of_rank_one (hL.isLocallyFree y)).exists_isGenerator x
  refine ⟨U, hx, g, hg, ?_⟩
  rw [toLine_app]
  refine (c.unitCocycle s t).isGenerator_toSection ?_
  obtain ⟨r, hr⟩ := (StackModule.isGenerator_pullSection (f := s) le_rfl hL hg _ le_rfl).2
    ((L.obj b).res le_top (restrictSection L t e))
  dsimp only at hr
  rw [res_self, ← h.coord_smul s t hL g, smul_smul] at hr
  exact .of_mul_eq_one_right r (((isGenerator_restrictSection hL t h.isGenerator).res
    le_top).smul_injective (hr.trans (one_smul _ _).symm))

end IsFrame

variable (ha : p.IsSchematicAt (@Smooth ⊓ @Surjective) a)

/-- The function of the frame of the line bundle of a cocycle. -/
theorem frameUnit_mem_sections :
    (c.unit (frame ha a) (proj ha a)).val ∈ (c.coverCocycle ha a).sections ⊤ :=
  c.mem_sections_of_lifts fun f g hfg hf hg => by
    have key {z : Y} (k : z ⟶ cover ha a) (hk : ⊤ ≤ (p.map k).left ⁻¹ᵁ ⊤) :
        (p.map k).left.value hk (c.unit (frame ha a) (proj ha a)).val =
          c.unit (k ≫ frame ha a) (k ≫ proj ha a) := by
      rw [← c.map_unit]
      exact Scheme.value_top _ hk _
    refine (key f hf).trans (Eq.trans ?_ (congrArg _ (key g hg)).symm)
    rw [← Units.val_mul, c.mul_unit, hfg]

/-- The frame of the line bundle of a cocycle. -/
def lineFrame : Γ((c.line ha).obj a, ⊤) :=
  (c.coverCocycle ha a).toSection (U := ⊤) ⟨_, c.frameUnit_mem_sections ha⟩

/-- **The line bundle of a cocycle has a frame with this cocycle.** -/
theorem isFrame_lineFrame : c.IsFrame (c.line ha) (c.lineFrame ha) where
  isGenerator := (c.coverCocycle ha a).isGenerator_toSection (Units.isUnit _)
  restrict_eq {z} f g := by
    have key (k : z ⟶ a) : restrictSection (c.line ha) k (c.lineFrame ha) =
      (c.coverCocycle ha z).toSection (U := ⊤) ((c.isPullback_coverCocycle ha k).sections ⊤
        ⟨_, c.frameUnit_mem_sections ha⟩) := (c.isPullback_coverCocycle ha k).hom_app (U := ⊤) _
    have hval (k : z ⟶ a) : ((c.isPullback_coverCocycle ha k).sections ⊤
        ⟨_, c.frameUnit_mem_sections ha⟩).1 = (c.unit (frame ha z) (proj ha z ≫ k)).val := by
      refine (Scheme.value_top (p.map (coverMap ha k)).left le_rfl _).trans ?_
      rw [c.map_unit, coverMap_frame, coverMap_proj]
    rw [key, key]
    refine Subtype.ext ((hval g).trans ?_)
    refine Eq.trans ?_ (congrArg ((p.map (proj ha z)).left.appTop (c.unit f g).val * ·)
      (hval f)).symm
    rw [c.map_unit, ← Units.val_mul, mul_comm, c.mul_unit]

namespace IsFrame

variable {c} {L L' : StackModule p} {e : Γ(L.obj a, ⊤)} {e' : Γ(L'.obj a, ⊤)} (h : c.IsFrame L e)
  (hL : L.IsLineBundle)

include h hL

/-- The coordinates in the frame, as a map to the line bundle of the cocycle. -/
def lineCoord (y : Y) : L.obj y ⟶ (c.line ha).obj y :=
  h.toLine (proj ha y) (frame ha y) hL

/-- The coordinates are compatible with the maps of the stack. -/
theorem lineCoord_naturality {y' y : Y} (f : y' ⟶ y) :
    (Scheme.Modules.pullback (p.map f).left).map (h.lineCoord ha hL y) ≫ (c.line ha).map f =
      L.map f ≫ h.lineCoord ha hL y' := by
  refine Scheme.Modules.pullback_hom_ext fun U x => ?_
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, pullbackSection_naturality]
  refine ((c.isPullback_coverCocycle ha f).hom_app (h.coord _ _ hL x)).trans ?_
  refine congrArg (c.coverCocycle ha y').toSection (h.coord_eq hL ?_).symm
  have h1 := congrArg (L.pullSection (coverMap ha f)
    ((c.isPullback_coverCocycle ha f).preimage_le U)) (h.coord_smul (proj ha y) (frame ha y) hL x)
  rw [StackModule.pullSection_smul, StackModule.pullSection_res] at h1
  have hk : (p.map (proj ha y')).left ⁻¹ᵁ (p.map f).left ⁻¹ᵁ U ≤
      (p.map (proj ha y' ≫ f)).left ⁻¹ᵁ U := by
    rw [p.map_comp]
    exact le_rfl
  refine Eq.trans ?_ (StackModule.pullSection_comp le_rfl hL rfl le_rfl hk x)
  rw [StackModule.pullSection_comp le_rfl hL (coverMap_proj ha f).symm
    ((c.isPullback_coverCocycle ha f).preimage_le U) hk x]
  refine Eq.trans ?_ h1
  congr 1
  rw [← coverMap_frame ha f, restrictSection_comp _ hL]
  exact StackModule.res_restrictSection _ _

/-- **A line bundle with a frame is the line bundle of its cocycle.** -/
theorem exists_iso_line : ∃ φ : L ≅ c.line ha, (φ.hom.app a).app ⊤ e = c.lineFrame ha := by
  have (y : Y) : IsIso (h.lineCoord ha hL y) := h.isIso_toLine _ _ hL
  refine ⟨StackModule.isoMk (fun y => asIso (h.lineCoord ha hL y))
    (fun f => h.lineCoord_naturality ha hL f), ?_⟩
  exact congrArg ((c.coverCocycle ha a).toSection (U := ⊤))
    ((h.coord_top_eq_iff hL).2 (h.restrict_eq (frame ha a) (proj ha a)).symm)

include ha in
/-- **The cocycle determines the line bundle**: two line bundles with frames that change by the same
units are isomorphic, and the isomorphism takes one frame to the other. -/
theorem exists_iso (h' : c.IsFrame L' e') (hL' : L'.IsLineBundle) :
    ∃ φ : L ≅ L', (φ.hom.app a).app ⊤ e = e' := by
  obtain ⟨φ, hφ⟩ := h.exists_iso_line ha hL
  obtain ⟨ψ, hψ⟩ := h'.exists_iso_line ha hL'
  refine ⟨φ ≪≫ ψ.symm, ?_⟩
  change (ψ.inv.app a).app ⊤ ((φ.hom.app a).app ⊤ e) = e'
  rw [hφ, ← hψ]
  exact congr((($(ψ.hom_inv_id)).app a).app ⊤ e')

end IsFrame

end FrameCocycle

end AlgebraicGeometry
