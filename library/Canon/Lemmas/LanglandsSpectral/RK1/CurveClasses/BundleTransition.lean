import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleMap
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.RatioSections
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.SectionTransport

/-!
# The transition of the map classified by a line bundle

Generators of a line bundle on two affine opens trivialise the map it classifies at the points of
the opens, and the ratio of the restrictions to the overlap is the transition function of the
generators.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Wang, The moduli stack of G-bundles, arXiv:1104.4828, Lemma 4.1.1 (r = 1) and its proof;
Schnell, Complex Manifolds (lecture notes); McMullen, Riemann Surfaces (course notes).

## Main results

* `LanglandsSpectral.CurveClasses.exists_trivialisation_of_generator`.
* `LanglandsSpectral.CurveClasses.exists_bundleTrivialisations`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open ClassicalLanglands (schemePrestack)
open LanglandsSpectral.RK1 (classifyingGm classifyingGmPoints gmBundle trivialPointGm)
open CategoryTheory.Pseudofunctor.Grothendieck (ofElementsFiber)
open AlgebraicGeometry.Scheme.Modules (pullbackSectionHom pullbackCompCongrIso IsGenerator)
open scoped CategoryTheory.Bicategory

namespace LanglandsSpectral.CurveClasses

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse coherence of the classifying stack along an equal composite. -/
theorem classifyingStackGm_mapComp'_inv_app {B : Scheme.{u}}
    {a b c : LocallyDiscrete (Over B)ᵒᵖ} {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c} (h : p ≫ q = r)
    (e : q.as.unop.left ≫ p.as.unop.left = r.as.unop.left) (x : (classifyingStackGm B).obj a) :
    (((classifyingStackGm B).mapComp' p q r h).inv.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso e x.of.obj).hom := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  have h₁ := classifyingStackGm_mapComp_eq (p := p) (q := q) rfl e x
  rw [eqToHom_refl, Category.id_comp] at h₁
  refine (cancel_mono (pullbackCompCongrIso e x.of.obj).inv).1 ?_
  rw [Iso.hom_inv_id, ← h₁]
  exact congrArg
    (fun t : ((classifyingStackGm B).map p ≫ (classifyingStackGm B).map q).toFunctor.obj x ⟶
      ((classifyingStackGm B).map p ≫ (classifyingStackGm B).map q).toFunctor.obj x =>
      t.iso.hom.hom)
    (Cat.Hom.inv_hom_id_toNatTrans_app ((classifyingStackGm B).mapComp p q) x)

/-- A property of the coherences of a pseudofunctor holds of the maps between the values of a
functor classified by one of its objects. -/
theorem ofElementsFiber_induction {D : Type (u + 1)} [Category.{u} D]
    (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
    {Q : ∀ {a b d : LocallyDiscrete D} (f : a ⟶ b) (g : b ⟶ d) (r : a ⟶ d) (x : G.obj a),
      ((G.map g).toFunctor.obj ((G.map f).toFunctor.obj x) ⟶ (G.map r).toFunctor.obj x) → Prop}
    (hQ : ∀ {a b d : LocallyDiscrete D} (f : a ⟶ b) (g : b ⟶ d) (r : a ⟶ d) (h : f ≫ g = r)
      (x : G.obj a), Q f g r x ((G.mapComp' f g r h).inv.toNatTrans.app x))
    {C : Type (u + 1)} [Category.{u} C] (F : C ⥤ D) {d₀ : D} (c : G.obj ⟨d₀⟩) {P : C ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q) {p q : P.Elements}
    (φ : p ⟶ q) :
    Q (ξ p).toLoc (F.map φ.1).toLoc (ξ q).toLoc c (ofElementsFiber F G c ξ hξ φ) :=
  hQ _ _ _ _ c

/-- The maps between the inverse images of one line bundle. -/
theorem ofElementsFiber_module {B : Scheme.{u}} {C : Type (u + 1)} [Category.{u} C]
    (F : C ⥤ (Over B)ᵒᵖ) {d₀ : (Over B)ᵒᵖ} (c : (classifyingStackGm B).obj ⟨d₀⟩)
    {P : C ⥤ Type u} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q) {p q : P.Elements} (φ : p ⟶ q)
    (e : (F.map φ.1).unop.left ≫ (ξ p).unop.left = (ξ q).unop.left) :
    (ofElementsFiber F (classifyingStackGm B) c ξ hξ φ).iso.hom.hom =
      (pullbackCompCongrIso e c.of.obj).hom :=
  ofElementsFiber_induction (classifyingStackGm B)
    (Q := fun f g r x t => ∀ e : g.as.unop.left ≫ f.as.unop.left = r.as.unop.left,
      t.iso.hom.hom = (pullbackCompCongrIso e x.of.obj).hom)
    (fun _ _ _ h x e => classifyingStackGm_mapComp'_inv_app h e x) F c ξ hξ φ e

/-- A pulled back section is carried to the pulled back section along the composite. -/
theorem carriedSection_pullbackComp {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) (N : Z.Modules) {U : Z.Opens} (h : ⊤ ≤ g₂ ⁻¹ᵁ U) (h' : ⊤ ≤ g₃ ⁻¹ᵁ U)
    (n : Γ(N, U)) :
    carriedSection g₁ (pullbackCompCongrIso e N).hom (pullbackSectionHom g₂ N h n) =
      pullbackSectionHom g₃ N h' n := by
  rw [carriedSection]
  exact Scheme.Modules.pullbackCompCongr_app_pullbackSection (V := ⊤) (V' := ⊤) e N h _ h' n

variable {k : CommRingCat.{u}} {X : Over (Spec k)}

/-- The map of schemes of a point. -/
abbrev pointHom (z : (schemePrestack X).obj) : Spec (CommRingCat.of z.1) ⟶ X.left :=
  (show (algSpec k).obj (op z.1) ⟶ X from z.2).left

/-- **Pulled back sections are transported to pulled back sections** by the map of a bundle. -/
theorem transportSection_bundleMap_map {N : X.left.Modules} (hN : N.IsInvertible)
    {z z' : (schemePrestack X).obj} (m : z ⟶ z') {U : X.left.Opens}
    (h : ⊤ ≤ pointHom z ⁻¹ᵁ U) (h' : ⊤ ≤ pointHom z' ⁻¹ᵁ U) (n : Γ(N, U)) :
    transportSection ((bundleMap hN).map m) (pullbackSectionHom (pointHom z) N h n) =
      pullbackSectionHom (pointHom z') N h' n := by
  have e : specMap m.1 ≫ pointHom z = pointHom z' := congrArg Over.Hom.left m.2
  have hf : ((bundleMap hN).map m).fiber.iso.hom.hom = (pullbackCompCongrIso e N).hom :=
    ofElementsFiber_module (B := Spec k) (algSpec k).rightOp (bundlePoint hN)
      (P := (Scheme.schemePoints k).obj X)
      (fun p => Quiver.Hom.op (X := (algSpec k).obj (op p.1)) (Y := X) p.2)
      (fun φ => congrArg Quiver.Hom.op φ.2) m e
  exact (congrArg (fun t => carriedSection (specMap m.1) t (pullbackSectionHom (pointHom z) N h n))
    hf).trans (carriedSection_pullbackComp e N h h' n)

/-- The unit section of the trivial point is transported to the unit section. -/
theorem transportSection_trivialPointGm_map {R S : CommAlgCat.{u} k} (f : R ⟶ S) :
    transportSection ((trivialPointGm k).map f) (trivialSection R) = trivialSection S := by
  have e : specMap f ≫ ((algSpec k).obj (op R)).hom = ((algSpec k).obj (op S)).hom :=
    Over.w ((algSpec k).map f.op)
  have hf : ((trivialPointGm k).map f).fiber.iso.hom.hom =
      (pullbackCompCongrIso e (SheafOfModules.unit (Spec k).ringCatSheaf)).hom :=
    ofElementsFiber_module (B := Spec k) (algSpec k).rightOp
      (LanglandsSpectral.RK1.trivialBundleGm k)
      (P := (CategoryTheory.Functor.const (CommAlgCat.{u} k)).obj PUnit.{u + 1})
      (fun p => Quiver.Hom.op (Over.homMk ((algSpec k).obj (op p.1)).hom (Category.comp_id _) :
        (algSpec k).obj (op p.1) ⟶ LanglandsSpectral.RK1.finalScheme k))
      (fun φ => congrArg Quiver.Hom.op (Over.OverMorphism.ext (Over.w ((algSpec k).map φ.1.op))))
      ((LanglandsSpectral.RK1.baseToConst k).map f) e
  exact (congrArg (fun t => carriedSection (specMap f) t (trivialSection R)) hf).trans
    (carriedSection_pullbackComp e _ _ _ _)

/-- The unit section generates the trivial bundle. -/
theorem isGenerator_trivialSection (R : CommAlgCat.{u} k) :
    IsGenerator (gmBundle ((trivialPointGm k).obj R)).1 (trivialSection R) :=
  IsGenerator.pullback_top _ (Scheme.Modules.isGenerator_one (X := Spec k) ⊤)

/-- **A generator of a point gives a trivialisation** carrying the unit section to it. -/
theorem exists_trivialisation_of_generator (y : (classifyingGm k).obj)
    {s : Γ((gmBundle y).1, ⊤)} (hs : IsGenerator (gmBundle y).1 s) :
    ∃ α : (trivialPointGm k).obj y.base ⟶ y,
      IsTrivialisation α ∧ transportSection α (trivialSection y.base) = s := by
  obtain ⟨e₁, he₁⟩ :=
    ((isGenerator_trivialSection y.base).pullback_top (specMap (𝟙 y.base))).exists_iso_unit
  obtain ⟨e₂, he₂⟩ := hs.exists_iso_unit
  let α : (trivialPointGm k).obj y.base ⟶ y :=
    { base := 𝟙 y.base, fiber := ⟨ObjectProperty.isoMk _ (e₁ ≪≫ e₂.symm)⟩ }
  refine ⟨α, ⟨rfl, rfl⟩, ?_⟩
  change e₂.inv.app ⊤ (e₁.hom.app ⊤ _) = s
  exact ((congrArg (e₂.inv.app ⊤) he₁).trans (congrArg (e₂.inv.app ⊤) he₂.symm)).trans
    (congrArg (fun φ : (gmBundle y).1 ⟶ (gmBundle y).1 => φ.app ⊤ s) e₂.hom_inv_id)

section

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point of an affine open lands in it. -/
theorem top_le_pointHom_chartPoint {U V : X.left.Opens} (hV : IsAffineOpen V) (h : V ≤ U) :
    ⊤ ≤ pointHom (chartPoint hV) ⁻¹ᵁ U :=
  hV.fromSpec_preimage_self.ge.trans (hV.fromSpec.preimage_mono h)

/-- Functions pulled back along the chart of an affine open. -/
theorem fromSpec_appLE {U : X.left.Opens} (hU : IsAffineOpen U) (h : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) :
    hU.fromSpec.appLE U ⊤ h = (Scheme.ΓSpecIso Γ(X.left, U)).inv := by
  rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
  exact (congrArg (_ ≫ ·) ((congrArg _ (Subsingleton.elim _ (𝟙 _))).trans
    ((Spec Γ(X.left, U)).presheaf.map_id _))).trans (Category.comp_id _)

variable {N : X.left.Modules} (hN : N.IsInvertible)

/-- Trivialisations by a generator and their restrictions to a smaller affine open. -/
theorem exists_chartTrivialisation {U W : X.left.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    (hle : W ≤ U) {n : Γ(N, U)} (hn : IsGenerator N n) :
    ∃ (β : (trivialPointGm _).obj (chartPoint hU).1 ⟶ (bundleMap hN).obj (chartPoint hU))
      (β' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ (bundleMap hN).obj (chartPoint hW)),
      IsTrivialisation β ∧ IsTrivialisation β' ∧
      (trivialPointGm _).map (chartRestriction hU hW hle).1 ≫ β' =
        β ≫ (bundleMap hN).map (chartRestriction hU hW hle) ∧
      transportSection β' (trivialSection (chartPoint hW).1) =
        pullbackSectionHom (pointHom (chartPoint hW)) N (top_le_pointHom_chartPoint hW le_rfl)
          (N.res hle n) := by
  obtain ⟨β, hβ, hs⟩ := exists_trivialisation_of_generator ((bundleMap hN).obj (chartPoint hU))
    (hn.pullbackSection_of_le (pointHom (chartPoint hU)) hN.isQuasicoherent
      (top_le_pointHom_chartPoint hU le_rfl))
  obtain ⟨β', hβ', eb⟩ := exists_pointRestriction (z := chartPoint hU) (z' := chartPoint hW)
    (F := bundleMap hN) hβ (chartRestriction hU hW hle)
  refine ⟨β, β', hβ, hβ', eb, ?_⟩
  have h := congrArg (fun t => transportSection t (trivialSection (chartPoint hU).1)) eb
  rw [transportSection_comp, transportSection_comp, transportSection_trivialPointGm_map] at h
  refine h.trans ((congrArg (transportSection _) hs).trans ?_)
  refine (transportSection_bundleMap_map hN _ _ (top_le_pointHom_chartPoint hW hle) n).trans ?_
  exact (Scheme.Modules.pullbackSection_res N _ hle n).symm

/-- **The trivialisations by generators have the transition of the generators as their ratio.** -/
theorem exists_bundleTrivialisations {U₁ U₂ : X.left.Opens}
    (hU₁ : IsAffineOpen U₁) (hU₂ : IsAffineOpen U₂) (hW : IsAffineOpen (U₁ ⊓ U₂))
    {n₁ : Γ(N, U₁)} {n₂ : Γ(N, U₂)} (h₁ : IsGenerator N n₁) (h₂ : IsGenerator N n₂)
    (v : Γ(X.left, U₁ ⊓ U₂)ˣ)
    (hv : N.res inf_le_right n₂ = (v : Γ(X.left, U₁ ⊓ U₂)) • N.res inf_le_left n₁) :
    ∃ (β₁ : (trivialPointGm _).obj (chartPoint hU₁).1 ⟶ (bundleMap hN).obj (chartPoint hU₁))
      (β₂ : (trivialPointGm _).obj (chartPoint hU₂).1 ⟶ (bundleMap hN).obj (chartPoint hU₂))
      (β₁' β₂' : (trivialPointGm _).obj (chartPoint hW).1 ⟶ (bundleMap hN).obj (chartPoint hW))
      (_ : IsTrivialisation β₁) (_ : IsTrivialisation β₂)
      (hβ₁' : IsTrivialisation β₁') (hβ₂' : IsTrivialisation β₂'),
      (trivialPointGm _).map (chartRestriction hU₁ hW inf_le_left).1 ≫ β₁' =
        β₁ ≫ (bundleMap hN).map (chartRestriction hU₁ hW inf_le_left) ∧
      (trivialPointGm _).map (chartRestriction hU₂ hW inf_le_right).1 ≫ β₂' =
        β₂ ≫ (bundleMap hN).map (chartRestriction hU₂ hW inf_le_right) ∧
      trivialisationRatio hβ₁' hβ₂' = v := by
  obtain ⟨β₁, β₁', hβ₁, hβ₁', eb₁, hs₁⟩ := exists_chartTrivialisation hN hU₁ hW inf_le_left h₁
  obtain ⟨β₂, β₂', hβ₂, hβ₂', eb₂, hs₂⟩ := exists_chartTrivialisation hN hU₂ hW inf_le_right h₂
  refine ⟨β₁, β₂, β₁', β₂', hβ₁, hβ₂, hβ₁', hβ₂', eb₁, eb₂,
    trivialisationRatio_eq_of_transport hβ₁' hβ₂' (r := (v : Γ(X.left, U₁ ⊓ U₂))) v HEq.rfl ?_ ?_⟩
  · rw [hs₁]
    exact (h₁.res inf_le_left).pullbackSection_of_le _ hN.isQuasicoherent _
  · rw [hs₁, hs₂, hv]
    refine (Scheme.Modules.pullbackSection_smul N _ _ _).trans (congrArg (· • _) ?_)
    exact ConcreteCategory.congr_hom (fromSpec_appLE hW _) _

end

end LanglandsSpectral.CurveClasses

end
