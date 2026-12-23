/-
Stable maps of nodal Riemann surfaces are stable maps of curves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.StableMap
import Canon.Lemmas.GromovWitten.PointSurface.ArithmeticGenus
import Canon.Lemmas.GromovWitten.PointSurface.BranchSurface
import Canon.Lemmas.GromovWitten.PointSurface.CurveUnique
import Canon.Lemmas.GromovWitten.PointSurface.Degree
import Canon.Lemmas.GromovWitten.PointSurface.ExistsCurve
import Canon.Lemmas.GromovWitten.PointSurface.Homeomorph
import Canon.Lemmas.GromovWitten.PointSurface.LineMap
import Canon.Lemmas.GromovWitten.PointSurface.Stability
import Canon.Lemmas.GromovWitten.PointSurface.SurfaceUnique

/-!
# Stable maps of Riemann surfaces and of curves

The isomorphism classes of stable maps of nodal Riemann surfaces to the sphere are those of stable
maps of complex curves to the projective line: the surface is that of the complex points.

## Main definitions

* `GromovWitten.FixedMaps.StableMap.IsPointMap`: the map of complex points of a morphism.

## Main results

* `GromovWitten.FixedMaps.StableMap.exists_moduliMap`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open FurtherTheory (AnalyticPoints.map)
open StatementNotions (lineSphere)
open StatementNotions.SchemePoints (pointsIn toHom toHom_injective)
open StatementNotions.GromovWitten (IsStableMap)
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {X X' : Over (Spec (CommRingCat.of ℂ))}

namespace IsPointSurface

variable {n : ℕ} {N N' : NodalCurve n}

/-- The surface of the points of an isomorphic curve. -/
theorem map_iso {q : N.carrier → analyticPoints X} (h : IsPointSurface N q) (e : X ≅ X') :
    IsPointSurface N fun x => AnalyticPoints.map e.hom (q x) where
  surjective p := by
    obtain ⟨x, hx⟩ := h.surjective (AnalyticPoints.map e.inv p)
    refine ⟨x, toHom_injective ?_⟩
    have h1 := congrArg (toHom · ≫ e.hom.left) hx
    refine h1.trans ?_
    change (toHom p ≫ e.inv.left) ≫ e.hom.left = toHom p
    rw [Category.assoc, ← Over.comp_left, e.inv_hom_id, Over.id_left, Category.comp_id]
  apply_eq_iff := (FurtherTheory.AnalyticPoints.injective_map e.hom).eq_iff.trans h.apply_eq_iff
  exists_function {U} s := by
    obtain ⟨F, hF, hFs⟩ := h.exists_function (e.hom.left.app U s)
    exact ⟨F, hF, fun x hx => ⟨(hFs x hx).1, (hFs x hx).2.trans (evalOrZero_map e.hom s hx).symm⟩⟩
  exists_section {U F} hF hd hn := by
    obtain ⟨s, hs⟩ := h.exists_section (U := e.hom.left ⁻¹ᵁ U) hF hd fun x y hx hxy =>
      hn x y hx (congrArg _ hxy)
    have : IsIso e.hom.left := ((Over.forget _).mapIso e).isIso_hom
    refine ⟨inv (e.hom.left.app U) s, fun x hx => (hs x hx).trans
      (Eq.trans ?_ (evalOrZero_map e.hom _ hx).symm)⟩
    rw [← CommRingCat.comp_apply, IsIso.inv_hom_id, CommRingCat.id_apply]

/-- The surface of the points of a curve after a biholomorphism. -/
theorem comp_biholomorph {q : N'.carrier → analyticPoints X} (h : IsPointSurface N' q)
    (e : RiemannSurface.Biholomorph N.carrier N'.carrier)
    (he : Sym2.map e.toEquiv '' N.nodePairs = N'.nodePairs) :
    IsPointSurface N fun x => q (e.toEquiv x) where
  surjective := h.surjective.comp e.toEquiv.surjective
  apply_eq_iff {x y} := by
    rw [h.apply_eq_iff, e.toEquiv.apply_eq_iff_eq, ← he, ← Sym2.map_mk,
      (Sym2.map.injective e.toEquiv.injective).mem_set_image]
  exists_function {U} s := by
    obtain ⟨F, hF, hFs⟩ := h.exists_function s
    exact ⟨F ∘ e.toEquiv, fun x _ =>
        RiemannSurface.MeromorphicAt.comp_mdifferentiable (hF _ trivial) e.mdifferentiable_toFun,
      fun x hx => ⟨(hFs _ hx).1.comp x (e.mdifferentiable_toFun x), (hFs _ hx).2⟩⟩
  exists_section {U F} hF hd hn := by
    have h1 (x) : F (e.toEquiv.symm (e.toEquiv x)) = F x :=
      congrArg F (e.toEquiv.symm_apply_apply x)
    obtain ⟨s, hs⟩ := h.exists_section (U := U) (F := F ∘ e.toEquiv.symm)
      (fun x _ =>
        RiemannSurface.MeromorphicAt.comp_mdifferentiable (hF _ trivial) e.mdifferentiable_invFun)
      (fun x hx => (hd (e.toEquiv.symm x) (by rwa [e.toEquiv.apply_symm_apply])).comp x
        (e.mdifferentiable_invFun x))
      fun x y hx hxy => hn _ _ (by rwa [e.toEquiv.apply_symm_apply])
        (by rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply])
    exact ⟨s, fun x hx => (h1 x).symm.trans (hs _ hx)⟩

end IsPointSurface

namespace FixedMaps.StableMap

variable {g d : ℕ}

/-- The map of the complex points of a morphism `φ` to the projective line is a stable map `f` of a
nodal Riemann surface, whose normalisation is `q`. -/
structure IsPointMap (φ : X ⟶ projectiveLine ℂ) (f : StableMap g 0 d)
    (q : f.curve.carrier → analyticPoints X) : Prop where
  isPointSurface : IsPointSurface f.curve q
  map_apply (x : f.curve.carrier) : AnalyticPoints.map φ (q x) = lineSphere (f.toFun x)

variable {φ : X ⟶ projectiveLine ℂ} {φ' : X' ⟶ projectiveLine ℂ} {f f' : StableMap g 0 d}
  {q : f.curve.carrier → analyticPoints X} {q' : f'.curve.carrier → analyticPoints X'}

/-- Stable maps of isomorphic curves are isomorphic. -/
theorem IsPointMap.toModuli_eq [IsProper X'.hom] (h : IsPointMap φ f q) (h' : IsPointMap φ' f' q')
    (e : X ≅ X') (he : e.hom ≫ φ' = φ) :
    f.toModuli = f'.toModuli := by
  obtain ⟨b, hb, hq⟩ := (h.isPointSurface.map_iso e).exists_biholomorph h'.isPointSurface
  refine toModuli_eq_iff.2 ⟨b, hb, fun i => i.elim0, fun x => lineSphere.injective ?_⟩
  rw [← h'.map_apply, hq, ← h.map_apply, ← he]
  exact toHom_injective (Category.assoc _ _ _)

/-- Curves with isomorphic stable maps are isomorphic. -/
theorem IsPointMap.exists_iso [IsProper X.hom] [IsProper X'.hom]
    (hX : ∀ x, HasAxesChart X.hom x) (hX' : ∀ x, HasAxesChart X'.hom x)
    (h : IsPointMap φ f q) (h' : IsPointMap φ' f' q') (hf : f.toModuli = f'.toModuli) :
    ∃ e : X ≅ X', e.hom ≫ φ' = φ := by
  obtain ⟨b, hb⟩ := toModuli_eq_iff.1 hf
  obtain ⟨e, he⟩ := h.isPointSurface.exists_iso hX hX' (h'.isPointSurface.comp_biholomorph b hb.1)
  have := isReduced_of_hasAxesChart hX
  refine ⟨e, FurtherNotions.ComplexVariety.map_injective (funext fun p => ?_)⟩
  obtain ⟨x, rfl⟩ := h.isPointSurface.surjective p
  refine Eq.trans ?_ (h.map_apply x).symm
  rw [← hb.2.2, ← h'.map_apply]
  refine toHom_injective ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ φ'.left) (he x)

/-- A nodal Riemann surface with a map to the sphere is a stable map if and only if it is that of
the complex points of one. -/
theorem isStableMap_iff [IsProper X.hom] (hX : ∀ x, HasAxesChart X.hom x) {N : NodalCurve 0}
    {q : N.carrier → analyticPoints X} (h : IsPointSurface N q) {F : N.carrier → OnePoint ℂ}
    (hF : ∀ x, AnalyticPoints.map φ (q x) = lineSphere (F x)) :
    IsStableMap φ.left g d ↔ ConnectedSpace N.Glued ∧
      (∑ᶠ K : ConnectedComponents N.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + N.nodes + 1 =
          g + Nat.card (ConnectedComponents N.carrier) ∧
      {z | (F ⁻¹' {z}).ncard ≠ d}.Finite ∧
      ∀ x, (∀ y ∈ connectedComponent x, F y = F x) →
        2 < 2 * Surface.genus (connectedComponent x) +
          (N.specialSet ∩ connectedComponent x).ncard := by
  have hF' x : toHom (lineSphere (F x)) = toHom (q x) ≫ φ.left := congrArg toHom (hF x).symm
  have hs : N.specialSet = N.branchSet := by
    rw [NodalCurve.specialSet, range_eq_empty N.mark, union_empty]
  rw [h.connectedSpace_iff hX, h.finrank_eq_iff hX hF', hs, ← h.finite_automorphisms_iff hX hF']
  have hw : φ.left ≫ (projectiveLine ℂ).hom = X.hom := Over.w φ
  constructor
  · intro H
    let _ := HasDerivedCategory.standard X.left.Modules
    let _ := HasDerivedCategory.standard (ModuleCat.{0} ℂ)
    have h1 := h.genus_eq hX ((h.connectedSpace_iff hX).2 H.connectedSpace)
    have h2 := H.genus
    rw [hw] at h2
    exact ⟨H.connectedSpace, h2 ▸ h1, H.degree, H.finite_automorphisms⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨by rwa [hw], h1, by rwa [hw], ?_, h3, h4⟩
    rw [hw]
    intro _ _
    have := h.genus_eq hX ((h.connectedSpace_iff hX).2 h1)
    omega

/-- The complex points of an algebraic stable map are a stable map. -/
theorem exists_isPointMap (h : IsStableMap φ.left g d) :
    ∃ (f : StableMap g 0 d) (q : f.curve.carrier → analyticPoints X), IsPointMap φ f q := by
  have hX : ∀ x, HasAxesChart X.hom x := Over.w φ ▸ h.exists_etale
  have : IsProper X.hom := Over.w φ ▸ h.isProper
  obtain ⟨N, q, hq⟩ := exists_isPointSurface hX
  obtain ⟨F, hF, hφ⟩ := hq.exists_sphereMap hX φ
  have hφ' x : AnalyticPoints.map φ (q x) = lineSphere (F x) := toHom_injective (hφ x).symm
  obtain ⟨h1, h2, h3, h4⟩ := (isStableMap_iff hX hq hφ').1 h
  refine ⟨⟨N, F, h1, h2, hF, fun k => lineSphere.injective ?_, h3, h4⟩, q, hq, hφ'⟩
  rw [← hφ', ← hφ', hq.apply_eq_iff.2 (Or.inr ⟨k, rfl⟩)]

/-- Every stable map is that of the complex points of an algebraic one. -/
theorem exists_isStableMap (f : StableMap g 0 d) :
    ∃ (X : Over (Spec (CommRingCat.of ℂ))) (φ : X ⟶ projectiveLine ℂ)
      (q : f.curve.carrier → analyticPoints X), IsStableMap φ.left g d ∧ IsPointMap φ f q := by
  obtain ⟨X, q, _, hX, hq⟩ := exists_curve f.curve
  obtain ⟨φ, hφ⟩ := hq.exists_lineMap hX f.mdifferentiable f.toFun_node
  have hφ' x : AnalyticPoints.map φ (q x) = lineSphere (f.toFun x) := toHom_injective (hφ x).symm
  exact ⟨X, φ, q, (isStableMap_iff hX hq hφ').2
    ⟨f.connected, f.genus_eq, f.finite_ncard_ne, f.stable⟩, hq, hφ'⟩

/-- A morphism of schemes to the projective line as a morphism over `ℂ`. -/
def lineHom (φ : Over (projectiveLine ℂ).left) :
    Over.mk (φ.hom ≫ (projectiveLine ℂ).hom) ⟶ projectiveLine ℂ :=
  Over.homMk φ.hom

/-- **The stable maps of nodal Riemann surfaces are those of complex curves.** The isomorphism
classes of the stable maps of genus `g` and degree `d` without marked points from nodal Riemann
surfaces to the sphere are those of the morphisms from complex curves to the projective line: the
class of a morphism is that of its map of complex points. -/
theorem exists_moduliMap (g d : ℕ) :
    ∃ F : {φ : Over (projectiveLine ℂ).left // IsStableMap φ.hom g d} → Moduli g 0 d,
      Surjective F ∧ (∀ φ φ', F φ = F φ' ↔ Nonempty (φ.1 ≅ φ'.1)) ∧
      ∀ φ (f : StableMap g 0 d), F φ = f.toModuli ↔ ∃ q, IsPointMap (lineHom φ.1) f q := by
  choose f q hq using fun φ : {φ : Over (projectiveLine ℂ).left // IsStableMap φ.hom g d} =>
    exists_isPointMap (φ := lineHom φ.1) φ.2
  have hp (φ : {φ : Over (projectiveLine ℂ).left // IsStableMap φ.hom g d}) :
      IsProper (Over.mk (φ.1.hom ≫ (projectiveLine ℂ).hom)).hom := φ.2.isProper
  refine ⟨fun φ => (f φ).toModuli, Quotient.ind fun f₀ => ?_, fun φ φ' => ⟨fun h => ?_, ?_⟩,
    fun φ f' => ⟨fun h => ?_, fun ⟨q', hq'⟩ => ?_⟩⟩
  · obtain ⟨X, φ, q₀, hφ, hq₀⟩ := exists_isStableMap f₀
    exact ⟨⟨Over.mk φ.left, hφ⟩, (hq₀.toModuli_eq (hq _)
      (Over.isoMk (Iso.refl _)) (Over.OverMorphism.ext (Category.id_comp _))).symm⟩
  · obtain ⟨e, he⟩ := (hq φ).exists_iso φ.2.exists_etale φ'.2.exists_etale (hq φ') h
    exact ⟨Over.isoMk ((Over.forget (Spec (CommRingCat.of ℂ))).mapIso e)
      (congrArg CommaMorphism.left he)⟩
  · rintro ⟨e⟩
    exact (hq φ).toModuli_eq (hq φ') (Over.isoMk ((Over.forget _).mapIso e))
      (Over.OverMorphism.ext (Over.w e.hom))
  · obtain ⟨b, hb⟩ := toModuli_eq_iff.1 h.symm
    exact ⟨_, (hq φ).isPointSurface.comp_biholomorph b hb.1, fun x =>
      ((hq φ).map_apply _).trans (congrArg lineSphere (hb.2.2 x))⟩
  · exact (hq φ).toModuli_eq hq' (Iso.refl _) (Category.id_comp _)

end FixedMaps.StableMap

end GromovWitten
