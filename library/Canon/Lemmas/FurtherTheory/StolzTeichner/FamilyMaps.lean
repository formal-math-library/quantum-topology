/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.StolzTeichner.ModuleSheaf

/-!
# Maps of families with the same parameters

The maps of families over the identity of a supermanifold `S` are the continuous maps of sheaves of
modules over the functions on `S`.

## Main definitions

* `FurtherTheory.ModuleSheaf.Hom.ofLinear`: the map of families with given linear maps on sections.
* `FurtherTheory.ModuleSheaf.Hom.linearMap`: the linear map on sections of a map of families.
* `FurtherTheory.ModuleSheaf.Hom.id`, `FurtherTheory.ModuleSheaf.Hom.comp`.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace FurtherTheory.ModuleSheaf.Hom

variable {S : CSManifold.{u}} {V V' V'' : ModuleSheaf S}

/-- The map of families with given linear maps on sections. -/
def ofLinear (l : ∀ U, V.sections U →ₗ[S.functions U] V'.sections U) (hc : ∀ U, Continuous (l U))
    (hn : ∀ {U U' : Opens S.space} (h : U ≤ U') x, l U (V.restrict h x) = V'.restrict h (l U' x))
    (hp : ∀ U x, l U (V.parity U x) = V'.parity U (l U x)) : Hom (.id S) V V' where
  app U := (l U).toAddMonoidHom
  continuous := hc
  natural := hn
  app_smul U := (l U).map_smul
  app_parity := hp

/-- The map on sections of a map of families, as a map of modules. -/
def linearMap (L : Hom (.id S) V V') (U : Opens S.space) :
    V.sections U →ₗ[S.functions U] V'.sections U where
  toFun := L.app U
  map_add' := map_add (L.app U)
  map_smul' := L.app_smul U

theorem app_restrict (L : Hom (.id S) V V') {U U' : Opens S.space} (h : U ≤ U')
    (x : V.sections U') : L.app U (V.restrict h x) = V'.restrict h (L.app U' x) :=
  L.natural h x

theorem app_add (L : Hom (.id S) V V') {U : Opens S.space} (x y : V.sections U) :
    L.app U (x + y) = L.app U x + L.app U y :=
  map_add (L.app U) x y

/-- Maps of families with the same values are equal. -/
theorem ext_app {L L' : Hom (.id S) V V'} (h : ∀ U (x : V.sections U), L.app U x = L'.app U x) :
    L = L' :=
  Hom.ext (funext fun U => AddMonoidHom.ext (h U))

/-- The identity map of a family. -/
protected def id (V : ModuleSheaf S) : Hom (.id S) V V :=
  ofLinear (fun _ => LinearMap.id) (fun _ => continuous_id) (fun _ _ => rfl) fun _ _ => rfl

/-- The composite of two maps of families. -/
def comp (g : Hom (.id S) V' V'') (f : Hom (.id S) V V') : Hom (.id S) V V'' where
  app U := (g.app U).comp (f.app U)
  continuous U := (g.continuous U).comp (f.continuous U)
  natural h x := (congrArg (g.app _) (f.natural h x)).trans (g.natural h _)
  app_smul U a x := (congrArg (g.app U) (f.app_smul U a x)).trans (g.app_smul U a _)
  app_parity U x := (congrArg (g.app U) (f.app_parity U x)).trans (g.app_parity U _)

end FurtherTheory.ModuleSheaf.Hom

end
