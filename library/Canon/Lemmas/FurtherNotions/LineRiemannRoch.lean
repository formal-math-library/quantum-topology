import Canon.ClassicalLanglands.Picard.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass

/-!
# The Euler characteristic of a line bundle on a curve

The first exterior power of a module is the module, so the theorem of Riemann and Roch for vector
bundles on a curve computes the Euler characteristic of a line bundle from the degree of any of its
rational sections.

## Main results

* `FurtherNotions.nonempty_det_one_iso`
* `FurtherNotions.finrank_sub_finrank_eq_sectionDegree_add`
-/

universe w w' u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands ClassicalLanglands.CurveBridge
open AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions

section Exterior

variable {X : Scheme.{u}}

local instance sectionsCommRing (U : (TopologicalSpace.Opens X)ᵒᵖ) :
    CommRing (X.ringCatSheaf.obj.obj U) :=
  inferInstanceAs (CommRing Γ(X, U.unop))

/-- The first exterior power of a module is the module. -/
theorem nonempty_det_one_iso (M : X.Modules) : Nonempty (det M 1 ≅ M) := by
  let e : _root_.PresheafOfModules.exteriorPower (R := X.presheaf) M.val 1 ≅ M.val :=
    _root_.PresheafOfModules.isoMk (fun U ↦ ModuleCat.exteriorPower.iso₁ (M.val.obj U))
      fun U V i ↦ ModuleCat.exteriorPower.hom_ext (M := M.val.obj U) <|
        ModuleCat.AlternatingMap.ext fun m ↦ by
          refine (congrArg (ModuleCat.exteriorPower.iso₁ (M.val.obj V)).hom
            (_root_.PresheafOfModules.exteriorPower_map_ιMulti (R := X.presheaf) M.val 1 i m)).trans
              ?_
          refine (ModuleCat.exteriorPower.iso₁_hom_apply _).trans ?_
          exact (congrArg (M.val.map i) (ModuleCat.exteriorPower.iso₁_hom_apply m)).symm
  exact ⟨(_root_.PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).mapIso e ≪≫
    (asIso (_root_.PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app M⟩

end Exterior

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
  [AlgebraicGeometry.IsIntegral X] [IsSmoothProjectiveCurve f] [IsLocallyNoetherian X]

/-- **Riemann–Roch** for a line bundle `L` on a curve of genus `g`: `dim H⁰(L) - dim H¹(L)` is
`d + 1 - g`, with `d` the degree of any non-zero rational section. -/
theorem finrank_sub_finrank_eq_sectionDegree_add [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] {L : X.Modules}
    (hL : HasLineFrames L) {U : X.Opens} {s : Γ(L, U)} (hs : s ≠ 0) :
    (Module.finrank k (cohomologyModule f L 0) : ℤ) - Module.finrank k (cohomologyModule f L 1) =
      L.sectionDegree f s + 1 - Module.finrank k (cohomologyModule f (structureModule X) 1) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  obtain ⟨e⟩ := nonempty_det_one_iso L
  have hs' : e.inv.app U s ≠ 0 := fun h ↦ hs <| by
    have := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.app U) e.inv_hom_id) s
    exact this.symm.trans ((congrArg (e.hom.app U) h).trans (map_zero (e.hom.app U).hom))
  have hd : (det L 1).sectionDegree f (e.inv.app U s) = L.sectionDegree f s :=
    finsum_congr fun x ↦ congrArg (· * _) (orderAt_map_iso e.symm s x)
  have h := (chi_eq_sectionDegree_add f hL.isLocallyFreeOfRank _ hs').2.2
  rw [hd] at h
  push_cast at h
  linarith

end FurtherNotions
