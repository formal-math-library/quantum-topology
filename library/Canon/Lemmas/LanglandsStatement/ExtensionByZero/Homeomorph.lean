import Canon.LanglandsStatement.ExtensionByZero
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extension by zero under homeomorphisms

Pushing sheaves of modules forward along a homeomorphism `g` carries the sections supported in
`g⁻¹ U` to those supported in `U`, and so the extension by zero from `g⁻¹ Z` to that from `Z`.

## Main definitions

* `LanglandsStatement.pushforwardSupportedIso`: for the sections supported in an open.
* `LanglandsStatement.pushforwardExtendByZeroIso`: for the extension by zero.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite SheafOfModules

noncomputable section

namespace LanglandsStatement

variable {X Y : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {S : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} {g : X ⟶ Y} (hg : IsHomeomorph g)
  (φ : S ⟶ ((Opens.map g).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
  (M : SheafOfModules.{u} R)

include hg in
/-- A section over the preimage of `W` is supported in the preimage of `U` exactly when, as a
section of the direct image over `W`, it is supported in `U`. -/
theorem mem_supportedInSubmodule_pushforward_iff {U' : Opens X} {U : Opens Y}
    (hU : ∀ x, x ∈ U' ↔ g x ∈ U) {W : Opens Y} (s : M.val.obj (op ((Opens.map g).obj W))) :
    s ∈ (supportedInSubmodule M U').obj (op ((Opens.map g).obj W)) ↔
      (show ((pushforward φ).obj M).val.obj (op W) from s) ∈
        (supportedInSubmodule ((pushforward φ).obj M) U).obj (op W) := by
  constructor
  · intro h y hy hyU
    obtain ⟨x, rfl⟩ := hg.bijective.surjective y
    obtain ⟨V, hV, hxV, hsV⟩ := h x hy fun hx => hyU ((hU x).1 hx)
    let V' : Opens Y := ⟨g '' V, hg.isOpenMap _ V.isOpen⟩
    have hV' : (Opens.map g).obj V' ≤ V :=
      (Set.preimage_image_eq (V : Set X) hg.bijective.injective).le
    refine ⟨V', Set.image_subset_iff.2 hV, ⟨x, hxV, rfl⟩, ?_⟩
    refine ((restrictSection_restrictSection M hV' hV s).symm).trans ?_
    exact (congrArg (restrictSection M hV') hsV).trans (map_zero _)
  · intro h x hx hxU
    obtain ⟨V, hV, hxV, hsV⟩ := h (g x) hx fun hx' => hxU ((hU x).2 hx')
    exact ⟨(Opens.map g).obj V, fun _ hy => hV hy, hxV, hsV⟩

/-- The direct image of the sections supported in the preimage of an open. -/
def pushforwardSupportedIso {U' : Opens X} {U : Opens Y} (hU : ∀ x, x ∈ U' ↔ g x ∈ U) :
    (pushforward φ).obj (sectionsSupportedIn M U') ≅
      sectionsSupportedIn ((pushforward φ).obj M) U where
  hom := ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨s.1, (mem_supportedInSubmodule_pushforward_iff hg φ M hU s.1).1 s.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl } }
    fun _ _ _ => rfl⟩
  inv := ⟨PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom
        { toFun := fun s => ⟨s.1, (mem_supportedInSubmodule_pushforward_iff hg φ M hU s.1).2 s.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl } }
    fun _ _ _ => rfl⟩

variable {Z' : Set X} {Z : Set Y} (hZ' : IsLocallyClosed Z') (hZ : IsLocallyClosed Z)
  [(pushforward.{u} φ).PreservesZeroMorphisms]
  [PreservesColimitsOfShape WalkingParallelPair (pushforward.{u} φ)]

/-- The direct image of the extension by zero from the preimage of a locally closed subset is the
extension by zero of the direct image. -/
def pushforwardExtendByZeroIso (h : Z' = g ⁻¹' Z) :
    (pushforward φ).obj ((extendByZero hZ').obj M) ≅
      (extendByZero hZ).obj ((pushforward φ).obj M) :=
  haveI : PreservesColimit (parallelPair (sectionsSupportedInOfLE M (exteriorOpens_le hZ')) 0)
      (pushforward φ) := PreservesColimitsOfShape.preservesColimit
  PreservesCokernel.iso (pushforward φ) _ ≪≫ cokernel.mapIso _ _
    (pushforwardSupportedIso hg φ M (U' := exteriorOpens Z') (U := exteriorOpens Z) fun x => by
      change x ∉ closure Z' ↔ g x ∉ closure Z
      rw [h, ← hg.isOpenMap.preimage_closure_eq_closure_preimage hg.continuous, Set.mem_preimage])
    (pushforwardSupportedIso hg φ M (U' := coborderOpens hZ') (U := coborderOpens hZ) fun x => by
      change x ∈ coborder Z' ↔ g x ∈ coborder Z
      rw [h, coborder_preimage hg.isOpenMap hg.continuous, Set.mem_preimage]) (by
      ext W s
      rfl)

end LanglandsStatement
