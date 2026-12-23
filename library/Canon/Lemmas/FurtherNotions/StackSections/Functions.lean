import Canon.Lemmas.FurtherNotions.StackSections.Global
import Canon.Lemmas.StatementNotions.AmpleGenerator.SchemeModule

/-!
# Functions on a scheme and on a scheme over it

Let `U` be a scheme over `B`. The functions on `B` are identified with those on `U` exactly if every
function on `U` is the inverse image of exactly one function on `B`.

## Main results

* `FurtherNotions.StackSections.exists_identifiesQuasicoherent_iff`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace FurtherNotions.StackSections

open Scheme.Modules hiding pullback

variable {B U : Scheme.{u}} (g : U ⟶ B)

/-- The points of `U`, as points of `B` with a map to `U`. -/
abbrev toSource (z : Over U) : (Over.map g ⋙ 𝟭 (Over B)).obj z ⟶ Over.mk g := Over.homMk z.hom

theorem toSource_w {a b : Over U} (f : a ⟶ b) :
    (Over.map g ⋙ 𝟭 (Over B)).map f ≫ toSource g b = toSource g a :=
  Over.OverMorphism.ext (Over.w f)

theorem left_from : ((𝟭 (Over B)).map (Over.mkIdTerminal.from
    ((Over.map g).obj (Over.mk (𝟙 U))))).left = g :=
  (Category.comp_id _).symm.trans ((Over.w (Over.mkIdTerminal.from
    ((Over.map g).obj (Over.mk (𝟙 U))))).trans (Category.id_comp g))

theorem bijective_pullbackSec_congr {g g' : U ⟶ B} (h : g = g') (N : B.Modules) :
    Function.Bijective (pullbackSec g N ⊤) ↔ Function.Bijective (pullbackSec g' N ⊤) := by
  rw [h]

/-- Sections of a module on `B` are identified with those of its inverse image on `U` exactly if
taking inverse images is a bijection of sections. -/
theorem identifiesQuasicoherent_restrict_iff {L : StackModule (𝟭 (Over B))} {M : U.Modules}
    [M.IsQuasicoherent]
    {i : StackModule.ofQuasicoherent (toSource g) (toSource_w g) M ≅ L.pullback (Over.map g)} :
    L.IdentifiesQuasicoherent (Over.map g) (toSource g) (toSource_w g) M i ↔
      Function.Bijective (pullbackSec g (L.obj (Over.mk (𝟙 B))) ⊤) := by
  have h := identifiesQuasicoherent_iff_of_isTerminal (L := L) (i := i) Over.mkIdTerminal
    Over.mkIdTerminal (bijective_pullbackSec_id rfl M)
  exact h.trans (bijective_pullbackSec_congr (left_from g) (L.obj (Over.mk (𝟙 B))))

theorem bijective_pullbackSec_iff_of_iso {N N' : B.Modules} (e : N ≅ N') :
    Function.Bijective (pullbackSec g N ⊤) ↔ Function.Bijective (pullbackSec g N' ⊤) := by
  have h1 : Function.Bijective (e.hom.app ⊤) := ConcreteCategory.bijective_of_isIso _
  have h2 : Function.Bijective (((Scheme.Modules.pullback g).map e.hom).app ⊤) :=
    ConcreteCategory.bijective_of_isIso _
  refine (Function.Bijective.of_comp_iff' h2 (pullbackSec g N ⊤)).symm.trans ?_
  refine Iff.trans (iff_of_eq (congrArg _ (funext fun s => ?_)))
    (Function.Bijective.of_comp_iff (pullbackSec g N' ⊤) h1)
  exact pullback_map_pullbackSec g e.hom s

theorem bijective_pullbackSec_structureModule_iff :
    Function.Bijective (pullbackSec g (structureModule B) ⊤) ↔ Function.Bijective g.appTop := by
  have := isIso_unitPullback g
  have h2 : Function.Bijective ((unitPullback g).app (g ⁻¹ᵁ ⊤)) :=
    ConcreteCategory.bijective_of_isIso _
  refine (Function.Bijective.of_comp_iff' h2 (pullbackSec g (structureModule B) ⊤)).symm.trans ?_
  exact iff_of_eq (congrArg _ (funext fun s => unitPullback_pullbackSec g s))

/-- The functions on `B` are identified with those on `U` exactly if every function on `U` is the
inverse image of exactly one function on `B`. -/
theorem exists_identifiesQuasicoherent_iff :
    (∃ i, (StackModule.const (𝟭 (Over B)) (structureModule B)).IdentifiesQuasicoherent (Over.map g)
      (toSource g) (toSource_w g) (structureModule U) i) ↔ Function.Bijective g.appTop := by
  have key {i} := (identifiesQuasicoherent_restrict_iff g (i := i)
    (L := StackModule.const (𝟭 (Over B)) (structureModule B)) (M := structureModule U)).trans
    ((bijective_pullbackSec_iff_of_iso g ((pullbackId B).app (structureModule B))).trans
      (bijective_pullbackSec_structureModule_iff g))
  let e {V : Scheme.{u}} (h : U ⟶ V) := @asIso _ _ _ _ (unitPullback h) (isIso_unitPullback h)
  obtain ⟨i⟩ := (StatementNotions.nonempty_iso_iff_of_isTerminal
    (L := StackModule.ofQuasicoherent (toSource g) (toSource_w g) (structureModule U))
    (L' := (StackModule.const (𝟭 (Over B)) (structureModule B)).pullback (Over.map g))
    (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 U)))).2 ⟨e (𝟙 U) ≪≫ (e (𝟙 U ≫ g)).symm⟩
  exact ⟨fun ⟨_, h⟩ => key.1 h, fun h => ⟨i, key.2 h⟩⟩

end FurtherNotions.StackSections

end
