/-
The internal Hom of a semisimple module category is exact.
-/
import Canon.Lemmas.CategoryTheory.DualityFunctor
import Canon.Lemmas.Links2.InternalHom.Transpose
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Opposites

/-!
# The internal Hom of a semisimple module category

Let a linear monoidal category `C` act bilinearly on a semisimple category `M`, with internal Homs.
Then the internal Hom is linear and exact in each variable.

* `Published2.InternalHom.isRightExactBilinear`: it is right exact and linear in each variable.
-/

namespace Published2.InternalHom

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalCategory.MonoidalLeftAction
  Opposite TensorCat

universe w v u

attribute [local instance] Linear.opLinear in
/-- The internal Hom of a semisimple locally finite category with a bilinear action of a locally
finite category is linear and right exact in each variable. -/
theorem isRightExactBilinear (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C] (M : Type u) [Category.{v} M]
    [Preadditive M] [Linear k M] [IsLocallyFinite k M] [IsSemisimple M] [MonoidalLeftAction C M]
    [ActionLinear k C M] [HasInternalHom C M] :
    IsRightExactBilinear k (internalHomBifunctor C M).flip := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have hA (n : M) : ((internalHomBifunctor C M).flip.obj n).Additive := ⟨fun {p q f g} => by
    apply hom_ext C
    refine (pre_ev C (f.unop + g.unop) n).trans ?_
    rw [ActionLinear.actionHomRight_add k, Preadditive.add_comp, ← pre_ev, ← pre_ev,
      ← Preadditive.add_comp, ← ActionLinear.add_actionHomLeft k]
    rfl⟩
  have hL (n : M) : ((internalHomBifunctor C M).flip.obj n).Linear k := ⟨fun {p q} f r => by
    apply hom_ext C
    refine (pre_ev C (r • f.unop) n).trans ?_
    rw [ActionLinear.actionHomRight_smul, Linear.smul_comp, ← pre_ev, ← Linear.smul_comp,
      ← ActionLinear.smul_actionHomLeft]
    rfl⟩
  have hA' (m : M) : (internalHomFunctor C m).Additive := ⟨fun {p q f g} => by
    apply hom_ext C
    rw [ActionLinear.add_actionHomLeft k, Preadditive.add_comp, map_ev, map_ev, map_ev,
      Preadditive.comp_add]⟩
  have hL' (m : M) : (internalHomFunctor C m).Linear k := ⟨fun {p q} f r => by
    apply hom_ext C
    rw [ActionLinear.smul_actionHomLeft, Linear.smul_comp, map_ev, map_ev, Linear.comp_smul]⟩
  refine ⟨fun n => ⟨hA n, hL n, ?_⟩, fun p => ⟨hA' p.unop, hL' p.unop, ?_⟩⟩
  · have := hA n
    have : (((internalHomBifunctor C M).flip.obj n).rightOp).Additive := inferInstance
    have := preservesFiniteLimits_of_isSemisimple k ((internalHomBifunctor C M).flip.obj n).rightOp
    exact preservesFiniteColimits_of_rightOp _
  · have := hA' p.unop
    exact preservesFiniteColimits_of_isSemisimple k (internalHomFunctor C p.unop)

end Published2.InternalHom
