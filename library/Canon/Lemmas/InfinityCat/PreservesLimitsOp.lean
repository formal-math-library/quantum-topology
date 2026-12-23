import Canon.InfinityCat.PreservesLimits
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.Quasicategory.LeftExactCone

/-!
# The opposite of a continuous functor

A limit cone is a colimit cocone of the opposites, so the opposite of a map that preserves small
limits preserves small colimits.

## Main results

* `InfinityCat.preservesSmallColimits_opFunctor_map`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- If a map preserves small limits, its opposite preserves small colimits. -/
theorem preservesSmallColimits_opFunctor_map {F : X ⟶ Y} (hF : PreservesSmallLimits.{w} F) :
    SSet.PreservesSmallColimits.{w} (opFunctor.map F) := by
  intro K' hK' p' c' hc'
  obtain ⟨K, hK, p, h, hp⟩ : ∃ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
      (h : K.op = K'), opFunctor.map p = eqToHom h ≫ p' :=
    ⟨K'.op, fun n => small_map opObjEquiv, LeftExactCone.unopMap p', LeftExactCone.op_op K',
      LeftExactCone.opFunctor_map_unopMap p'⟩
  subst h
  obtain rfl : opFunctor.map p = p' := by rw [hp, eqToHom_refl, Category.id_comp]
  exact LeftExactCone.mapsToColimit_opFunctor_map F K p (fun c hc => hF K hK p c hc) c' hc'

end InfinityCat
