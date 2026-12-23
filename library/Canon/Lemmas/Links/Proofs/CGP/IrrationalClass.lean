import Canon.Bridge.Proofs.CGP.State.Irrational
import Canon.Lemmas.SharedLemmasB.Proofs.DecoratedSurface

/-!
# Irrational classes of decorated surfaces

Decorated surfaces are defined twice in the library: `CGP.DecoratedSurface`, with a set of marked
points, and `Canon.DecoratedSurface`, with numbered marked points. They are the same up to the
numbering, by `CGP.DecoratedSurface.toOther` and `SharedLemmasB.DecoratedSurface.ofOther`. Both
translations respect the irrational classes.

## Main results

* `Published.Links.IrrationalClass.isIrrational_iff`: a surface with numbered marked points has an
  irrational class exactly when the same surface with a set of marked points has one.
* `Published.Links.IrrationalClass.isIrrational_toOther_iff`: the same in the other direction.
-/

open Set
open SharedLemmasB.DecoratedSurface (renumber order renumberCompl mapsTo_renumberCompl ofOther
  toOther_ofOther)

namespace Published.Links.IrrationalClass

/-- The values of a class of degree one on the non-zero homology classes do not change under a
homeomorphism. -/
theorem forall_value_map_iff {X Y A : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommGroup A] {B : Set X} {B' : Set Y} (f : C(X, Y)) (g : C(Y, X))
    (hgf : g.comp f = ContinuousMap.id X) (hfg : f.comp g = ContinuousMap.id Y)
    (hf : MapsTo f B B') (u : Canon.RelativeCohomologyOne Y A B') (p : A → Prop) :
    (∀ x : Canon.singularHomology 1 X, x ≠ 0 → p (Canon.RelativeCohomologyOne.toHomologyHom
        (Canon.RelativeCohomologyOne.map f hf u) x)) ↔
      ∀ y : Canon.singularHomology 1 Y, y ≠ 0 →
        p (Canon.RelativeCohomologyOne.toHomologyHom u y) := by
  have hb : Function.Bijective (Canon.singularHomologyMap 1 f) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨Canon.singularHomologyMap 1 g, fun x => ?_, fun x => ?_⟩
    · rw [← Canon.singularHomologyMap_comp, hgf, Canon.singularHomologyMap_id]
    · rw [← Canon.singularHomologyMap_comp, hfg, Canon.singularHomologyMap_id]
  refine ⟨fun h y hy => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, rfl⟩ := hb.2 y
    rw [← Canon.RelativeCohomologyOne.toHomologyHom_map f hf]
    exact h x fun h0 => hy (by rw [h0, map_zero])
  · rw [Canon.RelativeCohomologyOne.toHomologyHom_map]
    exact h _ fun h0 => hx (hb.1 (h0.trans (map_zero _).symm))

variable {r : ℕ} [r.AtLeastTwo]

/-- The class of a decorated surface stays irrational when the marked points are put in another
order. -/
theorem isIrrational_renumber_iff (T : Canon.DecoratedSurface r) {k : ℕ}
    (σ : Fin k ≃ Fin T.numPoints) : (renumber T σ).IsIrrational ↔ T.IsIrrational :=
  forall_value_map_iff (renumberCompl T σ)
    ⟨fun v => ⟨v.1, fun ⟨i, hi⟩ => v.2 ⟨σ i, hi⟩⟩, continuous_subtype_val.subtype_mk _⟩ rfl rfl
    (mapsTo_renumberCompl T σ) T.omega fun a => ∀ t : ℚ, a ≠ QuotientAddGroup.mk (t : ℂ)

/-- **The two notions of irrational class agree.** A decorated surface `T` with numbered marked
points has an irrational class in the sense of `Canon.DecoratedSurface.IsIrrational` exactly when
the same surface with its marked points as a set has one in the sense of
`CGP.DecoratedSurface.IsIrrational`. -/
theorem isIrrational_iff (T : Canon.DecoratedSurface r) :
    T.IsIrrational ↔ (ofOther T).IsIrrational := by
  rw [← CGP.DecoratedSurface.isIrrational_toOther_iff, toOther_ofOther, isIrrational_renumber_iff]

/-- A decorated surface `S` with a set of marked points has an irrational class in the sense of
`CGP.DecoratedSurface.IsIrrational` exactly when the same surface with numbered marked points has
one in the sense of `Canon.DecoratedSurface.IsIrrational`. -/
theorem isIrrational_toOther_iff (S : CGP.DecoratedSurface r) :
    S.toOther.IsIrrational ↔ S.IsIrrational :=
  S.isIrrational_toOther_iff

end Published.Links.IrrationalClass
