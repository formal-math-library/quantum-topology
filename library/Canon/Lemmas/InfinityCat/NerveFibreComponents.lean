import Canon.Lemmas.InfinityCat.NerveFiberPullback
import Canon.Lemmas.InfinityCat.NerveThinLoops

/-!
# Fibres of nerves over thin strict fibres

The fibre of the nerve of a functor over an object has a point as loops everywhere if the strict
fibre category has at most one map between objects, and two of its points are in one component
as soon as a map over the identity joins their objects.

## Main results

* `InfinityCat.isWeakEquivalence_toUnit_loops_fibre_nerveMap`
* `InfinityCat.π₀_mk_fibre_nerveMap_eq`
-/

universe u

open CategoryTheory Limits Simplicial Opposite CartesianMonoidalCategory HigherCat

noncomputable section

namespace InfinityCat

variable {X Y : Type u} [SmallCategory X] [SmallCategory Y] (R : X ⥤ Y) (y : Y)

/-- **A thin strict fibre has points as loops.** -/
theorem isWeakEquivalence_toUnit_loops_fibre_nerveMap
    (h : ∀ (x x' : X) (hx : R.obj x = y) (hx' : R.obj x' = y) (f g : x ⟶ x'),
      R.map f = eqToHom (hx.trans hx'.symm) → R.map g = eqToHom (hx.trans hx'.symm) → f = g)
    (z : Δ[0] ⟶ pullback (nerveMap R) (SSet.const (X := Δ[0]) (nerveEquiv.symm y))) :
    HigherCat.IsWeakEquivalence (toUnit (hoPullback z z)) := by
  have hval : ∀ {a b : R.Fiber y} (f : a ⟶ b), R.map f.1 = eqToHom (a.2.trans b.2.symm) :=
    fun {a b} f => by
      have := f.2
      exact (IsHomLift.fac' R (𝟙 y) f.1).trans (by simp)
  have : Quiver.IsThin (R.Fiber y) := fun a b =>
    ⟨fun f g => Functor.Fiber.hom_ext (h _ _ a.2 b.2 f.1 g.1 (hval f) (hval g))⟩
  exact isWeakEquivalence_toUnit_loops_of_isIso (inv (nerveFiberToPullback R y))
    isWeakEquivalence_toUnit_loops_nerve z

/-- **A map over the identity joins two points of the fibre.** -/
theorem π₀_mk_fibre_nerveMap_eq {x x' : X} (hx : R.obj x = y) (hx' : R.obj x' = y) (f : x ⟶ x')
    (hf : R.map f = eqToHom (hx.trans hx'.symm))
    {c c' : (pullback (nerveMap R) (SSet.const (X := Δ[0]) (nerveEquiv.symm y))) _⦋0⦌}
    (hc : (pullback.fst (nerveMap R) _).app _ c = nerveEquiv.symm x)
    (hc' : (pullback.fst (nerveMap R) _).app _ c' = nerveEquiv.symm x') :
    SSet.π₀.mk c = SSet.π₀.mk c' := by
  have hlift : R.IsHomLift (𝟙 y) f := IsHomLift.of_fac' _ _ _ hx hx' (by simp [hf])
  let f' : Functor.Fiber.mk hx ⟶ Functor.Fiber.mk hx' := ⟨f, hlift⟩
  have key : ∀ (z : X) (hz : R.obj z = y)
      (d : (pullback (nerveMap R) (SSet.const (X := Δ[0]) (nerveEquiv.symm y))) _⦋0⦌),
      (pullback.fst (nerveMap R) _).app _ d = nerveEquiv.symm z →
      (nerveFiberToPullback R y).app (op ⦋0⦌) (nerveEquiv.symm (Functor.Fiber.mk hz)) = d :=
    fun z hz d hd => by
      refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hd]
      exact congrArg SSet.yonedaEquiv.symm ((ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.lift_fst (f := nerveMap R) (g := SSet.const (X := Δ[0]) (nerveEquiv.symm y)) _ _ _)
        (op ⦋0⦌)) _).trans (ComposableArrows.ext₀ rfl))
  rw [← key x hx c hc, ← key x' hx' c' hc']
  exact SSet.π₀.sound ((nerve.edgeMk f').map (nerveFiberToPullback R y))

end InfinityCat

end
