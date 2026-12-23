import Canon.Lemmas.InfinityCat.CommaFinal

/-!
# Objects over a given one by the fat slice

The objects of `C` with an edge from their image under `F : C ⟶ D` to `d` can be taken as those of
the pullback of the fat slice of `D` over `d` along `F`.  Terminal objects of the two simplicial
sets correspond, with the same object of `C` and the same edge to `d`.

## Main results

* `FurtherTheory.IntegralTransform.exists_overObjects_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

namespace FurtherTheory.IntegralTransform

/-- The counit edge of an object over `d`. -/
noncomputable abbrev counitEdge {C D : SSet.{u}} {F : C ⟶ D} {d : D _⦋0⦌}
    (v : (overObjects F d) _⦋0⦌) : Δ[1] ⟶ D :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫
    overObjects.homotopy (SSet.yonedaEquiv.symm v)

/-- The two presentations of the objects over `d`, by the fat slice and by `overObjects`. -/
theorem exists_overObjects_iff {C D : SSet.{u}} {F : C ⟶ D} {t : Δ[0] ⟶ D} {d : D _⦋0⦌}
    (ht : t = SSet.yonedaEquiv.symm d) (P : C _⦋0⦌ → (Δ[1] ⟶ D) → Prop) :
    (∃ z : (pullback (altSliceOver.forget t) F : SSet.{u}) _⦋0⦌, SSet.IsHomTerminal _ z ∧
        P ((pullback.snd (altSliceOver.forget t) F).app _ z)
          (lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
              ((pullback.fst (altSliceOver.forget t) F).app _ z).1.1)) ↔
      ∃ v : (overObjects F d) _⦋0⦌, SSet.IsHomTerminal _ v ∧
        P ((overObjects.base F d).app _ v) (counitEdge v) := by
  subst ht
  let e := pullbackSymmetry (altSliceOver.forget (SSet.yonedaEquiv.symm d)) F
  have hc : ∀ x, counitEdge (e.hom.app _ x) =
      lift (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0))) (𝟙 _) ≫
          ((pullback.fst (altSliceOver.forget _) F).app (op ⦋0⦌) x).1.1 := by
    intro x
    have hsnd : (pullback.snd F (altSliceOver.forget (SSet.yonedaEquiv.symm d))).app _
        (e.hom.app _ x) = (pullback.fst (altSliceOver.forget _) F).app (op ⦋0⦌) x := by
      rw [← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_snd]
    rw [counitEdge, overObjects.homotopy, SSet.yonedaEquiv_symm_comp,
      altSliceOver.yonedaEquiv_symm_whiskerRight_cocone, hsnd, lift_whiskerRight_assoc, comp_lift,
      Category.comp_id]
  have hb : ∀ x, (overObjects.base F d).app _ (e.hom.app _ x) =
      (pullback.snd (altSliceOver.forget _) F).app (op ⦋0⦌) x := fun x => by
    rw [overObjects.base, ← NatTrans.comp_app_apply, pullbackSymmetry_hom_comp_fst]
  constructor
  · rintro ⟨z, hz, hP⟩
    exact ⟨e.hom.app _ z, (isHomTerminal_iff_of_iso e z).2 hz, by rw [hb, hc]; exact hP⟩
  · rintro ⟨v, hv, hP⟩
    obtain ⟨z, rfl⟩ : ∃ z, e.hom.app _ z = v := ⟨e.inv.app _ v, by simp⟩
    exact ⟨z, (isHomTerminal_iff_of_iso e z).1 hv, by rw [← hb, ← hc]; exact hP⟩

end FurtherTheory.IntegralTransform
