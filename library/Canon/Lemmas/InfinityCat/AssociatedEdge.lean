import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique

/-!
# Associated functors along coCartesian edges

The functor of fibres associated to an edge of the base carries the source of a coCartesian edge
over it to the target, up to equivalence.

## Main results

* `InfinityCat.vertexIso_app_of_isCoCartesianEdge`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

universe u

namespace InfinityCat

variable {Z S : SSet.{u}}

/-- An associated functor carries the source of a coCartesian edge over its edge to an object
isomorphic to the target. -/
theorem vertexIso_app_of_isCoCartesianEdge {q : Z ⟶ S} (hq : IsCoCartesianFibration q)
    {s t : S _⦋0⦌} {f : Edge s t} {F : (fibre q s : SSet.{u}) ⟶ fibre q t}
    (hF : IsAssociatedFunctor q f F) {x : (fibre q s : SSet.{u}) _⦋0⦌}
    {y : (fibre q t : SSet.{u}) _⦋0⦌} {e : Z _⦋1⦌} (he : IsCoCartesianEdge q e)
    (h₀ : Z.δ 1 e = x.1) (h₁ : Z.δ 0 e = y.1) (hqe : q.app _ e = f.edge) :
    (fibre q t : SSet.{u}).VertexIso (F.app _ x) y := by
  obtain ⟨h, ⟨hhq, hhc⟩, hh₀, hh₁⟩ := hF
  have := hq.1
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  let cx : (Δ[0] : SSet.{u}) ⟶ (fibre q s : SSet.{u}) := SSet.const x
  have heq : AreNaturallyEquivalent (cx ≫ F) (SSet.const y) := by
    refine Straightening.areNaturallyEquivalent_of_transformations hq f.tgt_eq
      (G := cx ▷ Δ[1] ≫ h) (G' := snd _ _ ≫ SSet.yonedaEquiv.symm e)
      ⟨by rw [Category.assoc, hhq, whiskerRight_snd_assoc], fun k ↦ ?_⟩
      ⟨by rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hqe], fun k ↦ ?_⟩ ?_ ?_ ?_
    · rw [lift_whiskerRight_assoc, const_comp]
      exact hhc _
    · rw [lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply]
      exact he
    · rw [ι₀_comp_assoc, hh₀, const_comp, ← Category.assoc ι₀, ι₀_snd, const_comp,
        yonedaEquiv_symm_app_zero, h₀]
      rfl
    · rw [ι₁_comp_assoc, hh₁, Category.assoc]
    · rw [← Category.assoc, ι₁_snd, const_comp, const_comp, yonedaEquiv_symm_app_one, h₁]
      rfl
  have h' := vertexIso_app_of_areNaturallyEquivalent heq (stdSimplex.obj₀Equiv.symm 0)
  rw [NatTrans.comp_app_apply, const_app_zero, const_app_zero] at h'
  exact h'

end InfinityCat
