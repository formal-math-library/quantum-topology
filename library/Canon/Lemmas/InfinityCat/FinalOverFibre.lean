import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Final vertices of coCartesian fibrations

A vertex of a coCartesian fibration over a quasicategory that is final in its fibre is final over
the base: a boundary that ends at it is moved along coCartesian edges into that fibre, filled
there and moved back (Lurie, *Higher topos theory*, Proposition 4.3.1.10).  In a monoidal or
symmetric monoidal infinity-category this applies to the vertices over the object without cells,
whose fibre is contractible.

## Main results

* `InfinityCat.IsCoCartesianFibration.isFinalOver_of_isStronglyFinal_fibre`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- A vertex that is final in its fibre of a coCartesian fibration is final over the base. -/
theorem IsCoCartesianFibration.isFinalOver_of_isStronglyFinal_fibre [Quasicategory S]
    (hp : IsCoCartesianFibration p) {s : S _⦋0⦌} {z : (fibre p s : SSet.{u}) _⦋0⦌}
    (hz : IsStronglyFinal z) : IsFinalOver p z.1 := by
  have hq : InnerFibration p := hp.1
  refine isFinalOver_of_isFibrewiseFinalOver (Y := S) (qY := 𝟙 S) (𝒴 := fun _ => True)
    (by simpa using hp.hasForwardTransport)
    (fun A K i _ a H g hH hg _ _ => ⟨H, Category.comp_id H, by simpa using hg.symm,
      by simpa using hH, fun _ => trivial⟩)
    (fun x => isCoCartesianEdge_σ hq x) (fun _ _ => trivial) ?_
  intro n σ τ hστ hlast hτ
  have hs : p.app _ z.1 = s :=
    (congrArg (fun φ => φ.app _ z) (fibre_ι_comp p s)).trans (SSet.const_app_vertex s _)
  have hτ' : τ = SSet.const s := by
    simpa [hs] using hτ
  have hσ : σ ≫ p = SSet.const s := by rw [hστ, hτ', comp_const]
  let σ' : (∂Δ[n + 1] : SSet.{u}) ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift σ (range_le_fibre _ _ _ hσ)
  obtain ⟨l, hl⟩ := hz n σ' (Subtype.ext hlast)
  refine ⟨l ≫ (fibre p s).ι, by rw [← Category.assoc, hl]; exact Subcomplex.lift_ι _ _, ?_⟩
  rw [Category.assoc, fibre_ι_comp, comp_const, hτ']

end InfinityCat
