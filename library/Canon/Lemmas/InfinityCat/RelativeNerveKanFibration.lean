import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibration
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Relative nerves of diagrams of Kan complexes are left fibrations

A simplex outside a horn of index other than the last contains the last vertex, so such a horn in
the relative nerve fills as soon as it fills in the last value.

## Main results

* `InfinityCat.Monadicity.leftFibrations_proj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] (F : I ⥤ SSet.{u})

/-- **The relative nerve of a diagram of Kan complexes is a left fibration.** -/
theorem leftFibrations_proj (hF : ∀ i, KanComplex (F.obj i)) :
    SSet.leftFibrations (Export.relativeNerve.proj F) := by
  rintro _ _ _ ⟨i, hn⟩
  constructor
  intro σ τ sq
  obtain ⟨l, hl⟩ := @KanComplex.hornFilling _ (hF (lastObj τ (topSimplex _))) _ i
    (pushLast τ _ σ sq.w)
  obtain ⟨L, hL, hLA, -⟩ :=
    exists_extension_of_last τ (last_mem_of_notMem_horn hn.ne) σ sq.w l hl.symm
  exact ⟨⟨⟨L, hLA, hL.trans (Category.id_comp _)⟩⟩⟩

end

end InfinityCat.Monadicity
