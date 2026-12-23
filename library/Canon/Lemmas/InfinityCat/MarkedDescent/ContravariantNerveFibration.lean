import Canon.Lemmas.InfinityCat.MarkedDescent.ContravariantNerveInitial
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Contravariant relative nerves of diagrams of Kan complexes are right fibrations

A simplex outside a horn of index other than the first contains the first vertex, so such a horn
in the contravariant relative nerve fills as soon as it fills in the first value.

## Main results

* `InfinityCat.relativeContravariantNerve.hasLiftingProperty_horn_proj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.relativeContravariantNerve

/-- An operator outside a horn of index other than the first takes the first vertex to the
first. -/
theorem apply_zero_of_notMem_horn {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) {k : SimplexCategory}
    {θ : k ⟶ ⦋n⦌}
    (h : stdSimplex.objEquiv.symm θ ∉ (horn n i : (Δ[n] : SSet.{u}).Subcomplex).obj (op k)) :
    θ.toOrderHom 0 = 0 := by
  rw [mem_horn_iff, not_not] at h
  rcases (h ▸ Set.mem_univ (0 : Fin (n + 1)) :
      (0 : Fin (n + 1)) ∈ Set.range (stdSimplex.asOrderHom (stdSimplex.objEquiv.symm θ)) ∪ {i}) with
    ⟨x, hx⟩ | h
  · refine le_antisymm ?_ (Fin.zero_le _)
    exact (θ.toOrderHom.monotone (Fin.zero_le x)).trans hx.le
  · exact absurd h.symm hi

variable {I : Type u} [SmallCategory I] (P : Iᵒᵖ ⥤ SSet.{u})

/-- **The contravariant relative nerve of a diagram of Kan complexes is a right fibration.** -/
theorem hasLiftingProperty_horn_proj (hP : ∀ i, KanComplex (P.obj i)) (n : ℕ) (i : Fin (n + 2))
    (hi : 0 < i) : HasLiftingProperty Λ[n + 1, i].ι (proj P) := by
  constructor
  intro σ τ sq
  obtain ⟨L, hL, hLτ⟩ := exists_extension_of_first
    (fun h => apply_zero_of_notMem_horn hi.ne' h) σ τ sq.w fun β _ => by
      have := hP (op ((show ComposableArrows I (n + 1) from SSet.yonedaEquiv τ).obj 0))
      obtain ⟨x, hx⟩ := KanComplex.hornFilling β
      exact ⟨x, hx.symm⟩
  exact ⟨⟨⟨L, hL, hLτ⟩⟩⟩

end InfinityCat.relativeContravariantNerve
