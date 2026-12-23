/-
Classes of positive degree on a compact orbifold are nilpotent.
-/
import Canon.Lemmas.FurtherNotions.ChernClass.CoverProduct
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Quotient.Transfer

/-!
# Nilpotent classes

The charts of an orbifold have contractible images, on which the classes of positive degree vanish.
Finitely many of them cover a compact orbifold, so the classes of positive degree are nilpotent.

## Main results

* `GromovWitten.isNilpotent_of_orbifoldChart`.
-/

open Set AlgebraicTopology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten

/-- **Classes of degree at least two on a compact orbifold** are nilpotent. -/
theorem isNilpotent_of_orbifoldChart {B : Type} [TopologicalSpace B] [CompactSpace B] {D : ℕ}
    {chart : B → OrbifoldChart D B} (h0 : ∀ b, (chart b).toFun 0 = b) {n : ℕ}
    (a : singularCohomologyB ℂ B ℂ (n + 2)) : IsNilpotent (ComplexCohomology.of (n + 2) a) := by
  let U (b : B) : Set B := (chart b).map '' univ
  have hU (b : B) : IsOpen (U b) := (chart b).isOpenMap_map _ isOpen_univ
  have hc (b : B) : ContractibleSpace (U b) := (chart b).contractibleSpace_image
    ⟨isOpen_univ, by rw [image_univ, Subtype.range_coe]; exact (chart b).convex_source,
      fun _ _ _ _ _ _ => mem_univ _⟩ ⟨⟨0, (chart b).zero_mem⟩, mem_univ _⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU fun b _ =>
    mem_iUnion.2 ⟨b, ⟨0, (chart b).zero_mem⟩, mem_univ _, h0 b⟩
  refine ⟨t.card, FurtherNotions.ChernClass.pow_eq_zero_of_iUnion_eq_univ
    (S := fun i => U (t.equivFin.symm i)) (fun i => hU _) (eq_univ_of_forall fun b => ?_)
    fun i => ?_⟩
  · obtain ⟨b', hb', h⟩ := mem_iUnion₂.1 (ht (mem_univ b))
    exact mem_iUnion.2 ⟨t.equivFin ⟨b', hb'⟩, by rwa [Equiv.symm_apply_apply]⟩
  · have := hc (t.equivFin.symm i)
    have := subsingleton_singularCohomology_of_contractibleSpace ℂ (A := ℂ)
      (U (t.equivFin.symm i)) (Nat.succ_ne_zero n)
    have := subsingleton_singularCohomology_of_contractibleSpace ℂ (A := ℂ)
      (U (t.equivFin.symm i)) (Nat.succ_ne_zero (n + 1))
    exact (relativeCohomology.forget_bijective_of_subsingleton ℂ ℂ (n := n + 1)).2 a

end GromovWitten
