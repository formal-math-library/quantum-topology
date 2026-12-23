/-
The first term of the Magnus expansion and the free Lie ring.
-/
import Canon.GroupTheory.MagnusHom
import Canon.Lemmas.GroupTheory.LieClassEquiv
import Canon.Lemmas.GroupTheory.LieClassUnique

/-!
# Magnus expansions on the lower central series

For an element of the term `k` of the lower central series of a free group the term of degree
`k + 1` of the Magnus expansion is the noncommutative polynomial of its class in the free Lie ring.

## Main results

* `FurtherTheorems.TreeLevel.component_magnusHom_eq`
-/

namespace FurtherTheorems.TreeLevel

/-- **The leading term of the Magnus expansion** is the Lie element of the class. -/
theorem component_magnusHom_eq {m : ℕ} {G : Type*} [Group G] {b : FreeGroupBasis (Fin m) G} {k : ℕ}
    {Φ : Additive (Group.lowerCentralPiece G k) ≃+ FreeLieAlgebra.gradedPart ℤ (Fin m) (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) {y : Additive (Group.lowerCentralPiece G k)} {f : G}
    (hf : y.toMul.1 = QuotientGroup.mk f) :
    GradedCompletion.component (FreeAlgebra.gradedPart ℤ (Fin m)) (k + 1)
        (FreeGroup.magnusHom m (b.repr f)) =
      FreeLieAlgebra.toFreeAlgebra ℤ (Fin m) (Φ y) := by
  obtain ⟨Φ', hΦ', hval⟩ := b.exists_isLieClassEquiv k
  obtain rfl := hΦ.eq hΦ'
  have hfk : f ∈ (⊤ : Subgroup G).lowerCentralSeries k :=
    (Group.mk_mem_lowerCentralPiece_iff k f).1 (hf ▸ y.toMul.2)
  have hy : y = Additive.ofMul (FreeGroupBasis.toPiece k ⟨f, hfk⟩) :=
    Additive.toMul.injective (Subtype.ext hf)
  rw [hy, hval]
  refine Eq.trans ?_ (FreeGroup.leadsIn_leadingLie (b.termRepr k ⟨f, hfk⟩)).2.2.symm
  rw [map_sub]
  exact (sub_eq_self.2 (by simp [GradedCompletion.component])).symm

end FurtherTheorems.TreeLevel
