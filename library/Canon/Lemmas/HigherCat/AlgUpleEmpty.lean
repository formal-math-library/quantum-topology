import Canon.HigherCat.AlgUple

/-!
# The uple space of composite algebras when there is no algebra

If the total space of `p` has no vertex, there is no algebra of any shape: the spaces of chains
of composite algebras are empty, and the constant uple space at the empty simplicial set is
the uple space of composite algebras.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

namespace HigherCat

variable {n : ℕ} {C : SSet.{u}}

/-- A vertex of the simplicial set of maps from a simplex to the simplicial set of maps from
the nerve of the opposite of `Δⁿ_{/I}` to `C` gives a vertex of `C`: the value, at the identity
of `I`, of the first map of the chain. -/
noncomputable def firstValue (I : Fin n → SimplexCategory) (m : SimplexCategory)
    (x : ((ihom (stdSimplex.{u}.obj m)).obj ((ihom (NDelta.over.{u} I)).obj C)) _⦋0⦌) :
    C _⦋0⦌ :=
  ((homVertexEquiv _ _).symm (((homVertexEquiv _ _).symm x).app _
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ m 0)))).app _
      (nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I)))))

/-- If `C` has no vertex, the space of chains of composite algebras of any shape is empty. -/
theorem algLevel_eq_bot_of_isEmpty (p : C ⟶ NDelta.{u} n) [IsEmpty (C _⦋0⦌)]
    (I : Fin n → SimplexCategory) (m : SimplexCategory) : algLevel p I m = ⊥ := by
  refine le_antisymm ?_ bot_le
  rintro Δ _ ⟨s, rfl⟩
  exact isEmptyElim (firstValue _ _ (((ihom _).map (compositeAlg p _).ι).app _
    (((core _ : SSet.{u}).map (SimplexCategory.const ⦋0⦌ Δ.unop 0).op s).1)))

/-- If `C` has no vertex, the constant uple space at the empty simplicial set is the uple
space of composite algebras of `p`: there is no algebra of any shape. -/
theorem isAlgUple_const_bot (p : C ⟶ NDelta.{u} n) [IsEmpty (C _⦋0⦌)] :
    IsAlgUple p (NUpleSimplicialSpace.const (n + 1) ((⊥ : C.Subcomplex) : SSet.{u})) := by
  have he : ∀ Δ : SimplexCategoryᵒᵖ, IsEmpty (((⊥ : C.Subcomplex) : SSet.{u}).obj Δ) :=
    fun Δ => ⟨fun x => x.2.elim⟩
  refine ⟨{ app := fun K => Subcomplex.isInitialBot.to _
            naturality := fun _ _ _ => Subcomplex.isInitialBot.hom_ext _ _ }, fun K => ⟨?_, ?_⟩⟩
  · rw [NatTrans.mono_iff_mono_app]
    intro Δ
    rw [mono_iff_injective]
    intro x
    exact (he Δ).elim x
  · rw [algLevel_eq_bot_of_isEmpty]
    refine le_antisymm ?_ bot_le
    rintro Δ _ ⟨x, rfl⟩
    exact (he Δ).elim x

end HigherCat
