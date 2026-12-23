import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# Pointwise relatively initial maps

If all the values of a map `K ⟶ Z` are initial over `π : Z ⟶ S`, then the map is initial over
the composition with `π` on simplicial sets of maps from `K`. Applied to universal arrows of a
relative adjunction, this lets the adjunction pass to categories of sections: the left adjoint
of a functor to a limit of categories is computed before the colimit is taken.

## Main results

* `InfinityCat.isInitialOver_ihom_map`: the statement above.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z S K : SSet.{u}}

/-- A map whose values are initial over the base is initial over the base in the simplicial set
of maps. -/
theorem isInitialOver_ihom_map {π : Z ⟶ S} (x : ((ihom K).obj Z) _⦋0⦌)
    (hx : ∀ k : K _⦋0⦌, IsInitialOver π (((homVertexEquiv K Z).symm x).app _ k)) :
    IsInitialOver ((ihom K).map π) x := by
  intro n σ τ hστ hσ
  let A : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : Subcomplex.{u} _).preimage (snd K Δ[n + 1])
  let e : (A : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (A.ι ≫ fst _ _) (Subcomplex.lift (A.ι ≫ snd _ _) (by
      rintro d _ ⟨q, rfl⟩
      exact q.2))
  have he : e ≫ K ◁ ∂Δ[n + 1].ι = A.ι := rfl
  let G : K ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ Z := MonoidalClosed.uncurry σ
  have hA : ∀ b : (K ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b => by
    change b.2 ∈ (∂Δ[n + 1] : Subcomplex.{u} _).obj (op ⦋0⦌)
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    exact Set.mem_univ _
  obtain ⟨F, hF, hFπ⟩ := IsInitialOver.exists_extension (π := π) A hA (e ≫ G)
    (MonoidalClosed.uncurry τ)
    (by
      rw [Category.assoc, ← MonoidalClosed.uncurry_natural_right, hστ,
        MonoidalClosed.uncurry_natural_left, ← Category.assoc, he])
    fun m b hb hbA => by
      -- the first vertex of a simplex outside the boundary projects to the vertex `0`
      have h₀ : ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).2 =
          (boundaryVertex.{u} n 0).1 := by
        have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
          by_contra h
          exact hbA h
        obtain ⟨l, hl⟩ := hs 0
        refine stdSimplex.ext _ _ fun i => ?_
        refine le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le l)).trans hl.le
      convert hx ((K ⊗ Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b).1
        using 1
      rw [← hσ, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      exact congrArg (G.app _) (Prod.ext rfl (Subtype.ext h₀))
  refine ⟨MonoidalClosed.curry F, MonoidalClosed.uncurry_injective ?_,
    MonoidalClosed.uncurry_injective ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨k, z⟩
    exact congrArg (fun φ : (A : SSet.{u}) ⟶ Z => φ.app d ⟨(k, z.1), z.2⟩) hF
  · rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, hFπ]

end InfinityCat
