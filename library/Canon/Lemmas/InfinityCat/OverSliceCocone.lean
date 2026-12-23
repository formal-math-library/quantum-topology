import Canon.InfinityCat.OverSlice
import Canon.Lemmas.InfinityCat.Cylinder

/-!
# The tautological cocone of a fat slice

A simplex of the fat slice `W // t` over a diagram `t : Y ⟶ W` is a map out of
`(Δ[n] ⊗ Y) ⊗ Δ[1]`.  Evaluating these maps at the identity simplex of `Δ[n]` gives one map
`(W // t ⊗ Y) ⊗ Δ[1] ⟶ W`, which restricts over the vertex `0` of `Δ[1]` to the projection of
the slice and over the vertex `1` to `t`.  For the slice over a vertex `x` this is the
tautological cocone: the map `W // x ⊗ Δ[1] ⟶ W` from the projection of the slice to the
constant map at `x`, whose edge at an object of the slice is the edge to `x` that the object
is.

## Main definitions

* `InfinityCat.altSliceOver.eval t`: the tautological map `(W // t ⊗ Y) ⊗ Δ[1] ⟶ W`.
* `InfinityCat.altSliceOver.cocone x`: the tautological cocone `W // x ⊗ Δ[1] ⟶ W` of the
  slice over a vertex `x`.

## Main results

* `InfinityCat.altSliceOver.ι₀_cocone`, `InfinityCat.altSliceOver.ι₁_cocone`: the cocone starts
  at the projection of the slice and ends at the constant map at `x`.
* `InfinityCat.altSliceOver.yonedaEquiv_symm_whiskerRight_cocone`: its leg at an object of the
  slice is the edge that the object is.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

namespace altSliceOver

variable {Y W : SSet.{u}}

/-- The tautological map `(W // t ⊗ Y) ⊗ Δ[1] ⟶ W` of the fat slice over a diagram
`t : Y ⟶ W`: it sends a simplex `(G, v)` of the slice, a simplex `y` of `Y` and a simplex `e`
of `Δ[1]`, all of dimension `n`, to the value of `G : (Δ[n] ⊗ Y) ⊗ Δ[1] ⟶ W` at the identity
simplex of `Δ[n]`, `y` and `e`. -/
noncomputable def eval (t : Y ⟶ W) : (altSliceOver t ⊗ Y) ⊗ Δ[1] ⟶ W where
  app d := ↾fun s ↦ s.1.1.1.1.app d
    (((stdSimplex.objEquiv.symm (𝟙 d.unop), s.1.2), s.2) :
      ((stdSimplex.obj d.unop ⊗ Y) ⊗ Δ[1]).obj d)
  naturality d d' φ := by
    refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
    obtain ⟨⟨⟨⟨G, v⟩, hG⟩, y⟩, e⟩ := s
    exact ConcreteCategory.congr_hom (G.naturality φ)
      (((stdSimplex.objEquiv.symm (𝟙 d.unop), y), e) :
        ((stdSimplex.obj d.unop ⊗ Y) ⊗ Δ[1]).obj d)

/-- Over the vertex `0` of `Δ[1]` the tautological map is the projection of the slice. -/
theorem ι₀_eval (t : Y ⟶ W) : ι₀ ≫ eval t = fst _ Y ≫ forget t := by
  ext d s
  obtain ⟨⟨⟨G, v⟩, h₀, h₁⟩, y⟩ := s
  have h := ConcreteCategory.congr_hom (congrArg (fun φ => φ.app d) h₀)
    ((stdSimplex.objEquiv.symm (𝟙 d.unop), y) : (stdSimplex.obj d.unop ⊗ Y).obj d)
  exact h

/-- Over the vertex `1` of `Δ[1]` the tautological map is the diagram `t`. -/
theorem ι₁_eval (t : Y ⟶ W) : ι₁ ≫ eval t = snd _ Y ≫ t := by
  ext d s
  obtain ⟨⟨⟨G, v⟩, h₀, h₁⟩, y⟩ := s
  have h := ConcreteCategory.congr_hom (congrArg (fun φ => φ.app d) h₁)
    ((stdSimplex.objEquiv.symm (𝟙 d.unop), y) : (stdSimplex.obj d.unop ⊗ Y).obj d)
  exact h

/-- The tautological cocone of the fat slice over a vertex `x` of `W`: the map
`W // x ⊗ Δ[1] ⟶ W` from the projection of the slice to the constant map at `x` whose edge
at an object of the slice, an edge of `W` ending at `x`, is that edge. -/
noncomputable def cocone (x : W _⦋0⦌) : altSliceOver (yonedaEquiv.symm x) ⊗ Δ[1] ⟶ W :=
  (lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1]) ≫ eval (yonedaEquiv.symm x)

/-- The tautological cocone starts at the projection of the slice. -/
theorem ι₀_cocone (x : W _⦋0⦌) : ι₀ ≫ cocone x = forget (yonedaEquiv.symm x) := by
  unfold cocone
  rw [ι₀_comp_assoc, ι₀_eval, lift_fst_assoc, Category.id_comp]

/-- The tautological cocone ends at the constant map at `x`. -/
theorem ι₁_cocone (x : W _⦋0⦌) : ι₁ ≫ cocone x = const x := by
  unfold cocone
  rw [ι₁_comp_assoc, ι₁_eval, lift_snd_assoc, const_comp]
  congr 1
  have hc : (SSet.yonedaEquiv.symm x : Δ[0] ⟶ W) = const x :=
    ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const x)).symm
  rw [hc]
  exact const_app_vertex x _

/-- The leg of the tautological cocone at an object of the slice is the edge that the object
is: for a vertex `s = (G, v)` of the slice over `x`, with `G : (Δ[0] ⊗ Δ[0]) ⊗ Δ[1] ⟶ W` an edge
of `W` ending at `x`, the restriction of the cocone to `{s} ⊗ Δ[1]` is `G` on the diagonal of
`Δ[0] ⊗ Δ[0]`. -/
theorem yonedaEquiv_symm_whiskerRight_cocone (x : W _⦋0⦌)
    (s : (altSliceOver (yonedaEquiv.symm x)) _⦋0⦌) :
    (yonedaEquiv.symm s ▷ Δ[1]) ≫ cocone x = (lift (𝟙 Δ[0]) (𝟙 Δ[0]) ▷ Δ[1]) ≫ s.1.1 := by
  ext d ⟨z, e⟩
  change (((altSliceOver (yonedaEquiv.symm x)).map (stdSimplex.objEquiv z).op s).1.1).app d
    (((stdSimplex.objEquiv.symm (𝟙 d.unop), _), e) :
      ((stdSimplex.obj d.unop ⊗ Δ[0]) ⊗ Δ[1]).obj d) = s.1.1.app d ((z, z), e)
  have : Subsingleton ((Δ[0] : SSet.{u}).obj d) :=
    ⟨fun _ _ => stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))⟩
  exact congrArg (fun p : (Δ[0] ⊗ Δ[0] : SSet.{u}).obj d => s.1.1.app d (p, e))
    (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

end altSliceOver

end InfinityCat
