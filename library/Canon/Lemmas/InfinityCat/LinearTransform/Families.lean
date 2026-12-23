import Canon.Lemmas.InfinityCat.LinearConservative

/-!
# Transformations of families of linear functors

A map into the infinity-category of linear functors is a family of linear functors.  Two such
families are naturally equivalent as soon as there is a transformation over `A` between their maps
of two variables whose components at the underlying infinity-category are invertible.

## Main results

* `InfinityCat.exists_hom_linearFunctorsOn`: a transformation over `A` gives a map into the
  linear functors.
* `InfinityCat.areNaturallyEquivalent_linearFunctorsOn`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {A M E X : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : E ⟶ A}
  {P : (M ⟶ E) → Prop}

/-- The value of a family at a vertex, read from its map of two variables. -/
theorem homVertexEquiv_symm_family {T : SSet.{u}} (g : T ⟶ (ihom M).obj E) (t : T _⦋0⦌) :
    (homVertexEquiv M E).symm (g.app _ t) =
      lift (𝟙 M) (SSet.const t) ≫ MonoidalClosed.uncurry g :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry g t

/-- A map of two variables over `A` whose values at the vertices are linear functors with the
property is a family of such functors. -/
theorem exists_hom_linearFunctorsOn {T : SSet.{u}} (G : M ⊗ T ⟶ E) (hG : G ≫ s = fst M T ≫ r)
    (hv : ∀ t : T _⦋0⦌, IsLinearFunctor p r s (lift (𝟙 M) (SSet.const t) ≫ G) ∧
      P (lift (𝟙 M) (SSet.const t) ≫ G)) :
    ∃ g : T ⟶ (linearFunctorsOn p r s P : SSet.{u}),
      MonoidalClosed.uncurry (g ≫ (linearFunctorsOn p r s P).ι) = G := by
  obtain ⟨g₀, hg₀⟩ := exists_hom_sections G hG
  have hle : Subcomplex.range (g₀ ≫ (sections s r).ι) ≤ linearFunctorsOn p r s P := by
    refine le_inf (le_inf ?_ (range_le_fullSubcomplex _ fun t => ?_))
      (range_le_fullSubcomplex _ fun t => ?_)
    · rintro Δ _ ⟨t, rfl⟩
      exact (g₀.app Δ t).2
    · change IsLinearFunctor p r s ((homVertexEquiv M E).symm _)
      rw [homVertexEquiv_symm_family, hg₀]
      exact (hv t).1
    · change P ((homVertexEquiv M E).symm _)
      rw [homVertexEquiv_symm_family, hg₀]
      exact (hv t).2
  exact ⟨Subcomplex.lift _ hle, by rw [Subcomplex.lift_ι, hg₀]⟩

/-- Two families of linear functors are naturally equivalent when their maps of two variables
are related by a transformation over `A` with invertible components at the underlying
infinity-category. -/
theorem areNaturallyEquivalent_linearFunctorsOn [InnerFibration s] (hE : IsLeftTensored p s)
    (hM : IsCoCartesianFibration (r ≫ p)) {Φ Φ' : X ⟶ (linearFunctorsOn p r s P : SSet.{u})}
    (H : (M ⊗ X) ⊗ Δ[1] ⟶ E)
    (h₀ : ι₀ ≫ H = MonoidalClosed.uncurry (Φ ≫ (linearFunctorsOn p r s P).ι))
    (h₁ : ι₁ ≫ H = MonoidalClosed.uncurry (Φ' ≫ (linearFunctorsOn p r s P).ι))
    (hH : H ≫ s = fst _ _ ≫ fst M X ≫ r)
    (hinv : ∀ (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) (x : X _⦋0⦌), IsInvertibleEdge
      (Edge.mk' (yonedaEquiv (lift (SSet.const (X := Δ[1])
        (show (M ⊗ X : SSet.{u}) _⦋0⦌ from (m.1, x))) (𝟙 Δ[1]) ≫ H)))) :
    AreNaturallyEquivalent Φ Φ' := by
  let G : M ⊗ (X ⊗ Δ[1]) ⟶ E :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) ≫ H
  have hG : G ≫ s = fst _ _ ≫ r := by
    rw [Category.assoc, hH, lift_fst_assoc, lift_fst_assoc]
  have hend : ∀ (x : X _⦋0⦌) (i : Fin 2),
      lift (𝟙 M) (SSet.const (X := M)
          (show (X ⊗ Δ[1] : SSet.{u}) _⦋0⦌ from (x, stdSimplex.obj₀Equiv.symm i))) ≫ G =
        lift (𝟙 M) (SSet.const x) ≫ lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H :=
    fun x i => by
      ext d m
      rfl
  obtain ⟨g, hg⟩ := exists_hom_linearFunctorsOn (P := P) G hG fun t => by
    obtain ⟨x, v⟩ := t
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    rw [hend]
    fin_cases i
    · have e : lift (𝟙 (M ⊗ X)) (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ H =
          MonoidalClosed.uncurry (Φ ≫ (linearFunctorsOn p r s P).ι) := h₀
      exact (congrArg (fun F => IsLinearFunctor p r s F ∧ P F)
        ((congrArg (lift (𝟙 M) (SSet.const x) ≫ ·) e).trans
          (homVertexEquiv_symm_family _ x).symm)).mpr (linearFunctorsOn_vertex (Φ.app _ x))
    · have e : lift (𝟙 (M ⊗ X)) (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) ≫ H =
          MonoidalClosed.uncurry (Φ' ≫ (linearFunctorsOn p r s P).ι) := h₁
      exact (congrArg (fun F => IsLinearFunctor p r s F ∧ P F)
        ((congrArg (lift (𝟙 M) (SSet.const x) ≫ ·) e).trans
          (homVertexEquiv_symm_family _ x).symm)).mpr (linearFunctorsOn_vertex (Φ'.app _ x))
  refine ⟨g, ?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (linearFunctorsOn p r s P).ι, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hg, ← h₀]
    rfl
  · rw [← cancel_mono (linearFunctorsOn p r s P).ι, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hg, ← h₁]
    rfl
  · refine isInvertibleEdge_linearFunctorsOn_of_underlying hE hM _ fun m => ?_
    refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hinv m x)
    refine congrArg yonedaEquiv ?_
    rw [Edge.mk'_edge, Equiv.symm_apply_apply, Category.assoc,
      MonoidalClosed.uncurry_natural_left, hg, ← Category.assoc, lift_whiskerLeft]
    ext d t
    rfl

end InfinityCat
