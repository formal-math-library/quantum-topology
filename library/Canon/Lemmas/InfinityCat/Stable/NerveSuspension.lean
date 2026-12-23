import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.InfinityCat.Stable.SquareCylinder
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.SSet.NerveZeroVertex
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Pushouts of zero objects in the nerve of a category

## Main statements

* `InfinityCat.isPushoutSquare_nerve_iff_of_isZero`: a square of the nerve of a category with zero
  objects at the upper right and lower left corners is a pushout square exactly when its last
  corner is a zero object.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory SSet
  Simplicial Opposite

namespace InfinityCat

variable {D : Type u} [SmallCategory D]

/-- A square of the nerve of a category whose upper right and lower left corners are zero is a
pushout square exactly when its last corner is zero. -/
theorem isPushoutSquare_nerve_iff_of_isZero (z : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ nerve D)
    (hU : IsZero (nerveEquiv (z.app _ (unitSquareVertex 1 0))))
    (hV : IsZero (nerveEquiv (z.app _ (unitSquareVertex 0 1)))) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      IsZero (nerveEquiv (z.app _ (unitSquareVertex 1 1))) := by
  rw [isPushoutSquare_iff_isColimitCocone]
  obtain ⟨p, hp⟩ : ∃ p, ι₀ ≫ spanCollapse ≫ z = p := ⟨_, rfl⟩
  obtain ⟨a, α, ha, hα, hαe⟩ := exists_legs_of_cocone _ hp _ (ι₁_spanCollapse_comp z)
  rw [ha, isColimitCocone_nerve_iff_of_legs _ hp (by rw [ι₁_spanCollapse_comp, ha]) hα,
    Equiv.apply_symm_apply]
  rw [ι₀_spanCollapse_comp] at hp
  have hvert : ∀ k, ∃ k', IsZero (nerveEquiv (p.app _ k')) ∧ (k' = k ∨ Nonempty (Edge k k')) := by
    have key : ∀ (e : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]),
        IsZero (nerveEquiv (p.app _ (e.app _ (stdSimplex.obj₀Equiv.symm 1)))) →
        ∀ t, ∃ k', IsZero (nerveEquiv (p.app _ k')) ∧
          (k' = e.app _ t ∨ Nonempty (Edge (e.app _ t) k')) := by
      intro e he t
      refine ⟨_, he, ?_⟩
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      fin_cases i
      · let e₀ : Edge (X := (Δ[1] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
            (stdSimplex.obj₀Equiv.symm 1) :=
          Edge.mk (stdSimplex.edge 1 0 1 (by decide)) (stdSimplex.obj₀Equiv.injective rfl)
            (stdSimplex.obj₀Equiv.injective rfl)
        exact Or.inr ⟨e₀.map e⟩
      · exact Or.inl rfl
    have h₁ : IsZero (nerveEquiv
        (p.app _ (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 1)))) := by
      have e := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ nerve D =>
        f.app _ (stdSimplex.obj₀Equiv.symm 1))
        (horn₂₀.isPushout.inl_desc (yonedaEquiv.symm ((unitSquareEdge 0 0 1 0).map z).edge)
          (yonedaEquiv.symm ((unitSquareEdge 0 0 0 1).map z).edge) (by
            simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]))
      rw [← hp]
      refine (congrArg (fun v => IsZero (nerveEquiv v)) (e.trans ?_)).mpr hU
      exact ((yonedaEquiv_symm_app_vertex_one _).trans ((unitSquareEdge 0 0 1 0).map z).tgt_eq)
    have h₂ : IsZero (nerveEquiv
        (p.app _ (horn₂₀.ι₀₂.app _ (stdSimplex.obj₀Equiv.symm 1)))) := by
      have e := congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ nerve D =>
        f.app _ (stdSimplex.obj₀Equiv.symm 1))
        (horn₂₀.isPushout.inr_desc (yonedaEquiv.symm ((unitSquareEdge 0 0 1 0).map z).edge)
          (yonedaEquiv.symm ((unitSquareEdge 0 0 0 1).map z).edge) (by
            simp only [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq]))
      rw [← hp]
      refine (congrArg (fun v => IsZero (nerveEquiv v)) (e.trans ?_)).mpr hV
      exact ((yonedaEquiv_symm_app_vertex_one _).trans ((unitSquareEdge 0 0 0 1).map z).tgt_eq)
    intro k
    rcases Types.eq_or_eq_of_isPushout
      (horn₂₀.isPushout.map ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))) k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact key _ h₁ t
    · exact key _ h₂ t
  have hfac : ∀ {b : D} (β : ∀ k, nerveEquiv (p.app _ k) ⟶ b),
      (∀ {k k'} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
        ∀ (f : a ⟶ b) k, α k ≫ f = β k := by
    intro b β hβ f k
    obtain ⟨k', hk', rfl | ⟨⟨e⟩⟩⟩ := hvert k
    · exact hk'.eq_of_src _ _
    · rw [← hβ e, ← hαe e, Category.assoc]
      exact congrArg (_ ≫ ·) (hk'.eq_of_src _ _)
  constructor
  · intro h
    obtain ⟨k', hk', -⟩ := hvert (horn₂₀.ι₀₁.app _ (stdSimplex.obj₀Equiv.symm 0))
    have huniq : ∀ {b : D} (f g : a ⟶ b), f = g := fun {b} f g => by
      have hβ : ∀ {k k'} (e : Edge k k'),
          nerve.homEquiv (e.map p) ≫ (α k' ≫ f) = α k ≫ f := fun e => by
        rw [← Category.assoc, hαe e]
      exact (h b _ hβ).unique (hfac _ hβ f) (hfac _ hβ g)
    exact hk'.of_iso ⟨hk'.from_ a, hk'.to_ a, huniq _ _, hk'.eq_of_src _ _⟩
  · intro hz b β hβ
    exact ⟨hz.to_ b, hfac β hβ _, fun g _ => hz.eq_of_src _ _⟩

end InfinityCat
