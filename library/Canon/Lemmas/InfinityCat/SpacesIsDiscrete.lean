import Canon.AlgebraicTopology.Quasicategory.FibrationCategory.Presheaves
import Canon.InfinityCat.Cofinal
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.SSet.LoopSpacesDiscrete

/-!
# Discrete objects of the infinity-category of spaces

The homotopy groups of positive degree of a Kan complex vanish at every point exactly when the map
to the discrete space of its components is a homotopy equivalence: it is then a trivial fibration.

## Main results

* `InfinityCat.isDiscrete_iff_isHomotopyEquivalence_componentsUnit`.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet HomotopicalAlgebra

noncomputable section

namespace InfinityCat

open KanHomotopy

/-- Maps to a constant simplicial set that agree on vertices are equal. -/
theorem hom_ext_constant {X : SSet.{u}} {T : Type u}
    {f g : X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T}
    (h : ∀ v : X _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  ext m x
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ m.unop 0).op x
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ m.unop 0).op x
  exact hf.symm.trans ((h _).trans hg)

/-- The component of a vertex, as the value of the unit of components. -/
theorem componentsUnit_app_vertex (X : Kan.{u}) (v : X.obj _⦋0⦌) :
    (componentsUnit X).hom.app _ v = (π₀.mk v : π₀ X.obj) :=
  NerveComponents.comp_vertex v

/-- If spheres with vertices in one component fill, the unit of components lifts against all
boundaries. -/
theorem hasLiftingProperty_componentsUnit (X : Kan.{u})
    (h : ∀ (n : ℕ) (v : X.obj _⦋0⦌) (s : (∂Δ[n + 1] : SSet.{u}) ⟶ X.obj),
      (∀ w, π₀.mk (s.app _ w) = π₀.mk v) → ∃ τ : Δ[n + 1] ⟶ X.obj, ∂Δ[n + 1].ι ≫ τ = s)
    (n : ℕ) : HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (componentsUnit X).hom :=
  ⟨fun {top bot} sq => by
    obtain _ | n := n
    · obtain ⟨v, hv⟩ := π₀.mk_surjective
        (show π₀ X.obj from bot.app _ (stdSimplex.obj₀Equiv.symm 0))
      exact ⟨⟨{ l := SSet.const v
                fac_left := boundary.hom_ext₀
                fac_right := hom_ext_constant fun w => by
                  rw [show w = SSet.stdSimplex.obj₀Equiv.symm 0 from
                    SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _]
                  exact (congrArg ((componentsUnit X).hom.app _) (SSet.const_app_vertex v _)).trans
                    ((componentsUnit_app_vertex X v).trans hv) }⟩⟩
    · let v := top.app _ ⟨stdSimplex.obj₀Equiv.symm 0, fun h' => by
        obtain ⟨i, hi⟩ := h' 1
        exact absurd hi (by change (0 : Fin (n + 2)) ≠ 1; simp)⟩
      have hc : ∀ w, π₀.mk (top.app _ w) = (bot.app _ w.1 : π₀ X.obj) := fun w =>
        (componentsUnit_app_vertex X _).symm.trans (congrArg (fun φ => φ.app _ w) sq.w)
      have hb : ∀ w w' : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
          (bot.app _ w : π₀ X.obj) = bot.app _ w' := fun w w' => by
        have e : ∀ w : (Δ[n + 1] : SSet.{u}) _⦋0⦌,
            (bot.app _ w : π₀ X.obj) = bot.app _ (yonedaEquiv (𝟙 Δ[n + 1])) := fun w => by
          have hw : w = Δ[n + 1].map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌
              (stdSimplex.asOrderHom w 0)).op (yonedaEquiv (𝟙 Δ[n + 1])) :=
            SSet.stdSimplex.ext _ _ fun j => by fin_cases j; rfl
          exact (congrArg (bot.app _) hw).trans (NatTrans.naturality_apply bot _ _)
        exact (e w).trans (e w').symm
      obtain ⟨τ, hτ⟩ := h n v top fun w => (hc w).trans ((hb _ _).trans (hc _).symm)
      exact ⟨⟨{ l := τ
                fac_left := hτ
                fac_right := hom_ext_constant fun w => by
                  have hw : w ∈ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _ := by
                    rw [boundary_obj_eq_univ 0 (n + 1)]
                    exact Set.mem_univ _
                  exact (congrArg (fun φ => (componentsUnit X).hom.app _ (φ.app _ ⟨w, hw⟩))
                    hτ).trans
                    ((componentsUnit_app_vertex X _).trans (hc ⟨w, hw⟩)) }⟩⟩⟩

/-- An object of the infinity-category of spaces is discrete exactly when the unit of components
at its space is a homotopy equivalence. -/
theorem isDiscrete_iff_isHomotopyEquivalence_componentsUnit (X : Kan.{u})
    (x : SSet.infinityCategoryOfSpaces.{u} _⦋0⦌) (hx : simplexSpace x 0 = X.obj) :
    SSet.infinityCategoryOfSpaces.IsDiscrete x ↔
      IsHomotopyEquivalence (componentsUnit X).hom := by
  have : X.obj.KanComplex := X.property
  obtain ⟨X, hX⟩ := X
  subst hx
  constructor
  · intro h
    obtain ⟨g, H, hg, h₀, h₁, -⟩ := exists_section_homotopy_over _
      (hasLiftingProperty_componentsUnit ⟨_, hX⟩ fun n v s hs =>
        exists_filler_of_subsingleton_homotopyGroup n v (h v) s hs)
    refine ⟨g, homotopy_symm ⟨{ h := H, h₀ := h₀, h₁ := h₁, rel := ?_ }⟩, ?_⟩
    · ext m ⟨⟨_, hx'⟩, _⟩
      exact hx'.elim
    · rw [hg]
      exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  · rintro ⟨g, ⟨H⟩, -⟩ v n
    refine subsingleton_homotopyGroup_of_fillers n v fun m s hs => ?_
    refine (exists_extension_iff_of_homotopy _ (homotopyPrecomp s H)).1 ?_ |>.imp fun τ hτ =>
      hτ.trans (Category.comp_id s)
    refine ⟨SSet.const (g.app _ ((componentsUnit (⟨_, hX⟩ : Kan.{u})).hom.app _ v)), ?_⟩
    rw [← Category.assoc, comp_const, ← const_comp]
    refine congrArg (· ≫ g) (hom_ext_constant fun w => ?_)
    refine (SSet.const_app_vertex _ _).trans ?_
    exact (componentsUnit_app_vertex _ _).trans
      ((hs w).symm.trans (componentsUnit_app_vertex _ _).symm)

end InfinityCat

end
