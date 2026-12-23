import Canon.Lemmas.InfinityCat.CommaAdjoint
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.RightAdjointColimit

/-!
# Identity arrows are initial over the source, and functors with right adjoints preserve colimits

In the simplicial set of arrows out of values of `F : C ⟶ D` the identity arrow at a value is
initial over `C`: a homotopy on the boundary of a simplex, out of the image of the simplex, whose
component at the vertex `0` is degenerate, extends to the simplex.  So a functor `F` for which
every `F / d` has a strongly final vertex preserves colimit cocones (Lurie, *Higher topos
theory*, Proposition 5.2.3.5).

## Main results

* `InfinityCat.arrowsFrom.isInitialOver_base_idArrow`: identity arrows are initial over `C`.
* `InfinityCat.IsColimitCocone.map_of_overObjects`: the preservation of colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D : SSet.{u}} [Quasicategory D] {F : C ⟶ D}

/-- An identity arrow is initial over the source. -/
theorem arrowsFrom.isInitialOver_base_idArrow (x : C _⦋0⦌) :
    IsInitialOver (arrowsFrom.base F) ((arrowsFrom.idArrow F).app _ x) := by
  intro n σ τ hστ hfirst
  let H : (∂Δ[n + 1] : SSet.{u}) ⊗ Δ[1] ⟶ D := arrowsFrom.homotopy σ
  let g : Δ[1] ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ D := lift (snd _ _) (fst _ _) ≫ H
  have hH₀ : ι₀ ≫ H = ∂Δ[n + 1].ι ≫ τ ≫ F := by
    rw [arrowsFrom.ι₀_homotopy, hστ, Category.assoc]
  obtain ⟨l, hl, hl₀⟩ := HomInitial.exists_extension_zero ∂Δ[n + 1]
    (fun b => by simp [boundary_obj_eq_univ]) g (τ ≫ F) (by
      rw [← hH₀]
      ext k y
      rfl) fun m b _ hbA => by
    have hb : b 0 = 0 := by
      have hsurj : Function.Surjective (stdSimplex.asOrderHom b) := by
        by_contra h
        exact hbA h
      obtain ⟨i, hi⟩ := hsurj 0
      exact le_antisymm (((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le)
        (Fin.zero_le _)
    refine ⟨F.app _ x, ?_⟩
    have hw : (⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b,
        by simp [boundary_obj_eq_univ]⟩ : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 :=
      Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hb)
    rw [hw]
    have e : SSet.yonedaEquiv.symm (boundaryVertex n 0) ≫ σ =
        SSet.yonedaEquiv.symm x ≫ arrowsFrom.idArrow F := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hfirst]
    have := congrArg (fun f => arrowsFrom.homotopy f) e
    simp only [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_idArrow,
      SSet.yonedaEquiv_symm_zero x] at this
    refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ D => φ.app (op ⦋1⦌)
      ((Δ[0] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0), SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))) this).trans ?_
    refine Eq.trans ?_ (NatTrans.naturality_apply F (SimplexCategory.σ (0 : Fin 1)).op x)
    refine congrArg (F.app (op ⦋1⦌)) ?_
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map φ.op x) (Subsingleton.elim _ _)
  let L : Δ[n + 1] ⊗ Δ[1] ⟶ D := lift (snd _ _) (fst _ _) ≫ l
  refine ⟨arrowsFrom.mk τ L ?_, arrowsFrom.hom_ext ?_ ?_, arrowsFrom.mk_base _ _ _⟩
  · rw [← hl₀, ← Category.assoc]
    refine congrArg (· ≫ l) ?_
    ext k y <;> rfl
  · rw [Category.assoc, arrowsFrom.mk_base, hστ]
  · rw [arrowsFrom.homotopy_comp, arrowsFrom.homotopy_mk]
    exact congrArg (lift (snd _ _) (fst _ _) ≫ ·) hl

/-- A functor `F` for which every `F / d` has a strongly final vertex preserves colimit
cocones. -/
theorem IsColimitCocone.map_of_overObjects
    (hF : ∀ d, ∃ u : (overObjects F d) _⦋0⦌, IsStronglyFinal u) {K : SSet.{u}}
    {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} (hh : IsColimitCocone h x) :
    IsColimitCocone (h ≫ F) (F.app _ x) :=
  hh.map_of_correspondence (arrowsFrom.base F) (arrowsFrom.π F) (arrowsFrom.idArrow F)
    arrowsFrom.idArrow_base arrowsFrom.idArrow_π arrowsFrom.isInitialOver_base_idArrow
    fun d => (hF d).elim fun u hu => arrowsFrom.exists_isFinalOver u hu

end InfinityCat
