import Canon.InfinityCat.Equivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Equivalences reflect strongly initial vertices

A boundary at a vertex whose image under an equivalence is strongly initial is filled in the
target, carried back by an inverse and moved to the given boundary along the homotopy to the
identity.

## Main results

* `InfinityCat.IsEquivalence.isStronglyInitial_of_app`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y : SSet.{u}}

/-- A vertex with a strongly initial image under an equivalence is strongly initial. -/
theorem IsEquivalence.isStronglyInitial_of_app {f : X ⟶ Y} (hf : IsEquivalence f) {x : X _⦋0⦌}
    (hx : IsStronglyInitial (f.app _ x)) : IsStronglyInitial x := by
  obtain ⟨hX, hY, G, ⟨H, hH₀, hH₁, hH⟩, -⟩ := hf
  intro n σ hσ
  obtain ⟨τ, hτ⟩ := hx n (σ ≫ f) (congrArg (f.app _) hσ)
  let sw : ∀ T : SSet.{u}, Δ[1] ⊗ T ⟶ T ⊗ Δ[1] := fun T => lift (snd _ _) (fst _ _)
  have hsw : ∀ (T : SSet.{u}) (j : Fin 2),
      lift (SSet.const (stdSimplex.obj₀Equiv.symm j)) (𝟙 T) ≫ sw T =
        lift (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm j)) := fun T j => by
    rw [comp_lift, lift_snd, lift_fst]
  have := stdSimplex.isTerminalObj₀.{u}
  let pt : X ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from X
  have : InnerFibration pt := (quasicategory_iff_of_isTerminal pt stdSimplex.isTerminalObj₀).1 hX
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  obtain ⟨l, hl, -, -⟩ := exists_lift_homotopy_one (p := pt) ∂Δ[n + 1]
    (fun b => by simp [boundary_obj_eq_univ]) (sw _ ≫ σ ▷ Δ[1] ≫ H) (τ ≫ G)
    (stdSimplex.isTerminalObj₀.from _)
    (by
      rw [← Category.assoc, hsw]
      exact (congrArg (_ ≫ ·) rfl).trans ((ι₁_comp_assoc σ H).trans
        ((congrArg (σ ≫ ·) hH₁).trans (by rw [← Category.assoc, ← hτ, Category.assoc]))))
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    fun m b _ _ => by
      let k : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := ⟨(Δ[n + 1] : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, by simp [boundary_obj_eq_univ]⟩
      obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hH (σ.app _ k))
      refine ⟨I.ofEq ?_⟩
      change SSet.yonedaEquiv _ = SSet.yonedaEquiv
        (lift (𝟙 Δ[1]) (SSet.const k) ≫ sw _ ≫ σ ▷ Δ[1] ≫ H)
      rw [comp_lift_assoc, lift_snd, lift_fst, lift_whiskerRight_assoc, const_comp]
  refine ⟨lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_⟩
  have h := congrArg (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ ·) hl
  rw [← Category.assoc, lift_whiskerLeft, Category.id_comp, ← Category.assoc (lift _ _) (sw _),
    hsw] at h
  rw [← Category.assoc, comp_lift, comp_const, Category.comp_id]
  exact h.trans ((ι₀_comp_assoc σ H).trans ((congrArg (σ ≫ ·) hH₀).trans (Category.comp_id σ)))

end InfinityCat
