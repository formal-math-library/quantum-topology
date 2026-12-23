import Canon.Lemmas.InfinityCat.Filtered.DiagramPointsColimit
import Canon.Lemmas.InfinityCat.Filtered.LeftLifting
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Lifts of cocones to left fibrations

A cocone on a diagram with a strongly initial vertex lifts to a left fibration, with constant end,
from a lift of its leg at that vertex.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_cocone_lift`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

/-- **A cocone on a diagram with a strongly initial vertex lifts to a left fibration** with
constant end, from a lift of its leg there. -/
theorem exists_cocone_lift {T S K : SSet.{u}} {q : T ⟶ S} (hq : leftFibrations q) {v : K _⦋0⦌}
    (hv : InfinityCat.IsStronglyInitial v) {h : K ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌}
    (hx : ι₁ ≫ h = const x) {t₀ t₁ : T _⦋0⦌} (d : SSet.Edge t₀ t₁)
    (hd : q.app _ d.edge = h.app _ (K.σ 0 v, SSet.yonedaEquiv (𝟙 Δ[1]))) :
    ∃ H : K ⊗ Δ[1] ⟶ T, H ≫ q = h ∧ ι₁ ≫ H = const t₁ := by
  have hv' : leftAnodyne (const v : (Δ[0] : SSet.{u}) ⟶ K) := by
    rw [← SSet.yonedaEquiv_symm_zero v]
    exact hv.leftAnodyne
  let j : (Δ[0] : SSet.{u}) ⟶ Δ[1] := const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono j := mono_of_mono_fac (show j ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have hdq : d.toMap ≫ q = lift (const v) (𝟙 _) ≫ h := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.Edge.toMap, Equiv.apply_symm_apply, hd, SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_const_one]
    rfl
  have hx' : q.app _ t₁ = x := by
    refine (d.map q).tgt_eq.symm.trans ((congrArg (S.δ 0) hd).trans
      ((InfinityCat.homotopyEdge h v).tgt_eq.trans ?_))
    rw [hx]
    exact SSet.const_app_vertex _ _
  have ev : ∀ A : SSet.{u}, A ◁ j = fst _ _ ≫ ι₁ := fun A ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, comp_const]
  obtain ⟨H, hH, -, hH₁⟩ := hq.exists_lift_pushoutProduct (const v : (Δ[0] : SSet.{u}) ⟶ K) j
    (SSet.leftAnodyne_pushoutObjObjι' _ hv') h (snd _ _ ≫ d.toMap) (const t₁)
    (by
      have e : snd (Δ[0] : SSet.{u}) Δ[1] ≫ lift (const v) (𝟙 _) = const v ▷ Δ[1] :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
      rw [Category.assoc, hdq, reassoc_of% e])
    (by rw [ev, Category.assoc, hx, const_comp, comp_const, hx'])
    (by rw [comp_const, ev, Category.assoc, SSet.Edge.ι₁_snd_toMap, comp_const])
  refine ⟨H, hH, ?_⟩
  have h'' := congrArg (lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ ·) hH₁
  rwa [ev, Category.assoc, lift_fst_assoc, Category.id_comp, comp_const] at h''

end FurtherNotions.LocallyFiniteScheme
