import Canon.Lemmas.InfinityCat.CommutativeModules.SegalLegs
import Canon.Lemmas.InfinityCat.Segal.FamilySegal
import Canon.Lemmas.InfinityCat.Straightening.Edges

/-!
# CoCartesian edges detected at single positions

In a coCartesian family of symmetric monoidal infinity-categories an edge that stays in place in
the base is coCartesian when its composites with the projections to the single positions at its
end are.

See more: Lurie, *Higher algebra*, Remark 2.1.2.19.

## Main results

* `LanglandsTheory.isCoCartesianEdge_of_positions`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsTheory

variable {B E : SSet.{w}} [Quasicategory B] {p : E ⟶ B ⊗ NFin.{w}}

/-- **An edge over a point of the base is coCartesian when its composites with coCartesian
projections to the positions are.** -/
theorem isCoCartesianEdge_of_positions (hp : IsCoCartesianFamily p) {n : ℕ} {b : B _⦋0⦌}
    {e : E _⦋1⦌} (he : (p.app _ e).1 = B.σ 0 b)
    (hn : (p.app _ (E.δ 0 e)).2 = NFin.pt n)
    (h : ∀ i : Fin n, ∃ t : E _⦋2⦌, E.δ 2 t = e ∧
      (p.app _ t).1 = (SSet.const b : NFin.{w} ⟶ B).app _ (p.app _ t).2 ∧
      IsCoCartesianEdge p (E.δ 0 t) ∧ (p.app _ (E.δ 0 t)).2 = (NFin.rho n i).edge ∧
        IsCoCartesianEdge p (E.δ 1 t)) :
    IsCoCartesianEdge p e := by
  have := quasicategory_tensor_NFin B
  let q := familyFibreProj p b
  have sq := isPullback_familyFibre p b
  have hq : IsSymmetricMonoidal q := hp.2 b
  have : Quasicategory NFin.{w} := inferInstanceAs (Quasicategory (nerve FinPtd.{w}))
  have := hq.isCoCartesianFibration.1
  have := quasicategory_of_innerFibration q
  obtain ⟨e', he'e, he'q⟩ := exists_app_of_isPullback sq e (p.app _ e).2
    (Prod.ext (he.trans (InfinityCat.const_app_one b (p.app _ e).2).symm) rfl)
  suffices he'c : IsCoCartesianEdge q e' from
    he'e ▸ (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp.1 sq e').2 he'c
  let X : SSet.{w} := (fibre (p ≫ fst B NFin.{w}) b : SSet.{w})
  have hb : q.app _ (X.δ 0 e') = NFin.pt n := by
    rw [δ_naturality_apply, he'q]
    exact (congrArg Prod.snd (δ_naturality_apply p 0 e)).symm.trans hn
  obtain ⟨F, hF, heq⟩ := hq.segal n
  have key : ∀ {s : NFin.{w} _⦋0⦌}, q.app _ (X.δ 0 e') = s → ∀ {r : Fin n → NFin.{w} _⦋0⦌}
      {φ : ∀ i, Edge s (r i)} {F : ∀ i, (fibre q s : SSet.{w}) ⟶ fibre q (r i)},
      (∀ i, IsAssociatedFunctor q (φ i) (F i)) → IsEquivalence (Limits.Pi.lift F) →
      (∀ i, (φ i).edge = (NFin.rho n i).edge) → IsCoCartesianEdge q e' := by
    rintro s rfl r φ F hF heq hφ
    refine IsCoCartesianEdge.of_pi_lift hq.isCoCartesianFibration (Edge.mk' e') hF heq fun i => ?_
    obtain ⟨t, ht₂, htb, htc, htr, htf⟩ := h i
    obtain ⟨t', ht't, -⟩ := exists_app_of_isPullback sq t (p.app _ t).2 (Prod.ext htb rfl)
    have h₂ : X.δ 2 t' = e' := Subtype.ext
      ((congrArg (E.δ 2) ht't).trans (ht₂.trans he'e.symm))
    have hsrc₀ : X.δ 1 (X.δ 0 t') = X.δ 0 e' := by
      rw [← h₂]
      exact (SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 2))
        (j := 1) (by decide) t').symm
    have hsrc₁ : X.δ 1 (X.δ 1 t') = X.δ 1 e' := by
      rw [← h₂]
      exact (SSet.δ_comp_δ_apply (S := X) (i := (1 : Fin 2))
        (j := 1) le_rfl t').symm
    have htgt : X.δ 0 (X.δ 1 t') = X.δ 0 (X.δ 0 t') :=
      SSet.δ_comp_δ_apply (S := X) (i := (0 : Fin 2))
        (j := 0) le_rfl t'
    refine ⟨_, Edge.mk (X.δ 0 t') hsrc₀ rfl, Edge.mk (X.δ 1 t') hsrc₁ htgt, ?_, ?_,
      ⟨Edge.CompStruct.mk t' h₂ rfl rfl⟩, ?_⟩
    · refine IsCoCartesianEdge.of_isPullback sq ((congrArg (IsCoCartesianEdge p) ?_).mpr htc)
      exact congrArg (E.δ 0) ht't
    · refine Eq.trans ?_ (hφ i).symm
      refine Eq.trans ?_ htr
      exact congrArg (fun z => (p.app _ z).2) (congrArg (E.δ 0) ht't)
    · refine IsCoCartesianEdge.of_isPullback sq ((congrArg (IsCoCartesianEdge p) ?_).mpr htf)
      exact congrArg (E.δ 1) ht't
  exact key hb hF heq fun _ => rfl

end LanglandsTheory

end
