import Canon.Lemmas.InfinityCat.CoCartesianDescent

/-!
# Maps to nerves that preserve coCartesian edges

Let `F : X ⟶ N(E)` be a map over the nerve of `P : E ⥤ B`.  A coCartesian edge of `X` has a
coCartesian image as soon as some coCartesian edge of `X` with the same source and the same image
in `N(B)` has one: the comparison of the two edges has an inverse in `E`, by the uniqueness property of
coCartesian edges in dimension three.

* `InfinityCat.isCoCartesianEdge_app_of_edge`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

variable {E B : Type u} [Category.{v} E] [Category.{v} B] (P : E ⥤ B)
  {X : SSet.{max u v}} {q : X ⟶ nerve B} (F : X ⟶ nerve E)

/-- If two coCartesian edges have the same source and the same image in the base and a map over
the base sends one of them to a coCartesian edge, then it sends the other to one. -/
theorem isCoCartesianEdge_app_of_edge (hF : F ≫ nerveMap P = q) {e u : X _⦋1⦌}
    (he : IsCoCartesianEdge q e) (hu : IsCoCartesianEdge q u) (hs : X.δ 1 u = X.δ 1 e)
    (hq : q.app _ u = q.app _ e) (hFu : IsCoCartesianEdge (nerveMap P) (F.app _ u)) :
    IsCoCartesianEdge (nerveMap P) (F.app _ e) := by
  have hw : ∀ (Δ : SimplexCategoryᵒᵖ) (a : X.obj Δ),
      (nerveMap P).app Δ (F.app Δ a) = q.app Δ a := fun Δ a =>
    congrArg (fun φ => φ.app Δ a) hF
  obtain ⟨σ, h2, h1, hσ⟩ := he.exists_two_simplex u hs ((nerve B).σ 1 (q.app _ e))
    (δ_comp_σ_succ_apply 1 _) ((δ_comp_σ_self_apply 1 _).trans hq.symm)
  obtain ⟨σ', h2', h1', hσ'⟩ := hu.exists_two_simplex e hs.symm ((nerve B).σ 1 (q.app _ e))
    ((δ_comp_σ_succ_apply 1 _).trans hq.symm) (δ_comp_σ_self_apply 1 _)
  have hqd : q.app _ (X.σ 1 e) = (nerve B).σ 1 (q.app _ e) := σ_naturality_apply q 1 e
  obtain ⟨ρ, hρ₁, hρ₂, hρ₃, -⟩ := he.exists_three_simplex σ' (X.σ 1 e) σ h2
    ((δ_comp_σ_succ_apply 1 e).trans h2.symm) (h2'.trans h1.symm)
    (h1'.trans (δ_comp_σ_self_apply 1 e).symm)
    ((nerve B).σ 2 ((nerve B).σ 1 (q.app _ e)))
    ((δ_comp_σ_of_le_apply (n := 1) (i := 1) (j := 1) le_rfl _).trans
      ((congrArg ((nerve B).σ 1) (δ_comp_σ_self_apply 1 _)).trans hσ'.symm))
    ((δ_comp_σ_self_apply 2 _).trans hqd.symm)
    ((δ_comp_σ_succ_apply 2 _).trans hσ.symm)
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (F.app _ e)
  obtain ⟨x₀, y₀, f₀, hf₀⟩ := ComposableArrows.mk₁_surjective (F.app _ u)
  obtain rfl : x₀ = x := congrArg (fun s : ComposableArrows E 0 => s.obj 0)
    (show (nerve E).δ 1 (ComposableArrows.mk₁ f₀) = (nerve E).δ 1 (ComposableArrows.mk₁ f) by
      rw [← hf₀, ← hf, ← δ_naturality_apply, ← δ_naturality_apply, hs])
  obtain ⟨ψ, hψ, hfψ⟩ := exists_eq_mk₂_of_δ_eq f f₀ (F.app _ σ)
    ((δ_naturality_apply F 2 σ).symm.trans ((congrArg (F.app _) h2).trans hf))
    ((δ_naturality_apply F 1 σ).symm.trans ((congrArg (F.app _) h1).trans hf₀))
  obtain ⟨ψ', hψ', hfψ'⟩ := exists_eq_mk₂_of_δ_eq f₀ f (F.app _ σ')
    ((δ_naturality_apply F 2 σ').symm.trans ((congrArg (F.app _) h2').trans hf₀))
    ((δ_naturality_apply F 1 σ').symm.trans ((congrArg (F.app _) h1').trans hf))
  -- the comparison morphisms lie over identities
  have key : ∀ τ : X _⦋2⦌, q.app _ τ = (nerve B).σ 1 (q.app _ e) →
      (nerveMap P).app _ ((nerve E).δ 0 (F.app _ τ)) = ComposableArrows.mk₁ (𝟙 (P.obj y)) := by
    intro τ hτ
    have key0 : (nerve B).δ 0 ((nerve B).σ 1 (q.app _ e)) =
        (nerve B).σ 0 ((nerve B).δ 0 (q.app _ e)) :=
      δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl _
    rw [← δ_naturality_apply, hw, δ_naturality_apply, hτ, key0, ← hw, hf, nerveMap_app_mk₁]
    exact (congrArg ((nerve B).σ 0) (show (nerve B).δ 0 (ComposableArrows.mk₁ (P.map f)) =
      ComposableArrows.mk₀ (P.obj y) from ComposableArrows.ext₀ rfl)).trans
      (nerve.σ₀_mk₀_eq (P.obj y))
  have hPψ := key σ hσ
  rw [hψ, nerve.δ₀_mk₂_eq, nerveMap_app_mk₁] at hPψ
  obtain ⟨q₁, q₂, hqψ⟩ := (mk₁_eq_mk₁_iff _ _).1 hPψ
  have hPψ' := key σ' hσ'
  rw [hψ', nerve.δ₀_mk₂_eq, nerveMap_app_mk₁] at hPψ'
  obtain ⟨q₁', q₂', hqψ'⟩ := (mk₁_eq_mk₁_iff _ _).1 hPψ'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hqψ hqψ'
  -- the fourth face of the `3`-simplex is the chain of the two comparisons
  have c2 : (nerve E).δ 2 (F.app _ (X.δ 0 ρ)) = ComposableArrows.mk₁ ψ :=
    (δ_naturality_apply F 2 _).symm.trans ((congrArg (F.app _)
      (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (Fin.zero_le _) ρ).symm).trans
      ((congrArg (fun s => F.app _ (X.δ 0 s)) hρ₃).trans
        ((δ_naturality_apply F 0 σ).trans ((congrArg _ hψ).trans (nerve.δ₀_mk₂_eq _ _)))))
  have c1 : (nerve E).δ 1 (F.app _ (X.δ 0 ρ)) = ComposableArrows.mk₁ (𝟙 y) :=
    (δ_naturality_apply F 1 _).symm.trans ((congrArg (F.app _)
      (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (Fin.zero_le _) ρ).symm).trans
      ((congrArg (fun s => F.app _ (X.δ 0 s)) hρ₂).trans
        ((δ_naturality_apply F 0 _).trans
          (by rw [σ_naturality_apply, hf, nerve_σ₁_mk₁, nerve.δ₀_mk₂_eq]))))
  have c0 : (nerve E).δ 0 (F.app _ (X.δ 0 ρ)) = ComposableArrows.mk₁ ψ' :=
    (δ_naturality_apply F 0 _).symm.trans ((congrArg (F.app _)
      (δ_comp_δ_apply (S := X) (i := (0 : Fin 3)) (j := (0 : Fin 3)) le_rfl ρ).symm).trans
      ((congrArg (fun s => F.app _ (X.δ 0 s)) hρ₁).trans
        ((δ_naturality_apply F 0 σ').trans ((congrArg _ hψ').trans (nerve.δ₀_mk₂_eq _ _)))))
  obtain ⟨a₀, a₁, a₂, v, v', ht⟩ := ComposableArrows.mk₂_surjective (F.app _ (X.δ 0 ρ))
  rw [ht, nerve.δ₂_mk₂_eq] at c2
  rw [ht, nerve.δ₁_mk₂_eq] at c1
  rw [ht, nerve.δ₀_mk₂_eq] at c0
  obtain ⟨k0, k1, hv⟩ := (mk₁_eq_mk₁_iff _ _).1 c2
  subst k0 k1
  obtain ⟨_, k2, hv'⟩ := (mk₁_eq_mk₁_iff _ _).1 c0
  subst k2
  obtain ⟨_, _, hvv⟩ := (mk₁_eq_mk₁_iff _ _).1 c1
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hv hv' hvv
  subst hv hv'
  rw [hf₀, isCoCartesianEdge_nerveMap_mk₁_iff] at hFu
  rw [hf, isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z k w hk
  obtain ⟨h₀, ⟨hh₀, hfh₀⟩, huniq⟩ := hFu k
    (P.map v' ≫ w) (by rw [← Category.assoc, ← P.map_comp, hfψ', hk])
  refine ⟨v ≫ h₀, ⟨?_, ?_⟩, fun h' ⟨hh', hfh'⟩ => ?_⟩
  · rw [P.map_comp, hh₀, ← Category.assoc, ← P.map_comp, hvv, P.map_id, Category.id_comp]
  · rw [← Category.assoc, hfψ, hfh₀]
  · have := huniq (v' ≫ h') ⟨by rw [P.map_comp, hh'], by rw [← Category.assoc, hfψ', hfh']⟩
    rw [← this, ← Category.assoc, hvv, Category.id_comp]

end InfinityCat
