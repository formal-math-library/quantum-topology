import Canon.Lemmas.InfinityCat.CorepresentedFibreProduct
import Canon.Lemmas.InfinityCat.CylinderNerve

/-!
# Lifts of an edge along a natural equivalence

Let `p : X ⟶ S` be a left fibration, `H` a natural equivalence between two maps `K ⟶ S` and `ε` a
lift of its component at the source of an edge `c` of `K`.  A lift of the first image of `c` from
the source of `ε` gives a lift of the second one from the end of `ε`, with an end joined to the first by a lift of
the component.

## Main results

* `SSet.leftFibrations.exists_lift_along_homotopy`: the transport.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet

noncomputable section

namespace SSet.leftFibrations

variable {X S K : SSet.{u}} {p : X ⟶ S}

/-- Faces of a pair are pairs of faces, under a map out of the product. -/
theorem δ_app_pair {L : SSet.{u}} (H : K ⊗ L ⟶ S) {n : ℕ} (i : Fin (n + 2))
    (a : K _⦋n + 1⦌) (b : L _⦋n + 1⦌) :
    S.δ i (H.app _ (a, b)) = H.app _ (K.δ i a, L.δ i b) :=
  (δ_naturality_apply H i ((a, b) : (K ⊗ L) _⦋n + 1⦌)).symm

open InfinityCat in
/-- **Lifts along a natural equivalence.** -/
theorem exists_lift_along_homotopy [Quasicategory S] (hp : leftFibrations p)
    (H : K ⊗ Δ[1] ⟶ S) (hH : IsInvertibleTransformation H) {k₀ k₁ : K _⦋0⦌} (c : Edge k₀ k₁)
    {x x₁ y : X _⦋0⦌} (ε : Edge x x₁)
    (hε : p.app _ ε.edge = yonedaEquiv (lift (SSet.const k₀) (𝟙 Δ[1]) ≫ H))
    (α : Edge x y) (hα : p.app _ α.edge = (ι₀ ≫ H).app _ c.edge) :
    ∃ (y₁ : X _⦋0⦌) (γ : Edge x₁ y₁), p.app _ γ.edge = (ι₁ ≫ H).app _ c.edge ∧
      ∃ e : Edge y y₁, Nonempty e.InvStruct ∧
        p.app _ e.edge = yonedaEquiv (lift (SSet.const k₁) (𝟙 Δ[1]) ≫ H) := by
  have := hp.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  let t : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))
  let diag : S _⦋1⦌ := H.app _ ((c.edge, t) : (K ⊗ Δ[1]) _⦋1⦌)
  let σu : S _⦋2⦌ := H.app _ ((K.σ 0 c.edge, (Δ[1] : SSet.{u}).σ 1 t) : (K ⊗ Δ[1]) _⦋2⦌)
  let σl : S _⦋2⦌ := H.app _ ((K.σ 1 c.edge, (Δ[1] : SSet.{u}).σ 0 t) : (K ⊗ Δ[1]) _⦋2⦌)
  have hu₂ : S.δ 2 σu = p.app _ ε.edge := by
    rw [hε, component_eq_app_σ, δ_app_pair]
    refine congrArg (H.app _) (Prod.ext ?_ (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _))
    exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) _).trans
      (congrArg (K.σ 0) c.src_eq)
  have hu₁ : S.δ 1 σu = diag :=
    (δ_app_pair _ _ _ _).trans (congrArg (H.app _) (Prod.ext
      (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _) (δ_comp_σ_self_apply (i := (1 : Fin 2)) _)))
  have hu₀ : S.δ 0 σu = (ι₁ ≫ H).app _ c.edge :=
    (δ_app_pair _ _ _ _).trans (congrArg (H.app _) (Prod.ext
      (δ_comp_σ_self_apply (i := (0 : Fin 2)) _)
      (SSet.stdSimplex.ext _ _ fun (i : Fin _) => by fin_cases i <;> rfl)))
  have hl₂ : S.δ 2 σl = p.app _ α.edge :=
    (δ_app_pair _ _ _ _).trans ((congrArg (H.app _) (Prod.ext
      (δ_comp_σ_succ_apply (i := (1 : Fin 2)) _)
      (SSet.stdSimplex.ext _ _ fun (i : Fin _) => by fin_cases i <;> rfl))).trans hα.symm)
  have hl₁ : S.δ 1 σl = diag :=
    (δ_app_pair _ _ _ _).trans (congrArg (H.app _) (Prod.ext
      (δ_comp_σ_self_apply (i := (1 : Fin 2)) _) (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _)))
  have hl₀ : S.δ 0 σl = yonedaEquiv (lift (SSet.const k₁) (𝟙 Δ[1]) ≫ H) := by
    rw [component_eq_app_σ, δ_app_pair]
    refine congrArg (H.app _) (Prod.ext ?_ (δ_comp_σ_self_apply (i := (0 : Fin 2)) _))
    exact (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl _).trans
      (congrArg (K.σ 0) c.tgt_eq)
  have hd : S.δ 1 diag = p.app _ x := by
    rw [← hu₁]
    refine (δ_comp_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl σu).symm.trans ?_
    rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl, hu₂]
    exact (δ_naturality_apply p 1 ε.edge).symm.trans (congrArg (p.app _) ε.src_eq)
  obtain ⟨δ, hδx, hδp⟩ := exists_lift_edge hp x diag hd
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle ε.edge δ σu (ε.src_eq.trans hδx.symm) hu₂
    (hu₁.trans hδp.symm)
  obtain ⟨τ', hτ'₂, hτ'₁, hτ'⟩ := hp.exists_triangle α.edge δ σl (α.src_eq.trans hδx.symm) hl₂
    (hl₁.trans hδp.symm)
  let γ : Edge x₁ (X.δ 0 δ) := Edge.mk (X.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (X.δ 0) hτ₂).trans ε.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans (congrArg (X.δ 0) hτ₁))
  let e : Edge y (X.δ 0 δ) := Edge.mk (X.δ 0 τ')
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ').symm.trans
      ((congrArg (X.δ 0) hτ'₂).trans α.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ').symm.trans (congrArg (X.δ 0) hτ'₁))
  refine ⟨_, γ, (δ_naturality_apply p 0 τ).trans ((congrArg (S.δ 0) hτ).trans hu₀), e, ?_⟩
  have he : p.app _ e.edge = yonedaEquiv (lift (SSet.const k₁) (𝟙 Δ[1]) ≫ H) :=
    (δ_naturality_apply p 0 τ').trans ((congrArg (S.δ 0) hτ').trans hl₀)
  have hinv : X.IsInvertibleEdge e.edge := hp.isInvertibleEdge_of_map (he ▸ by
    obtain ⟨I⟩ := (hH k₁).nonempty_invStruct
    exact ⟨I.ofEq rfl⟩)
  exact ⟨((InfinityCat.isInvertibleEdge_iff_edge e).2 hinv).nonempty_invStruct, he⟩

end SSet.leftFibrations
