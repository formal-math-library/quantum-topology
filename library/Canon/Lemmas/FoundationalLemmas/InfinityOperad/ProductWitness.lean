import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.Lemmas.FoundationalLemmas.InfinityOperad.FourCocycles
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# Products with a highly connected space

The projection `N(Fin_*) × K(ZMod 2, 4) ⟶ N(Fin_*)` has coCartesian lifts of all maps, realises
every family of colours, and lets the boundaries of the two lowest dimensions that occur in
relative products be filled. It is not an ∞-operad, as its fibre over `⟨0⟩` is not contractible.

## Main results

* `FoundationalLemmas.InfinityOperad.exists_lift_product`, `exists_projections_product`.
* `FoundationalLemmas.InfinityOperad.exists_fillers_of_le`.
* `FoundationalLemmas.InfinityOperad.quasicategory_product`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.InfinityOperad

open InfinityCat

/-- The product of `N(Fin_*)` with the space of normalised cocycles of degree four. -/
abbrev productTotal : SSet.{0} := NFin.{0} ⊗ fourCocycles

/-- The projection of the product to `N(Fin_*)`. -/
abbrev productProj : productTotal ⟶ NFin.{0} := fst _ _

/-- The product is a quasicategory. -/
theorem quasicategory_product : Quasicategory productTotal := by
  refine ⟨fun n i σ₀ h₀ hn ↦ ?_⟩
  have : Quasicategory NFin.{0} := inferInstanceAs (Quasicategory (nerve FinPtd.{0}))
  have := kanComplex_fourCocycles
  obtain ⟨a, ha⟩ := Quasicategory.hornFilling h₀ hn (σ₀ ≫ fst _ _)
  obtain ⟨b, hb⟩ := KanComplex.hornFilling (σ₀ ≫ snd _ _)
  refine ⟨CartesianMonoidalCategory.lift a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, lift_fst]
    exact ha
  · rw [Category.assoc, lift_snd]
    exact hb

/-- Every edge is coCartesian for the projection. -/
theorem isCoCartesianEdge_product (e : productTotal _⦋1⦌) :
    IsCoCartesianEdge productProj e := by
  intro n σ₀ τ h _
  have := kanComplex_fourCocycles
  obtain ⟨b, hb⟩ := KanComplex.hornFilling (σ₀ ≫ snd _ _)
  refine ⟨CartesianMonoidalCategory.lift τ b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_,
    lift_fst _ _⟩
  · rw [Category.assoc, lift_fst]
    exact h.symm
  · rw [Category.assoc, lift_snd]
    exact hb.symm

/-- Every edge of `N(Fin_*)` has a coCartesian lift at every vertex over its source. -/
theorem exists_lift_product (x : productTotal _⦋0⦌) (g : NFin.{0} _⦋1⦌)
    (hg : NFin.δ 1 g = productProj.app _ x) :
    ∃ e : productTotal _⦋1⦌, productTotal.δ 1 e = x ∧ productProj.app _ e = g ∧
      IsCoCartesianEdge productProj e :=
  ⟨(g, fourCocycles.σ 0 x.2), Prod.ext hg (SSet.δ_comp_σ_succ_apply (n := 0) (i := 0) x.2), rfl,
    isCoCartesianEdge_product _⟩

/-- The space has one vertex. -/
theorem subsingleton_vertices (v w : fourCocycles _⦋0⦌) : v = w :=
  Subtype.ext (funext fun e ↦ by
    have h : ¬ Function.Injective e.toOrderHom := fun hi ↦ by
      have := Fintype.card_le_of_injective _ hi
      simp at this
    rw [v.2.1 e h, w.2.1 e h])

/-- Every family of colours is a family of projections along coCartesian edges. -/
theorem exists_projections_product (n : ℕ) (c : Fin n → productTotal _⦋0⦌)
    (hc : ∀ i, productProj.app _ (c i) = NFin.pt 1) :
    ∃ (x : productTotal _⦋0⦌) (e : Fin n → productTotal _⦋1⦌),
      productProj.app _ x = NFin.pt n ∧ ∀ i, productTotal.δ 1 (e i) = x ∧
        productTotal.δ 0 (e i) = c i ∧ productProj.app _ (e i) = (NFin.rho n i).edge ∧
        IsCoCartesianEdge productProj (e i) :=
  ⟨(NFin.pt n, (0 : cocyclesOn ⦋0⦌)), fun i ↦ ((NFin.rho n i).edge, (0 : cocyclesOn ⦋1⦌)), rfl,
    fun i ↦ ⟨Prod.ext (NFin.rho n i).src_eq (subsingleton_vertices _ _),
      Prod.ext ((NFin.rho n i).tgt_eq.trans (hc i).symm) (subsingleton_vertices _ _), rfl,
      isCoCartesianEdge_product _⟩⟩

/-- For `k ≤ 1` the lifting problems of a relative product over any family of edges can be
solved: the space admits one map only from a simplicial set of dimension at most three. -/
theorem exists_fillers_of_le {n k : ℕ} (hk : k ≤ 1) (ω₀ : (∂Δ[k + 1] : SSet.{0}) ⟶ productTotal)
    (σ : Fin n → ((Λ[k + 2, Fin.last (k + 2)] : SSet.{0}) ⟶ productTotal))
    (τ₀ : Δ[k + 1] ⟶ NFin.{0}) (τ : Fin n → (Δ[k + 2] ⟶ NFin.{0}))
    (h₀ : ∂Δ[k + 1].ι ≫ τ₀ = ω₀ ≫ productProj)
    (h : ∀ i, Λ[k + 2, Fin.last (k + 2)].ι ≫ τ i = σ i ≫ productProj)
    (hτ : ∀ i, stdSimplex.δ (Fin.last (k + 2)) ≫ τ i = τ₀) :
    ∃ ω : Δ[k + 1] ⟶ productTotal, ∂Δ[k + 1].ι ≫ ω = ω₀ ∧ ω ≫ productProj = τ₀ ∧
      ∀ i, ∃ σ' : Δ[k + 2] ⟶ productTotal, Λ[k + 2, Fin.last (k + 2)].ι ≫ σ' = σ i ∧
        σ' ≫ productProj = τ i ∧ stdSimplex.δ (Fin.last (k + 2)) ≫ σ' = ω := by
  refine ⟨CartesianMonoidalCategory.lift τ₀ (zeroMap _), CartesianMonoidalCategory.hom_ext _ _ ?_
      (hom_ext_of_le (by omega) _ _ _), lift_fst _ _,
    fun i ↦ ⟨CartesianMonoidalCategory.lift (τ i) (zeroMap _),
      CartesianMonoidalCategory.hom_ext _ _ ?_ (hom_ext_of_le (by omega) _ _ _), lift_fst _ _, ?_⟩⟩
  · rw [Category.assoc, lift_fst]
    exact h₀
  · rw [Category.assoc, lift_fst]
    exact h i
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, lift_fst, hτ]
    · rw [Category.assoc, lift_snd, lift_snd]
      rfl

end FoundationalLemmas.InfinityOperad
