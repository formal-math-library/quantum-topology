/-
Moving cycles of an infinite cyclic covering off one another downstairs.
-/
import Canon.Lemmas.Knot.Blanchfield.GeneralPosition

/-!
# Cycles avoiding one another

A cycle whose image avoids a closed set can be subdivided and straightened within its class
without meeting that set, and a cycle can be moved within its class off finitely many radial
edges.  Hence two disjoint pairs of cycles are joined by a zigzag of disjoint pairs in the same
classes.

## Main results

* `Knot.exists_avoiding_cycles`: the zigzag.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology LaurentPolynomial Metric
  SingularSubdivision RadialStraightening
open scoped Manifold Topology

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {E : Type} [TopologicalSpace E] {p : E → K.complement} {t : E ≃ₜ E}

/-- A cycle that avoids a closed set is homologous to a cycle of radial edges with vertices in a
finite set that avoids it as well. -/
theorem exists_radial_cycle_avoiding (cov : IsCoveringMap p) {β : singularChain E 1}
    (hβ : singularChainBoundary E 1 β = 0) {C : Set (EuclideanSpace ℝ (Fin 4))} (hC : IsClosed C)
    (hβC : ∀ σ ∈ β.support, ∀ x,
      complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) ∉ C) :
    ∃ (β' : singularChain E 1) (F : Finset (EuclideanSpace ℝ (Fin 4))),
    singularChainBoundary E 1 β' = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β')
      = cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm β) ∧
    ∀ σ ∈ β'.support,
      (∀ x, complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) ∉ C) ∧
      ∃ w : Fin 2 → EuclideanSpace ℝ (Fin 4), (∀ i, w i ∈ F) ∧ ∀ x,
        complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)) =
          radial (∑ i, x.1 i • w i) := by
  classical
  obtain ⟨N, hN⟩ := exists_ball_Sd_iterate cov
    (SingularSubdivision.chainEquiv (TopCat.of E) 1 β) hC fun τ hτ x => by
      obtain ⟨σ, rfl⟩ := (simplexEquiv (TopCat.of E) 1).surjective τ
      exact hβC σ ((mem_support_chainEquiv (TopCat.of E) 1 β σ).2 hτ) x
  have hst : ∀ τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 β)).support,
      ∃ H, IsStraightening (fun e => complementInclusion K (p e)) id τ H := by
    intro τ hτ
    obtain ⟨u, r, hsub, -, hmem⟩ := hN N le_rfl τ hτ
    exact exists_isStraightening cov isEmbedding_complementInclusion norm_complementInclusion
      (convex_ball u r) (fun v hv => hsub hv) hmem fun i => hmem _
  obtain ⟨hcyc, hcls⟩ := straighten_Sd_iterate_cycle cov hβ hst
  refine ⟨_, ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 β)).support.biUnion
    fun τ : C(Splx 1, E) =>
      Finset.univ.image fun i => complementInclusion K (p (τ (stdSimplex.vertex i))),
    hcyc, hcls, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial hst hσ
  obtain ⟨u, r, -, hC', hmem⟩ := hN N le_rfl τ hτ
  refine ⟨fun x => ?_, _, fun i => Finset.mem_biUnion.2
    ⟨τ, hτ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, hqτ⟩
  rw [hqτ x]
  exact hC' _ ((convex_ball u r).sum_mem (fun i _ => x.2.1 i) x.2.2 fun i _ => hmem _)

/-- A cycle is homologous to one missing all radial edges with vertices in a given finite set. -/
theorem exists_cycle_disjoint_radial (cov : IsCoveringMap p) {α : singularChain E 1}
    (hα : singularChainBoundary E 1 α = 0) (F : Finset (EuclideanSpace ℝ (Fin 4))) :
    ∃ α' : singularChain E 1, singularChainBoundary E 1 α' = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α')
      = cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm α) ∧
    ∀ σ ∈ α'.support, ∀ ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌,
      (∃ w : Fin 2 → EuclideanSpace ℝ (Fin 4), (∀ i, w i ∈ F) ∧ ∀ x,
        complementInclusion K (p (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ x)) =
          radial (∑ i, x.1 i • w i)) →
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ)) := by
  classical
  obtain ⟨N, hN⟩ := exists_ball_Sd_iterate cov
    (SingularSubdivision.chainEquiv (TopCat.of E) 1 α) isClosed_empty fun _ _ _ => id
  choose ctr rad hsub _ hball using hN N le_rfl
  obtain ⟨g, hgball, hgen⟩ := exists_generic_move
    (fun (e : {τ // τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 α)).support})
      i => complementInclusion K (p (e.1 (stdSimplex.vertex i))))
    (fun e => ctr e.1 e.2) (fun e => rad e.1 e.2) (fun e i => hball e.1 e.2 _) F
  have hst : ∀ τ ∈ ((Sd E 1)^[N] (SingularSubdivision.chainEquiv (TopCat.of E) 1 α)).support,
      ∃ H, IsStraightening (fun e => complementInclusion K (p e)) g τ H := fun τ hτ =>
    exists_isStraightening cov isEmbedding_complementInclusion norm_complementInclusion
      (convex_ball _ _) (fun v hv => hsub τ hτ hv) (hball τ hτ) fun i => hgball ⟨τ, hτ⟩ i
  obtain ⟨hcyc, hcls⟩ := straighten_Sd_iterate_cycle cov hα hst
  refine ⟨_, hcyc, hcls, fun σ hσ ρ ⟨w, hw, hρ⟩ => ?_⟩
  obtain ⟨τ, hτ, hqτ⟩ := exists_apply_eq_radial hst hσ
  refine disjoint_of_isGeneric (hgen ⟨τ, hτ⟩ _ fun i => ?_) (fun x => ?_) hqτ hρ
  · fin_cases i <;> exact hw _
  · exact (hsub τ hτ ((convex_ball _ _).sum_mem (fun i _ => x.2.1 i) x.2.2
      fun i _ => hgball ⟨τ, hτ⟩ i)).1

/-- **Moving cycles off one another.**  Two pairs of cycles with disjoint images downstairs are
joined, within the classes of the cycles, by a zigzag of pairs with disjoint images. -/
theorem exists_avoiding_cycles (hp : IsInfiniteCyclicCovering p t)
    (α α₂ β β₂ : singularChain E 1) (hα : singularChainBoundary E 1 α = 0)
    (hβ : singularChainBoundary E 1 β = 0) (hβ₂ : singularChainBoundary E 1 β₂ = 0)
    (hd : ∀ σ ∈ α.support, ∀ ρ ∈ β.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ)))
    (hd₂ : ∀ σ ∈ α₂.support, ∀ ρ ∈ β₂.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) :
    ∃ α₁ β₁ β₃ : singularChain E 1,
    singularChainBoundary E 1 α₁ = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm α₁)
      = cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm α) ∧
    singularChainBoundary E 1 β₁ = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β₁)
      = cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm β) ∧
    singularChainBoundary E 1 β₃ = 0 ∧
    cycleClass ℤ (singularChainComplexB ℤ E) 1 ((singularChainLinearEquivFinsupp ℤ E 1).symm β₃)
      = cycleClass ℤ (singularChainComplexB ℤ E) 1
        ((singularChainLinearEquivFinsupp ℤ E 1).symm β₂) ∧
    (∀ σ ∈ α.support, ∀ ρ ∈ β₁.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
    (∀ σ ∈ α₁.support, ∀ ρ ∈ β₁.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
    (∀ σ ∈ α₁.support, ∀ ρ ∈ β₃.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) ∧
    ∀ σ ∈ α₂.support, ∀ ρ ∈ β₃.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ)) := by
  obtain ⟨cov, -⟩ := hp
  let q : E → EuclideanSpace ℝ (Fin 4) := fun e => complementInclusion K (p e)
  have hq : Continuous q := (complementInclusion K).continuous.comp cov.continuous
  let img : singularChain E 1 → Set (EuclideanSpace ℝ (Fin 4)) := fun γ =>
    ⋃ σ ∈ γ.support, Set.range fun x => q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ x)
  have himg : ∀ γ : singularChain E 1, IsClosed (img γ) := fun γ =>
    (γ.support.isCompact_biUnion fun σ _ => isCompact_range (hq.comp
      (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ).continuous)).isClosed
  have hout : ∀ {γ δ : singularChain E 1}, (∀ σ ∈ γ.support, ∀ ρ ∈ δ.support,
      Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
        (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ))) →
      ∀ ρ ∈ δ.support, ∀ x, q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ x) ∉ img γ := by
    intro γ δ h ρ hρ x hx
    simp only [img, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨σ, hσ, y, hy⟩ := hx
    exact Set.disjoint_left.1 (h σ hσ ρ hρ) ⟨_, ⟨y, rfl⟩, rfl⟩
      ⟨_, ⟨x, rfl⟩, (isEmbedding_complementInclusion.injective hy).symm⟩
  obtain ⟨β₁, F₁, hβ₁, hβ₁', hF₁⟩ :=
    exists_radial_cycle_avoiding cov hβ (himg α) (hout hd)
  obtain ⟨β₃, F₃, hβ₃, hβ₃', hF₃⟩ :=
    exists_radial_cycle_avoiding cov hβ₂ (himg α₂) (hout hd₂)
  classical
  obtain ⟨α₁, hα₁, hα₁', hdisj⟩ := exists_cycle_disjoint_radial cov hα (F₁ ∪ F₃)
  have hin : ∀ {γ δ : singularChain E 1}, (∀ ρ ∈ δ.support, ∀ x,
      q (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ x) ∉ img γ) →
      ∀ σ ∈ γ.support, ∀ ρ ∈ δ.support,
        Disjoint (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) σ))
          (p '' Set.range (TopCat.toSSetObjEquiv (TopCat.of E) (op ⦋1⦌) ρ)) := by
    intro γ δ h σ hσ ρ hρ
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩ ⟨_, ⟨x, rfl⟩, hxy⟩
    exact h ρ hρ x (Set.mem_biUnion hσ ⟨y, congrArg (complementInclusion K) hxy.symm⟩)
  refine ⟨α₁, β₁, β₃, hα₁, hα₁', hβ₁, hβ₁', hβ₃, hβ₃', hin fun ρ hρ => (hF₁ ρ hρ).1,
    fun σ hσ ρ hρ => hdisj σ hσ ρ ?_, fun σ hσ ρ hρ => hdisj σ hσ ρ ?_,
    hin fun ρ hρ => (hF₃ ρ hρ).1⟩
  · exact (hF₁ ρ hρ).2.imp fun w h => ⟨fun i => Finset.mem_union_left _ (h.1 i), h.2⟩
  · exact (hF₃ ρ hρ).2.imp fun w h => ⟨fun i => Finset.mem_union_right _ (h.1 i), h.2⟩

end Knot
