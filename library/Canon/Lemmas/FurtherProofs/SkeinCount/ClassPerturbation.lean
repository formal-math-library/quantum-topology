/-
Perturbations given class by class.
-/
import Canon.Lemmas.BareCurves.CloseClass
import Canon.Lemmas.BareCurves.Domains.ExactChange

/-!
# Perturbations given class by class

A perturbation is given for the bare maps of all classes.  The class of a bare map is locally
constant, so the maps of different classes can be perturbed independently of each other.

## Main results

* `Supplements.eventually_hasClass_approach`: bare maps that tend to another have its class.
* `Supplements.exists_perturbation_forall_hasClass`: one perturbation from one for each class.
-/

open AlgebraicTopology BareCurves Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace Supplements

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [T4Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X}

variable (E) in
include E in
/-- **The class of a bare map is locally constant**: bare maps that tend to `u` off finitely many
points have its class from some point on. -/
theorem eventually_hasClass_approach (hi : IsClosedEmbedding i) (u : BareMap (range i))
    (P : Finset u.carrier) : ∀ᶠ q in u.approach P, ∀ A,
      HasClass (range i) q.1.toFun A ↔ HasClass (range i) u.toFun A := by
  obtain ⟨Q, -, hQ⟩ := u.exists_map_approach_le P
  obtain ⟨W, hW, hPW, U, hU, huU, h⟩ :=
    exists_hasClass_of_isCloseOff E (EuclideanSpace ℝ (Fin 3)) hi u Q
  refine hQ (eventually_map.2 ?_ : ∀ᶠ v in (u.exactApproach Q).map Sigma.fst, ∀ A,
    HasClass (range i) v.toFun A ↔ HasClass (range i) u.toFun A)
  filter_upwards [(hasBasis_approach u Q).mem_of_mem (i := (W, U)) ⟨⟨hW, hPW⟩, hU, huU⟩]
    with q hq A
  refine ⟨h q.1 q.2 hq A, fun hA => ?_⟩
  obtain ⟨B, hB, -⟩ := existsUnique_hasClass q.1.continuous_toFun q.1.mapsTo_boundary
  rwa [(existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary).unique hA (h q.1 q.2 hq B hB)]

/-- **Perturbations class by class.**  For perturbations `Λ A`, one for each class `A`, with the
same number of branches and with one compact support, there is one perturbation with the branches of
`Λ A` at the bare maps of class `A`. -/
theorem exists_perturbation_forall_hasClass {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (hi : IsClosedEmbedding i)
    (Λ : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2 →
      Perturbation σ J (range i)) {N : ℕ} (hN : ∀ A, (Λ A).number = N)
    (hK : ∃ K, IsCompact K ∧ Disjoint K (range i) ∧
      ∀ A u k p, ∀ x ∉ K, (Λ A).branch u k p x = J x) :
    ∃ (Λ' : Perturbation σ J (range i)) (e : ∀ A, Fin Λ'.number ≃ Fin (Λ A).number),
      ∀ A u, HasClass (range i) u.toFun A → ∀ k, Λ'.branch u k = (Λ A).branch u (e A k) := by
  choose c hc huniq using fun u : BareMap (range i) =>
    existsUnique_hasClass u.continuous_toFun u.mapsTo_boundary
  let e : ∀ A, Fin N ≃ Fin (Λ A).number := fun A => finCongr (hN A).symm
  have hbr : ∀ v A, HasClass (range i) v.toFun A → ∀ k : Fin N,
      (Λ (c v)).branch v (e _ k) = (Λ A).branch v (e A k) := fun v A hA k => by
    obtain rfl := huniq v A hA
    rfl
  refine ⟨
    { isTamed := (Λ 0).isTamed
      number := N
      number_pos := hN 0 ▸ (Λ 0).number_pos
      branch := fun u k => (Λ (c u)).branch u (e _ k)
      contMDiff := fun u k => (Λ (c u)).contMDiff u _
      isTamed_branch := fun u k => (Λ (c u)).isTamed_branch u _
      exists_support := by
        obtain ⟨K, hK, hKL, h⟩ := hK
        exact ⟨K, hK, hKL, fun u k => h _ u _⟩
      branch_isomorphic := fun u v f hf h => by
        have hv := hc u
        rw [← h, hasClass_comp_iff hf] at hv
        obtain ⟨π, hπ⟩ := (Λ (c u)).branch_isomorphic u v f hf h
        exact ⟨(e (c u)).trans (π.trans (e (c u)).symm), fun k p x => by
          simpa [hbr v _ hv] using hπ (e (c u) k) p x⟩
      continuity := fun u P O hO hPO ε hε => by
        filter_upwards [(Λ (c u)).continuity u P O hO hPO ε hε,
          eventually_hasClass_approach E hi u P] with q hq h1 hq'
        obtain ⟨π, hπ⟩ := hq hq'
        exact ⟨(e (c u)).trans (π.trans (e (c u)).symm), fun k p hp x => by
          simpa [hbr q.1 _ ((h1 _).2 (hc u))] using hπ (e (c u) k) p hp x⟩ },
    e, fun A u hA k => hbr u A hA k⟩

end Supplements

end
