/-
Points of given infinite sets in general position on a compact Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.Diag.GeneralPosition.Basic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.CanonicalDegree

/-!
# Points of infinite sets in general position

A non-zero holomorphic form on a connected compact Riemann surface has finitely many zeros.  So
from finitely many infinite sets, arcs for instance, points can be chosen one after the other such
that any of them, as many as the genus, are in general position.

## Main results

* `FurtherTheory.FloerNaturality.finite_setOf_coefficient_eq_zero`: the zeros of a form.
* `FurtherTheory.FloerNaturality.exists_forall_isInGeneralPosition`: the choice of points.
-/

open Set Function Module RiemannSurface StableMappingClass.Moduli FloerAnalysis.Diag

open scoped Manifold ContDiff

namespace FurtherTheory.FloerNaturality

/-- Let the vectors `L x` in every proper subspace be those of finitely many `x`.  Then finitely
many infinite sets have points such that any of their vectors are independent, up to as many as
the dimension. -/
private theorem exists_forall_linearIndepOn {K V X ι : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {L : X → V}
    (hL : ∀ W : Submodule K V, W ≠ ⊤ → {x | L x ∈ W}.Finite) {U : ι → Set X}
    (hU : ∀ i, (U i).Infinite) (s : Finset ι) :
    ∃ q : ι → X, (∀ i, q i ∈ U i) ∧
      ∀ T ⊆ s, T.card ≤ finrank K V → LinearIndepOn K (L ∘ q) (T : Set ι) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun i => (hU i).nonempty.some, fun i => (hU i).nonempty.some_mem, fun T hT _ => ?_⟩
    rw [Finset.subset_empty.1 hT, Finset.coe_empty]
    exact linearIndepOn_empty K _
  | insert j s hj ih =>
    obtain ⟨q, hq, hind⟩ := ih
    have hfin : (⋃ T ∈ {T ∈ s.powerset | T.card < finrank K V},
        {x | L x ∈ Submodule.span K (L ∘ q '' (T : Set ι))}).Finite := by
      refine Finset.finite_toSet _ |>.biUnion fun T hT => hL _ fun h => ?_
      have h1 := finrank_span_finset_le_card (R := K) (T.image (L ∘ q))
      rw [Finset.coe_image, Set.finrank, h, finrank_top] at h1
      exact absurd (Finset.mem_filter.1 hT).2 (h1.trans Finset.card_image_le).not_gt
    obtain ⟨x, hx, hxb⟩ := ((hU j).sdiff hfin).nonempty
    have hcongr : ∀ T : Finset ι, j ∉ T → EqOn (L ∘ q) (L ∘ update q j x) T := fun T hT i hi =>
      congrArg L (update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hi) hT) x q).symm
    refine ⟨update q j x, fun i => ?_, fun T hT hcard => ?_⟩
    · rcases eq_or_ne i j with rfl | hi
      · rwa [update_self]
      · rw [update_of_ne hi]
        exact hq i
    have hsub : T.erase j ⊆ s := Finset.subset_insert_iff.1 hT
    by_cases hjT : j ∈ T
    · have hlt := (Finset.card_erase_lt_of_mem hjT).trans_le hcard
      have hjE := hcongr _ (Finset.notMem_erase j T)
      rw [← Finset.insert_erase hjT, Finset.coe_insert]
      refine ((hind _ hsub hlt.le).congr hjE).insert fun h => hxb ?_
      rw [comp_apply, update_self, ← hjE.image_eq] at h
      exact mem_iUnion₂.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hsub, hlt⟩, h⟩
    · rw [Finset.erase_eq_of_notMem hjT] at hsub
      exact (hind T hsub hcard).congr (hcongr T hjT)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  [ConnectedSpace S] {d : ℕ}

/-- A non-zero holomorphic form has finitely many zeros. -/
theorem finite_setOf_coefficient_eq_zero {θ : atlas ℂ S → ℂ → ℂ}
    (hθ : θ ∈ holomorphicOneForms S) (hne : θ ≠ 0) :
    {x | θ (chartMem x) (chartAt ℂ x x) = 0}.Finite := by
  refine ((isMeromorphicFamily_of_mem hθ).finite_formOrder_ne_zero fun x h =>
    hne (eq_zero_of_formOrder_eq_top hθ h)).subset fun x hx h => ?_
  have ha : AnalyticAt ℂ (θ (chartMem x)) (chartAt ℂ x x) :=
    (hθ (chartMem x) (chartMem x)).1.analyticAt
      ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
  obtain ⟨c, hc0, hc⟩ := tendsto_ne_zero_of_meromorphicOrderAt_eq_zero ha.meromorphicAt h
  refine hc0 (tendsto_nhds_unique hc ?_)
  rw [← show θ (chartMem x) (chartAt ℂ x x) = 0 from hx]
  exact ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- **Finitely many infinite sets have points in general position.** -/
theorem exists_forall_isInGeneralPosition {ι : Type*} [Finite ι]
    (hd : finrank ℂ (holomorphicOneForms S) = d) {U : ι → Set S} (hU : ∀ i, (U i).Infinite) :
    ∃ q : ι → S, (∀ i, q i ∈ U i) ∧
      ∀ c : Fin d → ι, Injective c → IsInGeneralPosition (q ∘ c) := by
  classical
  have := Fintype.ofFinite ι
  let Ω := holomorphicOneForms S
  let L : S → Dual ℂ Ω := fun x => LinearMap.proj () ∘ₗ formValues fun _ : Unit => x
  have hL : ∀ W : Submodule ℂ (Dual ℂ Ω), W ≠ ⊤ → {x | L x ∈ W}.Finite := fun W hW => by
    obtain ⟨θ, hθ, hθ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := W.dualCoannihilator)
      fun h => hW (by rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), h,
        Submodule.dualAnnihilator_bot])
    exact (finite_setOf_coefficient_eq_zero θ.2 fun h => hθ0 (Subtype.ext h)).subset
      fun x hx => (Submodule.mem_dualCoannihilator _).1 hθ _ hx
  obtain ⟨q, hq, hind⟩ := exists_forall_linearIndepOn hL hU Finset.univ
  refine ⟨q, hq, fun c hc => ?_⟩
  have h1 := hind (Finset.univ.image c) (Finset.subset_univ _) (by
    rw [Finset.card_image_of_injective _ hc, Subspace.dual_finrank_eq]
    simp [Ω, hd])
  rw [Finset.coe_image, Finset.coe_univ, image_univ, linearIndepOn_range_iff hc] at h1
  refine (injective_iff_map_eq_zero _).2 fun θ hθ =>
    (forall_dual_apply_eq_zero_iff ℂ θ).1 fun f => ?_
  have hker : Submodule.span ℂ (range ((L ∘ q) ∘ c)) ≤ LinearMap.ker (Dual.eval ℂ Ω θ) :=
    Submodule.span_le.2 (range_subset_iff.2 fun k => congrFun hθ k)
  rw [h1.span_eq_top_of_card_eq_finrank' (by simp [Ω, hd])] at hker
  exact hker Submodule.mem_top

end FurtherTheory.FloerNaturality
