/-
Families of equations which differ by small multiples of terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Families which differ by terms

Multiples of finitely many terms are added to the perturbations of a family, again and again.  The
norms of the values of the sums stay below a given bound.

## Main definitions

* `FurtherProofs.PropertyP.Perturbation.IsBoundedBy P b`: the norms of the values of `P` are at
  most `b`.
* `FurtherProofs.PropertyP.IsTermChange S P ρ K b P'`: the families `P'` which differ from `P` by
  terms in the set `S`.

## Main results

* `FurtherProofs.PropertyP.IsTermChange.eventually_termFamily`: small multiples of further terms.
* `FurtherProofs.PropertyP.IsTermChange.exists_isPerturbationPath`: they are families again.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

namespace Perturbation

variable {P : Perturbation (I := I) e q} {b : ℝ≥0}

/-- The norms of the values of the perturbation are at most `b`. -/
def IsBoundedBy (P : Perturbation (I := I) e q) (b : ℝ≥0) : Prop :=
  ∀ ⦃A⦄, IsConnection I q A → eLpNorm (selfDualForm (P.toFun A)) 2 (frameVolume e) ≤ b

/-- Perturbations on sets of finite volume are bounded. -/
theorem exists_isBoundedBy (hP : frameVolume e P.support ≠ ⊤) : ∃ b, P.IsBoundedBy b := by
  set S := toMeasurable (frameVolume e) P.support
  have hS : eLpNorm (S.indicator fun _ => (P.bound : ℝ)) 2 (frameVolume e) ≠ ⊤ :=
    (memLp_indicator_const 2 (measurableSet_toMeasurable _ _) _
      (Or.inr (by rwa [measure_toMeasurable]))).2.ne
  lift eLpNorm (S.indicator fun _ => (P.bound : ℝ)) 2 (frameVolume e) to ℝ≥0 using hS with b hb
  refine ⟨b, fun A hA => ?_⟩
  rw [hb]
  refine eLpNorm_mono fun x => ?_
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx, Real.norm_of_nonneg P.bound.coe_nonneg]
    exact_mod_cast (enorm_selfDualForm_le (P.toFun A) x).trans (P.formSize_le x hA)
  · have h2 : selfDualForm (P.toFun A) x = 0 := by
      ext i : 1
      exact Fin.cases rfl (fun i => P.eq_zero i fun h => hx (subset_toMeasurable _ _ h)) i
    rw [h2, norm_zero]
    exact norm_nonneg _

theorem IsBoundedBy.add_smul (hP : P.IsBoundedBy b) {R : Perturbation (I := I) e q} {β : ℝ≥0}
    (hR : R.IsBoundedBy β) (c : ℝ) : (c • R + P).IsBoundedBy (b + ‖c‖₊ * β) := fun A hA => by
  have hc : ∀ Q : Perturbation (I := I) e q,
      AEStronglyMeasurable (selfDualForm (Q.toFun A)) (frameVolume e) := fun Q =>
    (continuous_selfDualForm fun i => (Q.contMDiff i hA).continuous).aestronglyMeasurable
  have h1 : selfDualForm ((c • R + P).toFun A) =
      c • selfDualForm (R.toFun A) + selfDualForm (P.toFun A) := funext fun x => by
    rw [add_toFun, smul_toFun, selfDualForm_add, selfDualForm_smul]
    rfl
  rw [h1, add_comm b]
  push_cast
  refine (eLpNorm_add_le ((hc R).const_smul c) (hc P) one_le_two).trans (add_le_add ?_ (hP hA))
  rw [eLpNorm_const_smul]
  exact mul_le_mul_right (hR hA) _

theorem IsBoundedBy.congr (hP : P.IsBoundedBy b) {P' : Perturbation (I := I) e q}
    (h : ∀ {A}, IsConnection I q A → P'.toFun A = P.toFun A) : P'.IsBoundedBy b := fun A hA => by
  rw [h hA]
  exact hP hA

/-- The norm of a sum of terms. -/
theorem IsBoundedBy.addTerms {ν : Type*} [Fintype ν] {R : ν → Perturbation (I := I) e q}
    {β : ν → ℝ≥0} (hP : P.IsBoundedBy b) (hR : ∀ m, (R m).IsBoundedBy (β m)) (w : ν → ℝ) :
    (P.addTerms R w).IsBoundedBy (b + ∑ m, ‖w m‖₊ * β m) := by
  have h : ∀ l : List ν, (l.foldr (fun m P' => w m • R m + P') P).IsBoundedBy
      (b + (l.map fun m => ‖w m‖₊ * β m).sum) := fun l => by
    induction l with
    | nil => simpa using hP
    | cons m l ih =>
      rw [List.map_cons, List.sum_cons, add_comm (‖w m‖₊ * β m), ← add_assoc]
      exact ih.add_smul (hR m) (w m)
  rw [← Finset.sum_map_toList]
  exact h _

end Perturbation

section Path

variable {κ T : Type*} [Fintype κ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : T → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → T → ℝ}

/-- The perturbations of a path with parameters in a compact set are bounded. -/
theorem IsPerturbationPath.exists_isBoundedBy (hP : IsPerturbationPath P Q c) {K : Set T}
    (hK : IsCompact K) (hv : ∀ t, frameVolume e (P t).support ≠ ⊤) :
    ∃ b, ∀ t ∈ K, (P t).IsBoundedBy b := by
  choose β hβ using fun m => Perturbation.exists_isBoundedBy (hP.support_ne_top m)
  obtain ⟨b, hb⟩ := Perturbation.exists_isBoundedBy (hv 0)
  have h1 : Continuous fun t => b + ∑ m, ‖c m t - c m 0‖₊ * β m := by
    have h2 := fun m => (hP.contDiff m).continuous
    fun_prop
  obtain ⟨B, hB⟩ := (hK.image h1).bddAbove
  refine ⟨B, fun t ht A hA => ?_⟩
  rw [hP.toFun_eq 0 t hA, ← Perturbation.addTerms_toFun (P := P 0) (R := Q)
    (w := fun m => c m t - c m 0)]
  exact (hb.addTerms hβ _ hA).trans (ENNReal.coe_le_coe.2 (hB (mem_image_of_mem _ ht)))

/-- The perturbation `P` and the multiples `w R` of the terms `R`. -/
def Perturbation.addSum (P : Perturbation (I := I) e q) (w : FiniteTerm I e q →₀ ℝ) :
    Perturbation (I := I) e q :=
  P.addTerms (fun m : w.support => m.1.1) fun m => w m

theorem Perturbation.addSum_toFun (P : Perturbation (I := I) e q) (w : FiniteTerm I e q →₀ ℝ)
    (A : Fin 4 → M → ℍ[ℝ]) : (P.addSum w).toFun A =
      P.toFun A + Finsupp.linearCombination ℝ (fun R : FiniteTerm I e q => R.1.toFun A) w := by
  rw [addSum, addTerms_toFun, Finsupp.linearCombination_apply, Finsupp.sum,
    ← Finset.sum_coe_sort w.support fun R => w R • R.1.toFun A]

/-- **Families which differ from `P`** by multiples of finitely many terms in the set `S`, with the
factor `ρ`, and whose values with parameters in `K` have norms less than `b`. -/
structure IsTermChange (S : Set (FiniteTerm I e q)) (P : T → Perturbation (I := I) e q) (ρ : T → ℝ)
    (K : Set T) (b : ℝ≥0) (P' : T → Perturbation (I := I) e q) : Prop where
  hasCompactDomain (t : T) : (P' t).HasCompactDomain
  exists_isBoundedBy : ∃ a < b, ∀ t ∈ K, (P' t).IsBoundedBy a
  exists_support_subset : ∃ F : Finset (FiniteTerm I e q), ↑F ⊆ S ∧
    ∀ t, (P' t).support ⊆ (P t).support ∪ ⋃ R ∈ F, R.1.support
  exists_toFun_eq : ∃ w : FiniteTerm I e q →₀ ℝ, ↑w.support ⊆ S ∧
    ∀ t {A}, IsConnection I q A → (P' t).toFun A = ((P t).addSum (ρ t • w)).toFun A

namespace IsTermChange

variable {S : Set (FiniteTerm I e q)} {ρ : T → ℝ} {K : Set T} {b : ℝ≥0}
  {P' : T → Perturbation (I := I) e q}

omit [NormedAddCommGroup T] [NormedSpace ℝ T] in
theorem refl (hP : ∀ t, (P t).HasCompactDomain) (hb : ∃ a < b, ∀ t ∈ K, (P t).IsBoundedBy a) :
    IsTermChange S P ρ K b P where
  hasCompactDomain := hP
  exists_isBoundedBy := hb
  exists_support_subset := ⟨∅, by simp, by simp⟩
  exists_toFun_eq := ⟨0, by simp, fun t A _ => by simp [Perturbation.addSum_toFun]⟩

omit [NormedSpace ℝ T] in
/-- **Small multiples of further terms** may be added. -/
theorem eventually_termFamily (h : IsTermChange S P ρ K b P') (hK : IsCompact K)
    (hρ : Continuous ρ) (hS : ∀ R ∈ S, R.1.HasCompactDomain) {F : Finset (FiniteTerm I e q)}
    (hF : ↑F ⊆ S) : ∀ᶠ w in 𝓝 (0 : F → ℝ),
      IsTermChange S P ρ K b fun t => termFamily P' (fun m : F => m.1.1) ρ (w, t) := by
  classical
  obtain ⟨a, hab, ha⟩ := h.exists_isBoundedBy
  obtain ⟨F', hF', hsupp⟩ := h.exists_support_subset
  obtain ⟨w', hw', hfun⟩ := h.exists_toFun_eq
  choose β hβ using fun m : F => Perturbation.exists_isBoundedBy m.1.2
  obtain ⟨B, hB⟩ := (hK.image hρ.nnnorm).bddAbove
  have h1 : ∀ᶠ w : F → ℝ in 𝓝 0, a + ∑ m, B * ‖w m‖₊ * β m < b := by
    refine ContinuousAt.eventually_lt (g := fun _ => b) (Continuous.continuousAt ?_)
      continuousAt_const (by simpa)
    fun_prop
  filter_upwards [h1] with w hw
  refine ⟨fun t => (h.hasCompactDomain t).addTerms fun m => hS _ (hF m.2), ⟨_, hw, fun t ht A hA =>
    ((ha t ht).addTerms hβ _ hA).trans (ENNReal.coe_le_coe.2 (add_le_add_right
      (Finset.sum_le_sum fun m _ => mul_le_mul_left ?_ _) _))⟩, ⟨F' ∪ F, ?_, fun t => ?_⟩,
    w' + ∑ m, .single m.1 (w m), ?_, fun t A hA => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, nnnorm_mul]
    exact mul_le_mul_left (hB (mem_image_of_mem _ ht)) _
  · rw [Finset.coe_union]
    exact union_subset hF' hF
  · refine Perturbation.support_addTerms_subset.trans (union_subset ((hsupp t).trans
      (union_subset_union_right _ (biUnion_mono (fun R hR => Finset.mem_union_left _ hR)
        fun _ _ => subset_rfl))) (iUnion_subset fun m => ?_))
    exact subset_union_of_subset_right (subset_biUnion_of_mem
      (u := fun R : FiniteTerm I e q => R.1.support) (Finset.mem_union_right F' m.2)) _
  · refine fun R hR => by_contra fun hRS => ?_
    rw [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.finsetSum_apply,
      Finsupp.notMem_support_iff.1 fun h => hRS (hw' h), zero_add] at hR
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hR
    exact hRS ((Finsupp.single_apply_ne_zero.1 hm).1 ▸ hF m.2)
  · simp only [termFamily, Perturbation.addTerms_toFun, hfun t hA, Perturbation.addSum_toFun,
      map_smul, map_add, map_sum, Finsupp.linearCombination_single, smul_add, Finset.smul_sum,
      add_assoc, Pi.smul_apply, smul_assoc]

/-- **They are families again**, which are given by the same perturbations and terms. -/
theorem exists_isPerturbationPath (h : IsTermChange S P ρ K b P') (hP : IsPerturbationPath P Q c)
    {n : ℕ∞} (hc : ∀ m, ContDiff ℝ n (c m)) (hρ : ContDiff ℝ n ρ) (hn : 1 ≤ n) :
    ∃ (m : ℕ) (Q' : Fin m → Perturbation (I := I) e q) (c' : Fin m → T → ℝ),
      IsPerturbationPath P' Q' c' ∧ (∀ i, ContDiff ℝ n (c' i)) ∧
        ∀ i, Q' i ∈ range Q ∪ (fun R : FiniteTerm I e q => R.1) '' S := by
  obtain ⟨w, hw, hfun⟩ := h.exists_toFun_eq
  set σ := (Fintype.equivFin (κ ⊕ w.support)).symm
  set c' : κ ⊕ w.support → T → ℝ := Sum.elim c fun m t => ρ t * w m
  set Q' : κ ⊕ w.support → Perturbation (I := I) e q := Sum.elim Q fun m => m.1.1
  have hc' : ∀ i, ContDiff ℝ n (c' i) := Sum.rec hc fun m => hρ.mul contDiff_const
  refine ⟨_, Q' ∘ σ, c' ∘ σ, ⟨fun t t' A hA => ?_, fun i => (hc' _).of_le (mod_cast hn),
    fun i => ?_⟩, fun i => hc' _, fun i => ?_⟩
  · have h1 : ∑ i, ((c' ∘ σ) i t' - (c' ∘ σ) i t) • ((Q' ∘ σ) i).toFun A =
        ∑ i, (c' i t' - c' i t) • (Q' i).toFun A :=
      σ.sum_comp fun i => (c' i t' - c' i t) • (Q' i).toFun A
    rw [h1, hfun t hA, hfun t' hA, Perturbation.addSum_toFun, Perturbation.addSum_toFun,
      hP.toFun_eq t t' hA, Fintype.sum_sum_type, map_smul, map_smul,
      Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.sum_coe_sort w.support fun R => w R • R.1.toFun A]
    simp only [c', Q', Sum.elim_inl, Sum.elim_inr, sub_smul, mul_smul, Finset.sum_sub_distrib,
      Finset.smul_sum]
    abel
  · exact (σ i).rec (motive := fun i => frameVolume e (Q' i).support ≠ ⊤) hP.support_ne_top
      fun m => m.1.2
  · exact (σ i).rec (motive := fun i => Q' i ∈ range Q ∪ (fun R : FiniteTerm I e q => R.1) '' S)
      (fun m => .inl ⟨m, rfl⟩) fun m => .inr ⟨m.1, hw m.2, rfl⟩

end IsTermChange

end Path

end FurtherProofs.PropertyP
