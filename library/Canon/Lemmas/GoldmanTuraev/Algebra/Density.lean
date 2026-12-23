/-
The classes of a transported exponential expansion are dense.
-/
import Canon.Lemmas.GoldmanTuraev.Algebra.TransportedBracket
import Canon.Lemmas.GoldmanTuraev.ExpansionLeading

/-!
# Density of the transported classes

The values of the exponential expansion span the series up to every degree, so a series of cyclic
words that has zero necklace bracket with the transported class of every element is central.

## Main results

* `GoldmanTuraev.necklaceBracket_eq_zero_of_forall_transClass`.
-/

noncomputable section

namespace GoldmanTuraev

open KV GradedCompletion FreeAlgebra Finset

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

/-- The product of the `e^{xᵢ} - 1` along a word is spanned by values of the exponential
expansion and has the word as leading term. -/
theorem prod_exp_sub_one (z : List (Fin n)) :
    (z.map fun i => exp (Ass.gen i : Ass K (Fin n)) - 1).prod ∈
        Submodule.span K (Set.range fun g : FreeGroup (Fin n) => thetaExp (K := K) g) ∧
      (z.map fun i => exp (Ass.gen i : Ass K (Fin n)) - 1).prod - word z ∈
        degreeGE (gradedPart K (Fin n)) (z.length + 1) := by
  induction z with
  | nil =>
    refine ⟨Submodule.subset_span ⟨1, by simp⟩, ?_⟩
    simp [word]
  | cons i z ih =>
    rw [List.map_cons, List.prod_cons, word, List.map_cons, List.prod_cons, List.length_cons]
    set S := Submodule.span K (Set.range fun g : FreeGroup (Fin n) => thetaExp (K := K) g)
    constructor
    · have hS : S.map (LinearMap.mulLeft K (exp (Ass.gen i : Ass K (Fin n)))) ≤ S := by
        rw [Submodule.map_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        exact Submodule.subset_span
          ⟨FreeGroup.of i * g, show thetaExp _ = _ by rw [map_mul, thetaExp_of]; rfl⟩
      rw [sub_mul, one_mul]
      exact S.sub_mem (hS ⟨_, ih.1, rfl⟩) ih.1
    · set P := (z.map fun i => exp (Ass.gen i : Ass K (Fin n)) - 1).prod
      set r := exp (Ass.gen i : Ass K (Fin n)) - 1 - Ass.gen i with hr
      have hr2 : r ∈ degreeGE (gradedPart K (Fin n)) 2 := by
        refine Ass.mem_degreeGE_iff_coeff.2 fun w hw => ?_
        rw [hr, map_sub, map_sub, Ass.coeff_exp]
        rcases w with - | ⟨y, - | ⟨a, w⟩⟩
        · simp [Ass.coeff_one, Ass.coeff_gen]
        · simp [Finset.sum_range_succ, Ass.coeff_one, Ass.coeff_gen]
        · simp at hw
      have hz : (z.map Ass.gen).prod ∈ degreeGE (gradedPart K (Fin n)) z.length :=
        word_mem_degreeGE z
      have hP : P ∈ degreeGE (gradedPart K (Fin n)) z.length := by
        have := Submodule.add_mem _ (degreeGE_antitone _ (Nat.le_succ _) ih.2) hz
        simpa [P] using this
      have e : (exp (Ass.gen i : Ass K (Fin n)) - 1) * P - Ass.gen i * (z.map Ass.gen).prod =
          r * P + Ass.gen i * (P - (z.map Ass.gen).prod) := by
        simp only [hr, sub_mul, mul_sub]
        abel
      rw [e]
      exact Submodule.add_mem _
        (degreeGE_antitone _ (by omega) (Ass.mul_mem_degreeGE hr2 hP))
        (degreeGE_antitone _ (by omega)
          (Ass.mul_mem_degreeGE (Ass.gen_mem_degreeGE_one i) ih.2))

/-- A functional that sees finitely many degrees and kills the values of the exponential expansion
is zero. -/
theorem eq_zero_of_forall_thetaExp {φ : Ass K (Fin n) →ₗ[K] K} (N : ℕ)
    (hN : ∀ f ∈ degreeGE (gradedPart K (Fin n)) N, φ f = 0)
    (hφ : ∀ g : FreeGroup (Fin n), φ (thetaExp g) = 0) : φ = 0 := by
  suffices h : ∀ k ≤ N, ∀ f ∈ degreeGE (gradedPart K (Fin n)) (N - k), φ f = 0 by
    refine LinearMap.ext fun f => h N le_rfl f ?_
    rw [Nat.sub_self, degreeGE_zero]
    exact Submodule.mem_top
  intro k hk
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    intro f hf
    obtain ⟨m, hm⟩ : ∃ m, N - (k + 1) = m := ⟨_, rfl⟩
    rw [hm] at hf
    let P : (Fin m → Fin n) → Ass K (Fin n) := fun z =>
      ((List.ofFn z).map fun i => exp (Ass.gen i : Ass K (Fin n)) - 1).prod
    have hP : φ (∑ z, Ass.coeff (List.ofFn z) f • P z) = 0 := by
      rw [map_sum]
      refine sum_eq_zero fun z _ => ?_
      rw [map_smul, show φ (P z) = 0 from (Submodule.span_le (p := LinearMap.ker φ)).2
        (by rintro _ ⟨g, rfl⟩; exact hφ g) (prod_exp_sub_one (List.ofFn z)).1, smul_zero]
    have hd : f - ∑ z, Ass.coeff (List.ofFn z) f • P z ∈
        degreeGE (gradedPart K (Fin n)) (N - k) := by
      rw [show N - k = m + 1 by omega]
      refine Ass.mem_degreeGE_iff_coeff.2 fun v hv => ?_
      have hc : ∀ z : Fin m → Fin n, Ass.coeff v (P z) = if List.ofFn z = v then 1 else 0 := by
        intro z
        have h := Ass.mem_degreeGE_iff_coeff.1 (prod_exp_sub_one (K := K) (List.ofFn z)).2 v
          (by simpa using hv)
        rw [map_sub, sub_eq_zero, Ass.coeff_prod_map_gen] at h
        exact h.trans (if_congr eq_comm rfl rfl)
      simp only [map_sub, map_sum, map_smul, smul_eq_mul, hc, mul_ite, mul_one, mul_zero]
      by_cases hl : v.length = m
      · obtain ⟨z, rfl⟩ : ∃ z : Fin m → Fin n, List.ofFn z = v :=
          ⟨fun i => v[i.val]'(by omega), List.ext_getElem (by simp [hl]) (by simp)⟩
        rw [sum_eq_single z (fun y _ hy => if_neg fun e => hy (List.ofFn_injective e))
          (fun h => absurd (mem_univ z) h), if_pos rfl, sub_self]
      · rw [sum_eq_zero fun z _ => if_neg fun e => hl (by rw [← e, List.length_ofFn]), sub_zero]
        exact Ass.mem_degreeGE_iff_coeff.1 hf v (by omega)
    have h := ih (by omega) _ hd
    rw [map_sub, hP, sub_zero] at h
    exact h

/-- A series that has zero bracket with all transported classes is central. -/
theorem necklaceBracket_eq_zero_of_forall_transClass {u : Fin n → Ass K (Fin n)}
    {j : CyclicSeries K (Fin n)} (h : ∀ x, necklaceBracket (transClass u x) j = 0)
    (a : CyclicSeries K (Fin n)) : necklaceBracket a j = 0 := by
  funext c
  let ψ : Ass K (Fin n) →ₗ[K] K := ∑ p ∈ range (c.length + 2), ∑ v ∈ cyclicWords n p,
    necklaceBracket (Pi.single v 1) j c • (LinearMap.proj v ∘ₗ Ass.cyclicClass)
  have hψ : ∀ f, ψ f = necklaceBracket (Ass.cyclicClass f) j c := fun f => by
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul]
    rw [necklaceBracket_eq_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun v _ => mul_comm _ _
  have hdeg : ∀ f ∈ degreeGE (gradedPart K (Fin n)) (c.length + 2), ψ f = 0 := fun f hf => by
    simp only [ψ, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply]
    refine sum_eq_zero fun p hp => sum_eq_zero fun v hv => ?_
    rw [Ass.cyclicClass_apply, sum_eq_zero fun w hw => Ass.mem_degreeGE_iff_coeff.1 hf w ?_,
      smul_zero]
    rw [← Cycle.length_coe w, Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw),
      mem_cyclicWords.1 hv]
    simpa using hp
  have h0 : ψ ∘ₗ tanExp (-u) = 0 :=
    eq_zero_of_forall_thetaExp (c.length + 2) (fun f hf => hdeg _ (tanExp_mem_degreeGE _ hf))
      fun g => by
        rw [LinearMap.comp_apply, hψ, ← transClass_mk, h]
        rfl
  rw [necklaceBracket_eq_sum, Pi.zero_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun v _ => ?_
  have e := LinearMap.congr_fun h0 (tanExp u (word (cycleWord v)))
  rw [LinearMap.comp_apply, ← Module.End.mul_apply, tanExp_neg_mul_tanExp, Module.End.one_apply,
    hψ, LinearMap.zero_apply, word] at e
  have hs : (fun c : Cycle (Fin n) => if (↑(cycleWord v) : Cycle (Fin n)) = c then (1 : K) else 0) =
      Pi.single v 1 := by
    funext c
    simp [coe_cycleWord, Pi.single_apply, eq_comm]
  rw [← hs, show (fun c : Cycle (Fin n) =>
      if (↑(cycleWord v) : Cycle (Fin n)) = c then (1 : K) else 0) =
        Ass.cyclicClass ((cycleWord v).map Ass.gen).prod from
      funext fun c => (Ass.cyclicClass_prod_gen _ c).symm, e, mul_zero]

end GoldmanTuraev

end
