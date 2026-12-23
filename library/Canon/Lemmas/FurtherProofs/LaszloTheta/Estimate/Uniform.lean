/-
Bounds for the dimension of spaces of sections that are uniform in the bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloTheta.Estimate.ConstantSpan

/-!
# The dimension of spaces of sections

Let `n` be large, depending on the surface and a bound for the rank alone.  Then the sections of a
flat unitary bundle with a pole of order at most `n` and with values in the span of `k` sections are
no more than `k` times the functions with such a pole, and if they are as many, then the span is a
flat subbundle.

## Main results

* `LaszloTheta.exists_functionCount_eq`: the number of functions.
* `LaszloTheta.exists_forall_frame`: the bound for sections.
-/

noncomputable section

open Set Filter Function Module
open Matrix (unitaryGroup)
open scoped Matrix MatrixGroups Topology
open FlatConnection UpperHalfPlane LaszloLoops QuantumRep.SUn

namespace LaszloTheta

/-- As many vectors as coordinates span everything where they are independent. -/
theorem mem_frameSpan_self {M : ℕ} (u : Fin M → ℂ → Fin M → ℂ) (z : ℂ) (v : Fin M → ℂ) :
    v ∈ frameSpan u z :=
  have : IsEmpty (Fin (M + 1) ↪o Fin M) :=
    ⟨fun e => by simpa using Fintype.card_le_of_embedding e.toEmbedding⟩
  mem_frameSpan.2 (Subsingleton.elim _ _)

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {X : Type*} [TopologicalSpace X]
  [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X} [CompactSpace X] [ConnectedSpace X]

/-- The bound for all bundles of bounded rank. -/
theorem exists_forall_finrank_le (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) {c χ : ℤ} (hχ : ∀ D : X →₀ ℤ, c ≤ D.degree →
      (finrank ℂ (RiemannSurface.riemannRochSpace D) : ℤ) = D.degree + χ) (N : ℕ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ {k m M : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ}
      {u : Fin k → ℂ → Fin M → ℂ} {D : X →₀ ℤ}, M ≤ N → (∀ x, R x ∈ unitaryGroup (Fin M) ℂ) →
      IsSectionFrame h R m u →
      (∀ z : ℍ, (D (P z) : WithTop ℤ) = meromorphicOrderAt (fun w => wedge fun a => u a w) z) →
      (finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) : ℤ) ≤
        k * n + (k * χ + if D.degree = 0 then 0 else -1) := by
  obtain ⟨c', hc', t, ht, b, hb, hb0, htb⟩ := exists_exact_pole hP
  refine ⟨(c' * (N * |1 - χ| + 1)).toNat, fun n hn k m M R u D hM hR hu hD => ?_⟩
  obtain ⟨z₀, hz₀, hu₀⟩ := hu.exists_linearIndependent
  have hk : k ≤ N := by simpa using hu₀.fintype_card_le_finrank.trans (by simpa using hM)
  refine le_of_convex
    (a := fun n => finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u))) hc'
    (two_mul_finrank_le hP hc hR ht hb hb0 htb (frameSpan u)) (fun n => ?_) ?_ ?_
  · obtain ⟨x, hx, hxD⟩ := exists_inDifferentOrbits_notMem hP D.support.finite_toSet (n + 1)
    refine (finrank_inf_pi_le hP hc hR (frameSpan u) hx).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun i _ => show _ = k from ?_]
    · simp [mul_comm]
    have hi := linearIndependent_of_eq_zero hP hu hD (hx.1 i) (by simpa using hxD i)
    rw [frameSpan_eq_span hi, finrank_span_eq_card hi, Fintype.card_fin]
  · obtain ⟨n₀, hn₀⟩ := exists_finrank_le hP hc hR hχ hu hD
    have hdeg := degree_nonpos hP (fun z hz => (hu.meromorphicAt hP hc hR ⟨z, hz⟩).1)
      (hu.norm_wedge_smul hc hR) (hu.order_ne_top hP hc hR) fun z => (hD z).le
    refine ⟨n₀, fun n hn => (hn₀ n hn).trans ?_⟩
    split_ifs with h0
    · linarith
    · have : D.degree ≤ -1 := by omega
      linarith
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg c')) (Int.toNat_le.1 hn)
    have h1 : (k : ℤ) * (1 - χ) ≤ N * |1 - χ| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Int.natCast_nonneg k)).trans
        (mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hk) (abs_nonneg _))
    split_ifs <;> linarith

/-- **The number of functions** with a pole of large order. -/
theorem exists_functionCount_eq (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) {c χ : ℤ} (hχ : ∀ D : X →₀ ℤ, c ≤ D.degree →
      (finrank ℂ (RiemannSurface.riemannRochSpace D) : ℤ) = D.degree + χ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, (functionCount h n : ℤ) = n + χ := by
  obtain ⟨n₁, hn₁⟩ := exists_forall_finrank_le hP hc hχ 1
  have hR : ∀ _ : Fin g × Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ unitaryGroup (Fin 1) ℂ :=
    fun _ => one_mem _
  refine ⟨max n₁ c.toNat, fun n hn => le_antisymm ?_ ?_⟩
  · obtain ⟨c', -, t, ht, b, hb, hb0, htb⟩ := exists_exact_pole hP
    obtain ⟨s, hs, hsI, hs0⟩ := (htb.and (hP.eventually_notMem_markedOrbit.and
      ((hb.continuousAt.eventually_ne hb0).filter_mono nhdsWithin_le_nhds))).exists
    have hu : IsSectionFrame h (fun _ => 1) c' fun _ : Fin 1 => t :=
      ⟨fun _ => ht, ⟨_, hsI.1⟩, hsI.2, linearIndependent_unique_iff.2 fun h0 => hs0 (by
        rw [← hs]
        exact mul_eq_zero_of_right _ (congrFun h0 0))⟩
    obtain ⟨D, hD⟩ := exists_divisor hP (fun z hz => (hu.meromorphicAt hP hc hR ⟨z, hz⟩).1)
      (hu.norm_wedge_smul hc hR) (hu.order_ne_top hP hc hR)
    have h1 := hn₁ n ((le_max_left _ _).trans hn) le_rfl hR hu hD
    have h2 : polarSections h (fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)) n ⊓
        Submodule.pi univ (frameSpan fun _ : Fin 1 => t) = polarSections h (fun _ => 1) n :=
      inf_eq_left.2 fun f _ z _ => mem_frameSpan_self (fun _ => t) z (f z)
    rw [h2] at h1
    change (functionCount h n : ℤ) ≤ _ at h1
    split_ifs at h1 <;> push_cast at h1 <;> linarith
  · have h1 := hχ (Finsupp.single (P Complex.I) (n : ℤ)) (by
      rw [Finsupp.degree_single]
      exact Int.toNat_le.1 ((le_max_right _ _).trans hn))
    rw [Finsupp.degree_single] at h1
    rw [← h1]
    exact Int.ofNat_le.2 (finrank_riemannRochSpace_le hP hc n)

/-- **The bound for all frames** and the case of equality. -/
theorem exists_forall_frame (hP : IsUniformisation h P)
    (hc : h (SurfaceGroupExtension.centre g) = 1) (N : ℕ) :
    ∃ n₁ : ℕ, ∀ n ≥ n₁, functionCount h (n + 1) = functionCount h n + 1 ∧
      ∀ {k m M : ℕ} {R : Fin g × Fin 2 → Matrix (Fin M) (Fin M) ℂ} {u : Fin k → ℂ → Fin M → ℂ},
        M ≤ N → (∀ x, R x ∈ unitaryGroup (Fin M) ℂ) → IsSectionFrame h R m u →
        finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) ≤
          k * functionCount h n ∧
        (k * functionCount h n ≤
            finrank ℂ ↥(polarSections h R n ⊓ Submodule.pi univ (frameSpan u)) →
          ∃ W : Submodule ℂ (Fin M → ℂ), finrank ℂ W = k ∧ (∀ x, ∀ v ∈ W, R x *ᵥ v ∈ W) ∧
            ∀ f ∈ polarSections h R n ⊓ Submodule.pi univ (frameSpan u), ∀ z, f z ∈ W) := by
  obtain ⟨c, hX⟩ : ∃ c, StableMappingClass.Moduli.HasSharpSeries X c :=
    ⟨_, StableMappingClass.Moduli.hasSharpSeries⟩
  have hχ : ∀ D : X →₀ ℤ, c ≤ D.degree → (finrank ℂ (RiemannSurface.riemannRochSpace D) : ℤ) =
      D.degree + (finrank ℂ (RiemannSurface.riemannRochSpace
        (Finsupp.single (P Complex.I) c)) - c) := fun D hD => by
    have h1 := RiemannSurface.finrank_riemannRochSpace_sub_degree hX (D := D)
      (D' := Finsupp.single (P Complex.I) c) (by omega) (by rw [Finsupp.degree_single]; omega)
    rw [Finsupp.degree_single] at h1
    linarith
  obtain ⟨n₁, hn₁⟩ := exists_forall_finrank_le hP hc hχ N
  obtain ⟨n₂, hn₂⟩ := exists_functionCount_eq hP hc hχ
  refine ⟨max n₁ n₂, fun n hn => ⟨?_, fun {k m M R u} hM hR hu => ?_⟩⟩
  · have h1 := hn₂ n ((le_max_right _ _).trans hn)
    have h2 := hn₂ (n + 1) (((le_max_right _ _).trans hn).trans n.le_succ)
    push_cast at h2
    omega
  obtain ⟨D, hD⟩ := exists_divisor hP (fun z hz => (hu.meromorphicAt hP hc hR ⟨z, hz⟩).1)
    (hu.norm_wedge_smul hc hR) (hu.order_ne_top hP hc hR)
  have h1 := hn₁ n ((le_max_left _ _).trans hn) hM hR hu hD
  rw [← add_assoc, ← mul_add, ← hn₂ n ((le_max_right _ _).trans hn)] at h1
  by_cases hdeg : D.degree = 0
  · rw [if_pos hdeg, add_zero] at h1
    obtain ⟨W, hW, hWR, hWf⟩ := exists_constant_span hP hc hR hu hD hdeg
    exact ⟨by exact_mod_cast h1, fun _ => ⟨W, hW, hWR, hWf n⟩⟩
  · rw [if_neg hdeg] at h1
    norm_cast at h1
    exact ⟨by omega, fun h2 => by omega⟩

end LaszloTheta
