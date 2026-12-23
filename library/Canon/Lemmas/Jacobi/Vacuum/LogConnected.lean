import Canon.Jacobi.Connected
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.Vacuum.IntegralMul
import Canon.Lemmas.RingTheory.GradedCompletionEuler

/-!
# The logarithm of a series of configuration space integrals

The logarithm of the series `Σ_Γ I(Γ)/|Aut Γ| [Γ]` is the same sum over the connected graphs, as
integrals and classes are multiplicative under disjoint union. In particular its terms lie in the
connected part.

## Main results

* `Jacobi.Vacuum.component_log`: the term of each degree of the logarithm;
* `Jacobi.Vacuum.component_log_mem_connSubmodule`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Jacobi.Vacuum

open Diagram

variable {N a b : ℕ}

/-- A trivalent graph has an even number of vertices. -/
theorem even_of_diagram (D : Diagram (Fin N) Empty) : Even N := by
  have hcompl : D.tailSlotsᶜ = D.tailSlots.map D.slotPair.toEmbedding := by
    ext h
    have hsymm : D.slotPair.symm h = D.slotPair h :=
      D.slotPair.injective (by rw [Equiv.apply_symm_apply, slotPair_slotPair])
    simp only [Finset.mem_compl, Finset.mem_map_equiv, hsymm, tailSlots, Finset.mem_filter,
      Finset.mem_univ, true_and, slotPair_slotPair, not_lt]
    exact ⟨fun l => lt_of_le_of_ne l fun e => slotPair_ne D h (toLex.injective e),
      fun l => l.le⟩
  have h := Finset.card_add_card_compl D.tailSlots
  rw [hcompl, Finset.card_map, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [Nat.even_iff]
  omega

/-- There are no graphs on an odd number of vertices. -/
theorem isEmpty_diagram_odd (h : ¬ Even N) : IsEmpty (Diagram (Fin N) Empty) :=
  ⟨fun D => h (even_of_diagram D)⟩

/-- A connected graph has a vertex. -/
theorem connected_zero : connected 0 = ∅ :=
  Finset.eq_empty_of_forall_notMem fun D hD => by
    obtain ⟨v | l⟩ := (mem_connected.1 hD).2.1
    · exact v.elim0
    · exact l.elim

/-- The normalised sum over the connected graphs of degree `d` of a weight times the class. -/
def connectedSum (J : ∀ n, Diagram (Fin n) Empty → ℝ) (d : ℕ) : Space ℝ Empty :=
  (namingCount d : ℝ)⁻¹ • ∑ D ∈ connected (2 * d), J (2 * d) D • Space.of ℝ (2 * d) D

theorem connectedSum_mem_connSubmodule (J : ∀ n, Diagram (Fin n) Empty → ℝ) (d : ℕ) :
    connectedSum J d ∈ connSubmodule ℝ Empty :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun D hD =>
    Submodule.smul_mem _ _ <| Submodule.subset_span ⟨_, D, (mem_connected.1 hD).2, rfl⟩

theorem connectedSum_mem_degreePart (J : ∀ n, Diagram (Fin n) Empty → ℝ) (d : ℕ) :
    connectedSum J d ∈ Space.degreePart ℝ d :=
  Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun D _ =>
    Submodule.smul_mem _ _ <| Space.of_mem_trivalentPart ℝ _ D

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- There is at most one configuration space integral. -/
theorem configurationIntegral_unique (o : Manifold.Orientation (𝓡 3) M)
    {D : Diagram (Fin N) Empty}
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {r r' : ℝ}
    (h : D.IsConfigurationIntegral o η r) (h' : D.IsConfigurationIntegral o η r') : r = r' := by
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓡 3) M
  rw [← (h.2.2 ρ hρ).2, ← (h'.2.2 ρ hρ).2]

open Classical in
/-- The configuration space integral of a graph, zero where there is none. -/
def integralValue (o : Manifold.Orientation (𝓡 3) M)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (n : ℕ) (D : Diagram (Fin n) Empty) : ℝ :=
  if h : ∃ r, D.IsConfigurationIntegral o η r then h.choose else 0

theorem integralValue_eq (o : Manifold.Orientation (𝓡 3) M)
    {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}
    {D : Diagram (Fin N) Empty} {r : ℝ} (h : D.IsConfigurationIntegral o η r) :
    integralValue o η N D = r := by
  rw [integralValue, dif_pos ⟨r, h⟩]
  exact configurationIntegral_unique o (Exists.choose_spec (⟨r, h⟩ : ∃ r, _)) h

variable {o : Manifold.Orientation (𝓡 3) M}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Z : Space.Completed ℝ}

/-- A series of configuration space integrals provides the integral of every graph without
loops. -/
theorem exists_integral (hZ : Space.IsConfigurationSeries o η Z) {D : Diagram (Fin N) Empty}
    (hD : D.IsLoopFree) : D.IsConfigurationIntegral o η (integralValue o η N D) := by
  obtain ⟨d, rfl⟩ := (even_of_diagram D).two_dvd
  obtain ⟨I, hI, -⟩ := hZ d
  rw [integralValue_eq o (hI D hD)]
  exact hI D hD

/-- The term of degree `d` of the series, as a sum over named graphs. -/
theorem component_series (hZ : Space.IsConfigurationSeries o η Z) (d : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) d Z = (namingCount d : ℝ)⁻¹ •
      ∑ D ∈ loopFree (2 * d), integralValue o η (2 * d) D • Space.of ℝ (2 * d) D := by
  obtain ⟨I, hI, hc⟩ := hZ d
  rw [hc]
  congr 1
  have := finite_diagram (2 * d)
  change ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.IsLoopFree}, _ = _
  rw [finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), ← show loopFree (2 * d) = _ from rfl]
  exact Finset.sum_congr rfl fun D hD => by
    rw [integralValue_eq o (hI D (mem_loopFree.1 hD))]

/-- The series begins with one. -/
theorem component_series_zero (hZ : Space.IsConfigurationSeries o η Z) :
    GradedCompletion.component (Space.degreePart ℝ) 0 Z = 1 := by
  rw [component_series hZ]
  have hnil : loopFree (2 * 0) = {nil (Fin 0) Empty} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_loopFree.2 ?_, fun D _ => ?_⟩
    · rintro (⟨v, _⟩ | l)
      · exact v.elim0
      · exact l.elim
    · exact Diagram.ext fun x => by
        rcases x with ⟨v, _⟩ | l
        · exact v.elim0
        · exact l.elim
  have hloop : (nil (Fin 0) Empty).IsLoopFree := by
    rintro (⟨v, _⟩ | l) <;> [exact v.elim0; exact l.elim]
  obtain ⟨I, hI, -⟩ := hZ 0
  have hone : (nil (Fin 0) Empty).IsConfigurationIntegral o η 1 := by
    refine ⟨(hI _ hloop).1, hloop, ?_⟩
    intro ρ _
    have hd : ∀ c : Fin 0 → M, configurationChartDomain c = Set.univ := fun c =>
      Set.eq_univ_of_forall fun y => ⟨fun v => v.elim0, fun v => v.elim0⟩
    have hi : ∀ c y, weightedIntegrand o ((nil (Fin 0) Empty).configurationDensity η)
        (fun i j => ρ i j) c y = 1 := by
      intro c y
      simp [weightedIntegrand, configurationSign, configurationDensity, edgeWedge, tailSlots]
    refine ⟨fun c => ?_, ?_⟩
    · rw [hd c]
      exact (MeasureTheory.integrable_const (1 : ℝ)).integrableOn.congr_fun
        (fun y _ => (hi c y).symm) MeasurableSet.univ
    · rw [finsum_eq_single _ Fin.elim0 fun c hc => (hc (Subsingleton.elim _ _)).elim, hd]
      simp [hi, MeasureTheory.measureReal_def, MeasureTheory.volume_pi]
  rw [hnil, Finset.sum_singleton, integralValue_eq o hone, Space.one_def, cls_fin, one_smul]
  simp [namingCount]

/-- The weight integral times class is multiplicative. -/
theorem integralValue_smul_glue (hZ : Space.IsConfigurationSeries o η Z)
    (e : Fin a ⊕ Fin b ≃ Fin N) (hl : StrictMono fun i => e (Sum.inl i))
    (hr : StrictMono fun i => e (Sum.inr i)) (D : Diagram (Fin a) Empty)
    (E : Diagram (Fin b) Empty) (hD : D.IsLoopFree) (hE : E.IsLoopFree) :
    integralValue o η N (glue e D E) • Space.of ℝ N (glue e D E) =
      (integralValue o η a D • Space.of ℝ a D) * (integralValue o η b E • Space.of ℝ b E) := by
  rw [integral_glue o e hl hr (exists_integral hZ ((isLoopFree_glue e).2 ⟨hD, hE⟩))
    (exists_integral hZ hD) (exists_integral hZ hE), smul_mul_smul_comm, cls_glue]

/-- The series satisfies the recursion of Euler for the sums over the connected graphs. -/
theorem euler_series (hZ : Space.IsConfigurationSeries o η Z) (d : ℕ) :
    (d : ℝ) • GradedCompletion.component (Space.degreePart ℝ) d Z =
      ∑ p ∈ Finset.antidiagonal d, (p.1 : ℝ) •
        (connectedSum (integralValue o η) p.1 *
          GradedCompletion.component (Space.degreePart ℝ) p.2 Z) := by
  cases d with
  | zero => simp
  | succ m =>
    set S : ℕ → Space ℝ Empty := fun n =>
      ∑ D ∈ loopFree n, integralValue o η n D • Space.of ℝ n D with hS
    set K : ℕ → Space ℝ Empty := fun n =>
      ∑ D ∈ connected n, integralValue o η n D • Space.of ℝ n D with hK
    have hrec : S (2 * (m + 1)) = ∑ j ∈ Finset.range (2 * m + 2),
        (2 * m + 1).choose j • (K (j + 1) * S (2 * m + 1 - j)) :=
      sum_loopFree_eq (fun n D => integralValue o η n D • Space.of ℝ n D)
        (fun a b N e hl hr D E => integralValue_smul_glue hZ e hl hr D E) (2 * m + 1)
    have heven : S (2 * (m + 1)) = ∑ i ∈ Finset.range (m + 1),
        (2 * m + 1).choose (2 * i + 1) • (K (2 * (i + 1)) * S (2 * (m - i))) := by
      rw [hrec]
      refine (Finset.sum_of_injOn (fun i => 2 * i + 1) (fun i _ j _ h => by simpa using h)
        (fun i hi => by simp at hi ⊢; omega) (fun j hj hji => ?_) fun i hi => ?_).symm
      · have hodd : ¬ Even (j + 1) := by
          intro he
          obtain ⟨r, hr⟩ := he
          refine hji ⟨r - 1, ?_, ?_⟩
          · simp at hj ⊢; omega
          · simp; omega
        have := isEmpty_diagram_odd hodd
        have : K (j + 1) = 0 := Finset.sum_eq_zero fun D _ => isEmptyElim D
        rw [this, zero_mul, smul_zero]
      · have hi' := Finset.mem_range.1 hi
        rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega,
          show 2 * (m - i) = 2 * m + 1 - (2 * i + 1) by omega]
    rw [component_series hZ]
    change ((m + 1 : ℕ) : ℝ) • (namingCount (m + 1) : ℝ)⁻¹ • S (2 * (m + 1)) = _
    rw [heven, Finset.smul_sum,
      Finset.smul_sum, Finset.Nat.sum_antidiagonal_succ]
    simp only [Nat.cast_zero, zero_smul, zero_add]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    rw [component_series hZ]
    change _ = ((i + 1 : ℕ) : ℝ) • (((namingCount (i + 1) : ℝ)⁻¹ • K (2 * (i + 1))) *
      ((namingCount (m - i) : ℝ)⁻¹ • S (2 * (m - i))))
    rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ]
    simp only [smul_smul]
    congr 1
    have hchoose := Nat.add_one_mul_choose_eq (2 * m + 1) (2 * i + 1)
    have hfac := Nat.choose_mul_factorial_mul_factorial
      (show 2 * (i + 1) ≤ 2 * (m + 1) by omega)
    rw [show 2 * (m + 1) - 2 * (i + 1) = 2 * (m - i) by omega] at hfac
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      at hchoose
    have key : (m + 1) * ((2 * m + 1).choose (2 * i + 1)) *
        (namingCount (i + 1) * namingCount (m - i)) = (i + 1) * namingCount (m + 1) := by
      simp only [namingCount]
      rw [show 2 * (m + 1) = 2 * (i + 1) + 2 * (m - i) by omega, pow_add]
      rw [show 2 * (m + 1) = 2 * (i + 1) + 2 * (m - i) by omega] at hfac
      rw [← hfac]
      rw [← show 2 * (m + 1) = 2 * (i + 1) + 2 * (m - i) by omega]
      have h2 : (m + 1) * (2 * m + 1).choose (2 * i + 1) =
          (2 * (m + 1)).choose (2 * (i + 1)) * (i + 1) := by linarith
      rw [h2]
      ring
    have hpos : ∀ d, (namingCount d : ℝ) ≠ 0 := fun d =>
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ (by norm_num)))
    have keyR := congrArg (Nat.cast : ℕ → ℝ) key
    push_cast at keyR ⊢
    have := hpos (i + 1); have := hpos (m - i); have := hpos (m + 1)
    field_simp
    linear_combination keyR

/-- The terms of the logarithm of the series are the sums over the connected graphs. -/
theorem component_log (hZ : Space.IsConfigurationSeries o η Z) (d : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z) =
      connectedSum (integralValue o η) d := by
  let K : Space.Completed ℝ := ⟨PowerSeries.mk (connectedSum (integralValue o η)), fun k => by
    rw [PowerSeries.coeff_mk]; exact connectedSum_mem_degreePart _ k⟩
  have hcomp : ∀ k, GradedCompletion.component (Space.degreePart ℝ) k K =
      connectedSum (integralValue o η) k := fun k => by
    simp [GradedCompletion.component_apply, K]
  have hK0 : GradedCompletion.component (Space.degreePart ℝ) 0 K = 0 := by
    rw [hcomp, connectedSum, Nat.mul_zero, connected_zero, Finset.sum_empty, smul_zero]
  rw [GradedCompletion.log_eq_of_euler (component_series_zero hZ) hK0
    (fun k => by simp only [hcomp]; exact euler_series hZ k), hcomp]

/-- The logarithm of a series of configuration space integrals lies in the connected part. -/
theorem component_log_mem_connSubmodule (hZ : Space.IsConfigurationSeries o η Z) (d : ℕ) :
    GradedCompletion.component (Space.degreePart ℝ) d (GradedCompletion.log Z) ∈
      connSubmodule ℝ Empty :=
  component_log hZ d ▸ connectedSum_mem_connSubmodule _ d

end Jacobi.Vacuum
