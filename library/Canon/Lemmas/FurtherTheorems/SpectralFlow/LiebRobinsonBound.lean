/-
Lieb–Robinson bounds of a path of interactions in the quasi-local algebra.
-/
import Canon.Lemmas.FurtherTheorems.SpectralFlow.DecayFunction
import Canon.Lemmas.FurtherTheorems.SpectralFlow.NormedPath
import Canon.Lemmas.FurtherTheorems.SpectralFlow.QuasiLocalFlow
import Canon.Lemmas.FurtherTheorems.SpectralFlow.VelocityBound
import Canon.Lemmas.Quantum.Lattice.FlowConvergence
import Canon.FurtherTheorems.AutomorphicEquivalence
import Canon.FurtherTheorems.AutomorphicEquivalence.VelocityBound

/-!
# Lieb–Robinson bounds of paths of interactions

* `FurtherTheorems.SpectralFlow.hasLiebRobinsonBound_iff`: the bound, read in the quasi-local algebra.
* `FurtherTheorems.SpectralFlow.exists_hasLiebRobinsonBound`: a path of finite norm has one.
* `FurtherTheorems.SpectralFlow.exists_hasVelocity`: it bounds the spreading beyond a distance.
-/

open Set Quantum.Lattice StandardForms.SpectralFlow LatticeDynamics
open FurtherTheorems.AutomorphicEquivalence

namespace FurtherTheorems.SpectralFlow

variable {V : Type*} [DecidableEq V] [PseudoMetricSpace V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {F : ℝ → ℝ} {Φ : ℝ → ∀ X : Finset V, VolumeOp d X}
  {a v C : ℝ}

/-- The Lieb–Robinson bound, read in the quasi-local algebra. -/
theorem hasLiebRobinsonBound_iff (hι : IsQuasiLocalAlgebra d ι) :
    HasLiebRobinsonBound F Φ a v ↔ ∃ K : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ Λ X Y : Finset V, X ⊆ Λ → Y ⊆ Λ →
      ∀ (x : VolumeOp d X) (y : VolumeOp d Y) (t : ℝ),
        ‖heisenberg (∑ Z ∈ Λ.powerset, ι Z (Φ s Z)) t (ι X x) * ι Y y -
            ι Y y * heisenberg (∑ Z ∈ Λ.powerset, ι Z (Φ s Z)) t (ι X x)‖ ≤
          K * ‖x‖ * ‖y‖ * Real.exp (a * v * |t|) *
            ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y) := by
  refine exists_congr fun K => forall₂_congr fun s _ => forall₃_congr fun Λ X Y =>
    forall₂_congr fun hX hY => forall₃_congr fun x y t => ?_
  rw [← hι.norm_apply Λ, map_sub, map_mul, map_mul, map_heisenberg, hι.apply_includeOp,
    hι.apply_includeOp, map_volumeHamiltonian hι]

/-- **Lieb–Robinson bound.** A path of interactions of finite norm for `exp (-a r) F r` has one. -/
theorem exists_hasLiebRobinsonBound (hι : IsQuasiLocalAlgebra d ι) (hF : IsDecayFunction V F C)
    (hsa : ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X))
    (hc : ∀ X, ContinuousOn (fun s => Φ s X) (Icc 0 1)) (ha : 0 < a)
    (hN : interactionNorm (fun r => Real.exp (-a * r) * F r) (Icc (0 : ℝ) 1) Φ < ⊤) :
    ∃ v > 0, HasLiebRobinsonBound F Φ a v := by
  have hC := hF.const_pos
  have hF0 := hF.pos 0 le_rfl
  have hFa : ∀ r, 0 ≤ r → 0 < Real.exp (-a * r) * F r := fun r hr =>
    mul_pos (Real.exp_pos _) (hF.pos r hr)
  obtain ⟨b, K, hK0, hb, hK⟩ := exists_hasPairSums hFa hc hN
  refine ⟨(2 * K * C + 1) / a, by positivity, (hasLiebRobinsonBound_iff hι).2 ⟨2 / C + 2 / F 0,
    fun s hs Λ X Y hX hY x y t => ?_⟩⟩
  have hsum : ∀ z ∈ X, ∀ z' ∈ Y, 0 ≤ Real.exp (-a * dist z z') * F (dist z z') := fun _ _ _ _ =>
    (hFa _ dist_nonneg).le
  have hH : IsSelfAdjoint (∑ Z ∈ Λ.powerset, ι Z (Φ s Z)) := isSelfAdjoint_sum _ fun Z _ =>
    (hsa s hs Z).map _
  have hx := NonUnitalStarAlgHom.norm_apply_le (ι X) x
  have hy := NonUnitalStarAlgHom.norm_apply_le (ι Y) y
  have hxy : 2 * ‖ι X x‖ * ‖ι Y y‖ ≤ 2 * ‖x‖ * ‖y‖ := by gcongr
  rw [mul_div_cancel₀ _ ha.ne']
  set S := ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-a * dist x y) * F (dist x y)
  have hS : 0 ≤ S := Finset.sum_nonneg fun z hz => Finset.sum_nonneg fun z' hz' => hsum z hz z' hz'
  have hE : Real.exp (2 * K * C * |t|) ≤ Real.exp ((2 * K * C + 1) * |t|) := by
    rw [Real.exp_le_exp]; nlinarith [abs_nonneg t]
  by_cases h : Disjoint X Y
  · have hlr := norm_commutator_evolution_le hι.isLocalNet_localRange.commute
      (S := fun Z : Λ.powerset => Z.1) (Φ := fun Z _ => ι Z.1 (Φ s Z.1))
      (fun Z _ => apply_mem_localRange _ _) (fun Z _ => (hsa s hs Z.1).map _)
      (fun _ => continuous_const) (b := fun Z => b Z.1)
      (fun Z _ => (NonUnitalStarAlgHom.norm_apply_le (ι Z.1) _).trans (hb s hs Z.1))
      (U := expPropagator (∑ Z ∈ Λ.powerset, ι Z (Φ s Z))) (s := 0) (expPropagator_zero _)
      (fun r => expPropagator_mem_unitary hH r) (fun r => by
        simpa only [Finset.sum_coe_sort Λ.powerset fun Z => ι Z (Φ s Z)] using
          hasDerivAt_expPropagator _ r)
      (fun z z' => (hFa _ dist_nonneg).le) hC (isDecayFunction_exp_mul hF ha.le).sum_mul_le hK0
      (fun z z' => ?_) h (apply_mem_localRange X x) (apply_mem_localRange Y y) t
    · rw [← heisenberg_eq_conj hH, sub_zero] at hlr
      refine hlr.trans ?_
      calc 2 * ‖ι X x‖ * ‖ι Y y‖ * ((Real.exp (2 * K * C * |t|) - 1) / C * S)
          ≤ 2 * ‖x‖ * ‖y‖ * (Real.exp ((2 * K * C + 1) * |t|) / C * S) :=
            mul_le_mul_of_nonneg hxy (by gcongr; linarith) (by positivity) (by positivity)
        _ = 2 / C * ‖x‖ * ‖y‖ * Real.exp ((2 * K * C + 1) * |t|) * S := by ring
        _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
    · refine le_trans (le_of_eq ?_) (hK z z' (Λ.powerset.filter fun Z => z ∈ Z ∧ z' ∈ Z)
        fun Z hZ => (Finset.mem_filter.1 hZ).2)
      rw [Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_coe_sort Λ.powerset fun Z => if z ∈ Z ∧ z' ∈ Z then b Z else 0
  · obtain ⟨z, hzX, hzY⟩ := Finset.not_disjoint_iff.1 h
    have hz : F 0 ≤ S := by
      refine le_trans (le_of_eq ?_) ((Finset.single_le_sum (hsum z hzX) hzY).trans
        (Finset.single_le_sum (fun z hz => Finset.sum_nonneg (hsum z hz)) hzX))
      simp
    calc _ ≤ 2 * ‖heisenberg (∑ Z ∈ Λ.powerset, ι Z (Φ s Z)) t (ι X x)‖ * ‖ι Y y‖ :=
          norm_commutator_le _ _
      _ ≤ 2 * ‖x‖ * ‖y‖ * 1 * 1 := by
          rw [mul_one, mul_one]
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (norm_heisenberg_le hH t _) zero_le_two) (norm_nonneg _)).trans hxy
      _ ≤ 2 * ‖x‖ * ‖y‖ * Real.exp ((2 * K * C + 1) * |t|) * (S / F 0) := by
          gcongr
          · exact Real.one_le_exp (by positivity)
          · rwa [one_le_div hF0]
      _ = 2 / F 0 * ‖x‖ * ‖y‖ * Real.exp ((2 * K * C + 1) * |t|) * S := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

/-- The Lieb–Robinson bound bounds the spreading of observables beyond a distance. -/
theorem exists_hasVelocity (G : SiteGeometry V) (hG : ∀ x y, G.dist x y = ⌈dist x y⌉₊)
    (hι : IsQuasiLocalAlgebra d ι) (hF : IsDecayFunction V F C) (ha : 0 ≤ a)
    (h : HasLiebRobinsonBound F Φ a v) :
    ∃ q, 0 ≤ q ∧ HasVelocity G (localRange ι) (pathTerm ι Φ) q (a * v) a := by
  obtain ⟨K, hK⟩ := (hasLiebRobinsonBound_iff hι).1 h
  obtain ⟨B, hB⟩ := hF.exists_sum_le
  refine ⟨max K 0 * max B 0, by positivity, fun Λ Y hY r x' hx n u hu hy t => ?_⟩
  obtain ⟨x, rfl : ι Y x = x'⟩ := hx
  obtain ⟨y, rfl : ι _ y = u⟩ := hy
  have hy : ‖y‖ ≤ 1 := by
    rw [← hι.norm_apply]
    exact norm_le_one_of_mem_unitary hu
  have hsum : ∑ z ∈ Y, ∑ z' ∈ Λ \ thicken G Y n, Real.exp (-a * dist z z') * F (dist z z') ≤
      Y.card * (max B 0 * Real.exp (-(a * n))) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun z hz => ?_
    calc _ ≤ ∑ z' ∈ Λ \ thicken G Y n, F (dist z z') * Real.exp (-(a * n)) :=
          Finset.sum_le_sum fun z' hz' => by
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hF.pos _ dist_nonneg).le
            have h1 : ¬ G.dist z z' ≤ n := fun h =>
              (Finset.mem_sdiff.1 hz').2 ((mem_thicken G).2 ⟨z, hz, h⟩)
            rw [not_le, hG, Nat.lt_ceil] at h1
            linarith [mul_le_mul_of_nonneg_left h1.le ha]
      _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right ((hB z _).trans (le_max_left _ _)) (Real.exp_pos _).le
  refine (hK _ (clamp_mem r) Λ Y _ hY Finset.sdiff_subset x y t).trans ?_
  calc K * ‖x‖ * ‖y‖ * Real.exp (a * v * |t|) *
        ∑ z ∈ Y, ∑ z' ∈ Λ \ thicken G Y n, Real.exp (-a * dist z z') * F (dist z z')
      ≤ max K 0 * ‖x‖ * 1 * Real.exp (a * v * |t|) *
          (Y.card * (max B 0 * Real.exp (-(a * n)))) := by
        gcongr
        · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            (mul_pos (Real.exp_pos _) (hF.pos _ dist_nonneg)).le
        · exact le_max_left _ _
    _ = _ := by rw [hι.norm_apply, sub_eq_add_neg, Real.exp_add]; ring

end FurtherTheorems.SpectralFlow
