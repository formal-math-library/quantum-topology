/-
The dynamics of a finite-range interaction in infinite volume and its locality.
-/
import Canon.Lemmas.LatticeDynamics.CommutingNet
import Canon.Lemmas.LatticeDynamics.FlowLimit
import Canon.Lemmas.LatticeDynamics.InfiniteVolume
import Canon.Lemmas.LatticeDynamics.RapidApprox

/-!
# Infinite-volume dynamics

For terms of bounded range and norm in a sequence of volumes exhausting the sites, the finite-volume
evolutions converge on every element, the evolved and averaged local elements are rapidly
approximated uniformly in the volume, and commutators of such elements with the parts of the
Hamiltonians far away are uniformly small.

* `LatticeDynamics.exists_limit_dynamics`: the limit evolutions.
* `LatticeDynamics.exists_hasRapidApprox_heisenberg`: evolved local elements.
* `LatticeDynamics.exists_hasRapidApprox_smearedEvolution`: averaged local elements.
* `LatticeDynamics.exists_forall_norm_commutator_sub_le`: commutators with far terms.
-/

open MeasureTheory Real Finset Filter
open scoped Topology

namespace LatticeDynamics

section Evolution

variable {A : Type*} [CStarAlgebra A] {H : A}

/-- The evolutions form a group. -/
theorem heisenberg_add_time (H : A) (s t : ℝ) (a : A) :
    heisenberg H (s + t) a = heisenberg H s (heisenberg H t a) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set z := Complex.I * (s : ℂ)
  set w := Complex.I * (t : ℂ)
  have hzw : Commute (z • H) (w • H) := ((Commute.refl H).smul_left z).smul_right w
  simp only [heisenberg]
  rw [Complex.ofReal_add, mul_add, add_smul, neg_add_rev, NormedSpace.exp_add_of_commute hzw,
    NormedSpace.exp_add_of_commute hzw.symm.neg_left.neg_right]
  simp only [z, w, mul_assoc]

/-- The evolutions are multiplicative. -/
theorem heisenberg_mul_mul (hH : IsSelfAdjoint H) (t : ℝ) (a b : A) :
    heisenberg H t (a * b) = heisenberg H t a * heisenberg H t b := by
  simp only [heisenberg_eq_conj hH, mul_assoc]
  rw [← mul_assoc (expPropagator H t) (star (expPropagator H t)),
    Unitary.mul_star_self_of_mem (expPropagator_mem_unitary hH t), one_mul]

/-- The evolution commutes with the commutator with its Hamiltonian. -/
theorem heisenberg_commutator (H : A) (t : ℝ) (a : A) :
    heisenberg H t (H * a - a * H) = H * heisenberg H t a - heisenberg H t a * H := by
  have h1 : Commute H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) :=
    ((Commute.refl H).smul_right _).exp_right
  have h2 : Commute H (NormedSpace.exp (-((Complex.I * (t : ℂ)) • H))) :=
    (((Commute.refl H).smul_right _).neg_right).exp_right
  simp only [heisenberg, mul_sub, sub_mul, mul_assoc, ← h2.eq]
  simp only [← mul_assoc, ← h1.eq]

/-- The averaged evolution commutes with the commutator with its Hamiltonian. -/
theorem smearedEvolution_commutator {W : ℝ → ℝ} (hW : Integrable W) (hH : IsSelfAdjoint H)
    (a : A) : smearedEvolution W H (H * a - a * H) =
      H * smearedEvolution W H a - smearedEvolution W H a * H := by
  have hint := integrable_heisenberg hW hH a
  simp only [smearedEvolution, heisenberg_commutator]
  rw [show (fun t => W t • (H * heisenberg H t a - heisenberg H t a * H)) =
      fun t => H * (W t • heisenberg H t a) - W t • heisenberg H t a * H from funext fun t => by
    rw [smul_sub, mul_smul_comm, smul_mul_assoc]]
  rw [integral_sub (hint.const_mul H) (hint.mul_const H),
    integral_const_mul_of_integrable hint, integral_mul_const_of_integrable hint]

/-- Averaged evolutions converge along converging evolutions. -/
theorem tendsto_smearedEvolution {W : ℝ → ℝ} (hW : Integrable W) {H : ℕ → A}
    (hH : ∀ n, IsSelfAdjoint (H n)) {a : A} {g : ℝ → A}
    (h : ∀ t, Tendsto (fun n => heisenberg (H n) t a) atTop (𝓝 (g t))) :
    Tendsto (fun n => smearedEvolution W (H n) a) atTop (𝓝 (∫ t, W t • g t)) :=
  tendsto_integral_of_dominated_convergence (fun t => |W t| * ‖a‖)
    (fun n => (integrable_heisenberg hW (hH n) a).aestronglyMeasurable) (hW.abs.mul_const _)
    (fun n => .of_forall fun t => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_heisenberg_le (hH n) t a) (norm_nonneg _))
    (.of_forall fun t => (h t).const_smul (W t))

end Evolution

variable {V : Type*} [DecidableEq V] {G : SiteGeometry V} {κ : Type*} [DecidableEq κ]
  (E : VolumeSequence G κ) {A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A}
  (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M) {h : κ → A}
  (hmem : ∀ i, h i ∈ P (E.supp i)) (hsa : ∀ i, IsSelfAdjoint (h i)) (hnorm : ∀ i, ‖h i‖ ≤ M)

omit [DecidableEq V] [DecidableEq κ] in
include hsa in
/-- The finite-volume Hamiltonians are self-adjoint. -/
theorem isSelfAdjoint_volumeHamiltonian (n : ℕ) : IsSelfAdjoint (volumeHamiltonian G E h n) := by
  simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]

omit [DecidableEq V] [DecidableEq κ] in
/-- The commutator with a finite-volume Hamiltonian is the sum of those with its terms. -/
theorem commutator_volumeHamiltonian (f : κ → A) (y : A) (n : ℕ) :
    volumeHamiltonian G E f n * y - y * volumeHamiltonian G E f n =
      ∑ i ∈ E.terms n, (f i * y - y * f i) := by
  rw [volumeHamiltonian, sum_coe_sort (E.terms n) f, sum_mul, mul_sum, ← sum_sub_distrib]

include hP hM hmem hsa hnorm

/-- **The dynamics.** The finite-volume evolutions converge, to evolutions continuous in time. -/
theorem exists_limit_dynamics (hdense : Dense (⋃ S, (P S : Set A))) :
    ∃ τ : ℝ → A → A,
      (∀ t a, Tendsto (fun n => heisenberg (volumeHamiltonian G E h n) t a) atTop (𝓝 (τ t a))) ∧
      ∀ a, Continuous fun t => τ t a := by
  set H := volumeHamiltonian G E h with hHdef
  have hHsa : ∀ n, IsSelfAdjoint (H n) := isSelfAdjoint_volumeHamiltonian E hsa
  have hconj : ∀ (n : ℕ) (t : ℝ) (a : A),
      star (expPropagator (H n) t) * a * expPropagator (H n) t = heisenberg (H n) t a :=
    fun n t a => (heisenberg_eq_conj (hHsa n) t a).symm
  have hloc : ∀ T : ℕ, ∀ a ∈ ⋃ S, (P S : Set A), UniformCauchySeqOn
      (fun n (p : ℝ × ℝ) => star (expPropagator (H n) p.2) * a * expPropagator (H n) p.2) atTop
      (Set.Icc (-(T : ℝ)) T ×ˢ Set.Icc (-(T : ℝ)) T) := by
    intro T a ha
    obtain ⟨S, ha⟩ := Set.mem_iUnion.1 ha
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_norm_heisenberg_sub_le G E hP (hM.trans (le_max_left M ‖a‖)) S T
      (half_pos hε)
    have key : ∀ m n, N ≤ m → m ≤ n → ∀ t ∈ Set.Icc (-(T : ℝ)) T,
        dist (heisenberg (H m) t a) (heisenberg (H n) t a) < ε := fun m n hm hmn t ht => by
      rw [dist_eq_norm, norm_sub_rev]
      exact (hN m n hm hmn h hmem hsa (fun i => (hnorm i).trans (le_max_left _ _)) a ha
        (le_max_right _ _) t (abs_le.2 ⟨ht.1, ht.2⟩)).trans_lt (half_lt_self hε)
    refine ⟨N, fun m hm n hn p hp => ?_⟩
    rw [hconj, hconj]
    rcases le_total m n with hmn | hnm
    · exact key m n hm hmn p.2 hp.2
    · rw [dist_comm]; exact key n m hn hnm p.2 hp.2
  have hu : ∀ (T : ℕ) (a : A), UniformCauchySeqOn (fun n t => heisenberg (H n) t a) atTop
      (Set.Icc (-(T : ℝ)) T) := fun T a => by
    have h := Metric.uniformCauchySeqOn_iff.1 (uniformCauchySeqOn_conj
      (U := fun n (_ t : ℝ) => expPropagator (H n) t)
      (fun n s _ t _ => expPropagator_mem_unitary (hHsa n) t) hdense (hloc T) a)
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn t ht => ?_⟩
    rw [← hconj, ← hconj]
    exact hN m hm n hn (t, t) ⟨ht, ht⟩
  have hmemT : ∀ t : ℝ, t ∈ Set.Icc (-((⌈|t|⌉₊ : ℕ) : ℝ)) (⌈|t|⌉₊ : ℕ) := fun t =>
    Set.mem_Icc.2 (abs_le.1 (Nat.le_ceil |t|))
  have hlim : ∀ t a, Tendsto (fun n => heisenberg (H n) t a) atTop
      (𝓝 (limUnder atTop fun n => heisenberg (H n) t a)) := fun t a =>
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete ((hu _ a).cauchySeq (hmemT t)))
  refine ⟨fun t a => limUnder atTop fun n => heisenberg (H n) t a, hlim, fun a => ?_⟩
  refine continuous_iff_continuousAt.2 fun t => ?_
  set T := ⌈|t|⌉₊ + 1
  have htI : t ∈ Set.Ioo (-(T : ℝ)) T := by
    have h1 := hmemT t
    simp only [T, Set.mem_Ioo, Set.mem_Icc, Nat.cast_add, Nat.cast_one] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2]
  refine ((((hu T a).tendstoUniformlyOn_of_tendsto fun s _ => hlim s a).continuousOn
    (Frequently.of_forall fun n => (continuous_heisenberg continuous_const continuous_id
      continuous_const).continuousOn)).continuousAt (Icc_mem_nhds htI.1 htI.2))

/-- **Evolved local elements** are rapidly approximated, uniformly in the volume and for bounded
times. -/
theorem exists_hasRapidApprox_heisenberg (x₀ : V) {X : Finset V} {a : A} (ha : a ∈ P X)
    (T : ℝ) : ∃ K c, 0 < c ∧ ∀ n, ∀ t, |t| ≤ T →
      HasRapidApprox P G x₀ (heisenberg (volumeHamiltonian G E h n) t a) K c := by
  obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball X x₀
  set R := max E.range R₀
  obtain ⟨v, C, hv, hC, hlr⟩ := exists_norm_commutator_heisenberg_le G R E.mult hM
  set B := 2 * exp R + C * exp (v * T)
  refine ⟨‖a‖ * (B + 1), 1, one_pos, fun n t ht => ?_⟩
  set H := volumeHamiltonian G E h n with hHdef
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_volumeHamiltonian E hsa n
  have hmemΛ : heisenberg H t a ∈ P (E.volume n ∪ X) :=
    heisenberg_mem (hP.isClosed _) (sum_mem fun (i : E.terms n) _ =>
      hP.mono (((E.mem_terms n i).1 i.2).trans subset_union_left) (hmem i))
      (hP.mono subset_union_right ha) t
  refine HasRapidApprox.of_commutator hP hmemΛ ((norm_heisenberg_le hHsa t a).trans
    (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (by positivity))))
    fun k u hu hum => ?_
  rw [one_mul, mul_assoc]
  have hL : exp (-(k : ℝ)) ≤ exp (-logDampedExponent k) :=
    exp_le_exp.2 (neg_le_neg (logDampedExponent_le_self k.cast_nonneg))
  rcases le_or_gt R k with hk | hk
  · refine (hlr hP (fun i : E.terms n => E.supp i) (fun i : E.terms n => E.anchor i)
      (fun i : E.terms n => h i)
      (fun i => (E.supp_subset i).trans (G.ball_mono _ (le_max_left _ _)))
      (E.card_anchor_le n) (fun i => hmem i) (fun i => hsa i) (fun i => hnorm i) x₀ k X
      ((E.volume n ∪ X) \ G.ball x₀ k) (hR₀.trans (G.ball_mono _ (le_max_right _ _)))
      (fun y hy => lt_of_not_ge fun hle => (mem_sdiff.1 hy).2 ((G.mem_ball _ _ _).2 hle))
      hk a ha u hum t).trans ?_
    calc C * ‖a‖ * ‖u‖ * exp (v * |t| - k) ≤ C * ‖a‖ * 1 * (exp (v * T) * exp (-(k : ℝ))) := by
          rw [← exp_add, ← sub_eq_add_neg]
          gcongr
          exact norm_le_one_of_mem_unitary hu
      _ = ‖a‖ * (C * exp (v * T) * exp (-(k : ℝ))) := by ring
      _ ≤ _ := by gcongr; simp only [B]; linarith [exp_pos (R : ℝ)]
  · refine (norm_commutator_le _ _).trans ?_
    calc 2 * ‖heisenberg H t a‖ * ‖u‖ ≤ 2 * ‖a‖ * 1 := by
          gcongr
          · exact norm_heisenberg_le hHsa t a
          · exact norm_le_one_of_mem_unitary hu
      _ = ‖a‖ * (2 * 1) := by ring
      _ ≤ ‖a‖ * (2 * (exp R * exp (-logDampedExponent k))) := by
          gcongr
          rw [← exp_add]
          refine one_le_exp ?_
          have h1 := logDampedExponent_le_self (Nat.cast_nonneg (α := ℝ) k)
          have h2 : (k : ℝ) ≤ R := by exact_mod_cast hk.le
          linarith
      _ ≤ _ := by
          rw [← mul_assoc (2 : ℝ)]
          gcongr
          simp only [B]
          linarith [mul_pos hC (exp_pos (v * T))]

omit hmem hsa hnorm in
/-- **Averaged local elements** are rapidly approximated around any site, uniformly in the
volume and in the terms. -/
theorem exists_hasRapidApprox_smearedEvolution {W : ℝ → ℝ} (hW : Integrable W) {K η : ℝ}
    (hη : 0 < η) (hdec : ∀ t, |W t| ≤ K * exp (-(η * logDampedExponent |t|))) (R₀ : ℕ) :
    ∃ C c, 0 < C ∧ 0 < c ∧ ∀ h : κ → A, (∀ i, h i ∈ P (E.supp i)) → (∀ i, IsSelfAdjoint (h i)) →
      (∀ i, ‖h i‖ ≤ M) → ∀ (x : V) (X : Finset V), X ⊆ G.ball x R₀ → ∀ a ∈ P X, ∀ n,
      HasRapidApprox P G x (smearedEvolution W (volumeHamiltonian G E h n) a) (C * ‖a‖) c := by
  set R := max E.range R₀
  obtain ⟨v, C₁, hv, hC₁, hlr⟩ := exists_norm_commutator_heisenberg_le G R E.mult hM
  obtain ⟨c, C₂, hc, hC₂, hdecay⟩ := exists_pieceBound_le_exp hη hv hW hdec
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  set C := (2 + C₁ * L) * C₂ + 3 * L * exp (c * logDampedExponent R) + 1
  refine ⟨C, c, by positivity, hc, fun h hmem hsa hnorm x X hX a ha n => ?_⟩
  set H := volumeHamiltonian G E h n with hHdef
  have hHsa : IsSelfAdjoint H := isSelfAdjoint_volumeHamiltonian E hsa n
  have hnrm := norm_smearedEvolution_le hW hHsa a
  have hmemΛ : smearedEvolution W H a ∈ P (E.volume n ∪ X) :=
    smearedEvolution_mem (hP.isClosed _) hW hHsa (sum_mem fun (i : E.terms n) _ =>
      hP.mono (((E.mem_terms n i).1 i.2).trans subset_union_left) (hmem i))
      (hP.mono subset_union_right ha)
  have hE : 1 ≤ exp (c * logDampedExponent R) :=
    one_le_exp (mul_nonneg hc.le (logDampedExponent_nonneg R.cast_nonneg))
  refine HasRapidApprox.of_commutator hP hmemΛ (hnrm.trans ?_) fun k u hu hum => ?_
  · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg a)
    nlinarith [mul_nonneg (add_nonneg zero_le_two (mul_nonneg hC₁.le hL)) hC₂.le,
      mul_le_mul_of_nonneg_left hE hL]
  set e := exp (-(c * logDampedExponent k))
  rcases le_or_gt R k with hk | hk
  · have h1 : ∀ t, ‖heisenberg H t a * u - u * heisenberg H t a‖ ≤
        C₁ * ‖a‖ * exp (-(k : ℝ)) * exp (v * |t|) := fun t => by
      refine (hlr hP (fun i : E.terms n => E.supp i) (fun i : E.terms n => E.anchor i)
        (fun i : E.terms n => h i)
        (fun i => (E.supp_subset i).trans (G.ball_mono _ (le_max_left _ _)))
        (E.card_anchor_le n) (fun i => hmem i) (fun i => hsa i) (fun i => hnorm i) x k X
        ((E.volume n ∪ X) \ G.ball x k) (hX.trans (G.ball_mono _ (le_max_right _ _)))
        (fun y hy => lt_of_not_ge fun hle => (mem_sdiff.1 hy).2 ((G.mem_ball _ _ _).2 hle))
        hk a ha u hum t).trans ?_
      rw [mul_assoc (C₁ * ‖a‖) (exp _), ← exp_add, neg_add_eq_sub]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
        (norm_le_one_of_mem_unitary hu)) (exp_pos _).le
    refine (norm_commutator_smearedEvolution_le hW hHsa (by positivity) hv.le
      (norm_le_one_of_mem_unitary hu) h1 ((k : ℝ) / (2 * v))).trans ?_
    have hpb : (∫ t in {t | (k : ℝ) / (2 * v) < |t|}, |W t|) + exp (-((k : ℝ) / 2)) ≤ C₂ * e := by
      have h2 := hdecay (k + 1)
      rw [pieceBound, Nat.cast_add_one, add_sub_cancel_right] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_left (logDampedExponent_le_logDampedExponent k.cast_nonneg
          (by linarith)) hc.le))) hC₂.le)
    have hI : 0 ≤ ∫ t in {t | (k : ℝ) / (2 * v) < |t|}, |W t| :=
      integral_nonneg fun _ => abs_nonneg _
    rw [show v * ((k : ℝ) / (2 * v)) = (k : ℝ) / 2 by field_simp,
      mul_assoc (C₁ * ‖a‖) (exp _) (exp _), ← exp_add,
      show -(k : ℝ) + (k : ℝ) / 2 = -((k : ℝ) / 2) by ring]
    calc 2 * ‖a‖ * (∫ t in {t | (k : ℝ) / (2 * v) < |t|}, |W t|) +
          C₁ * ‖a‖ * exp (-((k : ℝ) / 2)) * L
        ≤ (2 + C₁ * L) * ‖a‖ *
          ((∫ t in {t | (k : ℝ) / (2 * v) < |t|}, |W t|) + exp (-((k : ℝ) / 2))) := by
          nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hL) (norm_nonneg a)) hI,
            mul_nonneg (norm_nonneg a) (exp_pos (-((k : ℝ) / 2))).le]
      _ ≤ (2 + C₁ * L) * ‖a‖ * (C₂ * e) := mul_le_mul_of_nonneg_left hpb (by positivity)
      _ = (2 + C₁ * L) * C₂ * ‖a‖ * e := by ring
      _ ≤ C * ‖a‖ * e := by
          gcongr
          simp only [C]
          linarith [mul_nonneg hL (exp_pos (c * logDampedExponent R)).le]
  · refine (norm_commutator_le _ _).trans ?_
    calc 2 * ‖smearedEvolution W H a‖ * ‖u‖ ≤ 2 * (L * ‖a‖) * 1 := by
          gcongr
          exact norm_le_one_of_mem_unitary hu
      _ ≤ 2 * (L * ‖a‖) * (exp (c * logDampedExponent R) * e) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← exp_add]
          refine one_le_exp ?_
          have h2 := mul_le_mul_of_nonneg_left (logDampedExponent_le_logDampedExponent
            (Nat.cast_nonneg (α := ℝ) k) (show (k : ℝ) ≤ R by exact_mod_cast hk.le)) hc.le
          linarith
      _ = 2 * L * exp (c * logDampedExponent R) * ‖a‖ * e := by ring
      _ ≤ C * ‖a‖ * e := by
          gcongr
          simp only [C]
          nlinarith [mul_nonneg (add_nonneg zero_le_two (mul_nonneg hC₁.le hL)) hC₂.le,
            mul_nonneg hL (exp_pos (c * logDampedExponent R)).le]

omit hmem hsa hnorm in
/-- **Commutators with far terms.** For large volumes the commutator of a rapidly approximated
element with the terms between two volumes is small. -/
theorem exists_forall_norm_commutator_sub_le (x₀ : V) (K : ℝ) {c ε : ℝ} (hc : 0 < c)
    (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ (f : κ → A), (∀ i, f i ∈ P (E.supp i)) → (∀ i, ‖f i‖ ≤ M) →
      ∀ y, HasRapidApprox P G x₀ y K c →
        ‖(volumeHamiltonian G E f n - volumeHamiltonian G E f m) * y -
          y * (volumeHamiltonian G E f n - volumeHamiltonian G E f m)‖ ≤ ε := by
  obtain ⟨C, c', hC, hc', hsum⟩ := HasRapidApprox.exists_sum_commutator G E.range E.mult hc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ, C * M * |K| * exp (-(c' * logDampedExponent ρ)) ≤ ε := by
    have h := (tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_logDampedExponent.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul_atTop hc')).const_mul (C * M * |K|)
    rw [mul_zero] at h
    exact (h.eventually (eventually_le_nhds hε)).exists
  obtain ⟨N, hN⟩ := E.exists_forall_anchor_mem_terms (G.ball x₀ ρ)
  refine ⟨N, fun m n hm hmn f hfmem hfnorm y hy => ?_⟩
  rw [sub_mul, mul_sub, sub_sub_sub_comm, commutator_volumeHamiltonian,
    commutator_volumeHamiltonian, ← sum_sdiff (E.terms_mono hmn), add_sub_cancel_right]
  refine ((hsum hP _ E.supp E.anchor f M x₀ y K (fun i _ => E.supp_subset i)
    (fun x => E.card_le x _ fun i hi => (mem_filter.1 hi).2) (fun i _ => hfmem i)
    (fun i _ => hfnorm i) hM hy).2 ρ fun i hi => ?_).trans (le_trans ?_ hρ)
  · by_contra hlt
    exact (mem_sdiff.1 hi).2 (hN m hm i ((G.mem_ball _ _ _).2 (le_of_not_ge hlt)))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity))
      (exp_pos _).le

omit hM hmem hsa hnorm [DecidableEq κ] in
/-- Commutators of a local element with the Hamiltonians are eventually constant in the volume,
from a volume that does not depend on the terms. -/
theorem exists_forall_commutator_eq {X : Finset V} :
    ∃ N, ∀ (f : κ → A), (∀ i, f i ∈ P (E.supp i)) → ∀ a ∈ P X, ∀ n, N ≤ n →
      volumeHamiltonian G E f n * a - a * volumeHamiltonian G E f n =
        volumeHamiltonian G E f N * a - a * volumeHamiltonian G E f N := by
  obtain ⟨N, hN⟩ := E.exists_forall_anchor_mem_terms (X.biUnion fun z => G.ball z E.range)
  refine ⟨N, fun f hfmem a ha n hn => ?_⟩
  rw [commutator_volumeHamiltonian, commutator_volumeHamiltonian]
  refine (sum_subset (E.terms_mono hn) fun i _ hi => sub_eq_zero.2 ?_).symm
  refine (hP.commute (disjoint_left.2 fun z hz hz' => hi (hN N le_rfl i (mem_biUnion.2
    ⟨z, hz', ?_⟩))) (f i) (hfmem i) a ha).eq
  rw [G.mem_ball, G.dist_comm]
  exact (G.mem_ball _ _ _).1 (E.supp_subset i hz)

end LatticeDynamics
