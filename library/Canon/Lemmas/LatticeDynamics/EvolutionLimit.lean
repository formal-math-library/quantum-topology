/-
Thermodynamic limit of evolutions of finite-range Hamiltonians and of their averages in time.
-/
import Canon.Lemmas.LatticeDynamics.Generator

/-!
# Convergence of finite-volume evolutions

For an interaction of bounded range with bounded terms, given by terms `h i` in an algebra with a
net of local algebras, the evolutions of a local observable in an increasing exhausting sequence of
finite volumes form a Cauchy sequence, uniformly for bounded times and uniformly in the parameter,
and so do the pieces of the generator of the spectral flow with a fixed centre and radius.

* `LatticeDynamics.VolumeSequence`: an increasing exhausting sequence of volumes with its terms.
* `LatticeDynamics.exists_norm_heisenberg_sub_le`: the evolutions.
* `LatticeDynamics.exists_norm_smearedEvolution_sub_le`: the averaged evolutions.
* `LatticeDynamics.exists_norm_generatorPiece_sub_le`: the pieces of the generator.
-/

open MeasureTheory Real Finset Filter
open scoped Topology

namespace LatticeDynamics

variable {V : Type*} [DecidableEq V] (G : SiteGeometry V)

/-- Finite volumes increasing to the whole space, for terms with supports `supp` of radius `range`
around the site `anchor` of the support and at most `mult` of them at a site, with the finite sets
of the terms inside each volume. -/
structure VolumeSequence (κ : Type*) where
  /-- The support of a term. -/
  supp : κ → Finset V
  /-- A site of the support of a term. -/
  anchor : κ → V
  /-- The range. -/
  range : ℕ
  /-- The number of terms at a site. -/
  mult : ℕ
  /-- The volumes. -/
  volume : ℕ → Finset V
  /-- The terms in a volume. -/
  terms : ℕ → Finset κ
  anchor_mem : ∀ i, anchor i ∈ supp i
  supp_subset : ∀ i, supp i ⊆ G.ball (anchor i) range
  card_le : ∀ (x : V) (s : Finset κ), (∀ i ∈ s, anchor i = x) → s.card ≤ mult
  volume_mono : Monotone volume
  exists_mem_volume : ∀ x, ∃ n, x ∈ volume n
  mem_terms : ∀ n i, i ∈ terms n ↔ supp i ⊆ volume n

namespace VolumeSequence

variable {G} {κ : Type*} (E : VolumeSequence G κ)

omit [DecidableEq V] in
/-- The terms increase with the volume. -/
theorem terms_mono : Monotone E.terms := fun m n h i hi =>
  (E.mem_terms n i).2 (((E.mem_terms m i).1 hi).trans (E.volume_mono h))

omit [DecidableEq V] in
/-- Every finite set of sites is eventually in the volume. -/
theorem exists_subset_volume (s : Finset V) : ∃ N, ∀ n, N ≤ n → s ⊆ E.volume n := by
  choose f hf using E.exists_mem_volume
  exact ⟨s.sup f, fun n hn z hz => E.volume_mono ((le_sup hz).trans hn) (hf z)⟩

/-- The terms centred in a finite set are eventually all in the volume. -/
theorem exists_forall_anchor_mem_terms (s : Finset V) :
    ∃ N, ∀ n, N ≤ n → ∀ i, E.anchor i ∈ s → i ∈ E.terms n := by
  obtain ⟨N, hN⟩ := E.exists_subset_volume (s.biUnion fun x => G.ball x E.range)
  exact ⟨N, fun n hn i hi => (E.mem_terms n i).2 fun z hz =>
    hN n hn (mem_biUnion.2 ⟨_, hi, E.supp_subset i hz⟩)⟩

/-- The terms are at most `mult` at each site. -/
theorem card_anchor_le [DecidableEq κ] (n : ℕ) (x : V) :
    (Finset.filter (fun i : E.terms n => E.anchor i.1 = x) univ).card ≤ E.mult := by
  rw [← card_map (Function.Embedding.subtype _)]
  exact E.card_le x _ fun i hi => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
    exact (Finset.mem_filter.1 hj).2

end VolumeSequence

variable {κ : Type*} [DecidableEq κ] (E : VolumeSequence G κ) {A : Type*} [CStarAlgebra A]
  {P : Finset V → StarSubalgebra ℂ A}

/-- The Hamiltonian of the terms in the `n`th volume. -/
noncomputable def volumeHamiltonian (h : κ → A) (n : ℕ) : A := ∑ i : E.terms n, h i

variable (hP : IsLocalNet P) {M : ℝ} (hM : 0 ≤ M)

include hP hM in
/-- **The evolutions of a local observable are a Cauchy sequence**, uniformly for bounded times
and for all interactions with the same bounds. -/
theorem exists_norm_heisenberg_sub_le (X : Finset V) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ h : κ → A, (∀ i, h i ∈ P (E.supp i)) →
      (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) → ∀ a ∈ P X, ‖a‖ ≤ M → ∀ t, |t| ≤ T →
        ‖heisenberg (volumeHamiltonian G E h n) t a
          - heisenberg (volumeHamiltonian G E h m) t a‖ ≤ ε := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, -⟩
  · refine ⟨0, fun m n _ _ h hmem hsa _ a ha _ t _ => le_of_eq_of_le ?_ hε.le⟩
    have hcomm : ∀ k, heisenberg (volumeHamiltonian G E h k) t a = a := fun k => by
      have hH : volumeHamiltonian G E h k ∈ P (E.volume k) :=
        sum_mem fun i _ => hP.mono ((E.mem_terms k i).1 i.2) (hmem i)
      have hsaH : IsSelfAdjoint (volumeHamiltonian G E h k) := by
        simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
      have hU : expPropagator (volumeHamiltonian G E h k) t ∈ P (E.volume k) := by
        have h1 := heisenberg_mem (hP.isClosed (E.volume k)) hH (one_mem _) (t / 2)
        rw [show expPropagator (volumeHamiltonian G E h k) t
          = NormedSpace.exp (-((Complex.I * (t : ℂ)) • volumeHamiltonian G E h k)) from rfl,
          NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        exact (hP.isClosed _).mem_of_tendsto
          (NormedSpace.expSeries_summable' (𝕂 := ℂ) _).hasSum (.of_forall fun s =>
            sum_mem fun j _ => SMulMemClass.smul_mem _
              (pow_mem (neg_mem (SMulMemClass.smul_mem _ hH)) j))
      rw [heisenberg_eq_conj hsaH, mul_assoc,
        (hP.commute (disjoint_empty_left _) a ha _ hU).eq, ← mul_assoc,
        Unitary.star_mul_self_of_mem (expPropagator_mem_unitary hsaH t), one_mul]
    rw [hcomm, hcomm, sub_self, norm_zero]
  obtain ⟨R₀, hR₀⟩ := G.exists_subset_ball X x₀
  set R := max E.range R₀
  obtain ⟨v, C, hv, hC, hlr⟩ := exists_norm_commutator_heisenberg_le G R E.mult hM
  obtain ⟨Cs, hCs, hsum⟩ := exists_sum_exp_neg_le (d := G.dist) G.growth_nonneg G.card_le
    (show (0 : ℝ) < 1 / 2 by norm_num)
  set K : ℝ := (C + 2) * M * M * exp (2 * R + 1) * exp (v * |T|)
  have hK : 0 ≤ K := by positivity
  set bound : ℕ → ℝ := fun r => |T| * (E.mult * K * (exp (-((r : ℝ) / 2)) * Cs)) with hbound
  have hto : Tendsto bound atTop (𝓝 0) := by
    have h1 : Tendsto (fun r : ℕ => exp (-((r : ℝ) / 2))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)
    simpa [hbound] using (((h1.mul_const Cs).const_mul (E.mult * K)).const_mul |T|)
  obtain ⟨r, hr⟩ := ((hto.eventually (eventually_le_nhds hε)).exists)
  obtain ⟨N, hN⟩ := E.exists_forall_anchor_mem_terms (G.ball x₀ r)
  refine ⟨N, fun m n hm hmn h hmem hsa hnorm a ha hanorm t ht => le_trans ?_ hr⟩
  set Hn := volumeHamiltonian G E h n with hHn
  set Hm := volumeHamiltonian G E h m with hHm
  have hHsa : ∀ k, IsSelfAdjoint (volumeHamiltonian G E h k) := fun k => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hstep : ∀ r' : ℝ, |t - r'| ≤ |T| →
      ‖(Hn - Hm) * heisenberg Hm (t - r') a - heisenberg Hm (t - r') a * (Hn - Hm)‖ ≤
        E.mult * K * (exp (-((r : ℝ) / 2)) * Cs) := by
    intro q hq
    have hdiff : Hn - Hm = ∑ i ∈ E.terms n \ E.terms m, h i := by
      rw [hHn, hHm, volumeHamiltonian, volumeHamiltonian, sum_coe_sort, sum_coe_sort,
        ← sum_sdiff (E.terms_mono hmn), add_sub_cancel_right]
    rw [hdiff, sum_mul, mul_sum, ← sum_sub_distrib]
    have hterm : ∀ i ∈ E.terms n \ E.terms m,
        ‖h i * heisenberg Hm (t - q) a - heisenberg Hm (t - q) a * h i‖ ≤
          K * exp (-(G.dist x₀ (E.anchor i) : ℝ)) := by
      intro i _
      rw [norm_sub_rev]
      set d := G.dist x₀ (E.anchor i) with hd
      have hte : exp (v * |t - q|) ≤ exp (v * |T|) :=
        exp_le_exp.2 (mul_le_mul_of_nonneg_left hq hv.le)
      rcases le_or_gt d (2 * R) with hdR | hdR
      · refine (norm_commutator_le _ _).trans ?_
        calc 2 * ‖heisenberg Hm (t - q) a‖ * ‖h i‖ ≤ 2 * M * M := by
              gcongr
              · exact (norm_heisenberg_le (hHsa m) _ a).trans hanorm
              · exact hnorm i
          _ ≤ 2 * M * M * (exp (2 * R + 1) * exp (v * |T|) * exp (-(d : ℝ))) := by
              refine le_mul_of_one_le_right (by positivity) ?_
              rw [← exp_add, ← exp_add]
              refine one_le_exp ?_
              have : (d : ℝ) ≤ 2 * R := by exact_mod_cast hdR
              have := mul_nonneg hv.le (abs_nonneg T)
              linarith
          _ ≤ K * exp (-(d : ℝ)) := by
              simp only [K]
              nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC.le (mul_nonneg hM hM))
                (exp_pos (2 * (R : ℝ) + 1)).le)
                (mul_nonneg (exp_pos (v * |T|)).le (exp_pos (-(d : ℝ))).le)]
      · have hRd : R + 1 ≤ d := by omega
        have hfar : ∀ y ∈ E.supp i, d - R - 1 < G.dist x₀ y := fun y hy => by
          have h1 := (G.mem_ball _ _ _).1 (E.supp_subset i hy)
          have h2 := G.dist_triangle x₀ (E.anchor i) y
          have h3 := G.dist_comm y (E.anchor i)
          have : E.range ≤ R := le_max_left _ _
          omega
        refine (hlr hP (fun j : E.terms m => E.supp j) (fun j => E.anchor j) (fun j => h j)
          (fun j => (E.supp_subset j).trans (G.ball_mono _ (le_max_left _ _)))
          (E.card_anchor_le m) (fun j => hmem j) (fun j => hsa j) (fun j => hnorm j) x₀ (d - R - 1)
          X (E.supp i) (hR₀.trans (G.ball_mono _ (le_max_right _ _))) hfar (by omega) a ha (h i)
          (hmem i) (t - q)).trans ?_
        rw [sub_eq_add_neg (v * |t - q|), exp_add]
        have h4 : exp (-((d - R - 1 : ℕ) : ℝ)) ≤ exp (2 * R + 1) * exp (-(d : ℝ)) := by
          rw [← exp_add, exp_le_exp, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
          linarith
        calc C * ‖a‖ * ‖h i‖ * (exp (v * |t - q|) * exp (-((d - R - 1 : ℕ) : ℝ)))
            ≤ (C + 2) * M * M * (exp (v * |T|) * (exp (2 * R + 1) * exp (-(d : ℝ)))) := by
              gcongr
              · linarith
              · exact hnorm i
          _ = K * exp (-(d : ℝ)) := by simp only [K]; ring
    refine (norm_sum_le_of_le _ hterm).trans ?_
    set s := E.terms n \ E.terms m
    have hfarA : ∀ x ∈ s.image E.anchor, r < G.dist x₀ x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact lt_of_not_ge fun hle => (Finset.mem_sdiff.1 hi).2 (hN m hm i ((G.mem_ball _ _ _).2 hle))
    calc ∑ i ∈ s, K * exp (-(G.dist x₀ (E.anchor i) : ℝ))
        = ∑ x ∈ s.image E.anchor, ((s.filter fun i => E.anchor i = x).card : ℝ) *
            (K * exp (-(G.dist x₀ x : ℝ))) := by
          rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem E.anchor hi)]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s.image E.anchor, E.mult * (K * (exp (-((r : ℝ) / 2)) *
            exp (-(1 / 2 * logDampedExponent (G.dist x₀ x))))) := by
          refine sum_le_sum fun x hx => mul_le_mul (Nat.cast_le.2 (E.card_le x _ fun i hi =>
            (Finset.mem_filter.1 hi).2)) (mul_le_mul_of_nonneg_left ?_ hK) (by positivity)
            (Nat.cast_nonneg _)
          rw [← exp_add, exp_le_exp]
          have h5 := logDampedExponent_le_self (Nat.cast_nonneg (α := ℝ) (G.dist x₀ x))
          have h6 : (r : ℝ) ≤ G.dist x₀ x := by exact_mod_cast (hfarA x hx).le
          linarith
      _ ≤ E.mult * K * (exp (-((r : ℝ) / 2)) * Cs) := by
          simp only [← mul_sum]
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum x₀ _) (exp_pos _).le)
            (by positivity)
  set U : A → ℝ → ℝ → A := fun H s t => expPropagator H (t - s)
  have hUd : ∀ H : A, ∀ s t, HasDerivAt (U H s) (generatorField (fun _ => H) t (U H s t)) t :=
    fun H s t => by simpa [U, generatorField] using
      (hasDerivAt_expPropagator H (t - s)).comp_sub_const t s
  have hUm : ∀ r' s t, U Hm r' t * U Hm s r' = U Hm s t := fun r' s t => by
    have hc : Commute (-((Complex.I * ((t - r' : ℝ) : ℂ)) • Hm))
        (-((Complex.I * ((r' - s : ℝ) : ℂ)) • Hm)) :=
      ((Commute.refl Hm).smul_left _).smul_right _ |>.neg_left.neg_right
    simp only [U, expPropagator]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    rw [← NormedSpace.exp_add_of_commute hc]
    congr 1
    rw [← neg_add, ← add_smul]
    congr 2
    push_cast; ring
  have hmain := norm_conj_sub_le (D := fun _ => Hn) (D' := fun _ => Hm) continuous_const
    continuous_const (fun _ => hHsa n) (fun _ => hHsa m) (U := U Hn) (U' := U Hm)
    (fun s => by simp [U]) (fun s t => expPropagator_mem_unitary (hHsa n) _) (hUd Hn)
    (fun s => by simp [U]) (fun s t => expPropagator_mem_unitary (hHsa m) _) (hUd Hm) hUm a 0 t
    (fun _ => E.mult * K * (exp (-((r : ℝ) / 2)) * Cs)) continuous_const fun q hq => by
      have h := Set.abs_sub_left_of_mem_uIcc (Set.uIcc_comm 0 t ▸ hq)
      rw [zero_sub, abs_neg, abs_sub_comm] at h
      have h' := hstep q (h.trans (ht.trans (le_abs_self T)))
      rw [heisenberg_eq_conj (hHsa m)] at h'
      exact h'
  simp only [U, sub_zero, intervalIntegral.integral_const, smul_eq_mul] at hmain
  rw [heisenberg_eq_conj (hHsa n), heisenberg_eq_conj (hHsa m)]
  refine hmain.trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ E.mult * K * (exp (-((r : ℝ) / 2)) * Cs) by positivity),
    hbound]
  exact mul_le_mul_of_nonneg_right (ht.trans (le_abs_self T)) (by positivity)

include hP hM in
/-- **The averaged evolutions of a local observable are a Cauchy sequence.** -/
theorem exists_norm_smearedEvolution_sub_le {W : ℝ → ℝ} (hW : Integrable W) (X : Finset V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ h : κ → A, (∀ i, h i ∈ P (E.supp i)) →
      (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) → ∀ a ∈ P X, ‖a‖ ≤ M →
        ‖smearedEvolution W (volumeHamiltonian G E h n) a
          - smearedEvolution W (volumeHamiltonian G E h m) a‖ ≤ ε := by
  set L := ∫ t, |W t|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have htail : Tendsto (fun k : ℕ => ∫ t in {t : ℝ | (k : ℝ) < |t|}, |W t|) atTop (𝓝 0) := by
    have h := tendsto_setIntegral_of_antitone (μ := MeasureTheory.volume)
      (s := fun k : ℕ => {t : ℝ | (k : ℝ) < |t|})
      (fun k => measurableSet_lt measurable_const measurable_norm)
      (fun i j hij t (ht : (j : ℝ) < |t|) => lt_of_le_of_lt (Nat.cast_le.2 hij) ht)
      ⟨0, hW.abs.integrableOn⟩
    rwa [show (⋂ k : ℕ, {t : ℝ | (k : ℝ) < |t|}) = ∅ from
      Set.eq_empty_of_forall_notMem fun t ht => by
        obtain ⟨k, hk⟩ := exists_nat_ge |t|
        exact absurd (Set.mem_iInter.1 ht k : (k : ℝ) < |t|) (not_lt.2 hk),
      setIntegral_empty] at h
  obtain ⟨k, hk⟩ := (htail.eventually (eventually_le_nhds
    (show 0 < ε / 2 / (2 * M + 1) by positivity))).exists
  obtain ⟨N, hN⟩ := exists_norm_heisenberg_sub_le G E hP hM X k
    (show 0 < ε / 2 / (L + 1) by positivity)
  refine ⟨N, fun m n hm hmn h hmem hsa hnorm a ha hanorm => ?_⟩
  have hHsa : ∀ j, IsSelfAdjoint (volumeHamiltonian G E h j) := fun j => by
    simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq]
  have hs : MeasurableSet {t : ℝ | (k : ℝ) < |t|} :=
    measurableSet_lt measurable_const measurable_norm
  rw [smearedEvolution, smearedEvolution,
    ← integral_sub (integrable_heisenberg hW (hHsa n) a) (integrable_heisenberg hW (hHsa m) a)]
  refine (norm_integral_le_of_norm_le (((hW.abs.indicator hs).const_mul (2 * M)).add
    (hW.abs.const_mul (ε / 2 / (L + 1)))) (.of_forall fun t => ?_)).trans ?_
  · rw [← smul_sub, norm_smul, Real.norm_eq_abs, Pi.add_apply]
    by_cases ht : (k : ℝ) < |t|
    · rw [Set.indicator_of_mem (show t ∈ {t : ℝ | (k : ℝ) < |t|} from ht)]
      have h1 := (norm_sub_le _ _).trans (add_le_add
        ((norm_heisenberg_le (hHsa n) t a).trans hanorm)
        ((norm_heisenberg_le (hHsa m) t a).trans hanorm))
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W t)),
        mul_nonneg (show 0 ≤ ε / 2 / (L + 1) by positivity) (abs_nonneg (W t))]
    · rw [Set.indicator_of_notMem (show t ∉ {t : ℝ | (k : ℝ) < |t|} from ht)]
      have h1 := hN m n hm hmn h hmem hsa hnorm a ha hanorm t (not_lt.1 ht)
      nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg (W t))]
  · rw [integral_add' ((hW.abs.indicator hs).const_mul _) (hW.abs.const_mul _), integral_const_mul,
      integral_const_mul, integral_indicator hs]
    calc 2 * M * (∫ t in {t : ℝ | (k : ℝ) < |t|}, |W t|) + ε / 2 / (L + 1) * L
        ≤ (2 * M + 1) * (ε / 2 / (2 * M + 1)) + ε / 2 / (L + 1) * (L + 1) := by
          refine add_le_add (mul_le_mul (by linarith) hk
            (integral_nonneg fun _ => abs_nonneg _) (by positivity))
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ = ε := by field_simp; ring

include hM in
/-- **The pieces of the generator with a fixed centre and radius are a Cauchy sequence.** -/
theorem exists_norm_generatorPiece_sub_le {W : ℝ → ℝ} (hW : Integrable W) (x : V) (k : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ m n, N ≤ m → m ≤ n → ∀ h a : κ → A, (∀ i, h i ∈ P (E.supp i)) →
      (∀ i, IsSelfAdjoint (h i)) → (∀ i, ‖h i‖ ≤ M) → (∀ i, a i ∈ P (E.supp i)) →
      (∀ i, ‖a i‖ ≤ M) →
        ‖generatorPiece G hP W (E.volume n) (fun i : E.terms n => E.anchor i)
            (volumeHamiltonian G E h n) (fun i : E.terms n => a i) x k
          - generatorPiece G hP W (E.volume m) (fun i : E.terms m => E.anchor i)
            (volumeHamiltonian G E h m) (fun i : E.terms m => a i) x k‖ ≤ ε := by
  obtain ⟨N₁, hN₁⟩ := exists_norm_smearedEvolution_sub_le G E hP hM hW (G.ball x E.range)
    (show 0 < ε / (2 * (E.mult + 1)) by positivity)
  obtain ⟨N₂, hN₂⟩ := E.exists_forall_anchor_mem_terms {x}
  refine ⟨max N₁ N₂, fun m n hm hmn h a hmem hsa hnorm hamem hanorm => ?_⟩
  have hm₁ := (le_max_left _ _).trans hm
  have hm₂ := (le_max_right _ _).trans hm
  set S := (E.terms m).filter fun i => E.anchor i = x with hS
  have hset : (E.terms n).filter (fun i => E.anchor i = x) = S := by
    ext i
    simp only [hS, Finset.mem_filter]
    exact ⟨fun hi => ⟨hN₂ m hm₂ i (by simp [hi.2]), hi.2⟩, fun hi => ⟨E.terms_mono hmn hi.1, hi.2⟩⟩
  have hsum : ∀ (j : ℕ) (f : κ → A),
      ∑ i ∈ Finset.filter (fun i : E.terms j => E.anchor i.1 = x) univ, f i.1
        = ∑ i ∈ (E.terms j).filter (fun i => E.anchor i = x), f i := fun j f => by
    rw [sum_filter, sum_filter, sum_coe_sort (E.terms j) fun i => if E.anchor i = x then f i else 0]
  simp only [generatorPiece]
  rw [hsum n fun i => hP.localPiece (E.volume n) (G.ball x)
      (smearedEvolution W (volumeHamiltonian G E h n) (a i)) k,
    hsum m fun i => hP.localPiece (E.volume m) (G.ball x)
      (smearedEvolution W (volumeHamiltonian G E h m) (a i)) k, hset, ← sum_sub_distrib]
  refine (norm_sum_le_of_le S (n := fun _ => ε / (E.mult + 1)) fun i hi => ?_).trans ?_
  swap
  · rw [sum_const, nsmul_eq_mul]
    calc (S.card : ℝ) * (ε / (E.mult + 1)) ≤ (E.mult + 1 : ℝ) * (ε / (E.mult + 1)) := by
          refine mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (Nat.cast_le.2 (E.card_le x _
            fun i hi => (Finset.mem_filter.1 hi).2)) zero_le_one) (by positivity)
      _ = ε := by field_simp
  rw [Finset.mem_filter] at hi
  have haP : a i ∈ P (G.ball x E.range) := hP.mono (hi.2 ▸ E.supp_subset i) (hamem i)
  set yn := smearedEvolution W (volumeHamiltonian G E h n) (a i)
  set ym := smearedEvolution W (volumeHamiltonian G E h m) (a i)
  have hd : ‖yn - ym‖ ≤ ε / (2 * (E.mult + 1)) :=
    hN₁ m n hm₁ hmn h hmem hsa hnorm (a i) haP (hanorm i)
  have hymem : ym ∈ P (E.volume m) :=
    smearedEvolution_mem (hP.isClosed _) hW
      (by simp [volumeHamiltonian, isSelfAdjoint_iff, star_sum, (hsa _).star_eq])
      (sum_mem fun j _ => hP.mono ((E.mem_terms m j).1 j.2) (hmem j))
      (hP.mono ((E.mem_terms m i).1 hi.1) (hamem i))
  have hexp : ∀ j, ‖hP.expect (E.volume n \ G.ball x j) yn
      - hP.expect (E.volume m \ G.ball x j) ym‖ ≤ ε / (2 * (E.mult + 1)) := by
    intro j
    rw [← hP.expect_eq_of_commute (T := E.volume n \ G.ball x j)
      (sdiff_subset_sdiff (E.volume_mono hmn) le_rfl) (a := ym) (fun z hz u hu =>
        hP.commute (disjoint_singleton_right.2 fun hzm => (Finset.mem_sdiff.1 hz).2
          (Finset.mem_sdiff.2 ⟨hzm, (Finset.mem_sdiff.1 (Finset.mem_sdiff.1 hz).1).2⟩)) ym hymem u hu), ← map_sub]
    exact (hP.norm_expect_le _ _).trans hd
  have hhalf : ε / (2 * (E.mult + 1)) + ε / (2 * (E.mult + 1)) = ε / ((E.mult : ℝ) + 1) := by
    field_simp; ring
  cases k with
  | zero =>
    refine (hexp 0).trans ?_
    rw [← hhalf]; exact le_add_of_nonneg_right (by positivity)
  | succ j =>
    rw [IsLocalNet.localPiece, IsLocalNet.localPiece, sub_sub_sub_comm, ← hhalf]
    exact (norm_sub_le _ _).trans (add_le_add (hexp (j + 1)) (hexp j))

end LatticeDynamics
