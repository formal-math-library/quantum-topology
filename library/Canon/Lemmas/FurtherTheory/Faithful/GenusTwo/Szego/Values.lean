/-
Three values of the determinant of the Szegő kernel determine it.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.General

/-!
# Three values determine the determinant of the Szegő kernel

On a surface of genus two the difference of the determinants of two Szegő kernels is a symmetric
tensor of holomorphic differentials.  Such a tensor is determined by its values at three pairs of
points.

## Main definitions

* `FurtherTheory.Faithful.Szego.IsTriple`: three points in general position.

## Main results

* `FurtherTheory.Faithful.Szego.det_eq_add_sum`: the determinant from three values.
* `FurtherTheory.Faithful.Szego.exists_conj_of_values_eq`: two representations whose Szegő kernels
  have the same determinants at three pairs of points are conjugate.
* `FurtherTheory.Faithful.Szego.exists_isTriple`: three points in general position exist.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful.Szego

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
  {ρ ρ' : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {S S' : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {q z : ℂ}

/-- The constant term of the Szegő kernel at the diagonal has no trace. -/
theorem exists_constantTerm (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) :
    ∃ B : ℂ → Matrix (Fin 2) (Fin 2) ℂ, (∀ i j, AnalyticAt ℂ (fun w => B w i j) z) ∧
      B z 1 1 = -B z 0 0 ∧ ∀ᶠ w in 𝓝[≠] z, S z w = (z - w)⁻¹ • 1 + B w := by
  obtain ⟨B, hB, hBS⟩ := hS.pole z hz
  have hc : Tendsto (fun w : ℂ => (z, w)) (𝓝 z) (𝓝 (z, z)) := by
    exact Continuous.tendsto (by fun_prop) z
  have hc' : Tendsto (fun w : ℂ => (w, z)) (𝓝 z) (𝓝 (z, z)) := by
    exact Continuous.tendsto (by fun_prop) z
  have ha : ∀ i j, AnalyticAt ℂ (fun w => B z w i j) z := fun i j => by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc.eventually (hB i j)] with w hw
    exact hw.comp w (f := fun w => (z, w)) (by fun_prop)
  have ha' : ∀ i j, AnalyticAt ℂ (fun w => B w z i j) z := fun i j => by
    rw [analyticAt_iff_eventually_differentiableAt]
    filter_upwards [hc'.eventually (hB i j)] with w hw
    exact hw.comp w (f := fun w => (w, z)) (by fun_prop)
  have hr : ∀ᶠ w in 𝓝[≠] z, S z w = (z - w)⁻¹ • 1 + B z w := by
    refine eventually_nhdsWithin_iff.2 ((hc.eventually hBS).mono fun w hw hne => hw (Ne.symm hne))
  have hl : ∀ᶠ w in 𝓝[≠] z, S w z = (w - z)⁻¹ • 1 + B w z :=
    eventually_nhdsWithin_iff.2 ((hc'.eventually hBS).mono fun w hw hne => hw hne)
  refine ⟨B z, ha, ?_, hr⟩
  have key : ∀ᶠ w in 𝓝[≠] z, B w z 1 1 = -B z w 0 0 := by
    filter_upwards [hr, hl, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hz)] with w h1 h2
      hw
    have h3 := congrFun (congrFun (hS.swap h hfree hz hw) 1) 1
    rw [h1, h2, ← neg_sub z w, inv_neg] at h3
    simp [Matrix.adjugate_fin_two] at h3
    linear_combination h3
  refine tendsto_nhds_unique ((ha' 1 1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (((ha 0 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).neg.congr' ?_)
  filter_upwards [key] with w hw
  exact hw.symm

/-- The determinant of the Szegő kernel has a double pole without residue on the diagonal. -/
theorem exists_doublePole (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) :
    ∃ s, AnalyticAt ℂ s z ∧ ∀ᶠ w in 𝓝[≠] z, (S z w).det = ((w - z) ^ 2)⁻¹ + s w := by
  obtain ⟨B, hB, hB0, hBS⟩ := exists_constantTerm hS h hfree hz
  obtain ⟨s, hs, hs'⟩ := exists_simplePole (w := z)
    (q := fun w => -((w - z)⁻¹ * (B w 0 0 + B w 1 1)) + (B w).det)
    (g := fun w => -(B w 0 0 + B w 1 1)) (k := fun w => (B w).det)
    ((hB 0 0).add (hB 1 1)).neg (analyticAt_det hB) (Eventually.of_forall fun w => by ring)
  refine ⟨s, hs, ?_⟩
  filter_upwards [hs', hBS, self_mem_nhdsWithin] with w h1 h2 hne
  rw [hB0, add_neg_cancel, neg_zero, zero_div, zero_add] at h1
  have h3 : w - z ≠ 0 := sub_ne_zero.2 hne
  rw [← h1, h2, Matrix.det_fin_two, Matrix.det_fin_two, ← neg_sub w z, inv_neg]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, ne_eq,
    zero_ne_one, not_false_eq_true, Matrix.one_apply_ne, mul_zero, zero_add, one_ne_zero]
  field_simp
  ring

/-- The difference of the determinants of two Szegő kernels is a holomorphic differential. -/
theorem exists_differential_det (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hz : z ∈ upperHalfPlaneSet) :
    ∃ w ∈ differentials ι, ∀ q ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) z ≠ q) →
      w q = (S z q).det - (S' z q).det := by
  obtain ⟨w, hw, hw'⟩ := exists_differential h (F := {z}) (by simpa using hz)
    (q := fun q => (S z q).det - (S' z q).det) (fun q hq hn => by
      have hn' := forall_moebius_ne_comm hq (hn z (by simp))
      exact (analyticAt_det (hS.analyticAt_right h hz hq hn')).sub
        (analyticAt_det (hS'.analyticAt_right h hz hq hn'))) (fun γ q hq _ => by
      rw [det_moebius hS hz hq, det_moebius hS' hz hq, mul_sub]) fun x hx => by
      obtain rfl := Finset.mem_singleton.1 hx
      obtain ⟨s, hs, hs1⟩ := exists_doublePole hS h hfree hz
      obtain ⟨s', hs', hs1'⟩ := exists_doublePole hS' h hfree hz
      refine ⟨fun q => s q - s' q, hs.sub hs', ?_⟩
      filter_upwards [hs1, hs1'] with q h1 h2
      rw [h1, h2]
      ring
  exact ⟨w, hw, fun q hq hn => (hw' q hq).2 (by simpa using hn)⟩

/-- Three points of a surface of genus two in general position, and differentials that vanish at one
of them. -/
structure IsTriple (ι : Γ →* SL(2, ℝ)) (x : Fin 3 → ℂ) (m : Fin 3 → ℂ → ℂ) : Prop where
  mem : ∀ k, x k ∈ upperHalfPlaneSet
  eq_zero : ∀ i j, i ≠ j → ∀ w ∈ differentials ι, w (x i) = 0 → w (x j) = 0 → w = 0
  mem_differentials : ∀ k, m k ∈ differentials ι
  apply_self : ∀ k, m k (x k) = 0
  apply_mul : ∀ k, m k (x (k + 1)) * m k (x (k + 2)) = 1

variable {x : Fin 3 → ℂ} {m : Fin 3 → ℂ → ℂ}

/-- The three points are not translates of each other. -/
theorem IsTriple.moebius_ne (hx : IsTriple ι x m) {i j : Fin 3} (hij : i ≠ j) (γ : Γ) :
    moebius (ι γ) (x i) ≠ x j := fun he => by
  have h0 := hx.eq_zero i j hij (m i) (hx.mem_differentials i) (hx.apply_self i) (by
    rw [← he, (hx.mem_differentials i).2.1 γ _ (hx.mem i), hx.apply_self, mul_zero])
  have h1 := hx.apply_mul i
  rw [h0] at h1
  simp at h1

/-- The values of the determinant of the Szegő kernel at the three pairs of points. -/
def values (x : Fin 3 → ℂ) (S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) : ℂ :=
  (S (x (k + 1)) (x (k + 2))).det

/-- **The determinant of the Szegő kernel is determined by three values.** -/
theorem det_eq_add_sum (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hx : IsTriple ι x m) (hz : z ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hn : ∀ γ, moebius (ι γ) z ≠ q) :
    (S z q).det = (S' z q).det + ∑ k, (values x S k - values x S' k) * (m k z * m k q) := by
  have hR : ∀ z ∈ upperHalfPlaneSet, ∃ w ∈ differentials ι, ∀ q ∈ upperHalfPlaneSet,
      (∀ γ, moebius (ι γ) z ≠ q) → w q = (S z q).det - (S' z q).det -
        ∑ k, (values x S k - values x S' k) * (m k z * m k q) := fun z hz => by
    obtain ⟨w, hw, hw'⟩ := exists_differential_det hS hS' h hfree hz
    refine ⟨w - ∑ k, ((values x S k - values x S' k) * m k z) • m k, sub_mem hw (sum_mem fun k _ =>
      Submodule.smul_mem _ _ (hx.mem_differentials k)), fun q hq hn => ?_⟩
    rw [Pi.sub_apply, hw' q hq hn, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
  have h1 : ∀ i j, i ≠ j → (S (x i) (x j)).det - (S' (x i) (x j)).det -
      ∑ k, (values x S k - values x S' k) * (m k (x i) * m k (x j)) = 0 := by
    have a0 : m 0 (x 1) * m 0 (x 2) = 1 := hx.apply_mul 0
    have a1 : m 1 (x 2) * m 1 (x 0) = 1 := hx.apply_mul 1
    have a2 : m 2 (x 0) * m 2 (x 1) = 1 := hx.apply_mul 2
    have v0 : ∀ T, values x T 0 = (T (x 1) (x 2)).det := fun T => rfl
    have v1 : ∀ T, values x T 1 = (T (x 2) (x 0)).det := fun T => rfl
    have v2 : ∀ T, values x T 2 = (T (x 0) (x 1)).det := fun T => rfl
    have c := fun i j => det_comm hS h hfree (hx.mem i) (hx.mem j)
    have c' := fun i j => det_comm hS' h hfree (hx.mem i) (hx.mem j)
    intro i j hij
    rw [Fin.sum_univ_three, v0, v1, v2, v0, v1, v2]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij ⊢ <;>
      simp only [hx.apply_self, mul_zero, zero_mul, add_zero, zero_add]
    · linear_combination -((S (x 0) (x 1)).det - (S' (x 0) (x 1)).det) * a2
    · rw [c 2 0, c' 2 0]
      linear_combination -((S (x 2) (x 0)).det - (S' (x 2) (x 0)).det) * a1
    · rw [c 0 1, c' 0 1]
      linear_combination -((S (x 0) (x 1)).det - (S' (x 0) (x 1)).det) * a2
    · linear_combination -((S (x 1) (x 2)).det - (S' (x 1) (x 2)).det) * a0
    · linear_combination -((S (x 2) (x 0)).det - (S' (x 2) (x 0)).det) * a1
    · rw [c 1 2, c' 1 2]
      linear_combination -((S (x 1) (x 2)).det - (S' (x 1) (x 2)).det) * a0
  have h2 : ∀ i, ∀ q ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) (x i) ≠ q) →
      (S (x i) q).det - (S' (x i) q).det -
        ∑ k, (values x S k - values x S' k) * (m k (x i) * m k q) = 0 := fun i q hq hn => by
    obtain ⟨w, hw, hw'⟩ := hR _ (hx.mem i)
    have hj : ∀ j, i ≠ j → w (x j) = 0 := fun j hij => by
      rw [hw' _ (hx.mem j) (hx.moebius_ne hij), h1 i j hij]
    have h0 : w = 0 := hx.eq_zero (i + 1) (i + 2) (by fin_cases i <;> decide) w hw
      (hj _ (by fin_cases i <;> decide)) (hj _ (by fin_cases i <;> decide))
    rw [← hw' q hq hn, h0, Pi.zero_apply]
  have h3 : (S z q).det - (S' z q).det -
      ∑ k, (values x S k - values x S' k) * (m k z * m k q) = 0 := by
    by_cases hzx : ∃ i γ, moebius (ι γ) (x i) = z
    · obtain ⟨i, γ, rfl⟩ := hzx
      have hxi := hx.mem i
      have hn' : ∀ δ, moebius (ι δ) (x i) ≠ q := fun δ he => hn (δ * γ⁻¹) (by
        rw [map_mul, moebius_mul _ _ hz, map_inv, moebius_inv_moebius _ hxi, he])
      have e : ∀ {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {S}, IsSzegoKernel ι ρ S →
          (S (moebius (ι γ) (x i)) q).det = automorphyFactor (ι γ) (x i) ^ 2 * (S (x i) q).det :=
        fun {ρ S} hS => by
          rw [det_comm hS h hfree hq hz, det_moebius hS hq hxi, det_comm hS h hfree hxi hq]
      rw [e hS, e hS']
      simp only [fun k => (hx.mem_differentials k).2.1 γ _ hxi]
      rw [← mul_zero (automorphyFactor (ι γ) (x i) ^ 2), ← h2 i q hq hn', mul_sub, mul_sub,
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    · push Not at hzx
      obtain ⟨w, hw, hw'⟩ := hR z hz
      have hj : ∀ j, w (x j) = 0 := fun j => by
        have hn' := forall_moebius_ne_comm hz (hzx j)
        rw [hw' _ (hx.mem j) hn', det_comm hS h hfree (hx.mem j) hz,
          det_comm hS' h hfree (hx.mem j) hz, ← h2 j z hz (hzx j)]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [← hw' q hq hn, hx.eq_zero 0 1 (by decide) w hw (hj 0) (hj 1), Pi.zero_apply]
  linear_combination h3

/-- **Three values of the determinant determine the representation**: two representations whose
Szegő kernels have the same determinants at three pairs of points in general position are
conjugate. -/
theorem exists_conj_of_values_eq (hS : IsSzegoKernel ι ρ S) (hS' : IsSzegoKernel ι ρ' S')
    (h : IsProperCocompact ι) (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (hdim : Module.finrank ℂ (differentials ι) = 2) (hx : IsTriple ι x m)
    (hv : values x S = values x S') : ∃ u, ∀ γ, ρ' γ = u * ρ γ * u⁻¹ := by
  refine exists_conj_of_det_eq hS hS' h hfree hdim fun z hz w hw => ?_
  by_cases hn : ∀ γ, moebius (ι γ) z ≠ w
  · rw [det_eq_add_sum hS hS' h hfree hx hz hw hn, hv]
    simp
  · push Not at hn
    obtain ⟨γ, rfl⟩ := hn
    rw [orbit_right hS hz γ, orbit_right hS' hz γ]

/-- A differential that vanishes at a point. -/
theorem exists_apply_eq_zero (hdim : Module.finrank ℂ (differentials ι) = 2) (p : ℂ) :
    ∃ w ∈ differentials ι, w ≠ 0 ∧ w p = 0 := by
  have : Module.Finite ℂ (differentials ι) := Module.finite_of_finrank_pos (by omega)
  set ev : differentials ι →ₗ[ℂ] ℂ :=
    { toFun := fun w => w.1 p, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := ev) (by rw [hdim, Module.finrank_self]; omega))
  exact ⟨w.1, w.2, fun h0 => hw0 (Subtype.ext h0), hw⟩

/-- Three points are in general position if a differential that vanishes at two of them is zero. -/
theorem exists_isTriple_of_eq_zero (hdim : Module.finrank ℂ (differentials ι) = 2)
    (hx : ∀ k, x k ∈ upperHalfPlaneSet)
    (h0 : ∀ i j, i ≠ j → ∀ w ∈ differentials ι, w (x i) = 0 → w (x j) = 0 → w = 0) :
    ∃ m, IsTriple ι x m := by
  have hm : ∀ k, ∃ w ∈ differentials ι, w (x k) = 0 ∧ w (x (k + 1)) * w (x (k + 2)) = 1 :=
      fun k => by
    obtain ⟨w, hw, hw0, hwk⟩ := exists_apply_eq_zero hdim (x k)
    have e1 : w (x (k + 1)) ≠ 0 := fun h1 =>
      hw0 (h0 k (k + 1) (by fin_cases k <;> decide) w hw hwk h1)
    have e2 : w (x (k + 2)) ≠ 0 := fun h1 =>
      hw0 (h0 k (k + 2) (by fin_cases k <;> decide) w hw hwk h1)
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (w (x (k + 1)) * w (x (k + 2)))⁻¹ two_pos
    refine ⟨s • w, Submodule.smul_mem _ _ hw, by simp [hwk], ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm, ← sq, hs,
      inv_mul_cancel₀ (mul_ne_zero e1 e2)]
  choose m hm1 hm2 hm3 using hm
  exact ⟨m, hx, h0, hm1, hm2, hm3⟩

/-- **Three points in general position**, outside a countable set. -/
theorem exists_isTriple (hdim : Module.finrank ℂ (differentials ι) = 2) {N : Set ℂ}
    (hN : N.Countable) : ∃ x m, IsTriple ι x m ∧ ∀ k, x k ∉ N := by
  obtain ⟨w₀, hw₀, hw₀0, -⟩ := exists_apply_eq_zero hdim I
  have hzero := countable_zeros_of_mem hw₀ hw₀0
  have hex : ∀ {M : Set ℂ}, M.Countable → ∃ v ∈ upperHalfPlaneSet, v ∉ M := fun {M} hM => by
    obtain ⟨v, hv, hvU⟩ := (hM.dense_compl ℝ).exists_mem_open isOpen_upperHalfPlaneSet
      ⟨I, by simp [upperHalfPlaneSet]⟩
    exact ⟨v, hvU, hv⟩
  obtain ⟨a, ha, haN⟩ := hex (hN.union hzero)
  obtain ⟨A, hA, hab⟩ := exists_countable_base hdim
    ⟨w₀, hw₀, fun h0 => haN (Or.inr ⟨ha, h0⟩)⟩
  obtain ⟨b, hb, hbN⟩ := hex ((hN.union hzero).union hA)
  obtain ⟨B, hB, hbc⟩ := exists_countable_base hdim
    ⟨w₀, hw₀, fun h0 => hbN (Or.inl (Or.inr ⟨hb, h0⟩))⟩
  obtain ⟨c, hc, hcN⟩ := hex ((hN.union hA).union hB)
  simp only [mem_union, not_or] at haN hbN hcN
  have h1 := hab b hb hbN.2
  have h2 := hab c hc hcN.1.2
  have h3 := hbc c hc hcN.2
  set x : Fin 3 → ℂ := ![a, b, c] with hx
  have hbase : ∀ i j, i ≠ j → ∀ w ∈ differentials ι, w (x i) = 0 → w (x j) = 0 → w = 0 := by
    intro i j hij w hw hi hj
    fin_cases i <;> fin_cases j <;> simp [hx] at hij hi hj
    exacts [h1 w hw hi hj, h2 w hw hi hj, h1 w hw hj hi, h3 w hw hi hj, h2 w hw hj hi,
      h3 w hw hj hi]
  obtain ⟨m, hm⟩ := exists_isTriple_of_eq_zero hdim (x := x) (fun k => by
    fin_cases k
    exacts [ha, hb, hc]) hbase
  refine ⟨x, m, hm, fun k => ?_⟩
  fin_cases k
  exacts [haN.1, hbN.1.1, hcN.1.1]

end FurtherTheory.Faithful.Szego
