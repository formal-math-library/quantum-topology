/-
The energy of gradient lines of the perturbed Chern-Simons function which return to a critical
class.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.LostEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Gradient lines with many returns

A gradient line of the perturbed Chern-Simons function which is close to the same critical class at
two times has between them almost an integral multiple of the energy of an instanton.  If there are
only `m` classes, a line which is close to one of them at `n + 1` times and moves in between returns
at least `n / m` times, so its energy is large.

## Main results

* `FurtherProofs.PropertyP.mul_div_card_le_sub`: the pigeonhole principle for decreasing values.
* `FurtherProofs.PropertyP.exists_mul_div_card_le_energy`: the energy of gradient lines.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- **The pigeonhole principle for decreasing values.**  If the values `F 0 ≥ F 1 ≥ ⋯ ≥ F n` have
labels, and drop at least by `c` between two equal labels, then they drop by `c` as often as `n`
contains the number of the labels. -/
theorem mul_div_card_le_sub {κ : Type*} [Fintype κ] {F : ℕ → ℝ} {c : ℝ} {n : ℕ} {σ : ℕ → κ}
    (hF : ∀ i < n, F (i + 1) ≤ F i)
    (h : ∀ i j, i < j → j ≤ n → σ i = σ j → c ≤ F i - F j) :
    c * (n / Fintype.card κ : ℕ) ≤ F 0 - F n := by
  set m := Fintype.card κ with hm
  have hanti : ∀ i j, i ≤ j → j ≤ n → F j ≤ F i := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (hF j hj).trans (ih (by omega))
  have key : ∀ k, k * m ≤ n → c * k ≤ F 0 - F (k * m) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have h0 : k * m ≤ n := (Nat.mul_le_mul_right m k.le_succ).trans hk
      obtain ⟨i, j, hij, hs⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (m + 1) => σ (k * m + i)) (by simp [hm])
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm hs.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
      have hkm : (k + 1) * m = k * m + m := by ring
      have h1 := h (k * m + i) (k * m + j) (by simpa using hlt) (by omega) hs
      have h2 := hanti (k * m) (k * m + i) (by omega) (by omega)
      have h3 := hanti (k * m + j) ((k + 1) * m) (by omega) hk
      have h4 := ih h0
      push_cast
      linarith
  refine (key (n / m) (Nat.div_mul_le_self n m)).trans ?_
  have := hanti (n / m * m) n (Nat.div_mul_le_self n m) le_rfl
  linarith

open InstantonFloer.Closed FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] {e : OrientedFrame o} (P : PerturbationFamily e) (π : P.Element)
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Gradient lines with many returns have much energy.**  The degrees of the twisted gauge
transformations are multiples of `d`. -/
theorem exists_mul_div_card_le_energy {κ : Type*} [Fintype κ] {x : κ → Form M}
    (hx : ∀ k, x k ∈ criticalSet P π) {d : ℕ} (hd : ∀ u ∈ PropertyP.gaugeGroup (𝓡 3) (M := M) q,
      ∃ k : ℤ, gaugeDegree e u = d * k) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (A : ℝ → Form M) (n : ℕ) (t : ℕ → ℝ) (w : ℕ → M → ℍ[ℝ]) (σ : ℕ → κ),
      IsSmoothPath A → (∀ t, InstantonFloer.Closed.IsConnection (A t)) →
      (∀ s ∈ Icc (t 0) (t n), formVelocity A s = vectorField P π (A s)) →
      (∀ i < n, t i ≤ t (i + 1)) →
      (∀ i < n, ε ≤ ∫ s in Icc (t i) (t (i + 1)),
        l2Inner e (formVelocity A s) (formVelocity A s)) →
      (∀ i ≤ n, w i ∈ PropertyP.gaugeGroup (𝓡 3) q) →
      (∀ i ≤ n, ∀ a y, ‖vectorField P π (A (t i)) a y‖ ≤ 1) →
      (∀ i ≤ n, ∀ a y, ‖InstantonFloer.Closed.gaugeTransform e (w i) (A (t i)) a y -
        x (σ i) a y‖ ≤ δ) →
      (2 * Real.pi ^ 2 * d - ε) * (n / Fintype.card κ : ℕ) ≤ ∫ s in Icc (t 0) (t n),
        l2Inner e (formVelocity A s) (formVelocity A s) := by
  obtain ⟨K, hK0, hK⟩ := exists_abs_perturbedChernSimons_sub_le_of_vectorField P π
  have hpi : 0 < 2 * Real.pi ^ 2 := by positivity
  obtain ⟨δ, hδ, hδ1, hδε⟩ : ∃ δ > 0, δ ≤ 1 ∧ 2 * Real.pi ^ 2 * (K * 3 * δ) ≤ ε / 4 :=
    ⟨min 1 (ε / (4 * (2 * Real.pi ^ 2 * (K * 3) + 1))), lt_min one_pos (by positivity),
      min_le_left _ _, by
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)) hpi.le).trans ?_
        rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hpi.le (mul_nonneg hK0 (by norm_num : (0 : ℝ) ≤ 3))]⟩
  refine ⟨δ, hδ, fun A n t w σ hA hA' hflow ht hbl hw hV hnear => ?_⟩
  have hgg : ∀ i ≤ n, w i ∈ InstantonFloer.Closed.gaugeGroup M := fun i hi =>
    ⟨(hw i hi).1, (hw i hi).2.1⟩
  -- the values of the function near a class
  have hval : ∀ i ≤ n, |perturbedChernSimons P π (A (t i)) + gaugeDegree e (w i) -
      perturbedChernSimons P π (x (σ i))| ≤ K * 3 * δ := fun i hi => by
    rw [← perturbedChernSimons_gaugeTransform P π (hA' _) (hgg i hi)]
    refine (hK (x (σ i)) _ 1 δ (hx _).1 (isConnection_gaugeTransform e (hgg i hi) (hA' _))
      zero_le_one hδ.le (fun a y => ?_) (fun a y => ?_) (hnear i hi)).trans ?_
    · rw [(hx (σ i)).2]
      simp
    · rw [norm_vectorField_gaugeTransform P π (hA' _) (hgg i hi)]
      exact hV i hi a y
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hK0) hδ.le
      nlinarith [pow_le_one₀ (n := 2) hδ.le hδ1]
  have hmono : ∀ i j, i ≤ j → j ≤ n → t i ≤ t j := fun i j hij => by
    induction j, hij using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih => exact fun hj => (ih (by omega)).trans (ht j hj)
  have hen : ∀ i j, i ≤ j → j ≤ n → ∫ s in Icc (t i) (t j),
      l2Inner e (formVelocity A s) (formVelocity A s) =
        2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t i)) -
          2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t j)) := fun i j hij hj => by
    rw [integral_Icc_energy hA hA' (hmono i j hij hj) fun s hs => hflow s
      ⟨(hmono 0 i (Nat.zero_le i) (hij.trans hj)).trans hs.1, hs.2.trans (hmono j n hj le_rfl)⟩]
    ring
  have hdrop : ∀ i < n, ε ≤ 2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t i)) -
      2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t (i + 1))) := fun i hi =>
    (hbl i hi).trans_eq (hen i (i + 1) (Nat.le_succ i) hi)
  rw [hen 0 n (Nat.zero_le n) le_rfl]
  refine mul_div_card_le_sub (σ := σ)
    (F := fun i => 2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t i)))
    (fun i hi => by linarith [hdrop i hi]) fun i j hij hj hs => ?_
  -- between two equal classes
  have h1 : ε ≤ 2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t i)) -
      2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t j)) := by
    have hanti : ∀ k, i + 1 ≤ k → k ≤ n → 2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t k)) ≤
        2 * Real.pi ^ 2 * perturbedChernSimons P π (A (t (i + 1))) := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ k _ ih => exact fun hk => by linarith [ih (by omega), hdrop k hk]
    linarith [hanti j hij hj, hdrop i (hij.trans_le hj)]
  obtain ⟨a, ha⟩ := hd _ (hw i (hij.le.trans hj))
  obtain ⟨b, hb⟩ := hd _ (hw j hj)
  have h2 := hval i (hij.le.trans hj)
  have h3 := hval j hj
  rw [hs] at h2
  rw [ha] at h2
  rw [hb] at h3
  have h4 : |perturbedChernSimons P π (A (t i)) - perturbedChernSimons P π (A (t j)) -
      d * ((b - a : ℤ) : ℝ)| ≤ 2 * (K * 3 * δ) := by
    rw [abs_le] at h2 h3 ⊢
    push_cast
    constructor <;> nlinarith [h2.1, h2.2, h3.1, h3.2]
  have h5 := abs_le.1 h4
  have h6 : 0 < d * ((b - a : ℤ) : ℝ) := by nlinarith [h5.1, h5.2]
  have h7 : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by
    have h8 : 0 < ((b - a : ℤ) : ℝ) := pos_of_mul_pos_right h6 (Nat.cast_nonneg d)
    exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast h8 : (0 : ℤ) < b - a)
  have h9 : (d : ℝ) ≤ d * ((b - a : ℤ) : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg d) h7
  nlinarith [h5.1, h5.2]

end FurtherProofs.PropertyP
