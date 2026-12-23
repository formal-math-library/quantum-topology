import Canon.LMO.Invariant
import Canon.Lemmas.LMO.ForestClosure
import Canon.Lemmas.LMO.CodePartner
import Canon.Lemmas.LMO.PairClosure
import Canon.Lemmas.LMO.TruncatedUnit
import Canon.Lemmas.LMO.UnknotClass
import Canon.Lemmas.ChordDiagram.Functional
import Canon.Lemmas.Kontsevich.FramedTerms
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The classes of the unknots with framings `±1` are invertible for every `n`

On a diagram of `n` chords on one circle the map `ι_n` takes the value `δ (δ + 2) ⋯ (δ + 2n - 2)`
times the empty graph, whatever the diagram. So in degree zero `[ι_n(Ž(K))]` only sees the sum of
the coefficients of the term of degree `n` of `Ž(K)`. This sum is multiplicative and kills the
deframed diagrams, hence it is `(ε/2)^n / n!` for the unknot with framing `ε`; so the class
begins with a multiple of the empty graph that is not zero when `ε ≠ 0`.

## Main results

* `LMO.iota_of_mem_degree_eq`, `LMO.iota_of_length_eq`: the map `ι_n` on the diagrams with `n`
  chords on one circle.
* `LMO.exists_iotaClass_unknot_eq`: the class of the unknot with framing `ε`.
* `LMO.isUnit_iotaClass_unknot`: the class of the unknot with framing `ε ≠ 0` is invertible.
-/

noncomputable section

namespace ChordDiagram

variable {R : Type*} [CommRing R] {φ : Space R 1 →ₗ[R] R}
  (hφ : ∀ (w : Fin 1 → List ℕ) (h : IsCode w), φ (Space.of R (OnCircles.mk w h)) = 1)

include hφ

/-- The sum of the coefficients is multiplicative for the connected sum. -/
theorem apply_mul_of_forall_eq_one (a b : Space R 1) : φ (a * b) = φ a * φ b := by
  have h : (Space.connectedSum 0).compr₂ φ = (LinearMap.mul R R).compl₁₂ φ φ := by
    refine Space.hom_ext fun A => Space.hom_ext fun B => ?_
    obtain ⟨u, hu, rfl⟩ := A.exists_mk
    obtain ⟨w, hw, rfl⟩ := B.exists_mk
    simp [Space.connectedSum_of_mk_eq_of 0 hu hw, hφ]
  rw [Space.mul_eq_connectedSum]
  exact LinearMap.congr_fun₂ h a b

/-- The sum of the coefficients of the deframing of a combination of diagrams with chords is
zero. -/
theorem apply_unframedSection_of_forall_eq_one {d : ℕ} (hd : 0 < d) {x : ReducedSpace R 1}
    (hx : x ∈ ReducedSpace.degree R 1 d) : φ (unframedSection R 1 x) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    rw [unframedSection_of, OnCircles.isolateSum_mk _ hw, map_sum]
    have hne : (selfLetters w).Nonempty := by
      have hlen : (flat w).length = 2 * d := by
        have h2 : (OnCircles.mk w hw).order = d := hD
        rw [OnCircles.order_mk, ← length_flat, hw.length_flat,
          Nat.mul_div_cancel_left _ (by decide)] at h2
        rw [hw.length_flat, h2]
      have hpos : 0 < (w 0).length := by
        rw [length_flat, Fin.sum_univ_one] at hlen
        omega
      obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos hpos
      refine ⟨a, mem_selfLetters.2 ⟨0, ?_⟩⟩
      have h2 := hw 0 a ha
      rwa [Fin.sum_univ_one] at h2
    have hone : ∀ S ∈ (selfLetters w).powerset,
        φ ((-1 : R) ^ S.card • Space.ofWords R (isolate w S)) = (-1 : R) ^ S.card := by
      intro S hS
      have hc : IsCode (isolate w S) := hw.of_count_eq (count_isolate fun x hx c hc =>
        count_eq_two_of_mem_selfLetters (hw.count_flat_le x) (Finset.mem_powerset.1 hS hx) hc)
      rw [map_smul, Space.ofWords_of_isCode _ hc, hφ, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hone]
    have h := Finset.prod_add (fun _ : ℕ => (-1 : R)) (fun _ => 1) (selfLetters w)
    simp only [neg_add_cancel, Finset.prod_const, one_pow, mul_one] at h
    rw [← h, zero_pow (Finset.card_ne_zero.2 hne)]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-- The diagram without chords has coefficient sum one. -/
theorem apply_one_of_forall_eq_one : φ (1 : Space R 1) = 1 :=
  hφ _ isCode_empty

/-- The power series of the sums of the coefficients of the terms of a product. -/
theorem coeffSum_mul (x y : Space.Completed R 1) :
    PowerSeries.mk (fun d => φ ((x * y) d)) =
      PowerSeries.mk (fun d => φ (x d)) * PowerSeries.mk (fun d => φ (y d)) := by
  ext n
  simp [PowerSeries.coeff_mul, Space.Completed.mul_apply, apply_mul_of_forall_eq_one hφ]

/-- The power series of the sums of the coefficients of the terms of the unit. -/
theorem coeffSum_one : PowerSeries.mk (fun d => φ ((1 : Space.Completed R 1) d)) = 1 := by
  ext n
  rw [PowerSeries.coeff_mk, Space.Completed.one_apply, PowerSeries.coeff_one]
  split_ifs
  · exact apply_one_of_forall_eq_one hφ
  · exact map_zero φ

end ChordDiagram

namespace Kontsevich

open ChordDiagram

variable {φ : Space ℂ 1 →ₗ[ℂ] ℂ}
  (hφ : ∀ (w : Fin 1 → List ℕ) (h : IsCode w), φ (Space.of ℂ (OnCircles.mk w h)) = 1)

include hφ

/-- For the framing zero the sums of the coefficients of the framed integral of the hump form
the series one. -/
theorem coeffSum_framedIntegral_hump :
    PowerSeries.mk (fun d => φ (framedIntegral hump 0 d)) = 1 := by
  ext n
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_one, framedIntegral_knot_zero]
  change φ (unframedSection ℂ 1 (integral hump n)) = _
  split_ifs with h
  · rw [h, integral_knot_apply_zero, unframedSection_one, apply_one_of_forall_eq_one hφ]
  · exact apply_unframedSection_of_forall_eq_one hφ (Nat.pos_of_ne_zero h) (integral hump n).2

/-- The sums of the coefficients of the inverse of the framed integral of the hump form the
series one. -/
theorem coeffSum_inverse_framedIntegral_hump :
    PowerSeries.mk (fun d => φ (Ring.inverse (framedIntegral hump 0) d)) = 1 := by
  have h := coeffSum_mul hφ (Ring.inverse (framedIntegral hump 0)) (framedIntegral hump 0)
  rw [Ring.inverse_mul_cancel _
      (Space.Completed.isUnit_of_apply_zero _ (framedIntegral_apply_zero hump 0)),
    coeffSum_one hφ, coeffSum_framedIntegral_hump hφ, mul_one] at h
  exact h.symm

end Kontsevich

namespace LMO

open ChordDiagram Kontsevich Jacobi

/-- The sum of the coefficients of the term of degree `d` of `Ž` of the unknot with framing `ε`
is `(ε/2)^d / d!`. -/
theorem apply_modifiedIntegral_unknot {φ : ChordDiagram.Space ℂ 1 →ₗ[ℂ] ℂ}
    (hφ : ∀ (w : Fin 1 → List ℕ) (h : IsCode w),
      φ (ChordDiagram.Space.of ℂ (OnCircles.mk w h)) = 1) (ε : ℤ) (d : ℕ) :
    φ (modifiedIntegral (omega.unknot ε) d) = ((ε : ℂ) / 2) ^ d / (d.factorial : ℂ) := by
  have hν := coeffSum_inverse_framedIntegral_hump hφ
  have h : PowerSeries.mk (fun e => φ (modifiedIntegral (omega.unknot ε) e)) =
      PowerSeries.mk (fun e => φ (framedIntegral.expTheta ((ε : ℂ) / 2) e)) := by
    have hpow : ∀ m : ℕ, PowerSeries.mk
        (fun e => φ ((Ring.inverse (framedIntegral hump 0) ^ m) e)) = 1 := by
      intro m
      induction m with
      | zero => simp only [pow_zero, coeffSum_one hφ]
      | succ m ih => simp only [pow_succ, coeffSum_mul hφ, ih, hν, mul_one]
    have hint := coeffSum_framedIntegral_hump hφ
    rw [framedIntegral_knot_zero] at hint
    rw [modifiedIntegral_unknot_eq_mul, finalFramedIntegral_eq_mul,
      framedIntegral_eq_mul hump (fun _ => ε)]
    simp only [coeffSum_mul hφ, hpow, hν, mul_one, hint, one_mul]
  have h2 := congrArg (PowerSeries.coeff d) h
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk] at h2
  rw [h2]
  change φ ((((ε : ℂ) / 2) ^ d / (d.factorial : ℂ)) •
    ChordDiagram.Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ d) = _
  have hθ : ∀ m : ℕ,
      φ (ChordDiagram.Space.of ℂ (OnCircles.mk ![[0, 0]] (by decide)) ^ m) = 1 := by
    intro m
    induction m with
    | zero => rw [pow_zero, apply_one_of_forall_eq_one hφ]
    | succ m ih => rw [pow_succ, apply_mul_of_forall_eq_one hφ, ih, hφ, mul_one]
  rw [map_smul, hθ, smul_eq_mul, mul_one]

/-- The formula on a code of `n` chords on one circle: the closure of `T_{2n}^n`. -/
theorem iota.code_eq_prod (R : Type*) [CommRing R] [Algebra ℚ R] (δ : R) (n : ℕ)
    (w : Fin 1 → List ℕ) (hw : IsCode w) (hl : (w 0).length = 2 * n) :
    iota.code R δ n w = (∏ i ∈ Finset.range n, (δ + 2 * (i : R))) • 1 := by
  unfold iota.code
  have key : ∀ ms : List ℕ, ms = [2 * n] → ∀ (m : Fin ms.sum → Fin ms.sum)
      (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) (e : {l // m l = l} ≃ Empty),
      Jacobi.Space.relabelLegs R e
          (Jacobi.Space.contract R δ m hm (iota.forestCircles R n ms)) =
        (∏ i ∈ Finset.range n, (δ + 2 * (i : R))) • 1 := by
    rintro ms rfl m hm hne e
    obtain rfl : e = noLegs m hne := Subsingleton.elim _ _
    have hf : ∀ y, y = forest R n (Fin [2 * n].sum) →
        Jacobi.Space.relabelLegs R (noLegs m hne) (Jacobi.Space.contract R δ m hm y) =
          (∏ i ∈ Finset.range n, (δ + 2 * (i : R))) • 1 := by
      rintro y rfl
      exact contract_forest_two_mul R δ n _ (by simp) m hm hne
    exact hf _ (iota.forestCircles_single R n (2 * n))
  rw [dif_pos (partner_ne_of_isCode w hw)]
  exact key _ (by simp [hl]) _ _ (partner_ne_of_isCode w hw) _

/-- The map `ι_n` sends a combination of diagrams with `n` chords on one circle to the sum of its
coefficients times `δ (δ + 2) ⋯ (δ + 2n - 2)` times the empty graph. -/
theorem iota_of_mem_degree_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {φ : ChordDiagram.Space R 1 →ₗ[R] R}
    (hφ : ∀ (w : Fin 1 → List ℕ) (h : IsCode w),
      φ (ChordDiagram.Space.of R (OnCircles.mk w h)) = 1) (δ : R) (n : ℕ)
    {x : ChordDiagram.Space R 1} (hx : x ∈ ChordDiagram.Space.degree R 1 n) :
    iota.withLoop R δ n 1 x =
      (φ x * ∏ i ∈ Finset.range n, (δ + 2 * (i : R))) • 1 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hl : (w 0).length = 2 * n := by
      have h2 : (OnCircles.mk w hw).order = n := hD
      rw [OnCircles.order_mk, ← length_flat, hw.length_flat,
        Nat.mul_div_cancel_left _ (by decide)] at h2
      have h1 := hw.length_flat
      rw [length_flat, Fin.sum_univ_one, h2] at h1
      exact h1
    rw [hφ, one_mul, iota_of_mk, iota.code_eq_prod R δ n w hw hl]
  | zero => rw [map_zero, map_zero, zero_mul, zero_smul]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_mul, add_smul]
  | smul r x _ hx => rw [map_smul, map_smul, hx, smul_smul, smul_eq_mul, mul_assoc]

/-- The factor `δ (δ + 2) ⋯ (δ + 2n - 2)` when a circle without vertices counts `δ = -2n`. -/
theorem prod_range_loop (R : Type*) [CommRing R] (n : ℕ) :
    ∏ i ∈ Finset.range n, (-2 * (n : R) + 2 * (i : R)) = (-2) ^ n * (n.factorial : R) := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod,
    ← Finset.prod_range_reflect (fun i => ((i + 1 : ℕ) : R))]
  have hc := Finset.pow_card_mul_prod (s := Finset.range n) (b := (-2 : R))
    (f := fun i => ((n - 1 - i + 1 : ℕ) : R))
  rw [Finset.card_range] at hc
  rw [hc]
  refine Finset.prod_congr rfl fun i hi => ?_
  have h : ((n - 1 - i + 1 : ℕ) : R) + (i : R) = (n : R) := by
    rw [← Nat.cast_add]
    exact congrArg _ (by have := Finset.mem_range.1 hi; omega)
  linear_combination 2 * h

/-- The map `ι_n` sends every diagram with `n` chords on one circle to `(-2)^n n!` times the empty
graph. -/
theorem iota_of_length_eq (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) {w : Fin 1 → List ℕ}
    (hw : IsCode w) (hl : (w 0).length = 2 * n) :
    iota R n 1 (ChordDiagram.Space.of R (OnCircles.mk w hw)) =
      ((-2) ^ n * (n.factorial : R)) • 1 := by
  rw [iota, iota_of_mk, iota.code_eq_prod R _ n w hw hl, prod_range_loop]

/-- For every `n` the class `[ι_n(Ž(U))]` of the unknot with framing `ε` is `(-ε)^n` times the
empty graph plus a combination of graphs with vertices. -/
theorem exists_iotaClass_unknot_eq (n : ℕ) (ε : ℤ) :
    ∃ m ∈ ⨆ j : ℕ, Jacobi.Space.trivalentPart ℂ Empty (j + 1),
      omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε)) =
        Jacobi.Space.Truncated.mk ℂ n ((-(ε : ℂ)) ^ n • 1 + m) := by
  obtain ⟨φ, hφ⟩ := ChordDiagram.Space.exists_linearMap_of_perm (k := 1) ℂ (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  set z := modifiedIntegral (omega.unknot ε)
  have hn : n ∈ Finset.range (n * (1 + 1) + 1) := Finset.mem_range.2 (by omega)
  refine ⟨∑ d ∈ (Finset.range (n * (1 + 1) + 1)).erase n, iota ℂ n 1 (z d),
    Submodule.sum_mem _ fun d hd => ?_, ?_⟩
  · obtain hlt | hgt := lt_or_gt_of_ne (Finset.ne_of_mem_erase hd)
    · rw [iota, iota_eq_zero_of_mem_degree_lt ℂ _ n 1 (by omega) (z d).2]
      exact zero_mem _
    · refine Submodule.mem_iSup_of_mem (2 * d - 2 * n - 1) ?_
      have h := iota_mem_trivalentPart ℂ (-2 * (n : ℂ)) n 1 (z d).2
      rwa [show 2 * d - 2 * n * 1 = 2 * d - 2 * n - 1 + 1 by omega] at h
  · rw [omega.iotaClass, ← Finset.add_sum_erase _ _ hn, iota, iota_of_mem_degree_eq hφ _ n (z n).2,
      apply_modifiedIntegral_unknot hφ, prod_range_loop]
    have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [div_mul_comm, mul_div_assoc, div_self hf, mul_one, ← mul_pow]
    congr 4
    ring

/-- Le, Murakami and Ohtsuki's Lemma 3.6: for every `n` the class `[ι_n(Ž(U))]` of the unknot
with a framing `ε` that is not zero is invertible in `A(∅)/D_{>n}`. -/
theorem isUnit_iotaClass_unknot (n : ℕ) {ε : ℤ} (hε : ε ≠ 0) :
    IsUnit (omega.iotaClass ℂ n (modifiedIntegral (omega.unknot ε))) := by
  obtain ⟨m, hm, h⟩ := exists_iotaClass_unknot_eq n ε
  rw [h]
  exact (Jacobi.Space.Truncated.isUnit_mk_smul_one_add_iff ℂ n _ hm).2
    (pow_ne_zero _ (neg_ne_zero.2 (Int.cast_ne_zero.2 hε)))

end LMO

end
