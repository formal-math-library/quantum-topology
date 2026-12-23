/-
Perturbations on a whole product end which are a slice term.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Translates

/-!
# Slice terms on the whole end

A perturbation which is a slice term on a bounded piece of a product end is continued to the whole
end by translations in time.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.exists_isEndTerm`: the perturbation on the whole end.
-/

open scoped Manifold ContDiff Topology Quaternion ENNReal NNReal
open Set Filter Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

/-- The pieces of the end. -/
def endPiece {M : Type*} (τ : M → ℝ) : ℕ → Set M
  | 0 => {x | τ x < 2}
  | n + 1 => {x | n + 2 ≤ τ x ∧ τ x < n + 3}

/-- A cut-off about a piece of the end. -/
def slabCut (n : ℕ) (t : ℝ) : ℝ := halfCut (t - (n + 2)) * halfCut (n + 3 - t)

theorem contDiff_slabCut (n : ℕ) : ContDiff ℝ ∞ (slabCut n) :=
  (contDiff_halfCut.comp (contDiff_id.sub contDiff_const)).mul
    (contDiff_halfCut.comp (contDiff_const.sub contDiff_id))

theorem slabCut_eq_one {n : ℕ} {t : ℝ} (h : n + 2 ≤ t) (h' : t ≤ n + 3) : slabCut n t = 1 := by
  rw [slabCut, halfCut_eq_one (by linarith), halfCut_eq_one (by linarith), one_mul]

theorem abs_slabCut_le (n : ℕ) (t : ℝ) : |slabCut n t| ≤ 1 := by
  rw [slabCut, abs_mul]
  exact mul_le_one₀ (abs_halfCut_le _) (abs_nonneg _) (abs_halfCut_le _)

theorem abs_deriv_slabCut_le {D : ℝ≥0} (hD : ∀ t, |deriv halfCut t| ≤ D) (n : ℕ) (t : ℝ) :
    |deriv (slabCut n) t| ≤ (2 * D : ℝ≥0) := by
  have h1 : ∀ t, HasDerivAt halfCut (deriv halfCut t) t := fun t =>
    (contDiff_halfCut.differentiable (by simp) t).hasDerivAt
  have h2 := ((h1 (t - (n + 2))).comp_sub_const t (n + 2 : ℝ)).mul
    ((h1 (n + 3 - t)).comp_const_sub (n + 3 : ℝ) t)
  have h3 : deriv (slabCut n) t = _ := h2.deriv
  rw [h3, two_mul, NNReal.coe_add]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_halfCut_le _)).trans (hD _)
  · rw [abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_halfCut_le _)).trans (hD _)

section Pieces

variable {M : Type*} {τ : M → ℝ}

theorem pairwise_disjoint_endPiece : Pairwise (Disjoint on endPiece τ) := by
  have h1 : ∀ m n : ℕ, m < n → Disjoint (endPiece τ m) (endPiece τ n) := fun m n hmn => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    refine disjoint_left.2 fun x hx hx' => ?_
    have h2 : ((m + n : ℕ) : ℝ) + 2 ≤ τ x := hx'.1
    rcases m with - | m
    · have h3 : τ x < 2 := hx
      have h4 : (0 : ℝ) ≤ ((0 + n : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    · have h3 : τ x < m + 3 := hx.2
      push_cast at h2
      have h4 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      linarith
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact h1 m n h
  · exact (h1 n m h).symm

theorem measurableSet_endPiece [MeasurableSpace M] (hτ : Measurable τ) (n : ℕ) :
    MeasurableSet (endPiece τ n) := by
  rcases n with - | n
  · exact measurableSet_lt hτ measurable_const
  · exact (measurableSet_le measurable_const hτ).inter (measurableSet_lt hτ measurable_const)

end Pieces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y}
  {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {hf : IsLocalFrameOn J E' ∞ f univ} {S : SliceTerm hf q} {P : Perturbation (I := I) e q}
  {χ ρ : ℝ → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] in
/-- The size of a form multiplied by a function of bounded slope. -/
theorem jetSize_fun_smul_le {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) {B : ℝ≥0}
    (h1 : ∀ x, |φ x| ≤ 1) (hB : ∀ k x, |frameDeriv e k φ x| ≤ B) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (x : M) :
    jetSize e (fun i x => φ x • a i x) x ≤ ((1 + 4 * B : ℝ≥0) : ℝ≥0∞) * jetSize e a x := by
  have hc : ‖φ x‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    exact h1 x
  have hd : ∀ k, ‖frameDeriv e k φ x‖ₑ ≤ B := fun k => by
    rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hB k x)
  have h2 : ∀ k i, ‖frameDeriv e k (fun x => φ x • a i x) x‖ₑ ≤
      ‖frameDeriv e k (a i) x‖ₑ + B * ‖a i x‖ₑ := fun k i => by
    rw [frameDeriv_fun_smul e k (hφ.mdifferentiableAt (by simp))
      ((ha i).mdifferentiableAt (by simp))]
    refine (enorm_add_le _ _).trans ?_
    rw [enorm_smul, enorm_smul]
    exact add_le_add (mul_le_of_le_one_left' hc) (mul_le_mul_left (hd k) _)
  calc jetSize e (fun i x => φ x • a i x) x
      ≤ formSize a x + ∑ k, (formSize (fun i => frameDeriv e k (a i)) x + B * formSize a x) :=
        add_le_add (Finset.sum_le_sum fun i _ => by
          rw [enorm_smul]
          exact mul_le_of_le_one_left' hc) (Finset.sum_le_sum fun k _ =>
            (Finset.sum_le_sum fun i _ => h2 k i).trans_eq (by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              rfl))
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← add_assoc,
        ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul, ENNReal.coe_mul, Fintype.card_fin,
        mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_right (mul_le_mul_right le_self_add _) _)

/-- **Slice terms on the whole end.**  A perturbation which is a slice term with the factor `χ` at
bounded times is continued to the whole end. -/
theorem IsProductEnd.exists_isEndTerm (h : IsProductEnd G f e τ R j)
    (hτ : IsNeckTimeFunction G e τ) (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (hP : P.IsEndTerm S τ R j χ) (hP0 : P.support ⊆ {x | 0 < τ x})
    (hJ0 : ∀ f x, τ x ≤ 0 → P.majorant.toFun f x = 0)
    (hχ : ∀ t < 4, χ t = ρ t) (hρ : ∀ t, 1 ≤ t → ρ t = 1) :
    ∃ Q : Perturbation (I := I) e q, Q.IsEndTerm S τ R j ρ ∧ Q.support = {x | 0 < τ x} ∧
      ∀ f x, τ x ≤ 0 → Q.majorant.toFun f x = 0 := by
  have hτc := hτ.contMDiff.continuous
  choose s hs hsj using fun n : ℕ => h.exists_neckHalf (n := n) n.cast_nonneg
  have hs4 := hτ.const_sub 4
  have hPτ : P.IsLocalOver τ := fun f g x hfg => by
    rcases le_or_gt (τ x) 0 with h0 | h0
    · rw [hJ0 f x h0, hJ0 g x h0]
    · exact hP.isLocalOver f g x fun y hy => hfg y (by
        have h1 : max 0 (τ y) = max 0 (τ x) := hy
        rw [max_eq_right h0.le] at h1
        rcases le_total (τ y) 0 with h2 | h2
        · rw [max_eq_left h2] at h1
          exact absurd h1 h0.ne
        · rwa [max_eq_right h2] at h1)
  have hQ : P.IsLocalOver fun x => max 0 (4 - τ x) := fun f g x hfg => hPτ f g x fun y hy =>
    hfg y (congrArg (fun t => max 0 (4 - t)) hy)
  have hd := pairwise_disjoint_endPiece (τ := τ)
  have hS := measurableSet_endPiece hτc.measurable
  -- the forms carried back
  set r : ℕ → (Fin 4 → M → ℍ[ℝ]) → Fin 4 → M → ℍ[ℝ] := fun n A k =>
    toHalf (s n) (fun x => 4 - τ x) 2 (A k)
  have hr : ∀ n {A}, IsConnection I q A → IsConnection I q (r n A) := fun n A hA =>
    (hs n).isConnection_toHalf hs4 le_rfl hA
  set F : (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun A =>
    fromSlices τ R j ρ fun t => S.toFun (sliceForm R j A t)
  set D : (Fin 4 → M → ℍ[ℝ]) → (Fin 4 → M → ℍ[ℝ]) → Fin 3 → M → ℍ[ℝ] := fun A a =>
    fromSlices τ R j ρ fun t => S.deriv (sliceForm R j A t) (sliceForm R j a t)
  have hF0 : ∀ {A}, IsConnection I q A → ∀ {x}, τ x < 4 → ∀ i, F A i x = P.toFun A i x :=
    fun {A} hA {x} hx i => by
      rcases le_or_gt (τ x) 0 with h0 | h0
      · exact (if_neg (not_lt.2 h0)).trans (P.eq_zero i fun h1 => (not_lt.2 h0) (hP0 h1)).symm
      · exact h.fromSlices_toFun_eq hP h0 (hχ _ hx) hA i
  have hD0 : ∀ {A a}, IsConnection I q A → IsConnection I q a → ∀ {x}, τ x < 4 →
      ∀ i, D A a i x = P.deriv A a i x := fun {A a} hA ha {x} hx i => by
    rcases le_or_gt (τ x) 0 with h0 | h0
    · have h1 := P.formSize_deriv_le x hA ha
      rw [hJ0 _ x h0, nonpos_iff_eq_zero, formSize, Finset.sum_eq_zero_iff] at h1
      exact (if_neg (not_lt.2 h0)).trans (enorm_eq_zero.1 (h1 i (Finset.mem_univ i))).symm
    · exact h.fromSlices_deriv_eq hP h0 (hχ _ hx) hA ha i
  have hχn : ∀ (n : ℕ) {x}, n + 1 < τ x → τ x < n + 4 → χ (τ x - n) = ρ (τ x) :=
    fun n x hx hx' => by
      have h1 : (0 : ℝ) ≤ n := n.cast_nonneg
      rw [hχ _ (by linarith), hρ _ (by linarith), hρ _ (by linarith)]
  have hF1 : ∀ (n : ℕ) {A}, IsConnection I q A → ∀ {x}, n + 1 < τ x → τ x < n + 4 →
      ∀ i, F A i x = P.toFun (r n A) i ((s n).symm x) := fun n A hA x hx hx' i =>
    h.fromSlices_toFun_eq_toHalf hτ n.cast_nonneg (hs n) (hsj n) hP hx (hχn n hx hx') hA i
  have hD1 : ∀ (n : ℕ) {A a}, IsConnection I q A → IsConnection I q a → ∀ {x}, n + 1 < τ x →
      τ x < n + 4 → ∀ i, D A a i x = P.deriv (r n A) (r n a) i ((s n).symm x) :=
    fun n A a hA ha x hx hx' i =>
      h.fromSlices_deriv_eq_toHalf hτ n.cast_nonneg (hs n) (hsj n) hP hx (hχn n hx hx') hA ha i
  -- the majorant
  have hU : ∀ n, {x | 4 - τ x < 2 + 1} ⊆ (s n).source := fun n x hx => by
    have h1 : 4 - τ x < 2 + 1 := hx
    rw [(hs n).source_eq]
    show 4 - τ x < 2 * 2
    linarith
  have hSj : ∀ n, endPiece τ (n + 1) ⊆ (s n).target := fun n x hx => by
    have h1 : n + 2 ≤ τ x := hx.1
    rw [(hs n).target_eq]
    show 2 + n - τ x < 2
    linarith
  set J' : ℕ → Majorant (frameVolume e) := fun n => match n with
    | 0 => P.majorant
    | n + 1 => P.majorant.carry (U := {x | 4 - τ x < 2 + 1}) (hs n).identification
        (measurableSet_lt (measurable_const.sub hτc.measurable) measurable_const) (hU n)
          (hS (n + 1)) (hSj n)
  have hJb : ∀ n, (J' n).bound ≤ P.majorant.bound := fun n => by cases n <;> exact le_rfl
  set J : Majorant (frameVolume e) := Majorant.glue J' (endPiece τ) hd hS P.majorant.bound hJb
  have hsymm : ∀ (n : ℕ) {x}, n < τ x → τ ((s n).symm x) = τ x - n := fun n x hx => by
    obtain ⟨y, -, hy⟩ := h.exists_symm_eq (hsj n) (hs n) n.cast_nonneg hx
    exact (congrArg τ hy).trans (h.height (τ x - n, y) (sub_pos.2 hx))
  have hJ1 : ∀ f {x}, τ x < 2 → J.toFun f x = P.majorant.toFun f x := fun f x hx =>
    (Majorant.glue_apply hd hS hJb f (n := 0) hx).trans (hPτ _ _ x fun y hy =>
      indicator_of_mem (s := endPiece τ 0) (show τ y < 2 from hy.trans_lt hx) f)
  have hJ2 : ∀ (n : ℕ) f {x}, n + 2 ≤ τ x → τ x < n + 3 → J.toFun f x =
      P.majorant.toFun ({x | 4 - τ x < 2 + 1}.indicator (f ∘ s n)) ((s n).symm x) :=
    fun n f x hx hx' => by
      have hxn : x ∈ endPiece τ (n + 1) := ⟨hx, hx'⟩
      refine (Majorant.glue_apply hd hS hJb f hxn).trans
        ((indicator_of_mem hxn _).trans (hPτ _ _ _ fun y hy => ?_))
      rw [hsymm n (by linarith)] at hy
      have h1 : y ∈ {x | 4 - τ x < 2 + 1} := by
        show 4 - τ y < 2 + 1
        linarith
      rw [indicator_of_mem h1, indicator_of_mem h1]
      refine indicator_of_mem ?_ f
      have h2 := (hs n).apply_eq y (by linarith)
      exact ⟨by linarith, by linarith⟩
  have hfl : ∀ x, 2 ≤ τ x → ∃ n : ℕ, n + 2 ≤ τ x ∧ τ x < n + 3 := fun x hx => by
    have h1 := Nat.floor_le (sub_nonneg.2 hx)
    have h2 := Nat.lt_floor_add_one (τ x - 2)
    exact ⟨⌊τ x - 2⌋₊, by linarith, by linarith⟩
  have hnear : ∀ (n : ℕ) {x}, n + 2 ≤ τ x → τ x < n + 3 → ∀ᶠ y in 𝓝 x, n + 1 < τ y ∧ τ y < n + 4 :=
    fun n x hn hn' => ((isOpen_lt continuous_const hτc).inter
      (isOpen_lt hτc continuous_const)).mem_nhds
        ⟨by show (n : ℝ) + 1 < τ x; linarith, by show τ x < n + 4; linarith⟩
  -- the estimates
  obtain ⟨c, hc⟩ := P.exists_isPerturbationAt he
  have hat : ∀ x, IsPerturbationAt e q F D J.toFun P.bound c x := fun x => by
    rcases lt_or_ge (τ x) 2 with hx | hx
    · have h1 := (isOpen_lt hτc continuous_const).mem_nhds (show τ x < 4 by linarith)
      refine (hc x).congr (fun A hA i => ?_) (fun A a hA ha i => ?_) fun f => hJ1 f hx
      · filter_upwards [h1] with y hy using hF0 hA hy i
      · filter_upwards [h1] with y hy using hD0 hA ha hy i
    · obtain ⟨n, hn, hn'⟩ := hfl x hx
      have h1 := hnear n hn hn'
      refine ((hs n).isPerturbationAt hs4 (hτ.const_sub (2 + n)).contMDiff.continuous le_rfl he he
        hQ
        (F := fun A i y => P.toFun (r n A) i ((s n).symm y))
        (D := fun A a i y => P.deriv (r n A) (r n a) i ((s n).symm y))
        (J := fun f y => P.majorant.toFun ({x | 4 - τ x < 2 + 1}.indicator (f ∘ s n))
          ((s n).symm y)) (b := P.bound) (c := c) (y := x) (by linarith)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl) (fun _ => rfl) le_rfl
        (fun m A x R hA hR hi => (hc x).orderSize_le m hA hR hi)
        fun m A a x R B hA ha hR hi hi' => (hc x).orderSize_deriv_le m hA ha hR hi hi').congr
        (fun A hA i => ?_) (fun A a hA ha i => ?_) fun f => hJ2 n f hn hn'
      · filter_upwards [h1] with y hy using hF1 n hA hy.1 hy.2 i
      · filter_upwards [h1] with y hy using hD1 n hA ha hy.1 hy.2 i
  -- smoothness
  have hsm : ∀ {Φ Ψ : M → ℍ[ℝ]} {Ψ' : ℕ → M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Ψ →
      (∀ n, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (Ψ' n)) → (∀ {x}, τ x < 4 → Φ x = Ψ x) →
      (∀ (n : ℕ) {x}, n + 1 < τ x → τ x < n + 4 → Φ x = Ψ' n ((s n).symm x)) →
        ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ Φ := fun {Φ Ψ Ψ'} hΨ hΨ' h0 h1 x => by
    rcases lt_or_ge (τ x) 4 with hx | hx
    · refine (hΨ x).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτc continuous_const).mem_nhds hx] with y hy using h0 hy
    · obtain ⟨n, hn, hn'⟩ := hfl x (by linarith)
      have h2 : x ∈ (s n).target := by
        rw [(hs n).target_eq]
        show 2 + n - τ x < 2
        linarith
      refine (((hΨ' n) _).comp x ((hs n).identification.contMDiffOn_symm.contMDiffAt
        ((s n).open_target.mem_nhds h2))).congr_of_eventuallyEq ?_
      filter_upwards [hnear n hn hn'] with y hy using h1 n hy.1 hy.2
  have hFc : ∀ A, IsConnection I q A → IsConnection I q (F A) := fun A hA i => by
    refine ⟨hsm (P.contMDiff i hA) (fun n => P.contMDiff i (hr n hA)) (fun hx => hF0 hA hx i)
      fun n _ hx hx' => hF1 n hA hx hx' i, fun x => ?_, fun g x => ?_⟩
    · rcases lt_or_ge (τ x) 4 with hx | hx
      · rw [hF0 hA hx, P.re_eq_zero i x hA]
      · obtain ⟨n, hn, hn'⟩ := hfl x (by linarith)
        rw [hF1 n hA (by linarith) (by linarith), P.re_eq_zero i _ (hr n hA)]
    · rcases lt_or_ge (τ x) 4 with hx | hx
      · rw [hF0 hA hx, hF0 hA (by rwa [hτ.smul]), P.isTwisted i hA g x]
      · obtain ⟨n, hn, hn'⟩ := hfl x (by linarith)
        have h2 : ∀ y, τ y = τ x → F A i y = P.toFun (r n A) i ((s n).symm y) := fun y hy =>
          hF1 n hA (by linarith) (by linarith) i
        rw [h2 x rfl, h2 (g • x) (hτ.smul g x), (hs n).symm_smul hs4 g (by linarith),
          P.isTwisted i (hr n hA) g]
  have hDa : ∀ A a b, IsConnection I q A → IsConnection I q a → IsConnection I q b →
      D A (a + b) = D A a + D A b := fun A a b hA ha hb => funext fun i => funext fun x => by
    rw [Pi.add_apply, Pi.add_apply]
    rcases lt_or_ge (τ x) 4 with hx | hx
    · rw [hD0 hA (ha.add hb) hx, hD0 hA ha hx, hD0 hA hb hx, P.deriv_add hA ha hb]
      rfl
    · obtain ⟨n, hn, hn'⟩ := hfl x (by linarith)
      have h1 : r n (a + b) = r n a + r n b := funext fun k => funext fun y => smul_add _ _ _
      have h2 : ∀ {a}, IsConnection I q a →
          D A a i x = P.deriv (r n A) (r n a) i ((s n).symm x) := fun ha =>
        hD1 n hA ha (by linarith) (by linarith) i
      rw [h2 (ha.add hb), h2 ha, h2 hb, h1, P.deriv_add (hr n hA) (hr n ha) (hr n hb)]
      rfl
  have hDs : ∀ (t : ℝ) A a, IsConnection I q A → IsConnection I q a → D A (t • a) = t • D A a :=
    fun t A a hA ha => funext fun i => funext fun x => by
      have hta : IsConnection I q (t • a) :=
        ha.fun_smul (φ := fun _ => t) contMDiff_const fun _ _ => rfl
      rw [Pi.smul_apply, Pi.smul_apply]
      rcases lt_or_ge (τ x) 4 with hx | hx
      · rw [hD0 hA hta hx, hD0 hA ha hx, P.deriv_smul t hA ha]
        rfl
      · obtain ⟨n, hn, hn'⟩ := hfl x (by linarith)
        have h1 : r n (t • a) = t • r n a := funext fun k => funext fun y =>
          smul_comm (halfCut (4 - τ y - 2)) t (a k (s n y))
        have h2 : ∀ {a}, IsConnection I q a →
            D A a i x = P.deriv (r n A) (r n a) i ((s n).symm x) := fun ha =>
          hD1 n hA ha (by linarith) (by linarith) i
        rw [h2 hta, h2 ha, h1, P.deriv_smul t (hr n hA) (hr n ha)]
        rfl
  have hJc : ∀ K : Set M, IsCompact K → ∃ L : Set M, IsCompact L ∧
      ∀ f g : M → ℝ≥0∞, EqOn f g L → EqOn (J.toFun f) (J.toFun g) K := fun K hK => by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hτc.continuousOn
    obtain ⟨m, hm⟩ := exists_nat_gt B
    obtain ⟨L, hL, hL'⟩ := P.exists_isCompact hK
    choose C hC hC' using fun n : ℕ => (hs n).exists_isCompact_eqOn hs4 le_rfl hQ
      (hK.inter_right (isClosed_le continuous_const hτc : IsClosed {x | (n : ℝ) + 2 ≤ τ x}))
      fun y hy => by
        have h1 : (n : ℝ) + 2 ≤ τ y := hy.2
        linarith
    refine ⟨L ∪ ⋃ n ∈ Finset.range m, C n, hL.union ((Finset.range m).isCompact_biUnion fun n _ =>
      hC n), fun f g hfg x hx => ?_⟩
    rcases lt_or_ge (τ x) 2 with h2 | h2
    · rw [hJ1 f h2, hJ1 g h2]
      exact hL' f g (hfg.mono subset_union_left) hx
    · obtain ⟨n, hn, hn'⟩ := hfl x h2
      have h3 : n < m := by
        have h4 := (le_abs_self _).trans (hB x hx)
        exact_mod_cast (show (n : ℝ) < m by linarith)
      rw [hJ2 n f hn hn', hJ2 n g hn hn']
      exact hC' n f g (hfg.mono ((subset_biUnion_of_mem (u := C)
        (Finset.mem_coe.2 (Finset.mem_range.2 h3))).trans subset_union_right)) x ⟨hx, hn⟩
  obtain ⟨b, hb, h6⟩ : ∃ b : ℝ≥0, P.bound ≤ b ∧ ∀ a, IsConnection I q a →
      eLpNorm (J.toFun (formSize a)) 6 (frameVolume e) ≤
        b * eLpNorm (jetSize e a) 2 (frameVolume e) := by
    obtain ⟨D', hD'⟩ := exists_abs_deriv_halfCut_le
    have hC : P.bound ≤ (1 + 4 * D') * P.bound * (1 + 4 * (2 * D')) :=
      (le_mul_of_one_le_left' le_self_add).trans (le_mul_of_one_le_right' le_self_add)
    refine ⟨(1 + 4 * D') * P.bound * (1 + 4 * (2 * D')) * 2,
      hC.trans (le_mul_of_one_le_right' one_le_two), fun a ha => ?_⟩
    have hm : Measurable (formSize a) :=
      Finset.measurable_fun_sum _ fun i _ => (ha i).1.continuous.enorm.measurable
    have hmj : Measurable (jetSize e a) := hm.add
      (Finset.measurable_fun_sum _ fun k _ => Finset.measurable_fun_sum _ fun i _ =>
        (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he k)
          (ha i).1).continuous.enorm.measurable)
    set U : ℕ → Set M := fun n => match n with
      | 0 => univ
      | n + 1 => {x | n + 1 < τ x ∧ τ x < n + 4}
    have hUm : ∀ n, MeasurableSet (U n) := fun n => by
      rcases n with - | n
      · exact MeasurableSet.univ
      · exact (measurableSet_lt measurable_const hτc.measurable).inter
          (measurableSet_lt hτc.measurable measurable_const)
    have h1 := eLpNorm_six_pieces_le (μ := frameVolume e) hd hS
      (u := fun n => (J' n).toFun ((endPiece τ n).indicator (formSize a)))
      (fun n => (J' n).measurable (hm.indicator (hS n))) hUm hmj
      (C := (1 + 4 * D') * P.bound * (1 + 4 * (2 * D'))) (K := 2) (fun x => ?_) fun n => ?_
    · rwa [← ENNReal.coe_mul] at h1
    · rw [tsum_eq_zero_add' ENNReal.summable]
      have h2 : ∀ n ∉ Finset.Icc (⌊τ x⌋₊ - 3) (⌊τ x⌋₊ - 1),
          (U (n + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x = 0 := fun n hn => by
        refine indicator_of_notMem (fun h3 => hn ?_) _
        have h4 : ((n + 1 : ℕ) : ℝ) ≤ τ x := by
          push_cast
          exact h3.1.le
        have h5 := (Nat.floor_lt ((Nat.cast_nonneg _).trans h4)).2 (show τ x < (n + 4 : ℕ) by
          push_cast
          exact h3.2)
        have h6 := Nat.le_floor h4
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      rw [tsum_eq_sum h2]
      have h3 : ∑ n ∈ Finset.Icc (⌊τ x⌋₊ - 3) (⌊τ x⌋₊ - 1),
          (U (n + 1)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ 3 := by
        refine (Finset.sum_le_card_nsmul _ _ 1 fun n _ => indicator_le_self _ _ x).trans ?_
        rw [nsmul_eq_mul, mul_one, Nat.card_Icc]
        exact_mod_cast (by omega : ⌊τ x⌋₊ - 1 + 1 - (⌊τ x⌋₊ - 3) ≤ 3)
      calc (U 0).indicator (fun _ => (1 : ℝ≥0∞)) x + _ ≤ 1 + 3 :=
            add_le_add (indicator_le_self _ _ x) h3
        _ = _ := by norm_num
    · rcases n with - | n
      · have h2 : eLpNorm ((endPiece τ 0).indicator
            (P.majorant.toFun ((endPiece τ 0).indicator (formSize a)))) 6 (frameVolume e) ≤
            eLpNorm (P.majorant.toFun (formSize a)) 6 (frameVolume e) :=
          eLpNorm_mono_enorm fun x => (indicator_le_self _ _ x).trans
            (P.majorant.mono (indicator_le_self _ _) x)
        refine h2.trans ((P.eLpNorm_six_le ha).trans ?_)
        rw [show (U 0).indicator (jetSize e a) = jetSize e a from indicator_univ _]
        exact mul_le_mul_left (mod_cast hC) _
      · set φ : M → ℝ := fun x => slabCut n (τ x)
        have hφ : ContMDiff I 𝓘(ℝ) ∞ φ := (contDiff_slabCut n).contMDiff.comp hτ.contMDiff
        set a' : Fin 4 → M → ℍ[ℝ] := fun i x => φ x • a i x
        have ha' : IsConnection I q a' :=
          ha.fun_smul hφ fun g x => congrArg (slabCut n) (hτ.smul g x)
        have h2 : (endPiece τ (n + 1)).indicator
            ((J' (n + 1)).toFun ((endPiece τ (n + 1)).indicator (formSize a))) =
            (endPiece τ (n + 1)).indicator (P.majorant.toFun
              ({x | 4 - τ x < 2 + 1}.indicator (formSize a' ∘ s n)) ∘ (s n).symm) := by
          refine indicator_congr fun x hx =>
            (indicator_of_mem hx _).trans (hPτ _ _ _ fun y hy => ?_)
          rw [hsymm n (by linarith [show (n : ℝ) + 2 ≤ τ x from hx.1])] at hy
          have h3 := (hs n).apply_eq y (by linarith [show (n : ℝ) + 2 ≤ τ x from hx.1])
          have h4 : s n y ∈ endPiece τ (n + 1) := by
            have h5 : τ (s n y) = τ x := by linarith
            exact ⟨by rw [h5]; exact hx.1, by rw [h5]; exact hx.2⟩
          have h5 : formSize a' (s n y) = formSize a (s n y) := Finset.sum_congr rfl fun i _ => by
            show ‖slabCut n (τ (s n y)) • a i (s n y)‖ₑ = _
            rw [slabCut_eq_one h4.1 h4.2.le, one_smul]
          simp only [indicator, comp_apply, h4, h5, if_true]
        have h3 : ∀ x, jetSize e a' x ≤
            ((1 + 4 * (2 * D') : ℝ≥0) : ℝ≥0∞) * (U (n + 1)).indicator (jetSize e a) x := fun x => by
          by_cases hx : x ∈ U (n + 1)
          · rw [indicator_of_mem hx]
            refine jetSize_fun_smul_le hφ (fun x => abs_slabCut_le n _) (fun k x => ?_)
              (fun i => (ha i).1) x
            rw [frameDeriv_comp_real
              ((contDiff_slabCut n).differentiable (by simp)).differentiableAt
                (hτ.contMDiff.mdifferentiableAt (by simp)), abs_mul]
            exact (mul_le_of_le_one_right (abs_nonneg _) (hτ.abs_frameDeriv_le k x)).trans
              (abs_deriv_slabCut_le hD' n _)
          · have h4 : ∀ᶠ y in 𝓝 x, slabCut n (τ y) = 0 := by
              rcases le_or_gt (τ x) (n + 1) with h5 | h5
              · filter_upwards [(isOpen_lt hτc continuous_const).mem_nhds
                  (show τ x < n + 3 / 2 by linarith)] with y hy
                have hy' : τ y < n + 3 / 2 := hy
                rw [slabCut, halfCut_eq_zero (t := n + 3 - τ y) (by linarith), mul_zero]
              · have h6 : n + 4 ≤ τ x := not_lt.1 fun h6 => hx ⟨h5, h6⟩
                filter_upwards [(isOpen_lt continuous_const hτc).mem_nhds
                  (show (n : ℝ) + 7 / 2 < τ x by linarith)] with y hy
                have hy' : n + 7 / 2 < τ y := hy
                rw [slabCut, halfCut_eq_zero (t := τ y - (n + 2)) (by linarith), zero_mul]
            have h5 : ∀ i, a' i =ᶠ[𝓝 x] (0 : Fin 4 → M → ℍ[ℝ]) i := fun i => by
              filter_upwards [h4] with y hy
              exact (congrArg (· • a i y) hy).trans (zero_smul ℝ _)
            refine (orderSize_congr (e := e) 1 h5).trans_le (le_trans (le_of_eq ?_) zero_le)
            have h6 : ∀ k, frameDeriv e k (0 : M → ℍ[ℝ]) x = 0 := fun k =>
              frameDeriv_fun_const e k 0 x
            simp [orderSize, formSize, h6]
        rw [h2]
        refine ((hs n).eLpNorm_six_le hs4 le_rfl hQ he hD' (S := endPiece τ (n + 1))
          (fun y hy => by linarith [show (n : ℝ) + 2 ≤ τ y from hy.1]) ha').trans ?_
        have h4 := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (μ := frameVolume e)
          (f := jetSize e a') (g := (U (n + 1)).indicator (jetSize e a)) (ae_of_all _ h3) 2
        rw [ENNReal.smul_def, smul_eq_mul] at h4
        rw [ENNReal.coe_mul ((1 + 4 * D') * P.bound), mul_assoc]
        exact mul_le_mul_right h4 _
  obtain ⟨Q, hQF, hQD, hQJ, -, hQS⟩ := exists_perturbation_of_isPerturbationAt ht he J
    (fun x => (hat x).mono hb fun _ => le_rfl)
    hFc (fun A a hA ha i => hsm (P.contMDiff_deriv i hA ha)
      (fun n => P.contMDiff_deriv i (hr n hA) (hr n ha)) (fun hx => hD0 hA ha hx i)
      fun n _ hx hx' => hD1 n hA ha hx hx' i) hDa hDs hJc h6 (S := {x | 0 < τ x})
    fun A i x hx => if_neg hx
  refine ⟨Q, ⟨?_, fun {A t} i y hA ht => ?_, fun {A a t} i y hA ha ht => ?_⟩, hQS, fun f x hx => by
    rw [hQJ, hJ1 f (hx.trans_lt two_pos), hJ0 f x hx]⟩
  · rw [Perturbation.IsLocalOver, hQJ]
    intro f g x hfg
    rcases lt_or_ge (τ x) 2 with h2 | h2
    · rw [hJ1 f h2, hJ1 g h2]
      exact hP.isLocalOver f g x hfg
    · obtain ⟨n, hn, hn'⟩ := hfl x h2
      rw [hJ2 n f hn hn', hJ2 n g hn hn']
      refine hPτ _ _ _ fun y hy => ?_
      rw [hsymm n (by linarith)] at hy
      have h3 := (hs n).apply_eq y (by linarith)
      have h4 : f (s n y) = g (s n y) := hfg _ (congrArg (max 0) (by linarith))
      simp only [indicator, comp_apply, h4]
  · rw [hQF]
    exact h.sum_smul_fromSlices ht y i
  · rw [hQD]
    exact h.sum_smul_fromSlices ht y i

end FurtherProofs.PropertyP
