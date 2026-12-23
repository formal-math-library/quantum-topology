/-
Derivatives of all orders in Lebesgue spaces on framed manifolds of dimension four.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Approximation
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.MiddleOrder
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Powers

/-!
# Derivatives of all orders in Lebesgue spaces

On functions with support in a compact set of a framed manifold of dimension four the derivatives of
order `i` are bounded in `L^{2m/i}` by the derivatives up to the order `m` in `L²`.  So products of
derivatives whose orders add up to `m` are in `L²`.

## Main results

* `FurtherProofs.PropertyP.exists_eLpNorm_orderSize_le`: derivatives of middle order.
* `FurtherProofs.PropertyP.exists_enorm_foldr_smul_le`: derivatives of products with cut-offs.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

section Size

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → (x : M) → TangentSpace I x}

omit [Fintype ι] in
private theorem tsupport_frameDeriv_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : ι) (w : M → V) : tsupport (frameDeriv e i w) ⊆ tsupport w :=
  closure_minimal (fun _ hx => not_imp_comm.1 (frameDeriv_eq_zero_of_notMem_tsupport e i) hx)
    (isClosed_tsupport w)

/-- The sizes increase with the order. -/
theorem orderSize_mono {i m : ℕ} (h : i ≤ m) (a : κ → M → ℍ[ℝ]) :
    orderSize e i a ≤ orderSize e m a :=
  monotone_nat_of_le_succ (f := fun k => orderSize e k a) (fun k => orderSize_le_succ k a) h

/-- The size of the derivatives along one field. -/
theorem orderSize_frameDeriv_le (k : ℕ) (a : κ → M → ℍ[ℝ]) (i : ι) :
    orderSize e k (fun j => frameDeriv e i (a j)) ≤ orderSize e (k + 1) a := fun x =>
  (Finset.single_le_sum (f := fun i => orderSize e k (fun j => frameDeriv e i (a j)) x)
    (fun _ _ => zero_le) (Finset.mem_univ i)).trans le_add_self

/-- The size vanishes outside the supports. -/
private theorem support_orderSize_subset {K : Set M} (k : ℕ) {a : κ → M → ℍ[ℝ]}
    (hs : ∀ j, tsupport (a j) ⊆ K) : Function.support (orderSize e k a) ⊆ K := by
  rw [Function.support_subset_iff']
  induction k generalizing a with
  | zero =>
    exact fun x hx => Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs j h), enorm_zero]
  | succ k ih =>
    intro x hx
    have h (i : ι) : orderSize e k (fun j => frameDeriv e i (a j)) x = 0 :=
      ih (fun j => (tsupport_frameDeriv_subset i (a j)).trans (hs j)) x hx
    simp only [orderSize, ih hs x hx, h, Finset.sum_const_zero, add_zero]

variable [IsManifold I ∞ M]

/-- **Derivatives of products with a cut-off.** -/
theorem exists_enorm_foldr_smul_le (he : IsLocalFrameOn I E ∞ e univ) {K : Set M} {k : ℕ}
    {θ : M → ℝ} (hθ : ContMDiff I 𝓘(ℝ) ∞ θ) (hc : HasCompactSupport θ) (hK : tsupport θ ⊆ K)
    {l : List ι} (hl : l.length ≤ k) : ∃ C : ℝ≥0, ∀ a : κ → M → ℍ[ℝ],
      (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) → ∀ j x,
        ‖l.foldr (frameDeriv e) (fun y => θ y • a j y) x‖ₑ ≤
          C * K.indicator (orderSize e k a) x := by
  induction l using List.reverseRecOn generalizing θ k with
  | nil =>
    obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hc
    refine ⟨C.toNNReal, fun a ha j x => ?_⟩
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, List.foldr_nil, enorm_smul]
      refine mul_le_mul' ?_ (enorm_foldr_le_orderSize k a x [] (Nat.zero_le _) j)
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC x)
    · rw [List.foldr_nil, image_eq_zero_of_notMem_tsupport fun h => hx (hK h), zero_smul,
        enorm_zero]
      exact zero_le
  | append_singleton l i ih =>
    rw [List.length_append, List.length_singleton] at hl
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (show k ≠ 0 by omega)
    have hd : ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e i θ) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hθ
    obtain ⟨C₁, hC₁⟩ := ih (k := k) hθ hc hK (by omega)
    obtain ⟨C₂, hC₂⟩ := ih (k := k) hd (hasCompactSupport_frameDeriv e i hc)
      ((tsupport_frameDeriv_subset i θ).trans hK) (by omega)
    refine ⟨C₁ + C₂, fun a ha j x => ?_⟩
    have hda (j : κ) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv e i (a j)) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha j)
    have h1 : frameDeriv e i (fun y => θ y • a j y) =
        fun y => θ y • frameDeriv e i (a j) y + frameDeriv e i θ y • a j y := funext fun y =>
      frameDeriv_fun_smul e i (hθ.mdifferentiableAt (by simp)) ((ha j).mdifferentiableAt (by simp))
    have h2 := foldr_frameDeriv_add he l (f := fun y => θ y • frameDeriv e i (a j) y)
      (g := fun y => frameDeriv e i θ y • a j y) (hθ.smul (hda j)) (hd.smul (ha j))
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, h1, h2, ENNReal.coe_add, add_mul]
    exact (enorm_add_le _ _).trans (add_le_add ((hC₁ _ hda j x).trans (mul_le_mul' le_rfl
      (indicator_le_indicator (orderSize_frameDeriv_le k a i x)))) ((hC₂ a ha j x).trans
        (mul_le_mul' le_rfl (indicator_le_indicator (orderSize_le_succ k a x)))))

end Size

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → (x : M) → TangentSpace I x}

theorem measurable_orderSize (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ) {a : κ → M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) : Measurable (orderSize e k a) := by
  obtain ⟨f, hf, hfa⟩ := exists_continuous_orderSize he k ha
  exact hfa ▸ hf.measurable.coe_nnreal_ennreal

variable {μ : Measure M} {p : ℝ≥0∞}

omit [IsManifold I ∞ M] in
/-- The norm of the size of a family of functions. -/
private theorem eLpNorm_orderSize_zero_le {a : κ → M → ℍ[ℝ]}
    (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) (hp : 1 ≤ p) :
    eLpNorm (orderSize e 0 a) p μ ≤ ∑ j, eLpNorm (a j) p μ := by
  have h : orderSize e 0 a = ∑ j, fun x => ‖a j x‖ₑ := funext fun x => by
    rw [Finset.sum_apply]
    rfl
  rw [h]
  refine (eLpNorm_sum_le (fun j _ => (ha j).continuous.enorm.measurable.aestronglyMeasurable)
    hp).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  rw [eLpNorm_enorm]

/-- The norm of the size of the derivatives, order by order. -/
private theorem eLpNorm_orderSize_succ_le (he : IsLocalFrameOn I E ∞ e univ) (k : ℕ)
    {a : κ → M → ℍ[ℝ]} (ha : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) (hp : 1 ≤ p) :
    eLpNorm (orderSize e (k + 1) a) p μ ≤ eLpNorm (orderSize e k a) p μ +
      ∑ i, eLpNorm (orderSize e k fun j => frameDeriv e i (a j)) p μ := by
  have h : orderSize e (k + 1) a =
      orderSize e k a + ∑ i, orderSize e k (fun j => frameDeriv e i (a j)) := funext fun x => by
    rw [Pi.add_apply, Finset.sum_apply]
    rfl
  have hm (i : ι) : AEStronglyMeasurable (orderSize e k fun j => frameDeriv e i (a j)) μ :=
    (measurable_orderSize he k fun j => contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha j)).aestronglyMeasurable
  rw [h]
  exact (eLpNorm_add_le (measurable_orderSize he k ha).aestronglyMeasurable
    (Finset.aestronglyMeasurable_sum _ fun i _ => hm i) hp).trans
      (add_le_add le_rfl (eLpNorm_sum_le (fun i _ => hm i) hp))

/-- The size of the derivatives up to an order is bounded if the derivatives are. -/
theorem exists_eLpNorm_orderSize_le_of_foldr {α : Type*} (he : IsLocalFrameOn I E ∞ e univ) (m : ℕ)
    {a : α → κ → M → ℍ[ℝ]} (ha : ∀ n j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a n j)) (hp : 1 ≤ p)
    (hb : ∀ j, ∀ l : List ι, l.length ≤ m → ∃ C : ℝ≥0, ∀ n,
      eLpNorm (l.foldr (frameDeriv e) (a n j)) p μ ≤ C) :
    ∃ C : ℝ≥0, ∀ n, eLpNorm (orderSize e m (a n)) p μ ≤ C := by
  induction m generalizing a with
  | zero =>
    choose C hC using fun j => hb j [] le_rfl
    refine ⟨∑ j, C j, fun n => (eLpNorm_orderSize_zero_le (ha n) hp).trans ?_⟩
    rw [ENNReal.ofNNReal_finsetSum]
    exact Finset.sum_le_sum fun j _ => hC j n
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih ha fun j l hl => hb j l (by omega)
    choose D hD using fun i : ι => ih (a := fun n j => frameDeriv e i (a n j)) (fun n j =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha n j)) fun j l hl => by
        simpa using hb j (l ++ [i]) (by simpa using hl)
    refine ⟨C + ∑ i, D i, fun n => (eLpNorm_orderSize_succ_le he m (ha n) hp).trans ?_⟩
    rw [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum]
    exact add_le_add (hC n) (Finset.sum_le_sum fun i _ => hD i n)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A gain of integrability by one derivative holds for all orders. -/
private theorem exists_eLpNorm_orderSize_le_succ (he : IsLocalFrameOn I E ∞ e univ) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {S : Set M} (D : ℝ≥0) (hD : ∀ w : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ w →
      HasCompactSupport w → tsupport w ⊆ S → eLpNorm w q (frameVolume e) ≤ D * jetNorm e p w)
    (k : ℕ) : ∃ D' : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      (∀ j, HasCompactSupport (a j)) → (∀ j, tsupport (a j) ⊆ S) →
        eLpNorm (orderSize e k a) q (frameVolume e) ≤
          D' * eLpNorm (orderSize e (k + 1) a) p (frameVolume e) := by
  induction k with
  | zero =>
    refine ⟨∑ _j : κ, D * (1 + Fintype.card ι), fun a ha hc hs =>
      (eLpNorm_orderSize_zero_le ha hq).trans ?_⟩
    have h1 (j : κ) (l : List ι) (hl : l.length ≤ 1) :
        eLpNorm (l.foldr (frameDeriv e) (a j)) p (frameVolume e) ≤
          eLpNorm (orderSize e 1 a) p (frameVolume e) :=
      eLpNorm_mono_enorm fun x => enorm_foldr_le_orderSize 1 a x l hl j
    rw [ENNReal.ofNNReal_finsetSum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (hD (a j) (ha j) (hc j) (hs j)).trans ?_
    rw [ENNReal.coe_mul, mul_assoc]
    refine mul_le_mul' le_rfl ((add_le_add (h1 j [] (by simp)) (Finset.sum_le_sum fun i _ =>
      h1 j [i] le_rfl)).trans_eq ?_)
    simp [add_mul]
  | succ k ih =>
    obtain ⟨D', hD'⟩ := ih
    refine ⟨D' * (1 + Fintype.card ι), fun a ha hc hs =>
      (eLpNorm_orderSize_succ_le he k ha hq).trans ?_⟩
    have h1 (i : ι) : eLpNorm (orderSize e k fun j => frameDeriv e i (a j)) q (frameVolume e) ≤
        D' * eLpNorm (orderSize e (k + 2) a) p (frameVolume e) :=
      (hD' _ (fun j => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (ha j))
        (fun j => hasCompactSupport_frameDeriv e i (hc j)) fun j =>
          (tsupport_frameDeriv_subset i (a j)).trans (hs j)).trans (mul_le_mul' le_rfl
            (eLpNorm_mono_enorm fun x => orderSize_frameDeriv_le (k + 1) a i x))
    have h2 : eLpNorm (orderSize e k a) q (frameVolume e) ≤
        D' * eLpNorm (orderSize e (k + 2) a) p (frameVolume e) :=
      (hD' a ha hc hs).trans (mul_le_mul' le_rfl
        (eLpNorm_mono_enorm fun x => orderSize_le_succ (k + 1) a x))
    refine (add_le_add h2 (Finset.sum_le_sum fun i _ => h1 i)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    ring

variable [BoundarylessManifold I M] [T2Space M]

/-- **Derivatives of middle order**: on functions with support in a compact set of a manifold of
dimension four the derivatives of order `i` are bounded in `L^{2m/i}` by those of order `m` in
`L²`. -/
theorem exists_eLpNorm_orderSize_le (hE : finrank ℝ E = 4) (he : IsLocalFrameOn I E ∞ e univ)
    {K : Set M} (hK : IsCompact K) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) :
    ∃ D : ℝ≥0, ∀ a : κ → M → ℍ[ℝ], (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) →
      (∀ j, tsupport (a j) ⊆ K) →
        eLpNorm (orderSize e i a) (2 * ENNReal.ofReal (m / i)) (frameVolume e) ≤
          D * eLpNorm (orderSize e m a) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨C, hC⟩ := exists_isSobolevPiece_of_isCompact hE he hK
  set A := {a : κ → M → ℍ[ℝ] // (∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a j)) ∧ ∀ j, tsupport (a j) ⊆ K}
  have hc (a : A) (j : κ) : HasCompactSupport (a.1 j) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (a.2.2 j)
  have h2 (k : ℕ) : ∃ D : ℝ≥0, ∀ a : A, eLpNorm (orderSize e k a.1) 4 (frameVolume e) ≤
      D * eLpNorm (orderSize e (k + 1) a.1) 2 (frameVolume e) := by
    obtain ⟨D, hD⟩ := exists_eLpNorm_orderSize_le_succ (κ := κ) he (p := 2) (q := 4) (by norm_num)
      (C + 1) (fun w hw hc hs => by simpa using hC.eLpNorm_four_le_jetNorm he hw hc hs) k
    exact ⟨D, fun a => hD a.1 a.2.1 (hc a) a.2.2⟩
  have h4 (n k : ℕ) : ∃ D : ℝ≥0, ∀ a : A, eLpNorm (orderSize e k a.1) (4 * (n + 1) : ℕ)
      (frameVolume e) ≤ D * eLpNorm (orderSize e (k + 1) a.1) 4 (frameVolume e) := by
    obtain ⟨D₁, hD₁⟩ := hC.exists_eLpNorm_le_jetNorm (V := ℍ[ℝ]) he n
    obtain ⟨D, hD⟩ := exists_eLpNorm_orderSize_le_succ (κ := κ) he (p := 4)
      (q := (4 * (n + 1) : ℕ)) (by norm_cast; omega) D₁ hD₁ k
    exact ⟨D, fun a => hD a.1 a.2.1 (hc a) a.2.2⟩
  obtain ⟨D, hD⟩ := exists_eLpNorm_le_of_gain (g := fun k (a : A) => orderSize e k a.1)
    hK.measure_ne_top (fun k a => measurable_orderSize he k a.2.1)
    (fun k a => support_orderSize_subset k a.2.2) (fun _ _ h a => orderSize_mono h a.1) h2 h4 hi him
  exact ⟨D, fun a ha hs => hD ⟨a, ha, hs⟩⟩

end FurtherProofs.PropertyP
