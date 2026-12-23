/-
Banach spaces of perturbations of the Chern-Simons function of singular connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Growth
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothLine
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.PairOrders
import Canon.Lemmas.FurtherProofs.SingularForms.FlowLines
import Canon.Lemmas.FurtherProofs.SingularForms.Variation

/-!
# Banach spaces of perturbations

Let countably many cylinder functions of the singular connections on the complement of a link be the
functions of smooth slice terms over the three-sphere, which is an orbifold.  Each of them, and its
gradient, has bounded derivatives of all orders.  So these functions give a Banach space of
perturbations of the Chern-Simons function for all large weights.

## Main results

* `FurtherProofs.Orbifold.IsSphere.isPerturbationSpace`: weights that grow fast.
* `FurtherProofs.Orbifold.IsSphere.exists_isPerturbationSpace`: they exist.
-/

open scoped ContDiff Quaternion NNReal
open SingularInstanton Set
open FurtherProofs.InstantonKnot (growthBelow readForm)

noncomputable section

namespace FurtherProofs.Orbifold.IsSphere

open OrbifoldSpace

/-- **Large weights.**  If each of countably many conditions on a number, for each index `i`, holds
for all large numbers, then the conditions hold for multiples of the weights. -/
private theorem exists_weights {κ : Type*} [Denumerable κ] {Q : κ → ℕ → ℝ → Prop}
    (h : ∀ k i, ∃ b, ∀ c, b ≤ c → Q k i c) : ∃ C₀ : ℕ → ℝ, ∀ C : ℕ → ℝ, (∀ i, C₀ i ≤ C i) →
      (∀ i, 0 < C i) ∧ ∀ k, ∃ K, ∀ i, Q k i (K * C i) := by
  choose b hb using h
  refine ⟨fun i => 1 + ∑ n ∈ Finset.range (i + 1), |b (Denumerable.ofNat κ n) i|, fun C hC => ?_⟩
  have h1 (i : ℕ) : 1 ≤ C i :=
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)).trans (hC i)
  refine ⟨fun i => one_pos.trans_le (h1 i), fun k =>
    ⟨1 + ∑ i ∈ Finset.range (Encodable.encode k), |b k i|, fun i => hb k i _ ?_⟩⟩
  have h2 : 0 ≤ ∑ i ∈ Finset.range (Encodable.encode k), |b k i| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (le_abs_self _).trans ?_
  rcases lt_or_ge i (Encodable.encode k) with hi | hi
  · have h3 := Finset.single_le_sum (f := fun i => |b k i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 hi)
    nlinarith [h1 i]
  · have h3 := Finset.single_le_sum (f := fun n => |b (Denumerable.ofNat κ n) i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    rw [Denumerable.ofNat_encode] at h3
    nlinarith [h1 i, hC i]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] {T : MetricFrame I X 3}
  {F : QuaternionBundle T} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ B b : Form} {r : X → ℍ[ℝ]} {x : X}

variable [I.Boundaryless] [CompactSpace (Cover I X)]

/-- The one-form over the orbifold of a direction in the configuration space. -/
theorem isConnection_toForm_of_isOrbifoldSmooth (h : IsSphere V G A₀ R F r)
    (hb : IsOrbifoldSmooth V G A₀ (0, b)) : F.IsConnection (toForm V R r F b) :=
  ⟨(MetricBundle.isSmooth_prod.1 (h.isSmooth_toSection hb)).2, fun x => (h.re_toSection hb x).2⟩

variable [MeasurableSpace X] [BorelSpace X] {f : Form → ℝ} {S : SliceTerm F}

section Line

variable (h : IsSphere V G A₀ R F r)
  (hf : ∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B)
  (hB : B ∈ configurationSpace V G A₀) (hb : IsOrbifoldSmooth V G A₀ (0, b))
include h hf hB hb

/-- The function along a line. -/
theorem function_line : (fun s : ℝ => f (B + s • b)) =
    fun s : ℝ => S.function (toForm V R r F (B - A₀) + s • toForm V R r F b) := funext fun s => by
  obtain ⟨h1, h2⟩ := h.line hB hb s
  rw [← hf _ h1, h2]
  rfl

/-- The derivative of a function of the connections along a line. -/
private theorem exists_variation_eq (hx : r x ∈ V) (d : Fin 3) :
    ∃ L : (PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) →L[ℝ] ℍ[ℝ],
      (∀ a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ], starOne G (ofForm V R r a) d (r x) = L (a x)) ∧
        ∀ s : ℝ, variation V f (B + s • b) d (r x) =
          L (S.toFun (toForm V R r F (B - A₀) + s • toForm V R r F b) x) := by
  obtain ⟨L, hL⟩ := h.exists_starOne_eq hx d
  refine ⟨L, hL, fun s => ?_⟩
  obtain ⟨h1, h2⟩ := h.line hB hb s
  rw [(h.isVariation hf h1).variation_eq h.isReading.isOpen h.eq_inter, hL, h2]
  rfl

variable (hS : S.IsSmoothTerm)
include hS

/-- The derivatives of the gradient along a line. -/
private theorem gradientDeriv_snd (j : ℕ) (hx : r x ∈ V) (i : Fin 3) :
    (gradientDeriv V G f j B b).2 i (r x) = ofForm V R r (fun x => iteratedDeriv j (fun s : ℝ =>
      S.toFun (toForm V R r F (B - A₀) + s • toForm V R r F b) x) 0) i (r x) := by
  set c := fun x => iteratedDeriv j (fun s : ℝ =>
    S.toFun (toForm V R r F (B - A₀) + s • toForm V R r F b) x) 0
  have h1 (d : Fin 3) : iteratedDeriv j (fun s : ℝ => variation V f (B + s • b) d (r x)) 0 =
      starOne G (ofForm V R r c) d (r x) := by
    obtain ⟨L, hL, h1⟩ := h.exists_variation_eq hf hB hb hx d
    rw [hL]
    simp only [h1]
    exact iteratedDeriv_clm L (hS.contDiff_line (h.isConnection_toForm hB).path
      (h.isConnection_toForm_of_isOrbifoldSmooth hb).path 0 x) j 0
  rw [← h.starTwo_starOne (ofForm V R r c) hx i]
  simp only [gradientDeriv, starTwo, h1]

end Line

section Bounds

variable (h : IsSphere V G A₀ R F r)
include h

/-- The derivatives of the gradient along lines are bounded by those over the orbifold. -/
private theorem exists_hasHessianBound_gradientDeriv (m : ℕ) : ∃ D : ℝ≥0,
    ∀ {S : SliceTerm F} {f : Form → ℝ}, S.IsSmoothTerm →
      (∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B) →
        ∀ B ∈ configurationSpace V G A₀, ∀ b : Form, IsOrbifoldSmooth V G A₀ (0, b) →
          ∀ (j : ℕ) (K : ℝ≥0), (∀ x, F.forms.orderSize m (fun x => iteratedDeriv j (fun s : ℝ =>
            S.toFun (toForm V R r F (B - A₀) + s • toForm V R r F b) x) 0) x ≤ K) →
              HasHessianBound V G A₀ m (D * K : ℝ≥0) (gradientDeriv V G f j B b) := by
  obtain ⟨D, hD⟩ := h.exists_hasHessianBound m
  refine ⟨D, fun {S f} hS hf B hB b hb j K hK => ?_⟩
  set c := fun x => iteratedDeriv j (fun s : ℝ =>
    S.toFun (toForm V R r F (B - A₀) + s • toForm V R r F b) x) 0
  have hc : F.forms.IsSmooth c := (hS.isSmooth_iteratedDeriv (h.isConnection_toForm hB).path
    (h.isConnection_toForm_of_isOrbifoldSmooth hb).path j).slice 0
  have hc' : (F.prod F.forms).IsSmooth fun x => WithLp.toLp 2 ((0 : ℍ[ℝ]), c x) :=
    MetricBundle.isSmooth_prod.2 ⟨MetricBundle.isSmooth_zero, hc⟩
  have h1 {x : X} (hx : r x ∈ V) (i : Fin 3) :
      (gradientDeriv V G f j B b).2 i (r x) = ofForm V R r c i (r x) :=
    h.gradientDeriv_snd hf hB hb hS j hx i
  rw [NNReal.coe_mul]
  refine hD _ hc' (gradientDeriv V G f j B b) contDiffOn_const (fun i => ?_) (fun x hx => ?_) K
    fun x => (MetricBundle.orderSize_inr_le m x hc).trans (hK x)
  · refine ((h.smoothOn_ofSection hc').2 i).congr fun q hq => ?_
    obtain ⟨x, hx⟩ := h.subset_range hq
    rw [mem_ofPred_eq, ← hx] at hq
    rw [← hx]
    exact h1 hq i
  · refine WithLp.ofLp_injective 2 (Prod.ext rfl ?_)
    refine (h.readForm_ofForm c hx).symm.trans ?_
    change readForm R r _ x = readForm R r (gradientDeriv V G f j B b).2 x
    simp only [readForm, h1 hx]

/-- **Bounds** of a function of the connections and of its gradient along lines, by a power of the
constants of the slice term. -/
private theorem exists_bound [CompactSpace X] (j m n : ℕ) : ∃ D : ℝ≥0,
    ∀ {S : SliceTerm F} {f : Form → ℝ}, S.IsSmoothTerm →
      (∀ B ∈ configurationSpace V G A₀, S.function (toForm V R r F (B - A₀)) = f B) →
        ∀ C : ℝ≥0, (∀ i ≤ m + j, S.IsBound i C) → ∀ c : ℝ, D * (1 + C) ^ (m + j + 1) ≤ c →
          ∀ B ∈ configurationSpace V G A₀, ∀ b : Form, IsOrbifoldSmooth V G A₀ (0, b) →
            (HasHessianBound V G A₀ 0 1 (0, b) →
              |iteratedDeriv j (fun s : ℝ => f (B + s • b)) 0| ≤ c ∧
                HasHessianBound V G A₀ 0 c (gradientDeriv V G f j B b)) ∧
            (HasHessianBound V G A₀ (m + j + 3) n (0, B - A₀) →
              HasHessianBound V G A₀ (m + j + 3) 1 (0, b) →
                HasHessianBound V G A₀ m c (gradientDeriv V G f j B b)) := by
  obtain ⟨D₂, hD₂⟩ := h.exists_hasHessianBound_gradientDeriv 0
  obtain ⟨C', hC'⟩ := h.exists_orderSize_toSection_le (m + j)
  obtain ⟨K₃, h3⟩ := SliceField.exists_orderSize_iteratedDeriv_le F m j (C' * n + C' * 1)
  obtain ⟨D₃, hD₃⟩ := h.exists_hasHessianBound_gradientDeriv m
  have hmono {m : ℕ} {c c' : ℝ} {u : Pair} (hc : c ≤ c') (hu : HasHessianBound V G A₀ m c u) :
      HasHessianBound V G A₀ m c' u := fun l hl x hx => (hu l hl x hx).trans hc
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, (v : ℝ) = T.volume.real univ :=
    ⟨_, Real.coe_toNNReal _ MeasureTheory.measureReal_nonneg⟩
  refine ⟨1 + v + (D₂ + D₃ * (1 + K₃) ^ (m + j)), fun {S f} hS hf C hC c hc B hB b hb => ?_⟩
  have hA := h.isConnection_toForm hB
  have ha := h.isConnection_toForm_of_isOrbifoldSmooth hb
  have hc' {x : ℝ≥0} (hx : x ≤ (1 + v + (D₂ + D₃ * (1 + K₃) ^ (m + j))) * (1 + C) ^ (m + j + 1)) :
      (x : ℝ) ≤ c := le_trans (by exact_mod_cast hx) hc
  have hC1 : C * (1 + C) ^ j ≤ (1 + C) ^ (m + j + 1) := by
    rw [pow_succ']
    exact mul_le_mul' le_add_self (pow_le_pow_right₀ le_self_add (Nat.le_add_left j m))
  refine ⟨fun h1b => ?_, fun hB' hb' => ?_⟩
  · have hb1 (x : X) : ‖toForm V R r F b x‖ ≤ 1 := h.norm_le_of_forall ha.1 (fun x hx => by
      rw [toForm_apply _ hx, h.norm_readForm _ hx]
      exact h1b 0 le_rfl _ hx) x
    refine ⟨?_, hmono (hc' ?_) (hD₂ hS hf B hB b hb j (C * (1 * C) ^ j) fun x => ?_)⟩
    · rw [h.function_line hf hB hb]
      refine (S.abs_iteratedDeriv_function_le hS (fun i hi => hC i (hi.trans (Nat.le_add_left j m)))
        hA ha hb1).trans (le_trans (le_of_eq ?_) (hc' (mul_le_mul' (le_self_add : 1 + v ≤ _) hC1)))
      push_cast
      rw [hv]
    · refine mul_le_mul' (le_self_add.trans le_add_self) (le_trans ?_ hC1)
      rw [one_mul]
      exact mul_le_mul_right (pow_le_pow_left' le_add_self j) C
    · rw [MetricBundle.orderSize_zero]
      exact enorm_le_coe.2 ((hC (j - 1) (by omega)).norm_iteratedDeriv_le (R := 1) hA ha hb1 0 x)
  · refine hmono (hc' ?_) (hD₃ hS hf B hB b hb j _ (h3 S.toSliceField C (hC (m + j) le_rfl) _ _ hA
      ha (fun x => ?_) fun x => ?_))
    · have h4 : 1 + K₃ * C ≤ (1 + K₃) * (1 + C) := by
        rw [add_mul, one_mul, mul_add, mul_one, add_assoc]
        exact add_le_add le_rfl (le_add_self.trans le_add_self)
      calc D₃ * (C * (1 + K₃ * C) ^ (m + j))
          ≤ D₃ * ((1 + C) * ((1 + K₃) * (1 + C)) ^ (m + j)) :=
            mul_le_mul_right (mul_le_mul' le_add_self (pow_le_pow_left' h4 _)) _
        _ = D₃ * (1 + K₃) ^ (m + j) * (1 + C) ^ (m + j + 1) := by
            rw [mul_pow]
            ring
        _ ≤ _ := mul_le_mul_left (le_add_self.trans le_add_self) _
    · refine (MetricBundle.orderSize_snd_le (m + j) x (h.isSmooth_toSection hB)).trans
        ((hC' _ hB n (by simpa using hB') x).trans ?_)
      exact_mod_cast (le_self_add : C' * n ≤ C' * n + C' * 1)
    · refine (MetricBundle.orderSize_snd_le (m + j) x (h.isSmooth_toSection hb)).trans
        ((hC' _ hb 1 (by simpa using hb') x).trans ?_)
      exact_mod_cast (le_add_self : C' * 1 ≤ C' * n + C' * 1)

end Bounds

variable [CompactSpace X] {φ : ℕ → Form → ℝ} {P : ℕ → SliceTerm F}

/-- **Banach spaces of perturbations.**  Cylinder functions which are functions of smooth slice
terms give a Banach space of perturbations if the weights grow faster than all powers of the
constants of the terms. -/
theorem isPerturbationSpace (h : IsSphere V G A₀ R F r)
    (hφ : ∀ i, ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (g : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder V q g μ ∧ φ i = cylinderFunctional q g μ)
    (hP : ∀ i, (P i).IsSmoothTerm) (hφP : ∀ i, ∀ B ∈ configurationSpace V G A₀,
      (P i).function (toForm V R r F (B - A₀)) = φ i B) {C : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hC : ∀ i, c ≤ C i)
    (hPC : ∀ m, ∃ d ∈ growthBelow fun i => (C i).toNNReal, ∀ i, (P i).IsBound m (d i)) :
    IsPerturbationSpace V G A₀ φ C := by
  have h0 (i) : 0 < C i := hc.trans_le (hC i)
  choose d hd hPd using hPC
  have hK (j m n : ℕ) := h.exists_bound j m n
  choose D hD using hK
  have h2 (j m n : ℕ) : ∃ K : ℝ, ∀ i, D j m n * (1 + ∑ k ∈ Finset.range (m + j + 1), d k i) ^
      (m + j + 1) ≤ K * C i := by
    obtain ⟨K, hK⟩ := (growthBelow fun i => (C i).toNNReal).smul_mem (pow_mem (add_mem (one_mem _)
      (sum_mem fun k _ => hd k)) (m + j + 1)) (D j m n) 1
    refine ⟨K * (c⁻¹ + 1), fun i => ?_⟩
    have h3 : (D j m n : ℝ) * (1 + ∑ k ∈ Finset.range (m + j + 1), (d k i : ℝ)) ^ (m + j + 1) ≤
        K * (1 + C i) := by
      have h4 := NNReal.coe_le_coe.2 (hK i)
      simpa [Real.coe_toNNReal _ (h0 i).le] using h4
    push_cast
    refine h3.trans ?_
    rw [mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add ((one_le_inv_mul₀ hc).2 (hC i)) le_rfl) K.2
  choose K hK using h2
  have h3 (i j m n : ℕ) := hD j m n (hP i) (hφP i) (∑ k ∈ Finset.range (m + j + 1), d k i)
    (fun k hk => (hPd k i).mono (Finset.single_le_sum (f := fun k => d k i) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk)))) _ (by exact_mod_cast hK j m n i)
  refine ⟨h0, hφ, fun i B hB => ⟨_, h.isVariation (hφP i) hB⟩, fun i B hB b hb => ⟨?_, ?_⟩,
    fun j => ?_, fun j => ?_, fun j m => ⟨m + j + 3, fun L => ?_⟩⟩
  · rw [h.function_line (hφP i) hB hb]
    exact (P i).contDiff_function_line (hP i) (h.isConnection_toForm hB)
      (h.isConnection_toForm_of_isOrbifoldSmooth hb)
  · intro a q hq
    obtain ⟨x, rfl⟩ := h.subset_range hq
    obtain ⟨L, -, h3⟩ := h.exists_variation_eq (hφP i) hB hb hq a
    simp only [h3]
    exact L.contDiff.comp ((hP i).contDiff_line (h.isConnection_toForm hB).path
      (h.isConnection_toForm_of_isOrbifoldSmooth hb).path 0 x)
  · exact ⟨_, fun i B hB b hb h1b => ((h3 i j 0 0 B hB b hb).1 h1b).1⟩
  · exact ⟨_, fun i B hB b hb h1b => ((h3 i j 0 0 B hB b hb).1 h1b).2⟩
  · exact ⟨_, fun i B hB b hB' hb hb' => (h3 i j m ⌈L⌉₊ B hB b hb).2
      (fun l hl x hx => (hB' l hl x hx).trans (Nat.le_ceil L)) hb'⟩

/-- Cylinder functions which are functions of smooth slice terms give Banach spaces of perturbations
for all large weights. -/
theorem exists_isPerturbationSpace (h : IsSphere V G A₀ R F r)
    (hφ : ∀ i, ∃ (l : ℕ) (q : Fin l → ℝ → EuclideanSpace ℝ (Fin 2) → ℍ[ℝ])
      (g : (Fin l → ℍ[ℝ]) → ℝ) (μ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCylinder V q g μ ∧ φ i = cylinderFunctional q g μ)
    (hP : ∀ i, (P i).IsSmoothTerm) (hφP : ∀ i, ∀ B ∈ configurationSpace V G A₀,
      (P i).function (toForm V R r F (B - A₀)) = φ i B) :
    ∃ C₀ : ℕ → ℝ, ∀ C : ℕ → ℝ, (∀ i, C₀ i ≤ C i) → IsPerturbationSpace V G A₀ φ C := by
  choose b hb using fun m i => (hP i).exists_isBound m
  obtain ⟨C₀, h0⟩ := exists_weights (Q := fun (k : ℕ × ℕ) i c => (b k.1 i : ℝ) ^ k.2 ≤ c)
    fun k i => ⟨_, fun _ => id⟩
  refine ⟨fun i => max 1 (C₀ i), fun C hC => ?_⟩
  obtain ⟨-, h1⟩ := h0 C fun i => (le_max_right _ _).trans (hC i)
  refine h.isPerturbationSpace hφ hP hφP one_pos (fun i => (le_max_left _ _).trans (hC i))
    fun m => ⟨b m, fun n => ?_, hb m⟩
  obtain ⟨K, hK⟩ := h1 (m, n)
  refine ⟨K.toNNReal, fun i => ?_⟩
  have h2 : 0 < C i := one_pos.trans_le ((le_max_left _ _).trans (hC i))
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ h2.le]
  nlinarith [hK i, Real.le_coe_toNNReal K, K.toNNReal.2]

end FurtherProofs.Orbifold.IsSphere
