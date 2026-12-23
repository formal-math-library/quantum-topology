/-
Maps of pairs that are integrals of expressions in smoothing operators, and their derivatives.
-/
import Canon.Lemmas.MonopoleFloer.FieldDerivative
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Functional
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ExpressionIntegral
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.OfficialNorm

/-!
# Superpositions of expressions as maps of pairs

Let `q` be a map of pairs which is an integral of expressions in smoothing operators.  Then `q` and
its derivatives of all orders are bounded and continuous in Sobolev norms.

## Main definition

* `FurtherProofs.MonopoleKnot.IsSuperposition e m K q`: the map is an integral of expressions.

## Main results

* `FurtherProofs.MonopoleKnot.IsSuperposition.exists_fieldDerivative`: the derivatives.
* `FurtherProofs.MonopoleKnot.IsSuperposition.exists_norm_le`: the bounds.
* `FurtherProofs.MonopoleKnot.IsSuperposition.eventually_norm_sub_le`: continuity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y]
  {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [MeasurableSpace L]

/-- On smooth pairs the map is an integral of expressions in smoothing operators. -/
def IsSuperposition (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x) (m : Measure L) (K : Set L)
    (q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  ∃ F : L → (ℕ → Y → FieldValue) → Y → FieldValue, IsExpression e ∅ F ∧ ∀ x, IsSmoothField x →
    fieldFunction (q x) = fun y => ∫ s in K, F s (fun _ => fieldFunction x) y ∂m

namespace IsSuperposition

variable [CompactSpace Y] [FiniteDimensional ℝ L] [BorelSpace L]
  {m : Measure L} [IsFiniteMeasureOnCompacts m] {K : Set L}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} (he : IsLocalFrameOn (𝓡 3) Space ∞ e univ)
  {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
include he

/-- The map takes smooth families to smooth families. -/
theorem isSmoothMap (hq : IsSuperposition e m K q) (hK : IsCompact K) : IsSmoothMap q :=
    fun n z hz => by
  obtain ⟨F, hF, h⟩ := hq
  rw [isSmoothFamily_iff] at hz ⊢
  simp only [h _ (isSmoothField_of_family (P := ℝ) (isSmoothFamily_iff.2
    (hz.comp_left contDiff_const)))]
  exact hF.isSmoothFunctionFamily_setIntegral he hK fun _ => hz

/-- **The derivatives of the map** are integrals of expressions. -/
theorem exists_fieldDerivative (hq : IsSuperposition e m K q) (hK : IsCompact K) (n : ℕ) :
    ∃ G : L → (ℕ → Y → FieldValue) → Y → FieldValue, IsExpression e (Finset.Icc 1 n) G ∧
      ∀ z : ℕ → MonopoleFloer.Field Y, (∀ i, IsSmoothField (z i)) →
        fieldFunction (fieldDerivative q (fun i : Fin n => z (n - i)) (z 0)) =
          fun y => ∫ s in K, G s (fun i => fieldFunction (z i)) y ∂m := by
  induction n with
  | zero =>
    obtain ⟨F, hF, h⟩ := hq
    refine ⟨F, hF, fun z hz => (h _ (hz 0)).trans (funext fun y => ?_)⟩
    simp only [hF.congr _ (z := fun _ => fieldFunction (z 0)) (z' := fun i => fieldFunction (z i))
      rfl (by simp)]
  | succ n ih =>
    obtain ⟨G, hG, h⟩ := ih
    obtain ⟨G', hG', h'⟩ := hG.exists_deriv he (i := n + 1) (by simp) (by simp)
    refine ⟨G', by rwa [Finset.insert_Icc_right_eq_Icc_add_one (by simp)] at hG', fun z hz =>
      funext fun y => ?_⟩
    set v : ℕ → Y → FieldValue := fun i => fieldFunction (z i) with hv
    have hvs : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, FieldValue) ∞ (v i) := fun i =>
      (hz i).1.prodMk_space (hz i).2
    -- the map on the line
    have h1 : ∀ r : ℝ, fieldFunction (fieldDerivative q (fun i : Fin n => z (n - i))
        (z 0 + r • z (n + 1))) = fun y => ∫ s in K,
          G s (Function.update v 0 fun y => v 0 y + r • v (n + 1) y) y ∂m := fun r => by
      have h2 := h (Function.update z 0 (z 0 + r • z (n + 1))) fun i => by
        rcases eq_or_ne i 0 with rfl | hi
        · simpa only [Function.update_self] using isSmoothField_add_smul (hz 0) (hz (n + 1)) r
        · simpa only [Function.update_of_ne hi] using hz i
      have h3 : ∀ i : Fin n, Function.update z 0 (z 0 + r • z (n + 1)) (n - i) = z (n - i) :=
        fun i => Function.update_of_ne (Nat.sub_ne_zero_of_lt i.2) _ _
      have h4 : (fun i => fieldFunction (Function.update z 0 (z 0 + r • z (n + 1)) i)) =
          Function.update v 0 fun y => v 0 y + r • v (n + 1) y := by
        funext i
        rcases eq_or_ne i 0 with rfl | hi
        · simp only [Function.update_self]
          rfl
        · simp only [Function.update_of_ne hi, hv]
      simpa only [h3, h4, Function.update_self] using h2
    have hs : IsSmoothFunctionFamily fun p : ℝ × L =>
        G p.2 (Function.update v 0 fun y => v 0 y + p.1 • v (n + 1) y) :=
      hG.isSmoothFunctionFamily_prod he fun i =>
        IsExpression.isSmoothFunctionFamily_update hvs (n + 1) i
    have h5 := congrFun (congrFun (pathDeriv_setIntegral (e := e) (m := m) hK
      (u := fun s r => G s (Function.update v 0 fun y => v 0 y + r • v (n + 1) y)) hs none) 0) y
    have h6 : DifferentiableAt ℝ (fun r : ℝ => fieldFunction (fieldDerivative q
        (fun i : Fin n => z (n - i)) (z 0 + r • z (n + 1))) y) 0 := by
      simp only [h1]
      exact (MonopoleKnot.isSmoothFunctionFamily_setIntegral (m := m) hK
        (u := fun s r => G s (Function.update v 0 fun y => v 0 y + r • v (n + 1) y))
        hs).differentiableAt y 0
    have h7 : fieldFunction (fieldDerivative q (fun i : Fin (n + 1) => z (n + 1 - i)) (z 0)) y =
        deriv (fun r : ℝ => fieldFunction (fieldDerivative q (fun i : Fin n => z (n - i))
          (z 0 + r • z (n + 1))) y) 0 := by
      have h8 : (Fin.tail fun i : Fin (n + 1) => z (n + 1 - i)) = fun i : Fin n => z (n - i) :=
        funext fun i => by simp [Fin.tail]
      simp only [fieldFunction, fieldDerivative_succ, h8, Fin.val_zero, Nat.sub_zero]
      exact Prod.ext
        ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
          h6.hasDerivAt).deriv
        ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt 0
          h6.hasDerivAt).deriv
    rw [h7]
    simp only [h1]
    refine h5.trans (integral_congr_ae (ae_of_all _ fun s => h' s v hvs y))

omit he [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] in
/-- The arguments of the derivatives of an expression in the order of the directions. -/
theorem exists_slots {A : Type*} {n : ℕ} (z w : A) (h : Fin n → A) : ∃ Z : ℕ → A,
    Z 0 = z ∧ Z (n + 1) = w ∧ (∀ i : Fin n, Z (n - i) = h i) ∧
      ∀ l, Z l = z ∨ Z l = w ∨ ∃ i, Z l = h i := by
  refine ⟨fun l => if l = 0 then z else if hl : l ≠ 0 ∧ l ≤ n then h ⟨n - l, by lia⟩ else w,
    by simp, by simp, fun i => ?_, fun l => ?_⟩
  · have := i.2
    simp only [show n - (i : ℕ) ≠ 0 by lia, if_false, ne_eq, not_false_eq_true, true_and,
      Nat.sub_le, dite_true]
    exact congrArg h (Fin.ext (by simp; lia))
  · dsimp only
    split_ifs with h1 h2
    exacts [.inl rfl, .inr (.inr ⟨_, rfl⟩), .inr (.inl rfl)]

omit he [TopologicalSpace Y] [ChartedSpace Space Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] [CompactSpace Y] in
theorem prod_Icc_eq {A : Type*} [CommMonoid A] (n j k : ℕ) (f : ℕ → ℕ → A) :
    ∏ l ∈ Finset.Icc 1 n, f (if l = n then j else k) l =
      ∏ i : Fin n, f (if (i : ℕ) = 0 then j else k) (n - i) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => f (if i = 0 then j else k) (n - i)) n]
  refine Finset.prod_nbij' (fun l => n - l) (fun l => n - l) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Finset.mem_Icc, Finset.mem_range] <;> intro l hl
  · lia
  · lia
  · lia
  · lia
  · rw [Nat.sub_sub_self hl.2]
    simp only [show n - l = 0 ↔ l = n by lia]

variable {ρ : Measure (ℝ × Y)} [IsFiniteMeasure ρ] {D : Finset (Option (Fin 3))} {c j k : ℕ}

/-- **The derivatives of the map are bounded** in the Sobolev spaces of paths. -/
theorem exists_pathSize_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (hρ : IsScale e FieldValue ρ D c) (hjk : j ≤ k) (hck : c ≤ k) (n : ℕ) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (z : ℝ → MonopoleFloer.Field Y) (h : Fin n → ℝ → MonopoleFloer.Field Y),
      IsSmoothFamily z → (∀ i, IsSmoothFamily (h i)) →
      pathSize e ρ D k (fun t => fieldFunction (z t)) ≤ R →
      pathSize e ρ D (if n = 0 then k else j)
        (fun t => fieldFunction (slicewiseDerivative q h z t)) ≤
        C * ∏ i : Fin n, pathSize e ρ D (if (i : ℕ) = 0 then j else k)
          fun t => fieldFunction (h i t) := by
  obtain ⟨G, hG, hd⟩ := hq.exists_fieldDerivative he hK n
  obtain ⟨C, hC⟩ := hG.exists_setIntegral_le he (m := m) hK hρ hjk hck R n
  refine ⟨C, fun z h hz hh hR => ?_⟩
  obtain ⟨Z, h0, -, hi, hZ⟩ := exists_slots z z h
  have hZs : ∀ l, IsSmoothFamily (Z l) := fun l => by
    obtain h1 | h1 | ⟨i, h1⟩ := hZ l <;> rw [h1]
    exacts [hz, hz, hh i]
  have h1 := hC (fun l t => fieldFunction (Z l t)) (fun l => isSmoothFamily_iff.1 (hZs l))
    (by simpa only [h0] using hR)
  have h2 : ∀ t, fieldFunction (slicewiseDerivative q h z t) =
      fun y => ∫ s in K, G s (fun i => fieldFunction (Z i t)) y ∂m := fun t => by
    rw [← hd (fun l => Z l t) fun l => isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp (hZs l)
      contDiff_const)]
    simp only [slicewiseDerivative, h0, hi]
  rw [prod_Icc_eq n j k fun o l => pathSize e ρ D o fun t => fieldFunction (Z l t)] at h1
  simp only [hi] at h1
  simp only [h2]
  convert h1 using 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', Nat.one_le_iff_ne_zero]

/-- **Differences of the derivatives of the map are bounded** by the difference of the paths. -/
theorem exists_pathSize_sub_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (hρ : IsScale e FieldValue ρ D c) (hjk : j ≤ k) (hck : c ≤ k) (n : ℕ) (R : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (z w : ℝ → MonopoleFloer.Field Y) (h : Fin n → ℝ → MonopoleFloer.Field Y),
      IsSmoothFamily z → IsSmoothFamily w → (∀ i, IsSmoothFamily (h i)) →
      pathSize e ρ D k (fun t => fieldFunction (z t)) ≤ R →
      pathSize e ρ D k (fun t => fieldFunction (w t)) ≤ R →
      pathSize e ρ D (if n = 0 then k else j) (fun t => fieldFunction
        (slicewiseDerivative q h (z + w) t - slicewiseDerivative q h z t)) ≤
        C * (pathSize e ρ D k (fun t => fieldFunction (w t)) *
          ∏ i : Fin n, pathSize e ρ D (if (i : ℕ) = 0 then j else k)
            fun t => fieldFunction (h i t)) := by
  obtain ⟨G, hG, hd⟩ := hq.exists_fieldDerivative he hK n
  obtain ⟨C, hC⟩ := hG.exists_setIntegral_sub_le he (m := m) hK hρ hjk hck R (i₀ := n) (i := n + 1)
    (by simp) (by simp) (by simp) (by simp)
  refine ⟨C, fun z w h hz hw hh hR hR' => ?_⟩
  obtain ⟨Z, h0, hn, hi, hZ⟩ := exists_slots z w h
  have hZs : ∀ l, IsSmoothFamily (Z l) := fun l => by
    obtain h1 | h1 | ⟨i, h1⟩ := hZ l <;> rw [h1]
    exacts [hz, hw, hh i]
  have h1 := hC (fun l t => fieldFunction (Z l t)) (fun l => isSmoothFamily_iff.1 (hZs l))
    (by simpa only [h0] using hR) (by simpa only [hn] using hR')
  have hf : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → ∀ t, IsSmoothField (z t) :=
    fun hz t => isSmoothField_of_family (P := ℝ) (isSmoothFamily_comp hz contDiff_const)
  have h2 : ∀ t, fieldFunction (slicewiseDerivative q h z t) =
      fun y => ∫ s in K, G s (fun i => fieldFunction (Z i t)) y ∂m := fun t => by
    rw [← hd (fun l => Z l t) fun l => hf (hZs l) t]
    simp only [slicewiseDerivative, h0, hi]
  have h3 : ∀ t, fieldFunction (slicewiseDerivative q h (z + w) t) = fun y => ∫ s in K,
      G s (Function.update (fun l => fieldFunction (Z l t)) 0 fun y =>
        fieldFunction (Z 0 t) y + fieldFunction (Z (n + 1) t) y) y ∂m := fun t => by
    have h4 := hd (Function.update (fun l => Z l t) 0 (z t + w t)) fun l => by
      rcases eq_or_ne l 0 with rfl | hl
      · simpa only [Function.update_self] using hf (isSmoothFamily_add hz hw) t
      · simpa only [Function.update_of_ne hl] using hf (hZs l) t
    have h5 : ∀ i : Fin n, Function.update (fun l => Z l t) 0 (z t + w t) (n - i) = h i t :=
      fun i => (Function.update_of_ne (Nat.sub_ne_zero_of_lt i.2) _ _).trans (by rw [hi])
    have h6 : (fun i => fieldFunction (Function.update (fun l => Z l t) 0 (z t + w t) i)) =
        Function.update (fun l => fieldFunction (Z l t)) 0 fun y =>
          fieldFunction (Z 0 t) y + fieldFunction (Z (n + 1) t) y := by
      funext i
      rcases eq_or_ne i 0 with rfl | hi
      · simp only [Function.update_self, h0, hn]
        rfl
      · simp only [Function.update_of_ne hi]
    simp only [h5, h6, Function.update_self] at h4
    exact h4
  rw [prod_Icc_eq n j k fun o l => pathSize e ρ D o fun t => fieldFunction (Z l t)] at h1
  simp only [hi, hn] at h1
  have h7 : (fun t => fieldFunction
      (slicewiseDerivative q h (z + w) t - slicewiseDerivative q h z t)) = fun t y =>
        fieldFunction (slicewiseDerivative q h (z + w) t) y -
          fieldFunction (slicewiseDerivative q h z t) y := rfl
  rw [h7]
  simp only [h2, h3, hn]
  convert h1 using 2
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simp [hn.ne', Nat.one_le_iff_ne_zero]

variable {N : ℕ → (ℝ → MonopoleFloer.Field Y) → ℝ}

omit he [IsManifold (𝓡 3) ∞ Y] [BorelSpace Y] [CompactSpace Y] [IsFiniteMeasure ρ] in
/-- A constant of comparison for the norms up to an order. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsSobolevNorm.exists_const
    (hN : IsSobolevNorm e ρ D N) (k : ℕ) : ∃ C : ℝ≥0, ∀ j ≤ k, ∀ z : ℝ → MonopoleFloer.Field Y,
      IsSmoothFamily z → 0 ≤ N j z ∧
      pathSize e ρ D j (fun t => fieldFunction (z t)) ≤ C * ENNReal.ofReal (N j z ^ 2) ∧
      ENNReal.ofReal (N j z ^ 2) ≤ C * pathSize e ρ D j fun t => fieldFunction (z t) := by
  choose C hC using hN
  refine ⟨∑ j ∈ Finset.range (k + 1), C j, fun j hj z hz => ?_⟩
  have h : C j ≤ ∑ j ∈ Finset.range (k + 1), C j :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.lt_succ_of_le hj))
  obtain ⟨h0, h1, h2⟩ := hC j z hz
  exact ⟨h0, h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- **The derivatives of the map are bounded** in norms that are equivalent to the sizes, and so are
their differences. -/
theorem exists_norm_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (hρ : IsScale e FieldValue ρ D c) (hN : IsSobolevNorm e ρ D N) (hjk : j ≤ k) (hck : c ≤ k)
    (n : ℕ) (R : ℝ) : ∃ C : ℝ,
      ∀ (z w : ℝ → MonopoleFloer.Field Y) (h : Fin n → ℝ → MonopoleFloer.Field Y),
      IsSmoothFamily z → IsSmoothFamily w → (∀ i, IsSmoothFamily (h i)) → N k z ≤ R → N k w ≤ R →
      N (if n = 0 then k else j) (slicewiseDerivative q h z) ≤
        C * ∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i) ∧
      N (if n = 0 then k else j) (slicewiseDerivative q h (z + w) - slicewiseDerivative q h z) ≤
        C * (N k w * ∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i)) := by
  obtain ⟨A, hA⟩ := hN.exists_const k
  obtain ⟨C, hC⟩ := hq.exists_pathSize_le he hK hρ hjk hck n (A * (R ^ 2).toNNReal)
  obtain ⟨C', hC'⟩ := hq.exists_pathSize_sub_le he hK hρ hjk hck n (A * (R ^ 2).toNNReal)
  have hs : ∀ {z : ℝ → MonopoleFloer.Field Y}, IsSmoothFamily z → N k z ≤ R →
      pathSize e ρ D k (fun t => fieldFunction (z t)) ≤ (A * (R ^ 2).toNNReal : ℝ≥0) :=
    fun hz hR => (hA k le_rfl _ hz).2.1.trans (by
      push_cast
      gcongr
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hA k le_rfl _ hz).1 hR 2))
  -- from sizes to norms
  set B : ℝ≥0 := (C + C') * (1 + A) * A ^ n
  have hκ : (if n = 0 then k else j) ≤ k := by split_ifs <;> lia
  have key : ∀ {v : ℝ → MonopoleFloer.Field Y} {b : ℝ}, IsSmoothFamily v → 0 ≤ b →
      pathSize e ρ D (if n = 0 then k else j) (fun t => fieldFunction (v t)) ≤
        B * ENNReal.ofReal (b ^ 2) →
      N (if n = 0 then k else j) v ≤ √(A * B) * b := fun {v b} hv hb h => by
    have h1 : ENNReal.ofReal (N (if n = 0 then k else j) v ^ 2) ≤
        ENNReal.ofReal (A * B * b ^ 2) := by
      refine ((hA _ hκ v hv).2.2.trans (mul_le_mul' le_rfl h)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul A.coe_nonneg]
      simp [mul_assoc]
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    calc _ ≤ √(A * B * b ^ 2) := Real.le_sqrt_of_sq_le h1
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
  have hp : ∀ {h : Fin n → ℝ → MonopoleFloer.Field Y}, (∀ i, IsSmoothFamily (h i)) →
      ∏ i : Fin n, pathSize e ρ D (if (i : ℕ) = 0 then j else k) (fun t => fieldFunction (h i t)) ≤
        A ^ n * ENNReal.ofReal ((∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i)) ^ 2) :=
    fun {h} hh => by
    rw [← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg fun i _ => sq_nonneg _]
    refine (Finset.prod_le_prod' fun i _ => (hA _ (by split_ifs <;> lia) _ (hh i)).2.1).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs' := fun {h : Fin n → ℝ → MonopoleFloer.Field Y} (hh : ∀ i, IsSmoothFamily (h i))
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) =>
      isSmoothFamily_fieldDerivative (hq.isSmoothMap he hK) hh hz
  refine ⟨√(A * B), fun z w h hz hw hh hR hR' => ?_⟩
  have h0 : 0 ≤ ∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i) :=
    Finset.prod_nonneg fun i _ => (hA _ (by split_ifs <;> lia) _ (hh i)).1
  refine ⟨key (hs' hh hz) h0 ?_, key ?_ (mul_nonneg (hA k le_rfl _ hw).1 h0) ?_⟩
  · refine (hC z h hz hh (hs hz hR)).trans ((mul_le_mul' le_rfl (hp hh)).trans ?_)
    rw [← mul_assoc]
    gcongr
    norm_cast
    exact mul_le_mul' ((le_add_of_nonneg_right zero_le).trans
      (le_mul_of_one_le_right' (le_add_of_nonneg_right zero_le))) le_rfl
  · have h1 := hs' hh (isSmoothFamily_add hz hw)
    exact ⟨h1.1.sub (hs' hh hz).1, h1.2.sub (hs' hh hz).2⟩
  · refine (hC' z w h hz hw hh (hs hz hR) (hs hw hR')).trans ((mul_le_mul' le_rfl
      (mul_le_mul' (hA k le_rfl w hw).2.1 (hp hh))).trans ?_)
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_mul_mul_comm, ← mul_assoc]
    gcongr
    norm_cast
    rw [← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (le_add_of_nonneg_left zero_le)
      (le_add_of_nonneg_left zero_le)) le_rfl

omit [IsFiniteMeasure ρ] [CompactSpace Y] in
/-- Norms that are equivalent to sizes are bounded on sums. -/
theorem _root_.FurtherProofs.MonopoleKnot.IsSobolevNorm.exists_add_sq_le
    (hN : IsSobolevNorm e ρ D N) (k : ℕ) : ∃ C : ℝ≥0, ∀ z w : ℝ → MonopoleFloer.Field Y,
      IsSmoothFamily z → IsSmoothFamily w → N k (z + w) ^ 2 ≤ C * (N k z ^ 2 + N k w ^ 2) := by
  obtain ⟨A, hA⟩ := hN k
  refine ⟨A * 2 * A, fun z w hz hw => (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_⟩
  refine (hA _ (isSmoothFamily_add hz hw)).2.2.trans ?_
  refine (mul_le_mul' le_rfl ((pathSize_add_le he k (isSmoothFamily_iff.1 hz)
    (isSmoothFamily_iff.1 hw)).trans (mul_le_mul' le_rfl
      (add_le_add (hA z hz).2.1 (hA w hw).2.1)))).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
  push_cast
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul A.coe_nonneg]
  simp only [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat]
  ring

/-- **The derivatives of the map are continuous** along Cauchy sequences. -/
theorem eventually_norm_sub_le (hq : IsSuperposition e m K q) (hK : IsCompact K)
    (hρ : IsScale e FieldValue ρ D c) (hN : IsSobolevNorm e ρ D N) (hjk : j ≤ k) (hck : c ≤ k)
    (n : ℕ) {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ i, IsSmoothFamily (z i))
    (hc : Filter.Tendsto (fun p : ℕ × ℕ => N k (z p.1 - z p.2)) Filter.atTop (𝓝 0)) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ p : ℕ × ℕ in Filter.atTop, ∀ h : Fin n → ℝ → MonopoleFloer.Field Y,
      (∀ i, IsSmoothFamily (h i)) → N (if n = 0 then k else j)
        (slicewiseDerivative q h (z p.1) - slicewiseDerivative q h (z p.2)) ≤
        ε * ∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i) := by
  have hsub : ∀ i l, IsSmoothFamily (z i - z l) := fun i l =>
    ⟨(hz i).1.sub (hz l).1, (hz i).2.sub (hz l).2⟩
  obtain ⟨A, hA⟩ := hN.exists_const k
  obtain ⟨B, hB⟩ := hN.exists_add_sq_le he k
  obtain ⟨⟨a, b⟩, hab⟩ := Filter.eventually_atTop.1 (hc.eventually_lt_const one_pos)
  set M := max a b
  set R := √(B * (N k (z M) ^ 2 + 1))
  have h1 : ∀ i ≥ M, N k (z i) ≤ R := fun i hi => by
    have h2 := hB _ _ (hz M) (hsub i M)
    rw [add_sub_cancel] at h2
    refine Real.le_sqrt_of_sq_le (h2.trans ?_)
    gcongr
    exact pow_le_one₀ (hA k le_rfl _ (hsub i M)).1
      (hab (i, M) ⟨(le_max_left a b).trans hi, le_max_right a b⟩).le
  obtain ⟨C, hC⟩ := hq.exists_norm_le he hK hρ hN hjk hck n (R + 1)
  have hC0 : 0 < |C| + 1 := by positivity
  filter_upwards [hc.eventually_lt_const (div_pos hε hC0), hc.eventually_lt_const one_pos,
    Filter.eventually_ge_atTop (M, M)] with p hp hp1 hpM h hh
  have hP : 0 ≤ ∏ i : Fin n, N (if (i : ℕ) = 0 then j else k) (h i) :=
    Finset.prod_nonneg fun i _ => (hA _ (by split_ifs <;> lia) _ (hh i)).1
  have h3 := (hC (z p.2) (z p.1 - z p.2) h (hz _) (hsub _ _) hh
    ((h1 _ hpM.2).trans (le_add_of_nonneg_right zero_le_one))
    (hp1.le.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _)))).2
  rw [add_sub_cancel, ← mul_assoc] at h3
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hP)
  rw [lt_div_iff₀' hC0] at hp
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (hA k le_rfl _ (hsub _ _)).1) hp.le
  linarith [le_abs_self C]

end IsSuperposition

end FurtherProofs.MonopoleKnot
