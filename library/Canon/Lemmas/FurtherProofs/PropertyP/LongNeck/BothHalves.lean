/-
Solutions with insertions on manifolds with longer and longer necks come apart into two solutions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfConvergence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfSolutions
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckSlices
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietHalf

/-!
# Solutions on longer and longer necks

If as many conditions hold at solutions on manifolds with longer and longer necks as their index
allows, then no energy is lost, neither in the neck nor elsewhere: on both halves of the neck a
subsequence comes close to solutions with these conditions, which have the same limit on the neck.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.ConvergesTo L l i T B a`: the connections `B n` come close
  to the connection `a` on the half `L`.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.charge_eq_add`: the charges on both sides of a slice.
* `FurtherProofs.PropertyP.TwistedHalf.exists_slices`: slices near a critical point.
* `FurtherProofs.PropertyP.TwistedHalf.exists_convergesTo`: the limits on both halves.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [SigmaCompactSpace L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {e' : Fin 4 → (x : L) → TangentSpace I x}
  {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {T : ℝ}

/-- The same solutions before earlier times. -/
theorem IsGrowingSolution.mono {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ}
    {P : Perturbation (I := I) e q} {ν : Type*} {l : Filter ν} {r r' : ν → ℝ}
    {A : ν → Fin 4 → M → ℍ[ℝ]}
    (h : IsGrowingSolution he P σ l r A) (hr' : Tendsto r' l atTop) (hr : ∀ᶠ n in l, r' n ≤ r n) :
    IsGrowingSolution he P σ l r' A where
  isConnection := h.isConnection
  tendsto := hr'
  selfDualCurvature_add := by
    filter_upwards [h.selfDualCurvature_add, hr] with n hn hrn x hx i using
      hn x (hx.trans_le hrn) i
  exists_energy_le := by
    obtain ⟨C, hC⟩ := h.exists_energy_le
    exact ⟨C, by
      filter_upwards [hC, hr] with n hn hrn using
        (lintegral_mono_set fun x hx => lt_of_lt_of_le hx hrn).trans hn⟩

namespace IsLongNeck

variable (h : IsLongNeck G e' e'' e i k s s' σ T)
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ)
  (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e' univ)
  (he'' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e'' univ)
  {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
include h he hA

/-- **The energy late in the neck** is energy far out on the other half. -/
theorem setLIntegral_energyDensity_carry_le {a b t : ℝ} (ha : 1 < a) (hb : b ≤ 2 * T - 1)
    {τ : R → ℝ} (hτ : ∀ y, 0 < s' y → τ y = s' y) (ht : t ≤ 2 * T - b)
    (h0 : frameVolume e'' (s' ⁻¹' {2 * T - a}) = 0) :
    ∫⁻ x in {x | a ≤ s x ∧ s x < b}, ENNReal.ofReal (energyDensity he'
        (fun l => carry i s T (A l)) x) ∂frameVolume e' ≤
      ∫⁻ x in {x | t < τ x ∧ s' x < 2 * T - a},
        ENNReal.ofReal (energyDensity he'' (fun l => carry k s' T (A l)) x) ∂frameVolume e'' := by
  have hσ := h.time.contMDiff.continuous.measurable
  have h1 : s' ⁻¹' Ioc (2 * T - b) (2 * T - a) ≤ᵐ[frameVolume e'']
      {x | t < τ x ∧ s' x < 2 * T - a} := by
    filter_upwards [compl_mem_ae_iff.2 h0] with y hy hy'
    exact ⟨by rw [hτ y (by linarith [hy'.1])]; exact ht.trans_lt hy'.1, lt_of_le_of_ne hy'.2 hy⟩
  refine le_trans (le_of_eq ?_) (lintegral_mono_set' h1)
  refine (h.left.setLIntegral_energyDensity_carry (he := he) h.time_left.contMDiff.continuous hσ hA
      (measurableSet_Ico (a := a) (b := b)) fun t ht => ht.2.trans_le hb).trans ?_
  rw [h.right.setLIntegral_energyDensity_carry (he := he) h.time_right.contMDiff.continuous hσ.neg
    hA measurableSet_Ioc fun t ht => mem_Iio.2 (ht.2.trans_lt (by linarith))]
  congr 2
  ext y
  simp only [mem_Ico, mem_Ioc, mem_ofPred_eq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **The charge** is the sum of those before a slice on both halves. -/
theorem charge_eq_add (hi : Integrable (chargeDensity he A) (frameVolume e)) {b : ℝ} (hb : 1 < b)
    (hbT : b < 2 * T - 1) (h0 : frameVolume e'' (s' ⁻¹' {2 * T - b}) = 0) :
    charge he A = chargeBefore he' s (fun l => carry i s T (A l)) b +
      chargeBefore he'' s' (fun l => carry k s' T (A l)) (2 * T - b) := by
  have hσ := h.time.contMDiff.continuous.measurable
  have h1 : s' ⁻¹' Iio (2 * T - b) =ᵐ[frameVolume e''] {y | s' y ≤ 2 * T - b} := by
    filter_upwards [compl_mem_ae_iff.2 h0] with y hy
    exact propext ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hy⟩
  have h2 := integral_add_compl (μ := frameVolume e) (s := {y | σ y + T ∈ Iic b})
    ((hσ.add_const T) measurableSet_Iic) hi
  have h3 : {y | σ y + T ∈ Iic b}ᶜ = {y | -σ y + T ∈ Iio (2 * T - b)} := by
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Iic, not_le, mem_Iio]
    constructor <;> intro h <;> linarith
  rw [charge, chargeBefore, chargeBefore, ← mul_add, ← h2, h3, ← setIntegral_congr_set h1,
    ← h.left.setIntegral_chargeDensity_carry (he := he) (he' := he')
      h.time_left.contMDiff.continuous hσ hA measurableSet_Iic
      fun t ht => lt_of_le_of_lt ht hbT,
    ← h.right.setIntegral_chargeDensity_carry (he := he) (he' := he'')
      h.time_right.contMDiff.continuous hσ.neg hA measurableSet_Iio
      fun t ht => mem_Iio.2 ((mem_Iio.1 ht).trans (by linarith))]
  rfl

end IsLongNeck

end General

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [T2Space N] [CompactSpace N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {Q : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}

namespace TwistedHalf

/-- The connections `B n` on manifolds with longer and longer necks, carried to a half of the neck,
come close to the connection `a` after gauge transformations. -/
def ConvergesTo (L : TwistedHalf f Q c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
    {ν : Type*} (l : Filter ν) {X : ν → TwistedSpace}
    (i : ∀ n, OpenPartialHomeomorph L.toPiece (X n)) (T : ν → ℝ) (B : ∀ n, Fin 4 → X n → ℍ[ℝ])
    (a : Fin 4 → L.toPiece → ℍ[ℝ]) : Prop :=
  ∃ A : ν → Fin 4 → L.toPiece → ℍ[ℝ], (∀ n, IsConnection (𝓡 4) pairTwist (A n)) ∧
    (∀ᶠ n in l, ∀ y, L.neckTime y ≤ 5 / 4 * T n → ∀ j, A n j y = B n j (i n y)) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      IsClose L.toPiece.frame K (gaugeTransform L.toPiece.frame g (A n)) a ε

variable {L : TwistedHalf f Q c} {R : TwistedHalf (fun i y => -f i y) (fun y => -Q y) c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ}
  {S : SliceTerm hf pairTwist} {S' : SliceTerm hf' pairTwist}
  {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {ι₁ ι₂ κ' Φ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ'] [NormedAddCommGroup Φ]
  [NormedSpace ℂ Φ] {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ' Φ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ' Φ}

section Slices

variable {ν : Type*} {l : Ultrafilter ν} {X : ν → TwistedSpace}
  {i : ∀ n, OpenPartialHomeomorph L.toPiece (X n)} {k : ∀ n, OpenPartialHomeomorph R.toPiece (X n)}
  {σ : ∀ n, X n → ℝ} {T : ν → ℝ} {P : ∀ n, Perturbation (I := 𝓡 4) (X n).frame pairTwist}
  {B : ∀ n, Fin 4 → X n → ℍ[ℝ]}
  (hL : IsQuietHalf L.toPiece.isLocalFrameOn P₁ L.time L.neckTime L.endTime S x Q L.neck)
  (hR : IsQuietHalf R.toPiece.isLocalFrameOn P₂ R.time R.neckTime R.endTime S'
    (fun k => -x k) (fun y => -Q y) R.neck)
  (hT : Tendsto T l atTop)
  (h : ∀ n, IsLongNeck (Fin 2 → ℤˣ) L.toPiece.frame R.toPiece.frame (X n).frame (i n) (k n)
    L.neckTime R.neckTime (σ n) (T n))
  (hik : ∀ n t y, 0 < t → t < 2 * T n → i n (L.neck (t, y)) = k n (R.neck (2 * T n - t, y)))
  (hP₁ : ∀ n, P₁.IsCarriedBy (P n) (fun x => max 0 (L.neckTime x)) (i n))
  (hP₂ : ∀ n, P₂.IsCarriedBy (P n) (fun x => max 0 (R.neckTime x)) (k n))
  (hB : ∀ n, IsSolution (X n).isLocalFrameOn (P n) (B n)) {K : ℝ≥0}
  (hK : ∀ n, ∫⁻ y, ENNReal.ofReal (energyDensity (X n).isLocalFrameOn (B n) y)
    ∂frameVolume (X n).frame ≤ K)
include hL hR hT h hik hP₁ hP₂ hB hK

/-- **Slices in the middle of longer and longer necks** at which solutions are near a critical
point. -/
theorem exists_slices [Finite κ] :
    let A₁ : ν → Fin 4 → L.toPiece → ℍ[ℝ] := fun n j => carry (i n) L.neckTime (T n) (B n j)
    let A₂ : ν → Fin 4 → R.toPiece → ℍ[ℝ] := fun n j => carry (k n) R.neckTime (T n) (B n j)
    IsGrowingSolution L.toPiece.isLocalFrameOn P₁ L.neckTime l (fun n => 7 / 4 * T n) A₁ ∧
    IsGrowingSolution R.toPiece.isLocalFrameOn P₂ R.neckTime l (fun n => 7 / 4 * T n) A₂ ∧
    ∃ (b : ν → ℝ) (κ₀ : κ), (Tendsto b l atTop ∧ Tendsto (fun n => 2 * T n - b n) l atTop) ∧
      ((∀ᶠ n in l, b n < 7 / 4 * T n) ∧ ∀ᶠ n in l, 2 * T n - b n < 7 / 4 * T n) ∧
      (∀ ε > 0, ∀ᶠ n in l, IsNearSlice pairTwist hf (productForm Q L.neck (A₁ n)) (x κ₀) (b n) ε) ∧
      (∀ ε > 0, ∀ᶠ n in l, IsNearSlice pairTwist hf' (productForm (fun y => -Q y) R.neck (A₂ n))
        (-x κ₀) (2 * T n - b n) ε) ∧
      ∀ᶠ n in l, charge (X n).isLocalFrameOn (B n) =
        chargeBefore L.toPiece.isLocalFrameOn L.neckTime (A₁ n) (b n) +
          chargeBefore R.toPiece.isLocalFrameOn R.neckTime (A₂ n) (2 * T n - b n) := by
  have hs₁ := L.isNeckTimeFunction
  have hs₂ := R.isNeckTimeFunction
  have hσ : ∀ n, Measurable (σ n) := fun n => (h n).time.contMDiff.continuous.measurable
  intro A₁ A₂
  have hA₁ : IsGrowingSolution L.toPiece.isLocalFrameOn P₁ L.neckTime l (fun n => 2 * T n - 1) A₁ :=
    IsNeckHalf.isGrowingSolution_carry (he := fun n => (X n).isLocalFrameOn) hs₁
      (fun n => (h n).left) hσ hT hP₁ (fun n => (hB n).isConnection)
      (fun n => (hB n).selfDualCurvature_add) hK
  have hA₂ : IsGrowingSolution R.toPiece.isLocalFrameOn P₂ R.neckTime l (fun n => 2 * T n - 1) A₂ :=
    IsNeckHalf.isGrowingSolution_carry (he := fun n => (X n).isLocalFrameOn) hs₂
      (fun n => (h n).right) (fun n => (hσ n).neg) hT hP₂ (fun n => (hB n).isConnection)
      (fun n => (hB n).selfDualCurvature_add) hK
  have hTc : ∀ c > 0, Tendsto (fun n => c * T n) l atTop := fun c hc => hT.const_mul_atTop hc
  have hT4 := hT.eventually_ge_atTop 4
  obtain ⟨b, κ₀, hb, hnear⟩ := (hA₁.mono (hTc (3 / 2) (by norm_num)) (by
    filter_upwards [hT4] with n hn using by linarith)).exists_isNearSlice hL.isQuietSystem
      hL.isProductEnd hL.isTwist hL.isTwist_slice hs₁.contMDiff.continuous hL.isEndTerm
      (a := fun n => 1 / 2 * T n) (by filter_upwards [hT4] with n hn using by linarith)
      (by simpa only [← sub_mul] using hTc (3 / 2 - 1 / 2) (by norm_num))
  have hr : ∀ᶠ n in l, 7 / 4 * T n ≤ 2 * T n - 1 := by
    filter_upwards [hT4] with n hn using by linarith
  refine ⟨hA₁.mono (hTc (7 / 4) (by norm_num)) hr, hA₂.mono (hTc (7 / 4) (by norm_num)) hr, b, κ₀,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, hnear, fun ε hε => ?_, ?_⟩
  · refine tendsto_atTop_mono' _ ?_ (hTc (1 / 2) (by norm_num))
    filter_upwards [hb] with n hn using hn.1.le
  · refine tendsto_atTop_mono' _ ?_ (hTc (1 / 2) (by norm_num))
    filter_upwards [hb] with n hn using by linarith
  · filter_upwards [hb, hT4] with n hn hn' using by linarith
  · filter_upwards [hb, hT4] with n hn hn' using by linarith
  · filter_upwards [hnear ε hε, hb, hT4] with n hn hbn hTn
    exact (h n).isNearSlice_carry L.toPiece.isLocalFrameOn R.toPiece.isLocalFrameOn
      (X n).isLocalFrameOn hL.isProductEnd hR.isProductEnd (hik n) (hB n).isConnection
      (by linarith) (by linarith) hn
  · filter_upwards [hb, hT4] with n hn hn'
    exact (h n).charge_eq_add (X n).isLocalFrameOn L.toPiece.isLocalFrameOn
      R.toPiece.isLocalFrameOn (hB n).isConnection (hB n).integrable_chargeDensity (by linarith)
      (by linarith) (hR.isProductEnd.frameVolume_preimage_singleton hf' R.toPiece.isLocalFrameOn
        hs₂.contMDiff.continuous.measurable (by linarith))

/-- **Solutions with insertions on manifolds with longer and longer necks** come apart into
solutions with insertions on both halves, which have the same limit on the neck. -/
theorem exists_convergesTo [Finite κ]
    (hS : S.IsSteep x m) (hS' : S'.IsSteep (fun k => -x k) fun k => -m k) {c₁ c₂ : ℝ}
    (hC₁ : IsGenericHalf L.toPiece.isLocalFrameOn P₁ hf x Q L.neck C₁ m c₁)
    (hC₂ : IsGenericHalf R.toPiece.isLocalFrameOn P₂ hf' (fun k => -x k) (fun y => -Q y) R.neck C₂
      (fun k => -m k) c₂)
    (hch : ∀ n, 2 * charge (X n).isLocalFrameOn (B n) ≤
      2 * (Fintype.card ι₁ + Fintype.card ι₂ : ℝ) + c₁ + c₂)
    {p₁ : ν → ι₁ → L.toPiece} {p₂ : ν → ι₂ → R.toPiece} (hp₁ : ∀ n j, p₁ n j ∈ C₁.domain j)
    (hp₂ : ∀ n j, p₂ n j ∈ C₂.domain j)
    (h₁ : ∀ n, C₁.value pairTwist (fun j => carry (i n) L.neckTime (T n) (B n j)) (p₁ n) = 0)
    (h₂ : ∀ n, C₂.value pairTwist (fun j => carry (k n) R.neckTime (T n) (B n j)) (p₂ n) = 0) :
    ∃ (κ₀ : κ) (a₁ a₂ : ℝ), 2 * a₁ + m κ₀ - c₁ = 2 * (Fintype.card ι₁ : ℝ) ∧
      2 * a₂ - m κ₀ - c₂ = 2 * (Fintype.card ι₂ : ℝ) ∧
      ∃ z₁ ∈ insertionsToward L.toPiece.isLocalFrameOn P₁ hf Q L.neck C₁ (x κ₀) a₁,
      ∃ z₂ ∈ insertionsToward R.toPiece.isLocalFrameOn P₂ hf' (fun y => -Q y) R.neck C₂ (-x κ₀) a₂,
        L.ConvergesTo l i T B z₁.1 ∧ Tendsto p₁ l (𝓝 z₁.2) ∧ R.ConvergesTo l k T B z₂.1 ∧
          Tendsto p₂ l (𝓝 z₂.2) := by
  obtain ⟨hG₁, hG₂, b, κ₀, ⟨hb₁, hb₂⟩, ⟨hbr₁, hbr₂⟩, hnear, hnear', hsum⟩ :=
    exists_slices hL hR hT h hik hP₁ hP₂ hB hK
  have hT4 := hT.eventually_ge_atTop 4
  -- no charge is lost
  obtain ⟨hlow₁, hfar₁⟩ := hL.two_mul_card_le hS hC₁ hG₁ hb₁ hbr₁ hnear hp₁ h₁
  obtain ⟨hlow₂, hfar₂⟩ := hR.two_mul_card_le hS' hC₂ hG₂ hb₂ hbr₂ hnear' hp₂ h₂
  have hup₁ : ∀ δ > 0, ∀ᶠ n in l, 2 * chargeBefore L.toPiece.isLocalFrameOn L.neckTime
      (fun j => carry (i n) L.neckTime (T n) (B n j)) (b n) + m κ₀ - c₁ ≤
        2 * (Fintype.card ι₁ : ℝ) + δ := fun δ hδ => by
    filter_upwards [hsum, hlow₂ δ hδ] with n hn hn'
    linarith [hch n]
  have hup₂ : ∀ δ > 0, ∀ᶠ n in l, 2 * chargeBefore R.toPiece.isLocalFrameOn R.neckTime
      (fun j => carry (k n) R.neckTime (T n) (B n j)) (2 * T n - b n) + -m κ₀ - c₂ ≤
        2 * (Fintype.card ι₂ : ℝ) + δ := fun δ hδ => by
    filter_upwards [hsum, hlow₁ δ hδ] with n hn hn'
    linarith [hch n]
  obtain ⟨-, hfar₁, -⟩ := hfar₁ hup₁
  obtain ⟨-, hfar₂, -⟩ := hfar₂ hup₂
  have hTt : ∀ t : ℝ, ∀ᶠ n in l, t < 1 / 4 * T n := fun t =>
    (hT.const_mul_atTop (by norm_num)).eventually_gt_atTop t
  -- no energy is lost in the neck
  have hneck₁ : ∀ δ > 0, ∀ᶠ n in l,
      ∫⁻ y in {y | b n ≤ L.neckTime y ∧ L.neckTime y < 7 / 4 * T n},
        ENNReal.ofReal (energyDensity L.toPiece.isLocalFrameOn
          (fun j => carry (i n) L.neckTime (T n) (B n j)) y)
          ∂frameVolume L.toPiece.frame ≤ ENNReal.ofReal δ := fun δ hδ => by
    obtain ⟨t, ht⟩ := hfar₂ δ hδ
    filter_upwards [ht, hb₁.eventually_gt_atTop 1, hb₂.eventually_gt_atTop 1, hT4, hTt t]
      with n hn hbn hbn' hTn htn
    exact ((h n).setLIntegral_energyDensity_carry_le (X n).isLocalFrameOn
      L.toPiece.isLocalFrameOn R.toPiece.isLocalFrameOn (hB n).isConnection hbn
      (by linarith) hR.isTimeUnion.right (by linarith)
      (hR.isProductEnd.frameVolume_preimage_singleton hf' R.toPiece.isLocalFrameOn
        R.continuous_neckTime.measurable (by linarith))).trans hn
  have hneck₂ : ∀ δ > 0, ∀ᶠ n in l,
      ∫⁻ y in {y | 2 * T n - b n ≤ R.neckTime y ∧ R.neckTime y < 7 / 4 * T n},
        ENNReal.ofReal (energyDensity R.toPiece.isLocalFrameOn
          (fun j => carry (k n) R.neckTime (T n) (B n j)) y)
          ∂frameVolume R.toPiece.frame ≤ ENNReal.ofReal δ := fun δ hδ => by
    obtain ⟨t, ht⟩ := hfar₁ δ hδ
    filter_upwards [ht, hb₁.eventually_gt_atTop 1, hb₂.eventually_gt_atTop 1, hT4, hTt t]
      with n hn hbn hbn' hTn htn
    have h3 := (h n).symm.setLIntegral_energyDensity_carry_le (X n).isLocalFrameOn
      R.toPiece.isLocalFrameOn L.toPiece.isLocalFrameOn (hB n).isConnection (a := 2 * T n - b n)
      (b := 7 / 4 * T n) hbn' (by linarith) hL.isTimeUnion.right (t := t) (by linarith)
      (hL.isProductEnd.frameVolume_preimage_singleton hf L.toPiece.isLocalFrameOn
        L.continuous_neckTime.measurable (by linarith))
    rw [sub_sub_cancel] at h3
    exact h3.trans hn
  -- the limits
  obtain ⟨A₁', B₁, y₁, hA₁', hAA₁, hB₁, hK₁, hlim₁, -, hy₁, hv₁, ha₁, hcl₁⟩ :=
    hL.exists_isClose hS hC₁ hG₁ hb₁ hbr₁ hnear hp₁ h₁ hup₁ hneck₁
  obtain ⟨A₂', B₂, y₂, hA₂', hAA₂, hB₂, hK₂, hlim₂, -, hy₂, hv₂, ha₂, hcl₂⟩ :=
    hR.exists_isClose hS' hC₂ hG₂ hb₂ hbr₂ hnear' hp₂ h₂ hup₂ hneck₂
  refine ⟨κ₀, charge L.toPiece.isLocalFrameOn B₁, charge R.toPiece.isLocalFrameOn B₂, ha₁,
    by linarith, (B₁, y₁), ⟨hB₁, hK₁, hlim₁, rfl, fun i => (hy₁ i).2, hv₁⟩, (B₂, y₂),
    ⟨hB₂, hK₂, hlim₂, rfl, fun i => (hy₂ i).2, hv₂⟩, ⟨A₁', hA₁', ?_, hcl₁⟩,
    tendsto_pi_nhds.2 fun i => (hy₁ i).1, ⟨A₂', hA₂', ?_, hcl₂⟩,
    tendsto_pi_nhds.2 fun i => (hy₂ i).1⟩
  · filter_upwards [hAA₁, hT4] with n hn hTn y hy j
    exact (hn y (by linarith) j).trans (carry_eq (by linarith))
  · filter_upwards [hAA₂, hT4] with n hn hTn y hy j
    exact (hn y (by linarith) j).trans (carry_eq (by linarith))

end Slices

end TwistedHalf

end FurtherProofs.PropertyP
