/-
Solutions with insertions on a half of a long neck are finite in number.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SolutionSequence
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.UniqueLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.SliceChart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.QuietNecks
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Isolated

/-!
# Solutions with insertions on a half of a long neck

Let as many conditions hold at solutions on a half of a long neck as the index allows.  Then these
solutions are compact modulo gauge transformations: no energy is lost.  If they are regular, then
there are finitely many classes of them for each limit on the neck.

## Main definition

* `FurtherProofs.PropertyP.insertionsToward he P hf R j C X a`: the solutions with charge `a`
  which are near `X` on late slices, with points at which the conditions hold.

## Main results

* `FurtherProofs.PropertyP.IsQuietHalf.exists_forall_energy_le`: the charge bounds the energy.
* `FurtherProofs.PropertyP.IsQuietHalf.exists_isClose_insertionsToward`: compactness.
* `FurtherProofs.PropertyP.IsQuietHalf.exists_finset_insertionsToward`: finitely many classes.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Representatives.**  A set has finitely many classes if every sequence in it meets a class
twice. -/
theorem exists_finset_representatives {X : Type*} {r : X → X → Prop} (hr : Equivalence r)
    {S : Set X} (h : ∀ z : ℕ → X, (∀ n, z n ∈ S) → ∃ m n, m ≠ n ∧ r (z m) (z n)) :
    ∃ F : Finset X, (∀ w ∈ F, w ∈ S) ∧ ∀ z ∈ S, ∃! w, w ∈ F ∧ r z w := by
  classical
  let s : Setoid X := ⟨r, hr⟩
  have hT : (Quotient.mk s '' S).Finite := by
    by_contra hT
    choose z hz hzf using fun n => (Set.Infinite.natEmbedding _ hT n).2
    obtain ⟨m, n, hmn, hr⟩ := h z hz
    refine hmn ((Set.Infinite.natEmbedding _ hT).injective (Subtype.ext ?_))
    rw [← hzf, ← hzf]
    exact Quotient.sound hr
  have := hT.fintype
  choose g hg hgq using fun c : Quotient.mk s '' S => c.2
  refine ⟨Finset.univ.image g, fun w hw => ?_, fun z hz => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
    exact hg c
  · refine ⟨g ⟨_, z, hz, rfl⟩, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
      hr.symm (Quotient.exact (hgq ⟨_, z, hz, rfl⟩))⟩, fun w ⟨hw, hzw⟩ => ?_⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hw
    refine congrArg g (Subtype.ext ?_)
    rw [← hgq c]
    exact (Quotient.sound hzw).symm

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {κ : Type*}
  {P : Perturbation (I := I) e q} {s τ τ₁ : M → ℝ} {S : SliceTerm hf q}
  {x : κ → Fin 3 → N → ℍ[ℝ]} {R : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Late on a neck there is little energy. -/
theorem exists_setIntegral_energyDensity_le {A : Fin 4 → M → ℍ[ℝ]}
    (hA : Integrable (energyDensity he A) (frameVolume e)) (hs : Measurable s) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ b : ℝ, ∀ c ≥ b, ∫ y in {y | c < s y}, energyDensity he A y ∂frameVolume e ≤ ε := by
  have h1 := tendsto_setIntegral_of_antitone (μ := frameVolume e) (f := energyDensity he A)
    (s := fun n : ℕ => {y | (n : ℝ) < s y}) (fun n => measurableSet_lt measurable_const hs)
    (fun m n hmn y (hy : (n : ℝ) < s y) => (Nat.cast_le.2 hmn).trans_lt hy)
    ⟨0, hA.integrableOn⟩
  have h2 : ⋂ n : ℕ, {y | (n : ℝ) < s y} = ∅ := eq_empty_of_forall_notMem fun y hy => by
    obtain ⟨n, hn⟩ := exists_nat_ge (s y)
    exact (mem_iInter.1 hy n).not_ge hn
  rw [h2, setIntegral_empty] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (ge_mem_nhds hε)).exists
  exact ⟨n, fun c hc => (setIntegral_mono_set hA.integrableOn
    (.of_forall fun y => energyDensity_nonneg he A y) (.of_forall fun y hy =>
      (hc : (n : ℝ) ≤ c).trans_lt hy)).trans hn⟩

omit [I.Boundaryless] [SigmaCompactSpace M] [Fintype G] in
/-- **The energy of solutions on a half** of all equations with the same slice term is bounded if
their charge is. -/
theorem IsQuietHalf.exists_forall_energy_le (hH : IsQuietHalf he P τ₁ s τ S x R j) {β : ℝ}
    (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β) (Λ r c : ℝ) :
    ∃ K : ℝ, ∀ P : Perturbation (I := I) e q, P.IsEndTerm S s R j (fun _ => 1) → P.bound ≤ Λ →
      (∀ A, IsConnection I q A → ∀ i y, r < τ₁ y → P.toFun A i y = 0) →
        ∀ A, IsSolution he P A → charge he A ≤ c →
          ∫ y, energyDensity he A y ∂frameVolume e ≤ K := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hsc := hH.isNeckTimeFunction.contMDiff.continuous
  obtain ⟨ε, hε, D, hD⟩ := hH.isQuietSystem.exists_isBoundedOnNecks hH.isTwist_slice
  set L := {y | τ y ≤ max 1 r}
  have hL : IsCompact L := hH.isExhaustion.isCompact_le _
  set V : ℝ := Λ ^ 2 * (frameVolume e).real L + 3
  obtain ⟨n, hn⟩ := exists_nat_ge ((2 * Real.pi ^ 2 * c + V / 2 + 2 * β) / ε)
  refine ⟨4 * Real.pi ^ 2 * c + V + (n + 1) * D, fun P hP hPΛ hr A hA hAc => ?_⟩
  have hA' := hA.isConnection
  obtain ⟨b, hb⟩ := exists_setIntegral_energyDensity_le hA.integrable hsc.measurable one_pos
  refine hH.isProductEnd.isProductPart.integral_energyDensity_le isOpen_Ioi hH.isTwist
    hH.isTwist_slice hsc.measurable hD hε hβ (le_max_left 1 b) (fun t ht => one_pos.trans_le ht.1)
    hA (fun t ht i y => by rw [hP.toFun_eq i y hA' (one_pos.trans_le ht.1), one_smul]) ?_
    hAc (by
      rw [div_le_iff₀ hε] at hn
      linarith)
  -- the square of the term off the neck
  set p : M → ℝ := fun x => ∑ i, ‖P.toFun A i x‖ ^ 2
  have hpe : ∀ x, p x = energyDensity he A x - 2 * chargeDensity he A x := fun x => by
    rw [energyDensity_eq, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun i _ => by
      rw [eq_neg_of_add_eq_zero_left (hA.selfDualCurvature_add i x), norm_neg]
  have hip : Integrable p (frameVolume e) := (hA.integrable.sub
    (hA.integrable_chargeDensity.const_mul 2)).congr (.of_forall fun x => (hpe x).symm)
  have hU : (s ⁻¹' Ioc 1 (max 1 b))ᶜ = {y | s y ≤ 1} ∪ {y | max 1 b < s y} := by
    ext y
    simp only [mem_compl_iff, mem_preimage, mem_Ioc, not_and_or, not_lt, not_le, mem_union,
      mem_ofPred_eq]
  have hd : Disjoint {y | s y ≤ 1} {y | max 1 b < s y} := disjoint_left.2 fun y hy hy' =>
    (le_trans hy (le_max_left 1 b)).not_gt hy'
  rw [hU, setIntegral_union hd (measurableSet_lt measurable_const hsc.measurable)
    hip.integrableOn hip.integrableOn]
  refine add_le_add ?_ ?_
  · have hi : Integrable (L.indicator fun _ => Λ ^ 2) (frameVolume e) :=
      (integrable_indicator_iff hL.measurableSet).2 (integrableOn_const hL.measure_ne_top)
    refine (setIntegral_mono_on hip.integrableOn hi.integrableOn
      (measurableSet_le hsc.measurable measurable_const) fun y hy => ?_).trans
        ((setIntegral_le_integral hi (.of_forall fun y => indicator_nonneg (fun _ _ =>
          sq_nonneg _) y)).trans_eq ?_)
    · by_cases hyL : y ∈ L
      · rw [indicator_of_mem hyL]
        exact (Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            ((P.sum_norm_le hA' y).trans hPΛ) 2)
      · have h1 : max 1 r < τ y := not_le.1 hyL
        have h2 : r < τ₁ y := by
          rcases hH.isTimeUnion.pos_or_pos y ((le_max_left _ _).trans_lt h1) with h3 | h3
          · exact ((le_max_right _ _).trans_lt h1).trans_eq (hH.isTimeUnion.left y h3)
          · have h4 := hH.isTimeUnion.right y h3
            linarith [le_max_left 1 r, show s y ≤ 1 from hy]
        rw [indicator_of_notMem hyL]
        simp [p, hr A hA' _ y h2]
    · rw [integral_indicator_const _ hL.measurableSet, smul_eq_mul, mul_comm]
  · refine (setIntegral_mono (g := fun y => 3 * energyDensity he A y) hip.integrableOn
      (hA.integrable.const_mul 3).integrableOn fun y => ?_).trans ?_
    · rw [hpe]
      linarith [(abs_le.1 (abs_chargeDensity_le he A y)).1]
    · rw [integral_const_mul]
      linarith [hb _ (le_max_right 1 b)]

omit [BoundarylessManifold J N] [CompactSpace N] [T2Space N] in
/-- **Closeness on the whole half.**  If no energy concentrates and none moves away, then
approximate solutions which converge on compact sets come close to their limit. -/
theorem IsQuietHalf.exists_isClose_of_convergesOn (hH : IsQuietHalf he P τ₁ s τ S x R j)
    {ν : Type*} {l : Ultrafilter ν} {A : ν → Fin 4 → M → ℍ[ℝ]}
    (happ : ∀ ε, 0 ≤ ε → IsApproximateSolution he P τ ε l A) {t : ℝ}
    (h0 : ∀ᶠ n in l, ∀ y, t < τ y → ∀ i, selfDualCurvature he (A n) i y + P.toFun (A n) i y = 0)
    (hE : ∀ z, ∀ δ > 0, ∃ V ∈ 𝓝 z, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ)
    (hfar : ∀ δ > 0, ∃ t : ℝ, ∀ᶠ n in l, ∫⁻ y in {y | t < τ y},
      ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal δ)
    {B : Fin 4 → M → ℍ[ℝ]} (hB : IsConnection I q B) (hconv : ConvergesOn e q l A B univ) :
    (∃ C₀, HasGap (I := I) e q B C₀) ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, ∀ᶠ n in l,
      ∃ g ∈ gaugeGroup I q, IsClose e K (gaugeTransform e g (A n)) B ε := by
  have ht := hH.isTwist
  have hτ := hH.isExhaustion
  obtain ⟨𝓑₁, 𝓑, -, -, hQ⟩ := hH.exists_hasQuietEnds
  obtain ⟨χ, hχ⟩ := hH.exists_isSlowCutoff
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  obtain ⟨ε₁, hε₁, hcl⟩ := hQ.exists_isClose ht hχ hτ hH.time_smul hN₀ hC₁
  obtain ⟨B', hB', hBK', ⟨C₀, hgap⟩, hcl'⟩ := hcl ε₁ ⟨hε₁, le_rfl⟩ (happ ε₁ hε₁.le) ⟨t, h0⟩
    (fun y => hE y ε₁ hε₁) (hfar ε₁ hε₁)
  have hconv' := (happ ε₁ hε₁.le).convergesOn_univ ht hχ hτ hN₀ hC₁ h0 (fun y => hE y ε₁ hε₁) hB'
    hBK' ⟨C₀, hgap⟩ fun ε hε => (hcl' ε hε).imp fun K h => h.2
  obtain ⟨h, hh, rfl⟩ := hconv'.isGaugeEquivalent hconv he ht hB'.isConnection hB
  refine ⟨⟨C₀, hgap.gaugeTransform ht hh⟩, fun ε hε => ?_⟩
  obtain ⟨K, -, hK⟩ := hcl' ε hε
  refine ⟨K, hK.mono fun n ⟨g, hg, hgB⟩ => ⟨g * h, mul_mem hg hh, ?_⟩⟩
  rw [gaugeTransform_mul (hg.1.mdifferentiable (by simp)) (hh.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hg)]
  exact hgB.gaugeTransform hh.2.1

omit [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N] [Fintype G] in
theorem IsNearSlice.mono {B : Fin 4 → ℝ × N → ℍ[ℝ]} {X : Fin 3 → N → ℍ[ℝ]} {t ε δ : ℝ}
    (h : IsNearSlice q hf B X t ε) (hεδ : ε ≤ δ) : IsNearSlice q hf B X t δ :=
  ⟨h.exists_gauge.imp fun _ h => ⟨h.1, fun i y => (h.2 i y).trans hεδ⟩,
    fun y => (h.energyDensity_le y).trans hεδ⟩

section Insertions

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  [FiniteDimensional ℂ Φ] {C : Insertions e G ι κ' Φ}

/-- The solutions with the charge `a` on a half which are near the connection `X` on late slices,
with points at which the conditions of the insertions `C` hold. -/
def insertionsToward (he : IsLocalFrameOn I E₄ ∞ e univ) (P : Perturbation (I := I) e q)
    (hf : IsLocalFrameOn J E' ∞ f univ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M)
    (C : Insertions e G ι κ' Φ) (X : Fin 3 → N → ℍ[ℝ]) (a : ℝ) :
    Set ((Fin 4 → M → ℍ[ℝ]) × (ι → M)) :=
  {z | IsSolution he P z.1 ∧ (∃ K : ℝ, ∀ i y, ‖z.1 i y‖ ≤ K) ∧ IsAsymptotic q hf R j z.1 X ∧
    charge he z.1 = a ∧ (∀ i, z.2 i ∈ C.domain i) ∧ C.value q z.1 z.2 = 0}

omit [FiniteDimensional ℂ Φ] in
/-- **Compactness of the solutions with insertions on a half**, if as many conditions hold as the
index allows. -/
theorem IsQuietHalf.exists_isClose_insertionsToward (hH : IsQuietHalf he P τ₁ s τ S x R j)
    {m : κ → ℝ} (hS : S.IsSteep x m) {β : ℝ} (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β)
    {c : ℝ} (hC : IsGenericHalf he P hf x R j C m c) {k : κ} {a : ℝ}
    (ha : 2 * a + m k - c = 2 * (Fintype.card ι : ℝ)) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {z : ℕ → (Fin 4 → M → ℍ[ℝ]) × (ι → M)}
    (hz : ∀ n, z n ∈ insertionsToward he P hf R j C (x k) a) :
    ∃ w ∈ insertionsToward he P hf R j C (x k) a, (∃ C₀, HasGap (I := I) e q w.1 C₀) ∧
      Tendsto (fun n => (z n).2) l (𝓝 w.2) ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in l,
        ∃ g ∈ gaugeGroup I q, ∃ K, IsClose e K (gaugeTransform e g (z n).1) w.1 ε := by
  have ht := hH.isTwist
  have hsc := hH.isNeckTimeFunction.contMDiff.continuous
  have hA := fun n => (hz n).1
  obtain ⟨r, hr⟩ := hH.exists_toFun_eq_zero
  obtain ⟨E₁, hE₁⟩ := hH.exists_forall_energy_le hβ P.bound r a
  have hint : ∀ n, ∫⁻ y, ENNReal.ofReal (energyDensity he (z n).1 y) ∂frameVolume e ≤
      E₁.toNNReal := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal (hA n).integrable
      (.of_forall (energyDensity_nonneg he _))]
    exact ENNReal.ofReal_le_ofReal (hE₁ P hH.isEndTerm le_rfl hr _ (hA n) (hz n).2.2.2.1.le)
  have hε : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hlim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) l (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl
  -- late times
  have hb : ∀ n : ℕ, ∃ b : ℝ, n ≤ b ∧
      IsNearSlice q hf (productForm R j (z n).1) (x k) b (1 / ((n : ℝ) + 1)) ∧
      ∀ c ≥ b - 1, ∫ y in {y | c < s y}, energyDensity he (z n).1 y ∂frameVolume e ≤
        1 / ((n : ℝ) + 1) := fun n => by
    obtain ⟨b₁, hb₁, h1⟩ := (hz n).2.2.1 _ (hε n)
    obtain ⟨b₂, h2⟩ := exists_setIntegral_energyDensity_le (hA n).integrable hsc.measurable (hε n)
    exact ⟨max n (max b₁ (b₂ + 1)), le_max_left _ _,
      h1 _ ((le_max_left _ _).trans (le_max_right _ _)), fun c hc => h2 c
        (by linarith [(le_max_right b₁ (b₂ + 1)).trans (le_max_right (n : ℝ) _)])⟩
  choose b hbn hbk hbE using hb
  have hbt : Tendsto b l atTop :=
    (tendsto_atTop_mono hbn tendsto_natCast_atTop_atTop).mono_left hl
  have hgrow : IsGrowingSolution he P s l (fun n => b n + 1) fun n => (z n).1 :=
    ⟨fun n => (hA n).isConnection, hbt.atTop_add tendsto_const_nhds,
      .of_forall fun n y _ i => (hA n).selfDualCurvature_add i y,
      ⟨_, .of_forall fun n => (setLIntegral_le_lintegral _ _).trans (hint n)⟩⟩
  obtain ⟨hE, hfar, B, y', hB, hBK, hBk, hconv, hlimy, hval, hch⟩ :=
    (hH.two_mul_card_le hS hC hgrow hbt (.of_forall fun n => lt_add_one (b n)) (k₁ := k)
      (fun ε hε => (hlim.eventually (ge_mem_nhds hε)).mono fun n hn => (hbk n).mono hn)
      (y := fun n => (z n).2) (fun n => (hz n).2.2.2.2.1) fun n => (hz n).2.2.2.2.2).2
        fun δ hδ => by
          filter_upwards [hlim.eventually (ge_mem_nhds hδ)] with n hn
          have hic := (hA n).integrable_chargeDensity
          have h1 := integral_add_compl (μ := frameVolume e)
            (measurableSet_le hsc.measurable (measurable_const (a := b n))) hic
          have h2 : {y | s y ≤ b n}ᶜ = {y | b n < s y} := by
            ext y
            simp
          have h3 : -∫ y in {y | b n < s y}, chargeDensity he (z n).1 y ∂frameVolume e ≤ δ := by
            rw [← integral_neg]
            refine (setIntegral_mono hic.neg.integrableOn (hA n).integrable.integrableOn
              fun y => ?_).trans ((hbE n _ (sub_le_self _ zero_le_one)).trans hn)
            exact (neg_le_abs _).trans (abs_chargeDensity_le he _ y)
          have h4 : charge he (z n).1 = a := (hz n).2.2.2.1
          have h5 : (2 * Real.pi ^ 2)⁻¹ ≤ 1 / 2 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]
            nlinarith [Real.pi_gt_three]
          have h6 : chargeBefore he s (z n).1 (b n) ≤ a + 1 / 2 * δ := by
            have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (2 * Real.pi ^ 2)⁻¹)
            have h7 := mul_le_mul_of_nonneg_right h5 hδ.le
            rw [← h4, chargeBefore, charge, ← h1, mul_add, h2]
            linarith
          linarith
  -- the solutions come close to the limit
  obtain ⟨hgap, hclose⟩ := hH.exists_isClose_of_convergesOn (fun ε hε =>
    isApproximateSolution_of_isSolution (P' := fun _ => P) hA (.of_forall hint) (Λ := P.bound)
      (.of_forall fun n i y => (Finset.single_le_sum (f := fun i => ‖P.toFun (z n).1 i y‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (P.sum_norm_le (hA n).isConnection y))
      (fun p _ => by
        have h1 : selfDualForm (0 : Fin 3 → M → ℍ[ℝ]) = 0 := by
          ext y i : 2
          exact Fin.cases rfl (fun i => rfl) i
        simp [h1]) (R := 0) (.of_forall fun n y _ i => rfl) hε) (t := 0)
    (.of_forall fun n y _ i => (hA n).selfDualCurvature_add i y) hE (fun δ hδ => by
      obtain ⟨t, ht'⟩ := hfar (δ / 2) (half_pos hδ)
      refine ⟨t, ?_⟩
      filter_upwards [ht', hlim.eventually (ge_mem_nhds (half_pos hδ))] with n hn hn'
      have h1 : {y | t < τ y} ⊆ {y | t < τ y ∧ s y < b n} ∪ {y | b n - 1 < s y} := fun y hy =>
        (lt_or_ge (s y) (b n)).imp (fun h => ⟨hy, h⟩) fun h => (sub_one_lt _).trans_le h
      refine (lintegral_mono_set h1).trans ((lintegral_union_le _ _ _).trans ((add_le_add hn
        (?_ : _ ≤ ENNReal.ofReal (δ / 2))).trans_eq ?_))
      · rw [← ofReal_integral_eq_lintegral_ofReal (hA n).integrable.integrableOn
          (.of_forall (energyDensity_nonneg he _))]
        exact ENNReal.ofReal_le_ofReal ((hbE n _ le_rfl).trans hn')
      · rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves])
    hB.isConnection hconv
  exact ⟨(B, y'), ⟨hB, hBK, hBk, by linarith, fun i => (hlimy i).2, hval⟩, hgap,
    tendsto_pi_nhds.2 fun i => (hlimy i).1, fun ε hε => (hclose ε hε).elim fun K hK =>
      hK.mono fun n ⟨g, hg, h⟩ => ⟨g, hg, K, h⟩⟩

/-- **Finitely many solutions with insertions on a half**, modulo gauge transformations, if they are
regular and if as many conditions hold as the index allows. -/
theorem IsQuietHalf.exists_finset_insertionsToward (hH : IsQuietHalf he P τ₁ s τ S x R j)
    {m : κ → ℝ} (hS : S.IsSteep x m) {β : ℝ} (hβ : ∀ A, IsConnection J q A → |S.function A| ≤ β)
    {c : ℝ} (hC : IsGenericHalf he P hf x R j C m c) {k : κ} {a : ℝ}
    (ha : 2 * a + m k - c = 2 * (Fintype.card ι : ℝ))
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hreg : ∀ z ∈ insertionsToward he P hf R j C (x k) a, IsRegularInsertion he P C z.1 z.2) :
    ∃ F : Finset ((Fin 4 → M → ℍ[ℝ]) × (ι → M)),
      (∀ w ∈ F, w ∈ insertionsToward he P hf R j C (x k) a) ∧
        ∀ z ∈ insertionsToward he P hf R j C (x k) a,
          ∃! w, w ∈ F ∧ IsGaugeEquivalent e q z.1 w.1 ∧ z.2 = w.2 := by
  have ht := hH.isTwist
  have hτ := hH.isExhaustion
  obtain ⟨χ, hχ⟩ := hH.exists_isSlowCutoff
  obtain ⟨N₀, hN₀⟩ := hH.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hH.exists_isSobolevPiece
  refine exists_finset_representatives ⟨fun z => ⟨.refl _, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
    fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩ fun z hz => ?_
  obtain ⟨w, hw, ⟨C₀, hgap⟩, hlim, hclose⟩ := hH.exists_isClose_insertionsToward hS hβ hC ha
    (hyperfilter_le_cofinite.trans_eq Nat.cofinite_eq_atTop) hz
  obtain ⟨T, -, hT⟩ := (⟨(), w.1, hw.1, .refl _⟩ : SolutionSpace he (fun _ : Unit => P)
    w.1).exists_isSliceBound ⟨N₀, hN₀⟩ hw.2.1 hgap P.majorant.bound
  obtain ⟨r, hr, V, hV, h⟩ := (hreg w hw).exists_forall_isGaugeEquivalent ht hw.1.isConnection
    hw.1.selfDualCurvature_add (hT P le_rfl) (hτ.isEmbedded he hC₁ q)
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ) hC.isAdmissible
    hrun hw.2.2.2.2.1 hw.2.2.2.2.2 (by simp) hτ hχ hC₁
  have key : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      IsGaugeEquivalent e q (z n).1 w.1 ∧ (z n).2 = w.2 := by
    filter_upwards [hclose r (ENNReal.coe_pos.2 hr), hlim hV] with n ⟨g, hg, K, hgK⟩ hn
    obtain ⟨h1, h2⟩ := h _ _ hn ((hz n).1.gaugeTransform hg ht) (by
      rw [hC.isAdmissible.value_gaugeTransform ht he (hz n).1.isConnection hg, (hz n).2.2.2.2.2,
        map_zero]) (hgK.eLpNorm_le 2 (by simp)) (hgK.eLpNorm_le 4 (by simp))
    exact ⟨.trans ⟨g, hg, rfl⟩ h1, h2⟩
  obtain ⟨m, hm⟩ := key.exists
  obtain ⟨n, hn, hmn⟩ := (key.and (hyperfilter_le_cofinite (eventually_cofinite_ne m))).exists
  exact ⟨m, n, hmn.symm, hm.1.trans hn.1.symm, hm.2.trans hn.2.symm⟩

end Insertions

end FurtherProofs.PropertyP
