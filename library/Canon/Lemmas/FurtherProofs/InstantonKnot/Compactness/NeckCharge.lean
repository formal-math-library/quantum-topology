/-
The charge of connections which almost solve an equation with slice terms on necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HoleEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.NeckEnergy

/-!
# The charge on a closed manifold with necks

On necks of a closed four-manifold let a perturbation be given by slice terms.  The charge of an
approximate solution on a piece of a neck is at least the difference of the functions of the slice
terms at both ends, whatever the length of the piece is.  So the charge off a small set is bounded
below by constants which do not depend on the lengths of the necks.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.HasNecks P j a b S`: the slice terms `S` on the
  necks `j`.

## Main result

* `FurtherProofs.InstantonKnot.Perturbation.HasNecks.exists_neg_le_charge`: the charge off small
  sets and off pieces of necks.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

section Piece

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {T' : MetricFrame J N 3}
  {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph (ℝ × N) M} {O : Set ℝ}

omit [T2Space M] [CompactSpace M] in
/-- **The charge on a piece of a neck.** -/
private theorem le_setIntegral_chargeDensity_piece {A : M → FormSpace} (hA : F.IsConnection A)
    (hj : F'.toMetricBundle.cylinder.IsIdentification F.toMetricBundle j)
    (hO : j.source = O ×ˢ univ) (S : SliceTerm F') {a b ε : ℝ} (hK : Icc a b ⊆ O)
    (h : ∀ p ∈ j.source, ∑ i : Fin 3, ‖F.selfDualCurvature A i (j p) +
      S.toFun (timeSlice (A ∘ j) p.1) p.2 i‖ ^ 2 ≤ ε ^ 2) {C : ℝ}
    (hC : ∀ X Y, F'.IsConnection X → F'.IsConnection Y → |S.function X - S.function Y| ≤ C) :
    -C ≤ ∫ x in j '' (Icc a b ×ˢ univ), (F.chargeDensity A x + ε ^ 2 / 2) ∂T.volume := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans
    (hC 0 0 QuaternionBundle.isConnection_zero QuaternionBundle.isConnection_zero)
  rcases lt_or_ge b a with hab | hab
  · simp [Icc_eq_empty hab.not_ge, hC0]
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  have hs : Icc a b ×ˢ univ ⊆ j.source := hO ▸ prod_mono_left hK
  have hm : MeasurableSet (Icc a b ×ˢ (univ : Set N)) := measurableSet_Icc.prod .univ
  obtain ⟨B, hB, hBA⟩ := QuaternionBundle.exists_isConnection_cylinder hj hO hA isClosed_Icc hK
  have h1 := S.setIntegral_sum_sq_add_le hB hab (Z := ∅) (by simp)
  rw [sdiff_empty] at h1
  have h2 (p : ℝ × N) (hp : p.1 ∈ Icc a b) : timeSlice B p.1 = timeSlice (A ∘ j) p.1 :=
    funext fun y => by rw [timeSlice, (hBA (p.1, y) hp).eq_of_nhds, timeSlice]
  have hc : IsCompact (Icc a b ×ˢ (univ : Set N)) := isCompact_Icc.prod isCompact_univ
  rw [hj.toIsIdentification.setIntegral_image hs]
  have h3 : ∫ p in Icc a b ×ˢ univ, (F.chargeDensity A (j p) + ε ^ 2 / 2) ∂T'.cylinder.volume =
      ∫ p in Icc a b ×ˢ univ, (F'.cylinder.chargeDensity B p + ε ^ 2 / 2) ∂T'.cylinder.volume :=
    setIntegral_congr_fun hm fun p hp => by
      rw [QuaternionBundle.chargeDensity_congr (hBA p hp.1)]
      exact congrArg (· + _)
        (QuaternionBundle.chargeDensity_comp hj (hs hp) (hA.1.isDiffAt _)).symm
  have h4 : ∫ p in Icc a b ×ˢ univ, ∑ i : Fin 3, ‖F'.cylinder.selfDualCurvature B i p +
      S.toFun (timeSlice B p.1) p.2 i‖ ^ 2 ∂T'.cylinder.volume ≤
        ε ^ 2 * T'.cylinder.volume.real (Icc a b ×ˢ univ) := by
    have h5 := setIntegral_mono_on (μ := T'.cylinder.volume) (s := Icc a b ×ˢ univ)
      ((S.continuous_sum_sq_error hB).continuousOn.integrableOn_compact hc)
        (continuousOn_const.integrableOn_compact hc) hm fun p hp => by
            have h6 (i : Fin 3) : F'.cylinder.selfDualCurvature B i p =
                F.selfDualCurvature A i (j p) := by
              rw [← QuaternionBundle.selfDualCurvature_comp (F' := F'.cylinder) hj (hs hp)
                (hA.1.isDiffAt _)]
              simp only [QuaternionBundle.selfDualCurvature,
                QuaternionBundle.curvature_congr (hBA p hp.1)]
            simp only [h6, h2 p hp.1]
            exact h p (hs hp)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at h5
    exact h5
  have h5 := (abs_le.1 (hC _ _ (hB.isConnectionPath_timeSlice.isConnection b)
    (hB.isConnectionPath_timeSlice.isConnection a))).1
  have h7 : 0 ≤ ∫ p in Icc a b ×ˢ univ, ∑ i : Fin 3, ‖F'.cylinder.curvature B 0 i.succ p‖ ^ 2
      ∂T'.cylinder.volume := integral_nonneg fun p => Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [h3, integral_add ((QuaternionBundle.continuous_chargeDensity
    hB).continuousOn.integrableOn_compact hc) (continuousOn_const.integrableOn_compact hc),
    setIntegral_const, smul_eq_mul]
  linarith

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [J.Boundaryless] [T2Space N] in
/-- The volume of a piece of a neck. -/
private theorem volume_image_piece [BoundarylessManifold J N] [SecondCountableTopology N]
    (hj : T'.cylinder.IsIdentification T j)
    (hO : j.source = O ×ˢ univ) {R : Set ℝ} (hR : R ⊆ O) :
    T.volume.real (j '' (R ×ˢ univ)) = volume.real R * T'.volume.real univ := by
  have h1 := hj.setIntegral_image (hO ▸ prod_mono_left hR : R ×ˢ univ ⊆ j.source) fun _ => (1 : ℝ)
  rw [setIntegral_const, setIntegral_const, smul_eq_mul, mul_one, smul_eq_mul, mul_one] at h1
  rw [h1, T'.volume_cylinder, measureReal_prod_prod]

end Piece

variable {η : Type*} [Fintype η] {N : η → Type*} [∀ k, TopologicalSpace (N k)]
  [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold J ∞ (N k)] [∀ k, T2Space (N k)]
  [∀ k, CompactSpace (N k)] [∀ k, MeasurableSpace (N k)] [∀ k, BorelSpace (N k)]
  {T' : ∀ k, MetricFrame J (N k) 3} {F' : ∀ k, QuaternionBundle (T' k)}
  {j : ∀ k, OpenPartialHomeomorph (ℝ × N k) M} {a b : η → ℝ}

/-- On the necks `j k`, pieces of cylinders which are disjoint, the perturbation `P` is given by the
slice terms `S k`. -/
structure Perturbation.HasNecks (P : Perturbation F) (j : ∀ k, OpenPartialHomeomorph (ℝ × N k) M)
    (a b : η → ℝ) (S : ∀ k, SliceTerm (F' k)) : Prop where
  isIdentification (k : η) :
    (F' k).toMetricBundle.cylinder.IsIdentification F.toMetricBundle (j k)
  lt (k : η) : a k < b k
  source_eq (k : η) : (j k).source = Ioo (a k) (b k) ×ˢ univ
  disjoint : Pairwise fun k l => Disjoint (j k).target (j l).target
  toFun_eq {A : M → FormSpace} (hA : F.IsConnection A) {k : η} {p : ℝ × N k}
    (hp : p ∈ (j k).source) (i : Fin 3) :
    P.toFun A (j k p) i.succ = (S k).toFun (timeSlice (A ∘ j k) p.1) p.2 i

omit [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The charge bounds the energy of connections which almost solve the equation with a multiple of
the perturbation. -/
theorem Perturbation.energyDensity_le {P : Perturbation F} {A : M → FormSpace} {s ε β : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : M} (hx : ‖(s • P).equation A x‖ ≤ ε) (hβ : ‖P.toFun A x‖ ≤ β) :
    F.energyDensity A x ≤ (β + ε) ^ 2 + 2 * F.chargeDensity A x := by
  have h1 : ‖selfDualForm (F.selfDualCurvature A) x‖ ≤ β + ε := by
    have h2 : selfDualForm (F.selfDualCurvature A) x =
        (s • P).equation A x - s • P.toFun A x := (add_sub_cancel_right _ _).symm
    rw [h2, add_comm β]
    refine (norm_sub_le _ _).trans (add_le_add hx ?_)
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hβ
  have h2 : ‖selfDualForm (F.selfDualCurvature A) x‖ ^ 2 =
      ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ, selfDualForm]
  rw [F.energyDensity_eq, ← h2]
  gcongr

namespace Perturbation.HasNecks

variable {P : Perturbation F} {S : ∀ k, SliceTerm (F' k)} (h : P.HasNecks j a b S) {σ : η → ℝ}
  (hσ : ∀ k X Y, (F' k).IsConnection X → (F' k).IsConnection Y →
    |(S k).function X - (S k).function Y| ≤ σ k) {β δ : ℝ}
  (hβ : ∀ A, F.IsConnection A → ∀ x ∉ ⋃ k, (j k).target, ‖P.toFun A x‖ ≤ β)
  (hδ : β ^ 2 / 2 * T.volume.real (⋃ k, (j k).target)ᶜ + 2 * ∑ k, σ k < δ)
include h hσ hβ hδ

/-- The charge off a set in a small neighbourhood `V` of pieces of the necks and of the rest of the
manifold. -/
private theorem exists_isOpen_neg_le_charge :
    ∃ ε > 0, ∀ c d : η → ℝ, (∀ k, a k < c k ∧ c k ≤ d k ∧ d k < b k) → ∃ V, IsOpen V ∧
      (⋃ k, (j k).target)ᶜ ⊆ V ∧ (∀ k y, ∀ t ∈ Icc (c k) (d k), j k (t, y) ∈ V) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ A, F.IsConnection A → (∀ x, ‖(s • P).equation A x‖ ≤ ε) →
        ∀ Z ⊆ V, MeasurableSet Z → (∀ k y, ∀ t ∈ Ioo (c k) (d k), j k (t, y) ∈ Z) →
          -δ ≤ ∫ x in Zᶜ, F.chargeDensity A x ∂T.volume := by
  have := J.secondCountableTopology
  have (k : η) := ChartedSpace.secondCountable_of_sigmaCompact H' (N k)
  have hjT (k : η) : (T' k).cylinder.IsIdentification T (j k) :=
    (h.isIdentification k).toIsIdentification
  set K := (⋃ k, (j k).target)ᶜ with hK
  set B := (P.bound : ℝ) with hB
  have hB0 : 0 ≤ B := P.bound.2
  have hPB {A : M → FormSpace} (hA : F.IsConnection A) (x : M) : ‖P.toFun A x‖ ≤ B := by
    have h1 := P.enorm_le x hA
    rwa [← ofReal_norm, ENNReal.ofReal_le_coe] at h1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (δ - (β ^ 2 / 2 * T.volume.real K + 2 * ∑ k, σ k)) / 3 :=
    ⟨_, rfl⟩
  have hγ0 : 0 < γ := by linarith
  have h0 (f : ℝ → ℝ) (a : ℝ) (hf : Continuous f) (ha : f 0 < a) : ∀ᶠ t in 𝓝[>] 0, f t ≤ a :=
    ((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_le_const ha
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ := (eventually_mem_nhdsWithin.and
    ((h0 (fun ε => ε) 1 continuous_id one_pos).and
      ((h0 (fun ε => ε ^ 2 / 2 * T.volume.real univ) γ (by fun_prop) (by simpa)).and
        (h0 (fun ε => (β + ε) ^ 2 / 2 * T.volume.real K) (β ^ 2 / 2 * T.volume.real K + γ)
          (by fun_prop) (by simpa))))).exists
  obtain ⟨r, hr, hr1⟩ := (eventually_mem_nhdsWithin.and
    (h0 (fun r => (B + 1) ^ 2 / 2 * ∑ k, 4 * r * (T' k).volume.real univ) γ (by fun_prop)
      (by simpa))).exists
  simp only [mem_Ioi] at hε hr
  refine ⟨ε, hε, fun c d hcd => ?_⟩
  set R : η → Set ℝ := fun k => Icc (a k + r) (c k - r) ∪ Icc (d k + r) (b k - r) with hR
  have hRO (k : η) : R k ⊆ Ioo (a k) (b k) := by
    rintro t (ht | ht)
    · exact ⟨by linarith [ht.1], by linarith [ht.2, hcd k]⟩
    · exact ⟨by linarith [ht.1, hcd k], by linarith [ht.2]⟩
  have hRs (k : η) : R k ×ˢ univ ⊆ (j k).source := h.source_eq k ▸ prod_mono_left (hRO k)
  have hRc (k : η) : IsCompact (j k '' (R k ×ˢ univ)) :=
    ((isCompact_Icc.union isCompact_Icc).prod isCompact_univ).image_of_continuousOn
      ((j k).continuousOn.mono (hRs k))
  have hRt (k : η) : j k '' (R k ×ˢ univ) ⊆ (j k).target :=
    image_subset_iff.2 fun p hp => (j k).map_source (hRs k hp)
  set G := ⋃ k, j k '' (R k ×ˢ univ) with hG
  have hGc : IsCompact G := isCompact_iUnion hRc
  refine ⟨Gᶜ, hGc.isClosed.isOpen_compl, compl_subset_compl.2 (iUnion_mono hRt),
    fun k y t ht hx => ?_, fun s hs A hA hAε Z hZG hZ hZc => ?_⟩
  · obtain ⟨l, p, hp, hpx⟩ := mem_iUnion.1 hx
    have h1 : (t, y) ∈ (j k).source := by
      rw [h.source_eq]
      exact ⟨⟨by linarith [hcd k, ht.1], by linarith [hcd k, ht.2]⟩, mem_univ y⟩
    obtain rfl : l = k := by
      by_contra hlk
      exact (h.disjoint hlk).le_bot ⟨hRt l (mem_image_of_mem _ hp), hpx ▸ (j k).map_source h1⟩
    obtain rfl := (j l).injOn (hRs l hp) h1 hpx
    rcases hp.1 with h2 | h2
    · linarith [h2.2, ht.1]
    · linarith [h2.1, ht.2]
  have hi : Integrable (F.chargeDensity A) T.volume :=
    (QuaternionBundle.continuous_chargeDensity hA).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hE (x : M) {β : ℝ} (hβ : ‖P.toFun A x‖ ≤ β) :
      -((β + ε) ^ 2 / 2) ≤ F.chargeDensity A x := by
    linarith [energyDensity_le hs (hAε x) hβ, F.energyDensity_nonneg A x]
  have hKm : MeasurableSet K := (isOpen_iUnion fun k => (j k).open_target).measurableSet.compl
  -- the long pieces
  have h1 : -(2 * ∑ k, σ k) - γ ≤ ∫ x in G, F.chargeDensity A x ∂T.volume := by
    have hi' : Integrable (fun x => F.chargeDensity A x + ε ^ 2 / 2) T.volume :=
      hi.add (integrable_const _)
    have h1 (k : η) : -(2 * σ k) ≤
        ∫ x in j k '' (R k ×ˢ univ), (F.chargeDensity A x + ε ^ 2 / 2) ∂T.volume := by
      have h2 {p : ℝ × N k} (hp : p ∈ (j k).source) :
          ∑ i : Fin 3, ‖F.selfDualCurvature A i (j k p) +
            (s • S k).toFun (timeSlice (A ∘ j k) p.1) p.2 i‖ ^ 2 ≤ ε ^ 2 := by
        refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hAε (j k p)) 2)
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ fun i => ‖(s • P).equation A (j k p) i‖ ^ 2]
        refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
        rw [SliceTerm.smul_toFun, Pi.smul_apply, PiLp.smul_apply, ← h.toFun_eq hA hp]
        rfl
      have h3 {a' b' : ℝ} (hab : Icc a' b' ⊆ Ioo (a k) (b k)) :=
        le_setIntegral_chargeDensity_piece hA (h.isIdentification k) (h.source_eq k) (s • S k)
          hab (fun p hp => h2 hp) (C := σ k) fun X Y hX hY => by
            rw [SliceTerm.smul_function, SliceTerm.smul_function, ← mul_sub, abs_mul,
              abs_of_nonneg hs.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (hσ k X Y hX hY)
      rw [hR, union_prod, image_union, setIntegral_union _ _ hi'.integrableOn hi'.integrableOn]
      · linarith [h3 (subset_union_left.trans (hRO k)), h3 (subset_union_right.trans (hRO k))]
      · refine disjoint_image_image fun p hp q hq hpq => ?_
        obtain rfl := (j k).injOn (hRs k ⟨.inl hp.1, hp.2⟩) (hRs k ⟨.inr hq.1, hq.2⟩) hpq
        linarith [hp.1.2, hq.1.1, hcd k]
      · exact ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
          ((j k).continuousOn.mono ((prod_mono_left subset_union_right).trans
            (hRs k)))).measurableSet
    have h2 := integral_iUnion_fintype (fun k => (hRc k).measurableSet)
      (fun k l hkl => (h.disjoint hkl).mono (hRt k) (hRt l)) fun k => hi'.integrableOn
    rw [← hG, integral_add hi.integrableOn (integrable_const _), setIntegral_const,
      smul_eq_mul] at h2
    have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => h1 k
    rw [← h2, Finset.sum_neg_distrib, ← Finset.mul_sum] at h3
    linarith [mul_le_mul_of_nonneg_right (measureReal_mono (μ := T.volume) (subset_univ G))
      (half_pos (pow_pos hε 2)).le]
  -- the rest of the manifold
  have h2 : -(β ^ 2 / 2 * T.volume.real K + γ) ≤
      ∫ x in Zᶜ \ G ∩ K, F.chargeDensity A x ∂T.volume := by
    refine le_trans ?_ (setIntegral_ge_of_const_le_real
      ((hZ.compl.diff hGc.measurableSet).inter hKm) (measure_ne_top _ _)
      (fun x hx => hE x (hβ A hA x hx.2)) hi.integrableOn)
    linarith [mul_le_mul_of_nonneg_left (measureReal_mono (μ := T.volume)
      (inter_subset_right (s := Zᶜ \ G) (t := K))) (by positivity : 0 ≤ (β + ε) ^ 2 / 2)]
  -- the short pieces
  have h3 : -γ ≤ ∫ x in (Zᶜ \ G) \ K, F.chargeDensity A x ∂T.volume := by
    refine le_trans ?_ (setIntegral_ge_of_const_le_real ((hZ.compl.diff hGc.measurableSet).diff hKm)
      (measure_ne_top _ _) (fun x hx => hE x (hPB hA x)) hi.integrableOn)
    let Q (k : η) : Set ℝ := (Icc (a k) (a k + r) ∪ Icc (c k - r) (c k) ∪ Icc (d k) (d k + r) ∪
      Icc (b k - r) (b k)) ∩ Ioo (a k) (b k)
    have h3 : (Zᶜ \ G) \ K ⊆ ⋃ k, j k '' (Q k ×ˢ univ) := by
      rintro x ⟨⟨hxZ, hxG⟩, hxK⟩
      obtain ⟨k, hk⟩ := mem_iUnion.1 (not_not.1 hxK)
      obtain ⟨⟨t, y⟩, hp, rfl⟩ := (j k).image_source_eq_target.ge hk
      have ht : t ∈ Ioo (a k) (b k) := (h.source_eq k ▸ hp : (t, y) ∈ Ioo (a k) (b k) ×ˢ univ).1
      refine mem_iUnion.2 ⟨k, (t, y), ⟨⟨?_, ht⟩, mem_univ y⟩, rfl⟩
      have h4 : t ∉ R k := fun h4 => hxG (mem_iUnion.2 ⟨k, (t, y), ⟨h4, mem_univ y⟩, rfl⟩)
      have h5 : t ∉ Ioo (c k) (d k) := fun h5 => hxZ (hZc k y t h5)
      simp only [hR, mem_union, mem_Icc, mem_Ioo, not_or, not_and_or, not_le, not_lt] at h4 h5 ht ⊢
      grind
    have h4 : T.volume.real ((Zᶜ \ G) \ K) ≤ ∑ k, 4 * r * (T' k).volume.real univ := by
      refine (measureReal_mono h3).trans ((measureReal_iUnion_fintype_le _).trans
        (Finset.sum_le_sum fun k _ => ?_))
      rw [volume_image_piece (hjT k) (h.source_eq k) inter_subset_right]
      have h5 (t : ℝ) : volume.real (Icc t (t + r)) = r := by simp [hr.le]
      have h6 (t : ℝ) : volume.real (Icc (t - r) t) = r := by simp [hr.le]
      gcongr
      refine (measureReal_mono inter_subset_left (((isCompact_Icc.union isCompact_Icc).union
        isCompact_Icc).union isCompact_Icc).measure_ne_top).trans
          ((measureReal_union_le _ _).trans ?_)
      linarith [measureReal_union_le (μ := volume) (Icc (a k) (a k + r) ∪ Icc (c k - r) (c k))
        (Icc (d k) (d k + r)), measureReal_union_le (μ := volume) (Icc (a k) (a k + r))
          (Icc (c k - r) (c k)), h5 (a k), h6 (c k), h5 (d k), h6 (b k)]
    have h5 : (B + ε) ^ 2 / 2 * T.volume.real ((Zᶜ \ G) \ K) ≤
        (B + 1) ^ 2 / 2 * ∑ k, 4 * r * (T' k).volume.real univ := by
      gcongr
    linarith
  have h4 := integral_inter_add_sdiff (s := Zᶜ) hGc.measurableSet hi.integrableOn
  rw [inter_eq_right.2 (subset_compl_comm.1 hZG),
    ← integral_inter_add_sdiff hKm (s := Zᶜ \ G) hi.integrableOn] at h4
  linarith


/-- **The charge off small sets** and off a piece of a neck, for connections which almost solve the
equation with a multiple of the perturbation.  It is bounded below by the perturbation off the necks
and the functions of the slice terms on them. -/
theorem exists_neg_le_charge :
    ∃ ε > 0, (∀ x, ∃ V ∈ 𝓝 x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ A, F.IsConnection A →
        (∀ x, ‖(s • P).equation A x‖ ≤ ε) → ∀ Z ⊆ V, MeasurableSet Z →
          -δ ≤ ∫ x in Zᶜ, F.chargeDensity A x ∂T.volume) ∧
      ∀ k c d, a k < c → c ≤ d → d < b k → ∀ s ∈ Icc (0 : ℝ) 1, ∀ A, F.IsConnection A →
        (∀ x, ‖(s • P).equation A x‖ ≤ ε) →
          -δ ≤ ∫ x in (j k '' (Ioo c d ×ˢ univ))ᶜ, F.chargeDensity A x ∂T.volume := by
  classical
  obtain ⟨ε, hε, hV⟩ := h.exists_isOpen_neg_le_charge hσ hβ hδ
  have h1 (k : η) : a k < (a k + b k) / 2 ∧ (a k + b k) / 2 ≤ (a k + b k) / 2 ∧
      (a k + b k) / 2 < b k := ⟨by linarith [h.lt k], le_rfl, by linarith [h.lt k]⟩
  have h2 {k : η} {c d : ℝ} (hc : a k < c) (hcd : c ≤ d) (hd : d < b k) (l : η) :
      a l < update (fun k => (a k + b k) / 2) k c l ∧
        update (fun k => (a k + b k) / 2) k c l ≤ update (fun k => (a k + b k) / 2) k d l ∧
        update (fun k => (a k + b k) / 2) k d l < b l := by
    rcases eq_or_ne l k with rfl | hl
    · simpa using ⟨hc, hcd, hd⟩
    · simpa [hl] using h1 l
  refine ⟨ε, hε, fun x => ?_, fun k c d hc hcd hd s hs A hA hAε => ?_⟩
  · by_cases hx : x ∈ ⋃ k, (j k).target
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      obtain ⟨⟨t, y⟩, hp, rfl⟩ := (j k).image_source_eq_target.ge hk
      have ht : t ∈ Ioo (a k) (b k) := (h.source_eq k ▸ hp : (t, y) ∈ Ioo (a k) (b k) ×ˢ univ).1
      obtain ⟨V, hVo, -, hV1, hV2⟩ := hV _ _ (h2 ht.1 le_rfl ht.2)
      exact ⟨V, hVo.mem_nhds (hV1 k y t (by simp)), fun s hs A hA hAε Z hZ hZm =>
        hV2 s hs A hA hAε Z hZ hZm fun k' y' t' ht' => absurd (ht'.1.trans ht'.2) (lt_irrefl _)⟩
    · obtain ⟨V, hVo, hV0, -, hV2⟩ := hV _ _ h1
      exact ⟨V, hVo.mem_nhds (hV0 hx), fun s hs A hA hAε Z hZ hZm =>
        hV2 s hs A hA hAε Z hZ hZm fun k' y' t' ht' => absurd (ht'.1.trans ht'.2) (lt_irrefl _)⟩
  · obtain ⟨V, -, -, hV1, hV2⟩ := hV _ _ (h2 hc hcd hd)
    refine hV2 s hs A hA hAε _ (image_subset_iff.2 fun p hp => hV1 k p.2 p.1 ?_) ?_
      fun l y t ht => ?_
    · simpa using Ioo_subset_Icc_self hp.1
    · exact ((j k).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_univ)
        (h.source_eq k ▸ prod_mono_left (Ioo_subset_Ioo hc.le hd.le))).measurableSet
    · rcases eq_or_ne l k with rfl | hl
      · exact ⟨(t, y), ⟨by simpa using ht, mem_univ y⟩, rfl⟩
      · simp [hl] at ht

end Perturbation.HasNecks

end FurtherProofs.InstantonKnot
