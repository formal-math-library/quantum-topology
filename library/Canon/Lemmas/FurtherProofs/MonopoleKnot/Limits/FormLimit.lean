/-
Local limits of monopoles where at most forms perturb the equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.LocalLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.FamilyLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.LocalCoulomb
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Sections
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.SpinorNear
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.System

/-!
# Local limits for metrics and forms which converge

The metrics of a smooth family converge, and the Seiberg-Witten equations are perturbed by forms
which converge too.  Then monopoles of bounded energy converge near each point, after gauge
transformations and for a subsequence.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.hasLocalLimit_of_isSupCauchy`: local limits for a
  sequence of forms.
* `FurtherProofs.MonopoleKnot.SpincBundle.hasLocalLimit_of_form`: local limits for forms of a
  smooth family.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Stretch

open WithLp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless] {T : MetricFrame I M 4} {S : SpincBundle T}
  {ι : Type*} {l : Filter ι} {u : ι → M → PairSpace} {v : M → PairSpace} {x : M}

/-- Convergence with all derivatives in the frames of another metric. -/
theorem tendstoSmoothlyAt_stretchPair (G : T.Stretch)
    (h : S.pairs.TendstoSmoothlyAt l u v x) : (S.stretch G).pairs.TendstoSmoothlyAt l
      (fun i => stretchPair G (u i)) (stretchPair G v) x := by
  set k := T.index x
  have h1 : SmoothConvergence.TendstoNearM I l (fun _ y i j => G.turned k y i j)
      (fun y i j => G.turned k y i j) x :=
    SmoothConvergence.tendstoNearM_const (T.isOpen_source k) (T.mem_source_index x)
      (contMDiffOn_pi_space.2 fun i => contMDiffOn_pi_space.2 fun j => G.contMDiffOn_turned k i j)
  have h2 : ContDiff ℝ ∞ fun p : (Fin 4 → Fin 4 → ℝ) × PairSpace =>
      (toLp 2 (toLp 2 fun i => ∑ j, p.1 i j * p.2.fst j, p.2.snd) : PairSpace) := by
    have h3 : ContDiff ℝ ∞ (prodContinuousLinearEquiv 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).symm :=
      ContinuousLinearEquiv.contDiff _
    refine h3.comp (ContDiff.prodMk
      (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => ContDiff.sum fun j _ => ?_)) ?_)
    · exact ((contDiff_apply_apply ℝ ℝ i j).comp contDiff_fst).mul
        (((PiLp.proj 2 (fun _ : Fin 4 => ℝ) j : _ →L[ℝ] ℝ) ∘L
          WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_snd)
    · exact (WithLp.sndL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contDiff.comp contDiff_snd
  have h3 (w : M → PairSpace) (y : M) : (S.stretch G).pairs.read k (stretchPair G w) y =
      toLp 2 (toLp 2 fun i => ∑ j, G.turned k y i j * (S.pairs.read k w y).fst j,
        (S.pairs.read k w y).snd) :=
    ofLp_injective 2 (Prod.ext (PiLp.ext fun i =>
      (MetricBundle.trivial T ℝ).read_components G k (fun y => (w y).fst) y i) rfl)
  exact (h1.comp₂ h (Φ := fun A p => toLp 2 (toLp 2 fun i => ∑ j, A i j * p.fst j, p.snd))
    h2).congr univ_mem (Eventually.of_forall fun i y _ => h3 _ y) fun y _ => h3 _ y

/-- **Convergence with all derivatives does not depend on the metric.** -/
private theorem tendstoSmoothlyAt_of_stretch (G : T.Stretch)
    (h : (S.stretch G).pairs.TendstoSmoothlyAt l (fun i => stretchPair G (u i)) v x) :
    S.pairs.TendstoSmoothlyAt l u (stretchPair G.inv v) x := by
  have h1 (w : M → PairSpace) : stretchPair G.inv (stretchPair G w) = w := funext fun y =>
    ofLp_injective 2 (Prod.ext (congrFun (G.components_inv fun y => (w y).fst) y) rfl)
  have h2 := tendstoSmoothlyAt_stretchPair G.inv h
  simp only [h1] at h2
  have h3 (w : M → PairSpace) (y : M) : S.pairs.read (T.index x) w y =
      ((S.stretch G).stretch G.inv).pairs.read (T.index x) w y :=
    (((S.stretch G).pairs_turn_stretch G.inv (T.index x) y (w y)).trans
      (S.pairs_turn_stretch G (T.index x) y (w y))).symm
  exact SmoothConvergence.TendstoNearM.congr h2 univ_mem
    (Eventually.of_forall fun i y _ => h3 (u i) y) fun y _ => h3 _ y

end Stretch

namespace SpincBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {S : SpincBundle T}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- Limits of a subsequence are limits of the sequence. -/
theorem HasLocalLimit.of_comp {u : ℕ → M → PairSpace} {σ : ℕ → ℕ} (hσ : StrictMono σ) {x : M}
    (h : S.HasLocalLimit (fun n => u (σ n)) x) : S.HasLocalLimit u x := by
  obtain ⟨s, ψ, g, v, hs, hx, hψ, h⟩ := h
  exact ⟨s, fun n => σ (ψ n), g, v, hs, hx, hσ.comp hψ, h⟩

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- Smooth pairs in the frame of a gauge for another metric. -/
private theorem contMDiff_read_stretchPair (G : T.Stretch) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) (k : T.Index) : ContMDiff I 𝓘(ℝ, PairSpace) ∞
      fun y : T.piece k => S.pairs.read k (stretchPair G v) y := by
  have h : ContMDiffOn I 𝓘(ℝ, PairSpace) ∞ (S.pairs.read k (stretchPair G v)) (T.source k) :=
    (S.isSmooth_stretchPair G hv k).congr fun y _ => (S.pairs_turn_stretch G k y _).symm
  exact h.comp_contMDiff contMDiff_subtype_val fun y => y.2

/-- Pairs with a bounded spinor are bounded in square mean by the form. -/
private theorem eLpNorm_pair_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {w : X → PairSpace}
    (hw : AEStronglyMeasurable w μ) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖(w x).snd‖ ≤ C) :
    eLpNorm w 2 μ ≤ ∑ i, eLpNorm (fun x => (w x).fst i) 2 μ + eLpNorm (fun _ => C) 2 μ := by
  have h1 (p : PairSpace) : ‖p‖ ≤ ∑ i, |p.fst i| + ‖p.snd‖ := by
    have h2 : ∑ i, p.fst i ^ 2 ≤ (∑ i, |p.fst i|) ^ 2 := by
      simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun i => |p.fst i|) fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ i, |p.fst i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    refine le_of_sq_le_sq ?_ (add_nonneg h3 (norm_nonneg _))
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, add_sq]
    linarith [mul_nonneg h3 (norm_nonneg p.snd)]
  have h2 (i : Fin 4) : AEStronglyMeasurable (fun x => (w x).fst i) μ :=
    ((PiLp.proj 2 (fun _ : Fin 4 => ℝ) i : _ →L[ℝ] ℝ) ∘L
      WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).continuous.comp_aestronglyMeasurable hw
  have h3 := eLpNorm_add_le (f := ∑ i, fun x => |(w x).fst i|) (g := fun _ => C)
    (Finset.aestronglyMeasurable_sum _ fun i _ => (h2 i).norm) aestronglyMeasurable_const one_le_two
  refine (eLpNorm_mono_ae_real (hC.mono fun x hx => ?_)).trans (h3.trans (add_le_add ?_ le_rfl))
  · rw [Pi.add_apply, Finset.sum_apply]
    exact (h1 _).trans (add_le_add le_rfl hx)
  · exact (eLpNorm_sum_le (fun i _ => (h2 i).norm) one_le_two).trans_eq
      (Finset.sum_congr rfl fun i _ => eLpNorm_norm _)

/-- The spinor of a pair. -/
private def spinorPart : PairSpace →L[ℝ] PairSpace := LinearMap.toContinuousLinearMap
  { toFun p := WithLp.toLp 2 (0, p.snd)
    map_add' _ _ := WithLp.ofLp_injective 2 (Prod.ext (add_zero _).symm rfl)
    map_smul' _ _ := WithLp.ofLp_injective 2 (Prod.ext (smul_zero _).symm rfl) }

/-- **Local limits for forms which are a Cauchy sequence**: near a point monopoles of bounded
energy, for metrics of a smooth family which converge and forms whose derivatives along a frame are
Cauchy sequences, have a limit after gauge transformations. -/
theorem hasLocalLimit_of_isSupCauchy {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    {l : ℕ → Λ} {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n)) {K : Set M} (hK : IsCompact K) {x : M} (hx : K ∈ 𝓝 x)
    {r : ℕ → M → PairSpace} (hr : ∀ n, S.targets.IsSmooth (r n)) {Q : Set M} (hQ : Q ∈ 𝓝 x)
    (hrQ : ∀ j, ∀ L : Set (T.piece (T.index x)), IsCompact L → Subtype.val '' L ⊆ Q →
      IsSupCauchy ((T.stretch (G l₀)).gaugeFrame (T.index x)) L j
        fun n (y : T.piece (T.index x)) => S.targets.read (T.index x) (r n) y)
    (hr' : ∀ n y, (r n y).fst 0 = 0 ∧ (r n y).snd = 0)
    (heq : ∀ᶠ n in atTop, ∀ y ∈ K, S.theory.equation (G (l n)) (v n) y + r n y = 0) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ y in K,
      (S.energyDensity (fun y => (v n y).fst) y + ‖(v n y).snd‖ ^ 4) ∂T.volume ≤ B) :
    S.HasLocalLimit v x := by
  set k := T.index x
  have hk : x ∈ T.source k := T.mem_source_index x
  have he := (T.stretch (G l₀)).isLocalFrameOn_gaugeFrame k
  have := Manifold.locallyCompact_of_finiteDimensional I (M := T.piece k)
  have hrk (n : ℕ) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ fun y : T.piece k => S.targets.read k (r n) y :=
    (hr n k).comp_contMDiff contMDiff_subtype_val fun y => y.2
  -- the forms are bounded
  obtain ⟨W₁, hW₁, C₀, hC₀⟩ : ∃ W₁ ∈ 𝓝 x, ∃ C₀, ∀ n, ∀ y ∈ W₁, ‖(r n y).fst‖ ≤ C₀ := by
    obtain ⟨L, hL, hLQ, hLc⟩ := local_compact_nhds
      (continuous_subtype_val.continuousAt.preimage_mem_nhds hQ : _ ∈ 𝓝 (⟨x, hk⟩ : T.piece k))
    obtain ⟨C₀, hC₀⟩ := (hrQ 0 L hLc (image_subset_iff.2 hLQ)).exists_le he hrk hLc
    refine ⟨_, (T.isOpen_source k).isOpenMap_subtype_val.image_mem_nhds hL, C₀, fun n => ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖S.targets.read k (r n) y‖₊ ≤ C₀ := enorm_le_coe.1 ((enorm_le_supSize (k := 0)
      (e := (T.stretch (G l₀)).gaugeFrame k) (f := fun y : T.piece k => S.targets.read k (r n) y)
        hy).trans (hC₀ n))
    rw [MetricBundle.read, LinearIsometryEquiv.nnnorm_map] at h1
    exact (WithLp.norm_fst_le _ _).trans (NNReal.coe_le_coe.2 h1)
  -- the spinors are bounded
  obtain ⟨C, hC⟩ := S.exists_norm_spinor_le_near hG l₀ (inter_mem hx hW₁) C₀
  rw [nhds_prod_eq] at hC
  obtain ⟨p₂, hL₂, q₂, hW₂, hpq₂⟩ := eventually_prod_iff.1 hC
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((heq.and hB).and (hl.eventually hL₂))
  refine HasLocalLimit.of_comp (σ := (· + m)) (fun i j hij => Nat.add_lt_add_right hij m) ?_
  have hspin (n : ℕ) (y : M) (hy : q₂ y) : ‖(v (n + m) y).snd‖ ≤ C := by
    obtain ⟨⟨h1, -⟩, h3⟩ := hm (n + m) le_add_self
    refine hpq₂ h3 hy (v (n + m)) (hv _) fun z hz => ?_
    have h4 := eq_neg_of_add_eq_zero_left (h1 z hz.1)
    rw [h4]
    exact ⟨(neg_eq_zero (a := (r (n + m) z).snd)).2 (hr' _ z).2,
      (norm_neg (r (n + m) z).fst).trans_le (hC₀ _ z hz.2)⟩
  -- the Coulomb gauge
  obtain ⟨U, hU, hxU, D, hD⟩ := S.exists_coulomb_gauge (G l₀) hK hx B
  have hE (n : ℕ) : ∫ y in K, S.energyDensity (fun y => (v (n + m) y).fst) y ∂T.volume ≤ B := by
    obtain ⟨c1, c2⟩ := MetricBundle.isSmooth_prod.1 (hv (n + m))
    have h1 := continuous_energyDensity (S := S) c1
    refine (setIntegral_mono (h1.continuousOn.integrableOn_compact hK)
      ((h1.add (c2.continuous_norm.pow 4)).continuousOn.integrableOn_compact hK) fun y => ?_).trans
        (hm (n + m) le_add_self).1.2
    exact le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) 4)
  choose g hg hg1 hfix hgD using fun n => hD (v (n + m)) (hv _) (hE n)
  have hgv (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (v (n + m))) :=
    isSmooth_gauge (hv _) (hg n) (hg1 n)
  let w (n : ℕ) (y : T.piece k) : PairSpace :=
    S.pairs.read k (stretchPair (G l₀) (gauge T (g n) (v (n + m)))) y
  have hw (n : ℕ) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ (w n) :=
    contMDiff_read_stretchPair (G l₀) (hgv n) k
  obtain ⟨A, Z, q, s, hA, hZ, hq, hs, hA0, hq0, hsys⟩ := S.exists_system hG l₀ k
  set O : Set (T.piece k) := U ∩ Subtype.val ⁻¹' (interior K ∩ interior (Q ∩ {y | q₂ y}))
  have hO : IsOpen O :=
    hU.inter ((isOpen_interior.inter isOpen_interior).preimage continuous_subtype_val)
  have hxO : (⟨x, hk⟩ : T.piece k) ∈ O := ⟨hxU, mem_interior_iff_mem_nhds.2 hx,
    mem_interior_iff_mem_nhds.2 (inter_mem hQ hW₂)⟩
  -- the right sides
  have hs' (l : Λ) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ (s l) :=
    hs.comp (contMDiff_const.prodMk contMDiff_id)
  let R (n : ℕ) (y : T.piece k) : PairSpace := -(S.targets.read k (r (n + m)) y + s (l (n + m)) y)
  have hR (n : ℕ) : ContMDiff I 𝓘(ℝ, PairSpace) ∞ (R n) := ((hrk _).add (hs' _)).neg
  have hR' (j : ℕ) (L : Set (T.piece k)) (hLO : L ⊆ O) (hL : IsCompact L) :
      IsSupCauchy ((T.stretch (G l₀)).gaugeFrame k) L j R := by
    have h1 : IsSupCauchy ((T.stretch (G l₀)).gaugeFrame k) L j
        fun n (y : T.piece k) => S.targets.read k (r (n + m)) y :=
      (hrQ j L hL (image_subset_iff.2 fun y hy => (interior_subset (hLO hy).2.2).1)).comp
        (tendsto_add_atTop_nat m)
    have h2 := (isSupClose_of_contMDiff he hs (hl.comp (tendsto_add_atTop_nat m)) hL j).isSupCauchy
      he (fun n => hs' _) (hs' _)
    exact IsSupCauchy.neg he (fun n => (hrk (n + m)).add (hs' _))
      (IsSupCauchy.add he (fun n => hrk (n + m)) (fun n => hs' _) h1 h2)
  let b (n : ℕ) (y : T.piece k) : PairSpace :=
    S.targets.read k (fun y => S.theory.equation (G (l (n + m))) (gauge T (g n) (v (n + m))) y +
      S.theory.fixing (G l₀) 0 (gauge T (g n) (v (n + m))) y) y - s (l (n + m)) y
  have hb (n : ℕ) (y : T.piece k) : b n y =
      ∑ i, A (l (n + m)) i y (frameDeriv ((T.stretch (G l₀)).gaugeFrame k) i (w n) y) +
        Z (l (n + m)) y (w n y) + q (l (n + m)) y (w n y) (w n y) :=
    (eq_sub_of_add_eq (hsys (l (n + m)) _ (hgv n) y)).symm
  have hbR (n : ℕ) : EqOn (b n) (R n) O := fun y hy => by
    refine (congrArg (· - s (l (n + m)) y) ((congrArg (S.targets.turn k y) ?_).trans
      (map_neg _ (r (n + m) y)))).trans (neg_add' _ _).symm
    have h1 := eq_neg_of_add_eq_zero_left ((hm (n + m) le_add_self).1.1 y (interior_subset hy.2.1))
    have h2 : turnPair (g n y) (-r (n + m) y) = -r (n + m) y :=
      WithLp.ofLp_injective 2 (Prod.ext rfl (by
        have h3 : (-r (n + m) y).snd = 0 := neg_eq_zero.2 (hr' _ _).2
        exact (congrArg (phase (g n y)) h3).trans ((map_zero _).trans h3.symm)))
    exact (congrArg₂ (· + ·) ((theory_equation_gauge _ (hg n) (hg1 n) (hv _) _).trans
      ((congrArg _ h1).trans h2)) (hfix n y hy.1)).trans (add_zero _)
  -- the sizes
  have hwC (n : ℕ) (y : T.piece k) (hy : y ∈ O) : ‖(w n y).snd‖ ≤ C :=
    (((S.plus.turn k y).norm_map _).trans ((norm_phase _ _).trans (by rw [hg1, mul_one]))).trans_le
      (hspin n y (interior_subset hy.2.2).2)
  have hsc := (T.stretch (G l₀)).sigmaCompactSpace_piece k
  obtain ⟨K₁, hK₁, hxK₁, hK₁O⟩ := exists_compact_subset hO hxO
  have hE4 : Module.finrank ℝ E = 4 := (Module.finrank_eq_card_basis
    ((T.isLocalFrameOn_gauge k).toBasisAt hk)).trans (Fintype.card_fin 4)
  obtain ⟨φ, hφ, hlim⟩ := exists_subseq_of_isSupCauchy hE4 he isDiracSymbol_pairSymbol hO hA hZ hq
    hR hR' (hl.comp (tendsto_add_atTop_nat m)) hA0 (P := spinorPart)
    (fun _ => rfl) (fun l y p p' hp hp' => hq0 l y p p' (congrArg WithLp.snd hp)
      (congrArg WithLp.snd hp')) hw (fun n y hy => (hb n y).symm.trans (hbR n hy))
    (C := C.toNNReal) (fun n y hy => by
      have h1 : ‖spinorPart (w n y)‖ = ‖(w n y).snd‖ := WithLp.norm_toLp_snd ..
      rw [← NNReal.coe_le_coe, coe_nnnorm, h1]
      exact (hwC n y hy).trans (Real.le_coe_toNNReal C))
    (fun L hLO hL => by
      have h1 := sobolevSize_lt_top (k := 0) he hL (contMDiff_const (c := C))
      refine ⟨D + _, fun n => (eLpNorm_pair_le (hw n).continuous.aestronglyMeasurable
        ((ae_restrict_mem hL.measurableSet).mono fun y hy => hwC n y (hLO hy))).trans
          ((add_le_add ((Finset.sum_le_sum fun i _ => eLpNorm_mono_measure _
            (Measure.restrict_mono (hLO.trans inter_subset_left) le_rfl)).trans (hgD n))
              (ENNReal.coe_toNNReal h1.ne).ge).trans_eq (ENNReal.coe_add _ _).symm)⟩) hK₁ hK₁O
  -- the limit
  obtain ⟨v₀, hv₀⟩ := exists_tendstoSmoothlyAt (S.stretch (G l₀)).pairs k isOpen_interior
    (fun n => hw (φ n)) fun j L hL _ => tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hlim j) (fun _ => zero_le) fun _ =>
        sobolevSize_mono (hL.trans interior_subset)
  have hv₁ : ∀ y ∈ Subtype.val '' interior K₁, S.pairs.TendstoSmoothlyAt atTop
      (fun n => gauge T (g (φ n)) (v (φ n + m))) (stretchPair (G l₀).inv v₀) y := by
    rintro _ ⟨y, hy, rfl⟩
    refine tendstoSmoothlyAt_of_stretch (G l₀) ((hv₀ y hy).congr
      ((T.isOpen_source k).mem_nhds y.2) (Eventually.of_forall fun n z hz => ?_) fun _ _ => rfl)
    refine (((S.stretch (G l₀)).pairs.ofPiece_apply (w (φ n)) ⟨z, hz⟩).trans ?_).symm
    exact (congrArg ((S.stretch (G l₀)).pairs.turn k z).symm
      (S.pairs_turn_stretch (G l₀) k z _).symm).trans (LinearIsometryEquiv.symm_apply_apply _ _)
  have hopen : IsOpen (Subtype.val '' interior K₁ : Set M) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ isOpen_interior
  exact ⟨_, φ, fun n => g (φ n), _, hopen, mem_image_of_mem _ hxK₁, hφ,
    fun n => ⟨(hg _).contMDiffOn, fun y _ => hg1 _ y⟩, fun y hy => (hv₁ y hy).isSmoothAt,
    (MetricBundle.convergesSmoothly_iff hopen (fun n y _ => (hgv (φ n)).isSmoothAt y)
      fun y hy => (hv₁ y hy).isSmoothAt).2 hv₁⟩

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- Forms of a smooth family are a Cauchy sequence if the parameters converge. -/
private theorem isSupCauchy_family {r : Λ → M → PairSpace} {k : T.Index}
    (hr : ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (r z.1) z.2) (univ ×ˢ T.source k))
    {e : Fin 4 → (x : T.piece k) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {l : ℕ → Λ}
    {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {L : Set (T.piece k)} (hL : IsCompact L) (j : ℕ) :
    IsSupCauchy e L j fun n (y : T.piece k) => S.targets.read k (r (l n)) y := by
  have h1 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      fun z : Λ × T.piece k => S.targets.read k (r z.1) z.2 :=
    hr.comp_contMDiff (f := fun z : Λ × T.piece k => (z.1, (z.2 : M)))
      (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)) fun z => ⟨mem_univ _, z.2.2⟩
  exact isSupCauchy_of_contMDiff he h1 hl hL j

/-- **Local limits where at most forms perturb the equations**: near a point monopoles of bounded
energy, for metrics and forms which converge, have a limit after gauge transformations. -/
theorem hasLocalLimit_of_form {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {l : ℕ → Λ}
    {l₀ : Λ} (hl : Tendsto l atTop (𝓝 l₀)) {r : Λ → M → PairSpace}
    (hr : ∀ k : T.Index, ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (r z.1) z.2) (univ ×ˢ T.source k))
    (hr' : ∀ l x, (r l x).fst 0 = 0 ∧ (r l x).snd = 0) {v : ℕ → M → PairSpace}
    (hv : ∀ n, S.pairs.IsSmooth (v n)) {K : Set M} (hK : IsCompact K) {x : M} (hx : K ∈ 𝓝 x)
    (heq : ∀ᶠ n in atTop, ∀ y ∈ K, S.theory.equation (G (l n)) (v n) y + r (l n) y = 0) {B : ℝ}
    (hB : ∀ᶠ n in atTop, ∫ y in K,
      (S.energyDensity (fun y => (v n y).fst) y + ‖(v n y).snd‖ ^ 4) ∂T.volume ≤ B) :
    S.HasLocalLimit v x := by
  have he := (T.stretch (G l₀)).isLocalFrameOn_gaugeFrame (T.index x)
  have h1 (n : ℕ) : S.targets.IsSmooth (r (l n)) := fun k =>
    ContMDiffOn.comp (f := fun y : M => (l n, y)) (hr k) (contMDiffOn_const.prodMk contMDiffOn_id)
      fun y hy => ⟨mem_univ _, hy⟩
  exact hasLocalLimit_of_isSupCauchy hG hl hv hK hx h1 univ_mem
    (fun j L hL _ => isSupCauchy_family (r := r) (k := T.index x) (hr _) he hl hL j)
    (fun n => hr' (l n)) heq hB

end SpincBundle

end FurtherProofs.MonopoleKnot
