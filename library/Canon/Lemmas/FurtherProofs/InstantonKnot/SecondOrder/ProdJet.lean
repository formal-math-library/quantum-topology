/-
Pairs of sections of class `L²_1` and `L²_2`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.JetBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.SmoothJet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Embedding

/-!
# Pairs of sections

A parallel map which does not increase lengths carries sections of class `L²_1` and `L²_2` to such
sections, with the same bounds.  So a pair of sections is of class `L²_1` or `L²_2` if both parts
are.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsJet.exists_prod`,
  `FurtherProofs.InstantonKnot.MetricBundle.IsSecondJet.exists_prod`: pairs.
* `FurtherProofs.InstantonKnot.MetricBundle.IsEmbedded.of_prod`: the embedding in `L⁴` for the two
  parts of a sum.
-/

open scoped Manifold ContDiff ENNReal NNReal
open Set Manifold MeasureTheory WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'} {L : V →ₗ[ℝ] V'} {w : M → V} {w' : M → V'}

variable (V V') in
/-- The inclusion of the first part. -/
def prodLeft : V →ₗ[ℝ] WithLp 2 (V × V') :=
  (WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ LinearMap.id.prod 0

variable (V V') in
/-- The inclusion of the second part. -/
def prodRight : V' →ₗ[ℝ] WithLp 2 (V × V') :=
  (WithLp.linearEquiv 2 ℝ (V × V')).symm.toLinearMap ∘ₗ LinearMap.prod 0 LinearMap.id

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
private theorem isParallel_left : IsParallel F (F.prod F') (prodLeft V V') :=
  IsParallel.toLp_prod ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [FiniteDimensional ℝ V] in
private theorem isParallel_right : IsParallel F' (F.prod F') (prodRight V V') :=
  IsParallel.toLp_prod ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩ ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
theorem norm_prodLeft (p : V) : ‖prodLeft V V' p‖ = ‖p‖ := WithLp.norm_toLp_fst 2 V V' p

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
theorem norm_prodRight (p : V') : ‖prodRight V V' p‖ = ‖p‖ := WithLp.norm_toLp_snd 2 V V' p

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ V'] in
theorem prodLeft_add_prodRight (p : V) (q : V') :
    prodLeft V V' p + prodRight V V' q = toLp 2 (p, q) :=
  ofLp_injective 2 (Prod.ext (add_zero p) (zero_add q))

namespace MetricBundle

/-- Parallel maps which do not increase lengths do not increase the norm in `L²_1`. -/
private theorem norm_mapJets_le_norm (hL : IsParallel F F' L) (h : ∀ p, ‖L p‖ ≤ ‖p‖) (J : F.jets) :
    ‖mapJets hL J‖ ≤ ‖J‖ :=
  (norm_mapJets_le (c := 1) hL (fun p => (h p).trans_eq (one_mul _).symm) J).trans_eq (one_mul _)

/-- **Pairs of sections of class `L²_1`.** -/
theorem IsJet.exists_prod {J : F.jets} {J' : F'.jets} (hJ : F.IsJet J.1 w)
    (hJ' : F'.IsJet J'.1 w') : ∃ K : (F.prod F').jets,
      (F.prod F').IsJet K.1 (fun x => toLp 2 (w x, w' x)) ∧ ‖K‖ ≤ ‖J‖ + ‖J'‖ := by
  have h := (hJ.mapJet isParallel_left).add (hJ'.mapJet (isParallel_right (F := F)))
  simp only [prodLeft_add_prodRight] at h
  exact ⟨mapJets isParallel_left J + mapJets isParallel_right J', h, (norm_add_le _ _).trans
    (add_le_add (norm_mapJets_le_norm _ (fun p => (norm_prodLeft p).le) J)
      (norm_mapJets_le_norm _ (fun p => (norm_prodRight p).le) J'))⟩

/-- **The parts of a pair of class `L²_1`.** -/
theorem IsJet.exists_parts {J : (F.prod F').jets} {w : M → WithLp 2 (V × V')}
    (hJ : (F.prod F').IsJet J.1 w) :
    (∃ K : F.jets, F.IsJet K.1 (fun x => (w x).fst) ∧ ‖K‖ ≤ ‖J‖) ∧
      ∃ K : F'.jets, F'.IsJet K.1 (fun x => (w x).snd) ∧ ‖K‖ ≤ ‖J‖ :=
  ⟨⟨mapJets isParallel_fstL J, hJ.mapJet isParallel_fstL,
      norm_mapJets_le_norm _ (fun p => WithLp.norm_fst_le _ p) J⟩,
    ⟨mapJets isParallel_sndL J, hJ.mapJet isParallel_sndL,
      norm_mapJets_le_norm _ (fun p => WithLp.norm_snd_le _ p) J⟩⟩

/-- The norm in `L⁴` of a smooth section of class `L²_1`. -/
theorem IsEmbedded.eLpNorm_le {C : ℝ≥0} (hC : F.IsEmbedded C) {J : F.jets} (hJ : F.IsJet J.1 w) :
    eLpNorm w 4 T.volume ≤ ↑(C * ‖J‖₊) := by
  rw [← eLpNorm_congr_ae hJ.fst_ae_eq, ENNReal.coe_mul, ← enorm_eq_nnnorm]
  exact hC J

/-- The embedding in `L⁴` is one for subbundles. -/
private theorem IsEmbedded.of_isometry {C : ℝ≥0} (hC : F'.IsEmbedded C) (hL : IsParallel F F' L)
    (h : ∀ p, ‖L p‖ = ‖p‖) : F.IsEmbedded C := fun J => by
  have h1 : eLpNorm (F.jetValue J) 4 T.volume = eLpNorm (F'.jetValue (mapJets hL J)) 4 T.volume :=
    eLpNorm_congr_norm_ae (by
      filter_upwards [coeFn_jetValue_mapJets hL J] with x hx
      rw [hx, h])
  rw [h1]
  refine (hC _).trans (mul_le_mul_right ?_ _)
  rw [enorm_eq_nnnorm, enorm_eq_nnnorm]
  exact mod_cast norm_mapJets_le_norm hL (fun p => (h p).le) J

/-- **The parts of a sum** are embedded in `L⁴` if the sum is. -/
theorem IsEmbedded.of_prod {C : ℝ≥0} (hC : (F.prod F').IsEmbedded C) :
    F.IsEmbedded C ∧ F'.IsEmbedded C :=
  ⟨hC.of_isometry isParallel_left norm_prodLeft, hC.of_isometry isParallel_right norm_prodRight⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] {τ : M → ℝ}

/-- **Parallel maps on sections of class `L²_2`.** -/
theorem IsSecondJet.exists_map (hτ : IsSecondExhaustion T τ) (hL : IsParallel F F' L)
    (h : ∀ p, ‖L p‖ ≤ ‖p‖) {J : F.secondJets} (hJ : F.IsSecondJet J.1 w) :
    ∃ K : F'.secondJets, F'.IsSecondJet K.1 (fun x => L (w x)) ∧ ‖K‖ ≤ 2 * ‖J‖ := by
  have h1 : F'.gradient (fun x => L (w x)) = fun x => mapForm n L (F.gradient w x) :=
    funext fun x => PiLp.ext fun i => hL.deriv (hJ.fst.isSmooth.isDiffAt x) i
  have h2 := hJ.snd.mapJet hL.forms
  rw [← h1] at h2
  obtain ⟨K, hK, hKJ⟩ := exists_isSecondJet hτ (J := mapJets hL (F.toJet J))
    (K := mapJets hL.forms (F.gradientJet J)) (hJ.fst.mapJet hL) h2
  refine ⟨K, hK, hKJ.trans ?_⟩
  have h3 : ‖F.toJet J‖ ≤ ‖J‖ := WithLp.norm_fst_le _ J.1
  have h4 : ‖F.gradientJet J‖ ≤ ‖J‖ := WithLp.norm_snd_le _ J.1
  have h5 (a : PiLp 2 fun _ : Fin n => V) : ‖mapForm n L a‖ ≤ ‖a‖ :=
    (norm_mapForm_le_mul zero_le_one (fun p => (h p).trans_eq (one_mul _).symm) a).trans_eq
      (one_mul _)
  linarith [norm_mapJets_le_norm hL h (F.toJet J),
    norm_mapJets_le_norm hL.forms h5 (F.gradientJet J)]

/-- **The parts of a pair of class `L²_2`.** -/
theorem IsSecondJet.exists_parts (hτ : IsSecondExhaustion T τ) {J : (F.prod F').secondJets}
    {w : M → WithLp 2 (V × V')} (hJ : (F.prod F').IsSecondJet J.1 w) :
    (∃ K : F.secondJets, F.IsSecondJet K.1 (fun x => (w x).fst) ∧ ‖K‖ ≤ 2 * ‖J‖) ∧
      ∃ K : F'.secondJets, F'.IsSecondJet K.1 (fun x => (w x).snd) ∧ ‖K‖ ≤ 2 * ‖J‖ :=
  ⟨hJ.exists_map hτ isParallel_fstL fun p => WithLp.norm_fst_le _ p,
    hJ.exists_map hτ isParallel_sndL fun p => WithLp.norm_snd_le _ p⟩

/-- **Pairs of sections of class `L²_2`.** -/
theorem IsSecondJet.exists_prod (hτ : IsSecondExhaustion T τ) {J : F.secondJets}
    {J' : F'.secondJets} (hJ : F.IsSecondJet J.1 w) (hJ' : F'.IsSecondJet J'.1 w') :
    ∃ K : (F.prod F').secondJets, (F.prod F').IsSecondJet K.1 (fun x => toLp 2 (w x, w' x)) ∧
      ‖K‖ ≤ 2 * (‖J‖ + ‖J'‖) := by
  obtain ⟨K, hK, hKJ⟩ := hJ.exists_map hτ (isParallel_left (F' := F')) fun p => (norm_prodLeft p).le
  obtain ⟨K', hK', hKJ'⟩ :=
    hJ'.exists_map hτ (isParallel_right (F := F)) fun p => (norm_prodRight p).le
  have h := hK.add hK'
  simp only [prodLeft_add_prodRight] at h
  exact ⟨K + K', h, (norm_add_le _ _).trans ((add_le_add hKJ hKJ').trans_eq (mul_add _ _ _).symm)⟩

end MetricBundle

end FurtherProofs.InstantonKnot
