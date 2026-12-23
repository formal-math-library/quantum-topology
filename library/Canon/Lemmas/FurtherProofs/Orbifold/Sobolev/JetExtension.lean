/-
Bounded maps of smooth sections over orbifolds act on sections of class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.JetMap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Jets

/-!
# Maps of smooth sections on sections of class `L²_1` over orbifolds

A linear map from the smooth sections over an orbifold to those over another one which is bounded
for the norms of the sections of class `L²_1` acts on these sections.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_jetMap_of_forall`: bounded linear maps.
* `FurtherProofs.Orbifold.MetricBundle.exists_jetMap_along`: linear maps between the fibres.
-/

open scoped ENNReal NNReal
open Set MeasureTheory

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [MeasurableSpace X] [BorelSpace X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X']
  [MeasurableSpace X'] [BorelSpace X'] {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {W : Type*}
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V}
  {F' : MetricBundle T' W}

/-- Functions which are bounded by square integrable ones along a map. -/
private theorem eLpNorm_le_of_le {X X' A B D : Type*} [MeasurableSpace X] [MeasurableSpace X']
    [NormedAddCommGroup A] [NormedAddCommGroup B] [NormedAddCommGroup D] {μ : Measure X}
    {ν : Measure X'} {C : ℝ≥0} {j : X' → X} (hj : Measurable j) (hν : ν.map j ≤ (C : ℝ≥0∞) • μ)
    (hC : 1 ≤ C) {g : X' → D} (f : Lp A 2 μ) (f' : Lp B 2 μ)
    (h : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * (‖f (j x)‖ + ‖f' (j x)‖)) :
    eLpNorm g 2 ν ≤ ENNReal.ofReal (C ^ 2 * (‖f‖ + ‖f'‖)) := by
  set φ : X → ℝ := fun y => ‖f y‖ + ‖f' y‖
  have hφ : AEStronglyMeasurable φ μ :=
    (Lp.aestronglyMeasurable f).norm.add (Lp.aestronglyMeasurable f').norm
  have h1 : ∀ᵐ x ∂ν, ‖g x‖ ≤ C * ‖(φ ∘ j) x‖ := h.mono fun x hx => by
    rwa [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul h1 2).trans ?_
  rw [← eLpNorm_map_measure (hφ.mono_ac (Measure.absolutelyContinuous_of_le_smul hν))
    hj.aemeasurable]
  refine (mul_le_mul_right (PropertyP.eLpNorm_le_mul_of_le_smul hν hC one_le_two _) _).trans ?_
  have h2 : eLpNorm φ 2 μ ≤ ENNReal.ofReal (‖f‖ + ‖f'‖) := by
    refine (eLpNorm_add_le (Lp.aestronglyMeasurable f).norm (Lp.aestronglyMeasurable f').norm
      one_le_two).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm, ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
      Lp.norm_def, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f')]
  refine (mul_le_mul_right (mul_le_mul_right h2 _) _).trans_eq ?_
  rw [ENNReal.ofReal_coe_nnreal, ← mul_assoc, ENNReal.ofReal_mul (by positivity), pow_two,
    ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- **Bounded maps of smooth sections** act on the sections of class `L²_1`. -/
theorem exists_jetMap_of_forall [T2Space X] [I.Boundaryless] {S : (X → V) →ₗ[ℝ] X' → W} {C : ℝ}
    (hc : ∀ w, HasCompactSupport w → HasCompactSupport (S w))
    (hS : ∀ J w, F.IsJet J w → ∃ K, F'.IsJet K (S w) ∧ ‖K‖ ≤ C * ‖J‖) :
    ∃ Φ : F.jets →L[ℝ] F'.jets, (∀ J, ‖Φ J‖ ≤ C * ‖J‖) ∧
      ∀ (J : F.jets) w, F.IsJet J.1 w → F'.IsJet (Φ J).1 (S w) := by
  -- the smooth sections with compact support
  let P : Submodule ℝ (X → V) :=
    { carrier := {w | HasCompactSupport w ∧ F.IsSmooth w}
      add_mem' h h' := ⟨h.1.add h'.1, h.2.add h'.2⟩
      zero_mem' := ⟨HasCompactSupport.zero, isSmooth_zero⟩
      smul_mem' c _ h := ⟨h.1.smul_left (f := fun _ => c), h.2.const_smul c⟩ }
  choose e he using fun w : P => w.2.2.exists_isJet w.2.1
  choose f hf hfn using fun w : P => hS _ _ (he w)
  let e' : P →ₗ[ℝ] F.jets :=
    { toFun := e
      map_add' w v := Subtype.ext ((he (w + v)).eq ((he w).add (he v)))
      map_smul' c w := Subtype.ext ((he (c • w)).eq ((he w).smul c)) }
  let f' : P →ₗ[ℝ] F'.jets :=
    { toFun w := ⟨f w, mem_jets (hc _ w.2.1) (hf w)⟩
      map_add' w v := Subtype.ext ((hf (w + v)).eq ((map_add S w.1 v.1) ▸ (hf w).add (hf v)))
      map_smul' c w := Subtype.ext ((hf (c • w)).eq ((map_smul S c w.1) ▸ (hf w).smul c)) }
  have hd : DenseRange e' := fun J => jets_induction (P := fun J => J ∈ closure (range e'))
    isClosed_closure (fun J w hw hJ => subset_closure
      ⟨⟨w, hw, hJ.isSmooth⟩, Subtype.ext ((he _).eq hJ)⟩) J
  have hn (w : P) : ‖f' w‖ ≤ C * ‖e' w‖ := hfn w
  set Φ := f'.extendOfNorm e'
  have hΦ (w : P) : Φ (e w) = f' w := LinearMap.extendOfNorm_eq hd ⟨_, hn⟩ w
  have hΦn (J : F.jets) : ‖Φ J‖ ≤ C * ‖J‖ := LinearMap.norm_extendOfNorm_apply_le hd _ hn J
  refine ⟨Φ, hΦn, fun J w hJ => ?_⟩
  obtain ⟨K, hK, -⟩ := hS _ _ hJ
  suffices h : K = (Φ J).1 from h ▸ hK
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨v, hv⟩ := hd.exists_dist_lt J (ε := ε / (2 * |C| + 1)) (by positivity)
  have h1 : ‖K - f v‖ ≤ C * ‖J - e v‖ := by
    obtain ⟨L, hL, hLn⟩ := hS _ _ (hJ.sub (he v))
    have h2 : F'.IsJet (K - f v) (S fun x => w x - v.1 x) :=
      (map_sub S w v.1).symm ▸ hK.sub (hf v)
    exact h2.eq hL ▸ hLn
  have h2 : ‖f v - (Φ J).1‖ ≤ C * ‖J - e v‖ := by
    have h3 := hΦn (J - e v)
    rw [map_sub, hΦ, ← norm_neg, neg_sub] at h3
    exact h3
  have h3 : ‖J - e v‖ * (2 * |C| + 1) < ε := by
    rwa [dist_eq_norm, lt_div_iff₀ (by positivity)] at hv
  have h4 := norm_sub_le_norm_sub_add_norm_sub K (f v) (Φ J).1
  nlinarith [norm_nonneg (J - e v), le_abs_self C]

/-- **Linear maps between the fibres** along a map of orbifolds act on the sections of class `L²_1`
if they bound smooth sections and their covariant derivatives. -/
theorem exists_jetMap_along [T2Space X] [I.Boundaryless] {j : X' → X} (hj : Continuous j)
    (hjc : ∀ s, IsCompact s → IsCompact (j ⁻¹' s)) {Y : X' → V →L[ℝ] W} {C : ℝ≥0}
    (hν : T'.volume.map j ≤ (C : ℝ≥0∞) • T.volume) (hC : 1 ≤ C)
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u (j x)))
    (h0 : ∀ᵐ x ∂T'.volume, ‖Y x‖ ≤ C)
    (h1 : ∀ u, F.IsSmooth u → ∀ᵐ x ∂T'.volume, ‖F'.gradient (fun z => Y z (u (j z))) x‖ ≤
      C * (‖F.gradient u (j x)‖ + ‖u (j x)‖)) :
    ∃ Φ : F.jets →L[ℝ] F'.jets, (∀ J, ‖Φ J‖ ≤ 4 * C ^ 2 * ‖J‖) ∧
      ∀ (J : F.jets) w, F.IsJet J.1 w → F'.IsJet (Φ J).1 fun x => Y x (w (j x)) := by
  let S : (X → V) →ₗ[ℝ] X' → W :=
    { toFun w x := Y x (w (j x))
      map_add' w v := funext fun x => map_add (Y x) _ _
      map_smul' c w := funext fun x => map_smul (Y x) c _ }
  refine exists_jetMap_of_forall (S := S) (fun w hw => HasCompactSupport.intro' (hjc _ hw)
    ((isClosed_tsupport w).preimage hj) fun x hx => ?_) fun J w hJ => ?_
  · exact (congrArg (Y x) (image_eq_zero_of_notMem_tsupport hx)).trans (map_zero _)
  have hq : Measure.QuasiMeasurePreserving j T'.volume T.volume :=
    ⟨hj.measurable, Measure.absolutelyContinuous_of_le_smul hν⟩
  have hw := hY w hJ.isSmooth
  have h2 : eLpNorm (S w) 2 T'.volume ≤ ENNReal.ofReal (C ^ 2 * (‖J.fst‖ + ‖J.snd‖)) := by
    refine eLpNorm_le_of_le hj.measurable hν hC J.fst J.snd ?_
    filter_upwards [hq.ae hJ.fst_ae_eq, h0] with x hx hx'
    rw [hx]
    exact ((Y x).le_of_opNorm_le hx' _).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) C.coe_nonneg)
  have h3 : eLpNorm (F'.gradient (S w)) 2 T'.volume ≤
      ENNReal.ofReal (C ^ 2 * (‖J.fst‖ + ‖J.snd‖)) := by
    refine eLpNorm_le_of_le hj.measurable hν hC J.fst J.snd ?_
    filter_upwards [hq.ae hJ.fst_ae_eq, hq.ae hJ.snd_ae_eq, h1 w hJ.isSmooth] with x h4 h5 h6
    rw [h4, h5, add_comm]
    exact h6
  have h4 : MemLp (S w) 2 T'.volume :=
    ⟨hw.stronglyMeasurable.aestronglyMeasurable, h2.trans_lt ENNReal.ofReal_lt_top⟩
  have h5 : MemLp (F'.gradient (S w)) 2 T'.volume :=
    ⟨hw.stronglyMeasurable_gradient.aestronglyMeasurable, h3.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨WithLp.toLp 2 (h4.toLp _, h5.toLp _), ⟨hw, h4.coeFn_toLp, h5.coeFn_toLp⟩, ?_⟩
  have h6 : C ^ 2 * (‖J.fst‖ + ‖J.snd‖) ≤ 2 * C ^ 2 * ‖J‖ := by
    nlinarith [WithLp.norm_fst_le (x := J), WithLp.norm_snd_le (x := J), sq_nonneg (C : ℝ)]
  have h7 : ‖h4.toLp (S w)‖ ≤ 2 * C ^ 2 * ‖J‖ := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans h6
  have h8 : ‖h5.toLp (F'.gradient (S w))‖ ≤ 2 * C ^ 2 * ‖J‖ := by
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_le_of_le_ofReal (by positivity) h3).trans h6
  refine (WithLp.prod_norm_eq_of_L2 _).trans_le (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
  exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) h7 2)
    (pow_le_pow_left₀ (norm_nonneg _) h8 2)).trans (by nlinarith [sq_nonneg (C ^ 2 * ‖J‖)])

end FurtherProofs.Orbifold.MetricBundle
