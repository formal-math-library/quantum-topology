/-
The kernel of the linearised Seiberg-Witten equations and the orbits of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FamilyIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.BoundedSolutions
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Invariance.SliceSpaces
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.Gap
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Phase.NearSlice

/-!
# Orbits of the gauge group to first order

The kernel of the linearised Seiberg-Witten equations with gauge fixing is orthogonal to the orbit
of the solution.  So the inner product of a vector of the kernel with the difference of two near
solutions in one orbit is of second order.  Inner products are those for the metric of the solution.

## Main result

* `FurtherProofs.MonopoleKnot.eventually_inner_le`: inner products with the kernel on orbits.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology RealInnerProductSpace
open Set Manifold MeasureTheory WithLp Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T}

/-- The gauge fixing is linear. -/
private theorem fixing_smul_fst (G : T.Stretch) (u : M → PairSpace) {w : M → PairSpace}
    (hw : S.pairs.IsSmooth w) (s : ℝ) (x : M) :
    (S.theory.fixing G u (s • w) x).fst 0 = s * (S.theory.fixing G u w x).fst 0 := by
  have h1 : (fun y => (stretchPair G (s • w) y).fst) = fun y => s • (stretchPair G w y).fst := by
    funext y
    rw [← stretchMap_apply, ← stretchMap_apply, Pi.smul_apply, map_smul]
    rfl
  have h2 := (MetricBundle.trivial (T.stretch G) ℝ).divergence_smul (φ := fun _ => s) (x := x)
    mdifferentiableAt_const
    ((MetricBundle.isSmooth_prod.1 (isSmooth_stretchPair G hw)).1.isDiffAt x)
  have h3 : (S.theory.fixing G u (s • w) x).fst 0 =
    (MetricBundle.trivial (T.stretch G) ℝ).divergence (fun y => (stretchPair G (s • w) y).fst) x +
      ⟪phase Complex.I (u x).snd, s • (w x).snd⟫ := rfl
  have h4 : (S.theory.fixing G u w x).fst 0 =
    (MetricBundle.trivial (T.stretch G) ℝ).divergence (fun y => (stretchPair G w y).fst) x +
      ⟪phase Complex.I (u x).snd, (w x).snd⟫ := rfl
  rw [h3, h4, h1, h2, real_inner_smul_right]
  simp only [frameDeriv_fun_const, smul_eq_mul, zero_mul, Finset.sum_const_zero, add_zero]
  ring

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {Λ Φ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
  {P : Problem S.theory Λ Φ}

omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The first component of the linearised problem is the gauge fixing. -/
private theorem ae_linearization_fst (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    {z : Λ × (M → PairSpace)} {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : P.IsLinearization z L) (l : Λ) {J : S.pairs.jets} {w : M → PairSpace}
    (hJ : S.pairs.IsJet J.1 w) :
    ∀ᵐ x ∂T.volume, ((L (l, J)).1 x).fst 0 = (S.theory.fixing (P.metric z.1) z.2 w x).fst 0 := by
  have h1 (y : Λ × (M → PairSpace)) (x : M) : (P.equation y x).fst 0 = 0 :=
    (zero_add _).trans (hterm _ _ x)
  have key {l : Λ} {J : S.pairs.jets} {w : M → PairSpace} (hJ : S.pairs.IsJet J.1 w) {c : M → ℝ}
      (hc : ∀ (s : ℝ) x, (P.sliceEquation z (s • (l, w)) x).fst 0 = s * c x) :
      ∀ᵐ x ∂T.volume, ((L (l, J)).1 x).fst 0 = c x := by
    filter_upwards [(hL l J w hJ).1] with x hx
    have h2 : HasDerivAt (fun s : ℝ => (P.sliceEquation z (s • (l, w)) x).fst 0)
        (((L (l, J)).1 x).fst 0) 0 :=
      (PiLp.proj 2 (fun _ : Fin 4 => ℝ) 0 ∘L fstL 2 ℝ _ ℍ[ℝ]).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hx
    simp only [hc] at h2
    exact h2.unique (by simpa using (hasDerivAt_id (0 : ℝ)).mul_const (c x))
  have h2 : ∀ᵐ x ∂T.volume, ((L (l, 0)).1 x).fst 0 = 0 := key .zero fun s x => by
    have h3 (G : T.Stretch) : (S.theory.fixing G z.2 0 x).fst 0 = 0 := by
      simpa using fixing_smul_fst (S := S) G z.2 MetricBundle.isSmooth_zero 0 x
    rw [mul_zero, Prod.smul_mk, smul_zero]
    exact (congrArg₂ (· + ·) (h1 _ x) (h3 _)).trans (add_zero 0)
  have h3 := key (l := 0) hJ (c := fun x => (S.theory.fixing (P.metric z.1) z.2 w x).fst 0)
    fun s x => by
      have h4 : P.sliceEquation z (s • (0, w)) x = P.equation (z + s • (0, w)) x +
          S.theory.fixing (P.metric z.1) z.2 (s • w) x := by simp [Problem.sliceEquation]
      rw [h4, ← fixing_smul_fst _ _ hJ.isSmooth]
      exact (congrArg (· + _) (h1 _ x)).trans (zero_add _)
  have h4 : L (l, J) = L (l, 0) + L (0, J) := by rw [← map_add]; simp
  filter_upwards [h2, h3, Lp.coeFn_add (L (l, 0)).1 (L (0, J)).1] with x h5 h6 h7
  rw [h4, Prod.fst_add, h7, Pi.add_apply]
  exact (congrArg₂ (· + ·) h5 h6).trans (zero_add _)

/-- Integration by parts for the gauge fixing. -/
private theorem integral_fixing (G : T.Stretch) {u w : M → PairSpace} (hu : S.pairs.IsSmooth u)
    (hw : S.pairs.IsSmooth w) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∫ x, ⟪stretchMap G x (w x), stretchMap G x (toLp 2 ((MetricBundle.trivial T ℝ).gradient f x,
      -(f x • phase Complex.I (u x).snd)))⟫ ∂(T.stretch G).volume =
        -∫ x, (S.theory.fixing G u w x).fst 0 * f x ∂(T.stretch G).volume := by
  have ha := (MetricBundle.isSmooth_prod.1 (isSmooth_stretchPair G hw)).1
  have hf' : (MetricBundle.trivial (T.stretch G) ℝ).IsSmooth f := MetricBundle.isSmooth_trivial.2 hf
  have h1 := (MetricBundle.trivial (T.stretch G) ℝ).integral_inner_divergence hf' ha (.inl hc)
  have h2 (x : M) : ⟪stretchMap G x (w x), stretchMap G x (toLp 2
      ((MetricBundle.trivial T ℝ).gradient f x, -(f x • phase Complex.I (u x).snd)))⟫ =
        ⟪(MetricBundle.trivial (T.stretch G) ℝ).gradient f x, (stretchPair G w x).fst⟫ -
          ⟪f x, ⟪phase Complex.I (u x).snd, (w x).snd⟫⟫ := by
    have h4 : (MetricBundle.trivial (T.stretch G) ℝ).gradient f x =
        G.componentMap ℝ x ((MetricBundle.trivial T ℝ).gradient f x) := PiLp.ext fun i => by
      rw [G.componentMap_apply ((MetricBundle.trivial T ℝ).gradient f), G.components_apply]
      simp only [MetricBundle.gradient_apply, MetricBundle.deriv_trivial, frameDeriv_stretch]
    rw [stretchMap_apply, h4, real_inner_comm]
    have h5 : ⟪-(f x • phase Complex.I (u x).snd), (w x).snd⟫ =
        -⟪f x, ⟪phase Complex.I (u x).snd, (w x).snd⟫⟫ := by
      rw [inner_neg_left, real_inner_smul_left]
      exact congrArg Neg.neg (mul_comm _ _)
    exact (prod_inner_apply _ _).trans ((congrArg (_ + ·) h5).trans (sub_eq_add_neg _ _).symm)
  have h3 (x : M) : (S.theory.fixing G u w x).fst 0 * f x = ⟪f x, (MetricBundle.trivial
      (T.stretch G) ℝ).divergence (fun y => (stretchPair G w y).fst) x⟫ +
        ⟪f x, ⟪phase Complex.I (u x).snd, (w x).snd⟫⟫ := add_mul _ _ _
  have i1 : Integrable (fun x => ⟪(MetricBundle.trivial (T.stretch G) ℝ).gradient f x,
      (stretchPair G w x).fst⟫) (T.stretch G).volume :=
    (MetricBundle.isSmooth_gradient hf').integrable_inner
      (MetricBundle.hasCompactSupport_gradient hc) ha
  have i2 : Integrable (fun x => ⟪f x, ⟪phase Complex.I (u x).snd, (w x).snd⟫⟫)
      (T.stretch G).volume :=
    hf'.integrable_inner hc (MetricBundle.isSmooth_trivial.2 ((S.isParallel_plus.isSmooth
      (MetricBundle.isSmooth_prod.1 hu).2).contMDiff_inner (MetricBundle.isSmooth_prod.1 hw).2))
  have i3 : Integrable (fun x => ⟪f x, (MetricBundle.trivial (T.stretch G) ℝ).divergence
      (fun y => (stretchPair G w y).fst) x⟫) (T.stretch G).volume :=
    hf'.integrable_inner hc ((MetricBundle.trivial (T.stretch G) ℝ).isParallel_traceForm.isSmooth
      (MetricBundle.isSmooth_gradient ha))
  simp only [h2, h3]
  rw [integral_sub i1 i2, integral_add i3 i2, h1]
  ring

private theorem inner_smul_single (c : ℝ) (p : PairSpace) :
    ⟪c • (toLp 2 (EuclideanSpace.single 0 1, 0) : PairSpace), p⟫ = c * p.fst 0 := by
  rw [real_inner_smul_left, prod_inner_apply, inner_zero_left, add_zero]
  exact congrArg (c * ·) ((EuclideanSpace.inner_single_left 0 1 p.fst).trans (by simp))

/-- **The kernel of the linearised problem** is orthogonal to the infinitesimal gauge
transformations, in the metric of the solution. -/
private theorem inner_embedding_eq_zero (hG : MetricFrame.IsSmoothFamily P.metric) {K : Set M}
    (hK : IsCompact K) (h1 : ∀ l, ∀ x ∉ K, (P.metric l).toFun x = 1)
    (hterm : ∀ l v x, (P.term l v x).fst 0 = 0) {z : Λ × (M → PairSpace)}
    (hz : S.pairs.IsSmooth z.2) {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : P.IsLinearization z L) {k : Λ × S.pairs.jets} (hk : L k = 0) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) {h : Lp PairSpace 2 T.volume}
    (hh : h =ᵐ[T.volume] fun x => toLp 2 ((MetricBundle.trivial T ℝ).gradient f x,
      -(f x • phase Complex.I (z.2 x).snd))) :
    ⟪(S.sliceSpaces hG hK h1).embedding z.1 (S.pairs.jetValue k.2),
      (S.sliceSpaces hG hK h1).embedding z.1 h⟫ = 0 := by
  have hd := (P.metric z.1).continuous_det
  have hm : Measurable fun x => ENNReal.ofReal ((P.metric z.1).toFun x).det⁻¹ :=
    hd.measurable.inv.ennreal_ofReal
  have h0 (x : M) := (P.metric z.1).det_pos x
  have hp : MemLp (fun x => (((P.metric z.1).toFun x).det⁻¹ * f x) •
      (toLp 2 (EuclideanSpace.single 0 1, 0) : PairSpace)) 2 T.volume :=
    (((hd.inv₀ fun x => (h0 x).ne').mul hf.continuous).smul
      continuous_const).memLp_of_hasCompactSupport hc.mul_left.smul_right
  have key (J : S.pairs.jets) : ⟪(S.sliceSpaces hG hK h1).embedding z.1 (S.pairs.jetValue J),
      (S.sliceSpaces hG hK h1).embedding z.1 h⟫ = -⟪hp.toLp _, (L (k.1, J)).1⟫ := by
    induction J using MetricBundle.jets_induction with
    | hP => exact isClosed_eq (by fun_prop) (by fun_prop)
    | h J w _ hJ => ?_
    have h2 : (T.stretch (P.metric z.1)).volume ≪ T.volume := by
      rw [(P.metric z.1).volume_stretch]
      exact withDensity_absolutelyContinuous _ _
    rw [S.inner_embedding, integral_congr_ae (g := fun x => ⟪stretchMap (P.metric z.1) x (w x),
      stretchMap (P.metric z.1) x (toLp 2 ((MetricBundle.trivial T ℝ).gradient f x,
        -(f x • phase Complex.I (z.2 x).snd)))⟫), integral_fixing _ hz hJ.isSmooth hf hc,
      (P.metric z.1).volume_stretch, integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), L2.inner_def]
    · refine congrArg Neg.neg (integral_congr_ae ?_)
      filter_upwards [ae_linearization_fst hterm hL k.1 hJ, hp.coeFn_toLp] with x h3 h4
      rw [h4, inner_smul_single, h3, ENNReal.toReal_ofReal (inv_pos.2 (h0 x)).le, smul_eq_mul,
        mul_assoc, mul_comm (f x)]
    · filter_upwards [h2.ae_le hJ.fst_ae_eq, h2.ae_le hh] with x h3 h4
      exact congrArg₂ _ (congrArg _ h3) (congrArg _ h4)
  rw [key k.2, Prod.mk.eta, hk, Prod.fst_zero, inner_zero_right, neg_zero]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {e : κ → T.End J} {C : ℝ≥0}

/-- Functionals which vanish on the infinitesimal gauge transformations are of second order on the
differences of near pairs in one orbit. -/
private theorem exists_le_sq (he : IsEndSystem τ e) {u : M → PairSpace} (hu : S.pairs.IsBounded u)
    (hC : HasPhaseGap T (fun x => (u x).snd) C) {A : Lp PairSpace 2 T.volume →L[ℝ] ℝ}
    (hA : ∀ (f : M → ℝ) (h : Lp PairSpace 2 T.volume), ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
      (h =ᵐ[T.volume] fun x => toLp 2 ((MetricBundle.trivial T ℝ).gradient f x,
        -(f x • phase Complex.I (u x).snd))) → A h = 0) :
    ∃ δ D : ℝ≥0, 0 < δ ∧ ∀ v w, S.pairs.IsSmooth v → S.pairs.IsSmooth w → IsGaugeEquivalent T v w →
      S.distance v u ≤ δ → S.distance w u ≤ δ →
        ENNReal.ofReal |A (S.theory.difference u v - S.theory.difference u w)| ≤
          D * (S.distance v u + S.distance w u) ^ 2 := by
  obtain ⟨C', hC'⟩ := he.exists_isSobolevPiece_univ
  obtain ⟨K, hK⟩ := exists_abs_apply_le he.isExhaustion hu.isSmooth
    (hC.mono ((le_max_left C C').trans le_self_add))
    (S.pairs.isEmbedded (hC'.mono Subset.rfl (le_max_right C C'))) hA
  obtain ⟨B, δ, hδ, hB⟩ := SpincBundle.exists_isSecondJet he.isSecondExhaustion hu hC'
  have key {v : M → PairSpace} (hv : S.pairs.IsSmooth v) (h : S.distance v u ≤ δ) :
      ∃ J : S.pairs.jets, S.pairs.IsJet J.1 (v - u) ∧ ‖J‖ₑ ≤ B * S.distance v u ∧
        S.theory.difference u v = S.pairs.jetValue J := by
    have h1 : u + (v - u) = v := add_sub_cancel u v
    obtain ⟨J, hJ, hJB⟩ := hB (v - u) (hv.sub hu.isSmooth) (h1.symm ▸ h)
    rw [h1] at hJB
    exact ⟨S.pairs.toJet J, hJ.fst, (enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)).trans hJB,
      S.theory.difference_eq hJ.fst.fst_ae_eq⟩
  refine ⟨δ, K.toNNReal * B ^ 2, hδ, fun v w hv hw hvw h1 h2 => ?_⟩
  obtain ⟨J, hJ, hJB, h3⟩ := key hv h1
  obtain ⟨J', hJ', hJB', h4⟩ := key hw h2
  obtain ⟨g, hg, hg1, hg2⟩ := hvw
  have hg3 : IsGaugeBetween T u (v - u) (w - u) g :=
    ⟨hg, hg1, by rw [add_sub_cancel, add_sub_cancel, hg2]⟩
  rw [h3, h4]
  refine (ENNReal.ofReal_le_ofReal (hK _ _ J J' hJ hJ' g hg3 (he.memLp_sub_one hC
    ((memLp_congr_ae hJ.fst_ae_eq).1 (Lp.memLp _)) ((memLp_congr_ae hJ'.fst_ae_eq).1 (Lp.memLp _))
      hg3))).trans ?_
  rw [ENNReal.ofReal_mul' (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm, ENNReal.coe_mul,
    ENNReal.coe_pow, mul_assoc, ← mul_pow, mul_add]
  gcongr
  exact le_rfl

/-- **To first order the inner product with the kernel is constant on orbits.** -/
theorem eventually_inner_le {K : Set (Λ × (M → PairSpace))} [P.IsInvariant K] {K' : Set M}
    (he : IsEndSystem τ e) (hG : MetricFrame.IsSmoothFamily P.metric) (hK' : IsCompact K')
    (h1 : ∀ l, ∀ x ∉ K', (P.metric l).toFun x = 1) (hterm : ∀ l v x, (P.term l v x).fst 0 = 0)
    (z : boundedSolutions P K) (hC : HasPhaseGap T (fun x => ((boundedPair z).2 x).snd) C)
    {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Φ}
    (hL : P.IsLinearization (boundedPair z) L) {k : Λ × S.pairs.jets} (hk : L k = 0) {c : ℝ≥0}
    (hc : 0 < c) : ∀ᶠ p : boundedSolutions P K × boundedSolutions P K in 𝓝 (z, z),
      (∃ g : secondGaugeGroup T, g • p.1 = p.2) →
        ENNReal.ofReal |⟪(S.sliceSpaces hG hK' h1).embedding (boundedPair z).1
          (S.pairs.jetValue k.2), (S.sliceSpaces hG hK' h1).embedding (boundedPair z).1
            (S.theory.difference (boundedPair z).2 (boundedPair p.1).2 -
              S.theory.difference (boundedPair z).2 (boundedPair p.2).2)⟫| ≤
          c * (edist p.1 z + edist p.2 z) := by
  set a := (S.sliceSpaces hG hK' h1).embedding (boundedPair z).1
  obtain ⟨δ, D, hδ, h2⟩ := exists_le_sq he z.2 hC (A := innerSL ℝ (a (S.pairs.jetValue k.2)) ∘L a)
    fun f h hf hc hh => inner_embedding_eq_zero hG hK' h1 hterm z.2.isSmooth hL hk hf hc hh
  have h3 : Tendsto (fun p : boundedSolutions P K × boundedSolutions P K =>
      edist p.1 z + edist p.2 z) (𝓝 (z, z)) (𝓝 0) :=
    ((continuous_fst.edist continuous_const).add (continuous_snd.edist continuous_const)).tendsto'
      _ _ (by simp)
  filter_upwards [h3.eventually_lt_const (lt_min (ENNReal.coe_pos.2 hδ)
    (ENNReal.div_pos (ENNReal.coe_pos.2 hc).ne' (ENNReal.coe_ne_top (r := D))))] with p hp hg
  have h4 (y : boundedSolutions P K) : S.distance (boundedPair y).2 (boundedPair z).2 ≤ edist y z :=
    le_max_right _ _
  have h5 := hp.le.trans (min_le_left _ _)
  refine (h2 _ _ p.1.2.isSmooth p.2.2.isSmooth (exists_smul_eq_iff_boundedPair.1 hg).2
    ((h4 p.1).trans (le_self_add.trans h5)) ((h4 p.2).trans (le_add_self.trans h5))).trans ?_
  calc D * (S.distance (boundedPair p.1).2 (boundedPair z).2 +
        S.distance (boundedPair p.2).2 (boundedPair z).2) ^ 2
      ≤ D * (edist p.1 z + edist p.2 z) ^ 2 := by gcongr <;> exact h4 _
    _ = D * (edist p.1 z + edist p.2 z) * (edist p.1 z + edist p.2 z) := by ring
    _ ≤ c * (edist p.1 z + edist p.2 z) := by
      gcongr
      exact ENNReal.mul_le_of_le_div' (hp.le.trans (min_le_right _ _))

end FurtherProofs.MonopoleKnot
