/-
Covariant derivatives and derivatives along a map, with constants from bounds of the data.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrderSize
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Riemann
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.Value
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Derivatives along maps and covariant derivatives

A section of a metric bundle, read in a gauge along a map from a vector space, is a function on this
space.  Its derivatives are bounded by the covariant derivatives of the section, and for a local
diffeomorphism also conversely.  The constants are powers of a bound of the derivatives of the map
and of the connections along it.

## Main definitions

* `FurtherProofs.InstantonKnot.MetricFrame.component`: the components of the derivative of a map.
* `FurtherProofs.InstantonKnot.MetricBundle.IsGaugeBound`: bounds of the map and the connections.
* `FurtherProofs.InstantonKnot.MetricFrame.IsFieldBound`: fields that go to the frame of a gauge.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_read_le_of_isGaugeBound`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le`: the two estimates.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_isGaugeBound`: bounds on compact sets.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-! ### Derivatives at a point -/

section Derivs

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V W U : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {z : Z} {m l : ℕ}

/-- The derivatives of a bilinear expression at a point. -/
private theorem enorm_iteratedFDeriv_bilinear_le {L : V →L[ℝ] W →L[ℝ] U} (hL : ‖L‖ ≤ 1)
    {f : Z → V} {g : Z → W} (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) {P Q : ℝ≥0∞}
    (hP : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f z‖ₑ ≤ P) (hQ : ∀ i ≤ m, ‖iteratedFDeriv ℝ i g z‖ₑ ≤ Q)
    (hl : l ≤ m) : ‖iteratedFDeriv ℝ l (fun y => L (f y) (g y)) z‖ₑ ≤ 2 ^ m * (P * Q) := by
  obtain ⟨s, hs, hzs, hfs⟩ := hf.contDiffWithinAt (s := univ).contDiffOn' (m := l)
    (by exact_mod_cast le_top) (by simp)
  obtain ⟨t, ht, hzt, hgt⟩ := hg.contDiffWithinAt (s := univ).contDiffOn' (m := l)
    (by exact_mod_cast le_top) (by simp)
  have hz : z ∈ s ∩ t := ⟨hzs, hzt⟩
  have ho := hs.inter ht
  have h1 := L.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one
    (hfs.mono (t := s ∩ t) fun y hy => ⟨.inr trivial, hy.1⟩)
    (hgt.mono fun y hy => ⟨.inr trivial, hy.2⟩) ho.uniqueDiffOn hz le_rfl hL
  simp only [iteratedFDerivWithin_of_isOpen _ ho hz] at h1
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (Finset.sum_le_sum (g := fun i => (l.choose i : ℝ≥0∞) * (P * Q)) fun i hi => ?_).trans ?_
  · have hi' : i ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ofReal_norm,
      ofReal_norm, ENNReal.ofReal_natCast, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' (hP _ (hi'.trans hl)) (hQ _ ((Nat.sub_le l i).trans hl)))
  · rw [← Finset.sum_mul]
    refine mul_le_mul' (le_trans ?_ (pow_le_pow_right₀ (by norm_num) hl)) le_rfl
    exact_mod_cast (Nat.sum_range_choose l).le

private theorem enorm_iteratedFDeriv_sum_le {ι : Type*} {s : Finset ι} {f : ι → Z → V}
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) z) :
    ‖iteratedFDeriv ℝ l (fun y => ∑ i ∈ s, f i y) z‖ₑ ≤ ∑ i ∈ s, ‖iteratedFDeriv ℝ l (f i) z‖ₑ := by
  rw [iteratedFDeriv_fun_sum_apply fun i hi => (hf i hi).of_le (by exact_mod_cast le_top)]
  exact enorm_sum_le s fun i => iteratedFDeriv ℝ l (f i) z

private theorem enorm_iteratedFDeriv_comp_left_le (L : V →L[ℝ] W) {f : Z → V}
    (hf : ContDiffAt ℝ ∞ f z) :
    ‖iteratedFDeriv ℝ l (fun y => L (f y)) z‖ₑ ≤ ‖L‖ₑ * ‖iteratedFDeriv ℝ l f z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (L.norm_iteratedFDeriv_comp_left hf (by exact_mod_cast le_top))

private theorem enorm_iteratedFDeriv_smul_const_le {f : Z → ℝ} (hf : ContDiffAt ℝ ∞ f z) (v : V) :
    ‖iteratedFDeriv ℝ l (fun y => f y • v) z‖ₑ ≤ ‖v‖ₑ * ‖iteratedFDeriv ℝ l f z‖ₑ := by
  refine (enorm_iteratedFDeriv_comp_left_le ((ContinuousLinearMap.id ℝ ℝ).smulRight v)
    hf).trans_eq (congrArg (· * _) ?_)
  rw [← ofReal_norm, ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id, one_mul,
    ofReal_norm]

private theorem enorm_iteratedFDeriv_add_le {f g : Z → V} (hf : ContDiffAt ℝ ∞ f z)
    (hg : ContDiffAt ℝ ∞ g z) : ‖iteratedFDeriv ℝ l (fun y => f y + g y) z‖ₑ ≤
      ‖iteratedFDeriv ℝ l f z‖ₑ + ‖iteratedFDeriv ℝ l g z‖ₑ := by
  have h1 := iteratedFDeriv_add_apply (i := l) (hf.of_le (by exact_mod_cast le_top))
    (hg.of_le (by exact_mod_cast le_top))
  exact (congrArg (‖·‖ₑ) h1).trans_le (enorm_add_le (E := Z [×l]→L[ℝ] V) _ _)

private theorem enorm_iteratedFDeriv_const_le (v : V) :
    ‖iteratedFDeriv ℝ l (fun _ : Z => v) z‖ₑ ≤ ‖v‖ₑ := by
  rcases l with _ | l
  · rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  · rw [← ofReal_norm, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero l), Pi.zero_apply, norm_zero,
      ENNReal.ofReal_zero]
    exact zero_le

private theorem enorm_iteratedFDeriv_zero (z : Z) :
    ‖iteratedFDeriv ℝ l (fun _ : Z => (0 : V)) z‖ₑ = 0 := by
  rw [← ofReal_norm, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, ENNReal.ofReal_zero]

/-- The derivatives of a function of the second component. -/
private theorem enorm_iteratedFDeriv_comp_snd_le {f : Z → V} (hf : ContDiffAt ℝ ∞ f z) (t : ℝ) :
    ‖iteratedFDeriv ℝ l (fun y : ℝ × Z => f y.2) (t, z)‖ₑ ≤ ‖iteratedFDeriv ℝ l f z‖ₑ := by
  obtain ⟨s, hs, hzs, hfs⟩ := hf.contDiffWithinAt (s := univ).contDiffOn' (m := l)
    (by exact_mod_cast le_top) (by simp)
  have ho : IsOpen (ContinuousLinearMap.snd ℝ ℝ Z ⁻¹' s) := hs.preimage continuous_snd
  have h1 := (ContinuousLinearMap.snd ℝ ℝ Z).iteratedFDerivWithin_comp_right (x := (t, z))
    (hfs.mono (t := s) fun y hy => ⟨.inr trivial, hy⟩) hs.uniqueDiffOn ho.uniqueDiffOn hzs le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ ho hzs, iteratedFDerivWithin_of_isOpen _ hs
    (x := ContinuousLinearMap.snd ℝ ℝ Z (t, z)) hzs] at h1
  rw [← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((congrArg norm h1).trans_le ?_)
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) ?_)
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
    ContinuousLinearMap.norm_snd_le ℝ ℝ Z

private theorem enorm_iteratedFDeriv_comp_left_snd_le {L : V →L[ℝ] W} (hL : ‖L‖ ≤ 1) {f : Z → V}
    (hf : ContDiffAt ℝ ∞ f z) (t : ℝ) :
    ‖iteratedFDeriv ℝ l (fun y : ℝ × Z => L (f y.2)) (t, z)‖ₑ ≤ ‖iteratedFDeriv ℝ l f z‖ₑ := by
  refine ((enorm_iteratedFDeriv_comp_left_le L (hf.comp (t, z) contDiffAt_snd)).trans
    (mul_le_of_le_one_left zero_le ?_)).trans (enorm_iteratedFDeriv_comp_snd_le hf t)
  rwa [← ofReal_norm, ENNReal.ofReal_le_one]

/-- The derivatives of a smooth function are bounded on compact sets. -/
private theorem exists_nnnorm_iteratedFDeriv_le {f : Z → V} {K : Set Z} (hK : IsCompact K)
    (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) (m : ℕ) :
    ∃ B : ℝ≥0, ∀ z ∈ K, ∀ l ≤ m, ‖iteratedFDeriv ℝ l f z‖₊ ≤ B := by
  choose C hC using fun l : ℕ => hK.exists_bound_of_continuousOn fun z hz =>
    ((hf z hz).iteratedFDeriv_right (m := 0) (i := l)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt.continuousWithinAt
  refine ⟨∑ l ∈ Finset.range (m + 1), (C l).toNNReal, fun z hz l hl => ?_⟩
  refine (NNReal.le_toNNReal_of_coe_le (hC l z hz)).trans ?_
  exact Finset.single_le_sum (f := fun l => (C l).toNNReal) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))

end Derivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {k : T.Index}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {θ : Z → M}
  {m : ℕ} {B : ℝ≥0} {z : Z}

/-- The components of the derivative of a map in the frame of a gauge. -/
def MetricFrame.component (T : MetricFrame I M n) (k : T.Index) (θ : Z → M) (i : Fin n) (z : Z) :
    Z →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (E := Z) ((T.isLocalFrameOn_gauge k).coeff i (θ z) ∘ₗ
    (mfderiv 𝓘(ℝ, Z) I θ z).toLinearMap)

/-- The number `B` bounds the derivatives up to the order `m` of the components of the derivative of
the map `θ` and of the potentials and the Levi-Civita connection along it, in a gauge at a point. -/
structure MetricBundle.IsGaugeBound (F : MetricBundle T V) (k : T.Index) (θ : Z → M) (m : ℕ)
    (B : ℝ≥0) (z : Z) : Prop where
  mem_source : θ z ∈ T.source k
  component_le (i : Fin n) {l : ℕ} : l ≤ m → ‖iteratedFDeriv ℝ l (T.component k θ i) z‖₊ ≤ B
  gaugeForm_le (i : Fin n) {l : ℕ} : l ≤ m →
    ‖iteratedFDeriv ℝ l (fun y => F.gaugeForm k i (θ y)) z‖₊ ≤ B
  leviCivita_le (i a b : Fin n) {l : ℕ} : l ≤ m →
    ‖iteratedFDeriv ℝ l (fun y => T.leviCivita k i a b (θ y)) z‖₊ ≤ B

/-- The fields `w` go to the frame of a gauge near a point, and `B` bounds their derivatives up to
the order `m`. -/
structure MetricFrame.IsFieldBound (T : MetricFrame I M n) (k : T.Index) (θ : Z → M)
    (w : Fin n → Z → Z) (m : ℕ) (B : ℝ≥0) (z : Z) : Prop where
  contDiffAt (i : Fin n) : ContDiffAt ℝ ∞ (w i) z
  mfderiv_eq : ∀ᶠ y in 𝓝 z, ∀ i, mfderiv 𝓘(ℝ, Z) I θ y (w i y) = T.gauge k i (θ y)
  norm_le (i : Fin n) {l : ℕ} : l ≤ m → ‖iteratedFDeriv ℝ l (w i) z‖₊ ≤ B

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem MetricFrame.IsFieldBound.mono {w : Fin n → Z → Z}
    {m' : ℕ} {B' : ℝ≥0} (h : T.IsFieldBound k θ w m B z) (hm : m' ≤ m) (hB : B ≤ B') :
    T.IsFieldBound k θ w m' B' z where
  contDiffAt := h.contDiffAt
  mfderiv_eq := h.mfderiv_eq
  norm_le i _ hl := (h.norm_le i (hl.trans hm)).trans hB

section Smooth

variable (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) (hz : θ z ∈ T.source k)
include hθ hz

theorem MetricFrame.contDiffAt_component (i : Fin n) : ContDiffAt ℝ ∞ (T.component k θ i) z := by
  refine contMDiffAt_iff_contDiffAt.1 (contMDiffAt_clm_of_apply fun v => ?_)
  have h1 : ContMDiff 𝓘(ℝ, Z) (I.prod 𝓘(ℝ, E)) ∞
      fun z => (⟨θ z, mfderiv 𝓘(ℝ, Z) I θ z v⟩ : TangentBundle I M) := fun z =>
    ((hθ.contMDiff_tangentMap (m := ∞) (by simp)) _).comp z
      (f := fun z => (⟨z, v⟩ : TangentBundle 𝓘(ℝ, Z) Z))
        (contMDiffAt_vectorSpace_iff_contDiffAt.2 contDiffAt_const)
  exact contMDiffAt_coeff_comp (T.isLocalFrameOn_gauge k) (T.isOpen_source k) hz h1.contMDiffAt i

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
theorem MetricBundle.contDiffAt_gaugeForm_comp (F : MetricBundle T V) (i : Fin n) :
    ContDiffAt ℝ ∞ (fun y => F.gaugeForm k i (θ y)) z :=
  ((F.contMDiffAt_gaugeForm hz i).comp z hθ.contMDiffAt).contDiffAt

omit [FiniteDimensional ℝ Z] in
theorem MetricFrame.contDiffAt_leviCivita_comp (i a b : Fin n) :
    ContDiffAt ℝ ∞ (fun y => T.leviCivita k i a b (θ y)) z :=
  ((T.contMDiffAt_leviCivita hz i a b).comp z hθ.contMDiffAt).contDiffAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
theorem MetricBundle.IsSmooth.contDiffAt_read_comp {F : MetricBundle T V} {f : M → V}
    (hf : F.IsSmooth f) : ContDiffAt ℝ ∞ (fun y => F.read k f (θ y)) z :=
  ((hf.contMDiffAt hz).comp z hθ.contMDiffAt).contDiffAt

end Smooth

namespace MetricBundle

variable (F : MetricBundle T V)

omit [FiniteDimensional ℝ E] in
theorem IsGaugeBound.mono {F : MetricBundle T V} {m' : ℕ} {B' : ℝ≥0}
    (h : F.IsGaugeBound k θ m B z) (hm : m' ≤ m) (hB : B ≤ B') : F.IsGaugeBound k θ m' B' z where
  mem_source := h.mem_source
  component_le i _ hl := (h.component_le i (hl.trans hm)).trans hB
  gaugeForm_le i _ hl := (h.gaugeForm_le i (hl.trans hm)).trans hB
  leviCivita_le i a b _ hl := (h.leviCivita_le i a b (hl.trans hm)).trans hB

/-- **Bounds on compact sets.** -/
theorem exists_isGaugeBound (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) {K : Set Z} (hK : IsCompact K)
    (hKk : K ⊆ θ ⁻¹' T.source k) (m : ℕ) :
    ∃ B : ℝ≥0, 1 ≤ B ∧ ∀ z ∈ K, F.IsGaugeBound k θ m B z := by
  choose b hb using fun i => exists_nnnorm_iteratedFDeriv_le hK
    (fun z hz => T.contDiffAt_component hθ (hKk hz) i) m
  choose c hc using fun i => exists_nnnorm_iteratedFDeriv_le hK
    (fun z hz => F.contDiffAt_gaugeForm_comp hθ (hKk hz) i) m
  choose d hd using fun q : Fin n × Fin n × Fin n => exists_nnnorm_iteratedFDeriv_le hK
    (fun z hz => T.contDiffAt_leviCivita_comp hθ (hKk hz) q.1 q.2.1 q.2.2) m
  have h1 {ι : Type} [Fintype ι] (b : ι → ℝ≥0) (i : ι) : b i ≤ ∑ i, b i :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)
  refine ⟨1 + (∑ i, b i + (∑ i, c i + ∑ q, d q)), le_self_add, fun z hz => ⟨hKk hz,
    fun i l hl => ?_, fun i l hl => ?_, fun i j p l hl => ?_⟩⟩
  · exact (hb i z hz l hl).trans ((h1 b i).trans (le_self_add.trans le_add_self))
  · exact (hc i z hz l hl).trans ((h1 c i).trans
      (le_self_add.trans (le_add_self.trans le_add_self)))
  · exact (hd (i, j, p) z hz l hl).trans ((h1 d _).trans
      (le_add_self.trans (le_add_self.trans le_add_self)))

/-- One-forms with one value. -/
private def single (i : Fin n) : V →L[ℝ] PiLp 2 fun _ : Fin n => V :=
  LinearMap.mkContinuous
    { toFun v := PiLp.single 2 i v
      map_add' _ _ := PiLp.single_add 2 i
      map_smul' c v := PiLp.ext fun j => by simp } 1 fun v => by simp

omit [FiniteDimensional ℝ V] in
private theorem single_apply (i j : Fin n) (v : V) :
    (single i v : PiLp 2 fun _ : Fin n => V) j = if j = i then v else 0 := Pi.single_apply i v j

omit [FiniteDimensional ℝ V] in
private theorem enorm_single_le (i : Fin n) :
    ‖(single i : V →L[ℝ] PiLp 2 fun _ : Fin n => V)‖ₑ ≤ 1 := by
  rw [← ofReal_norm, ENNReal.ofReal_le_one]
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
/-- The derivatives of a function whose values are given by components. -/
private theorem enorm_iteratedFDeriv_toLp_le {g : Fin n → Z → V}
    (hg : ∀ i, ContDiffAt ℝ ∞ (g i) z) {l : ℕ} {Q : ℝ≥0∞}
    (hQ : ∀ i, ‖iteratedFDeriv ℝ l (g i) z‖ₑ ≤ Q) :
    ‖iteratedFDeriv ℝ l (fun y => WithLp.toLp 2 fun i => g i y) z‖ₑ ≤ n * Q := by
  have h1 : (fun y => WithLp.toLp 2 fun i => g i y) = fun y => ∑ i, single i (g i y) := by
    refine funext fun y => PiLp.ext fun j => ?_
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp [single_apply]
  rw [h1]
  refine (enorm_iteratedFDeriv_sum_le fun i _ =>
    (single (V := V) i).contDiff.contDiffAt.comp z (hg i)).trans ((Finset.sum_le_sum fun i _ =>
      (enorm_iteratedFDeriv_comp_left_le (single (V := V) i) (hg i)).trans
        ((mul_le_of_le_one_left zero_le (enorm_single_le i)).trans (hQ i))).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The bounds for the bundle of one-forms. -/
theorem exists_isGaugeBound_forms (m : ℕ) : ∃ C : ℝ≥0,
    ∀ (k : T.Index) (θ : Z → M) (B : ℝ≥0) (z : Z), ContMDiff 𝓘(ℝ, Z) I ∞ θ →
      F.IsGaugeBound k θ m B z → F.forms.IsGaugeBound k θ m (C * B) z := by
  let p (j : Fin n) : (PiLp 2 fun _ : Fin n => V) →L[ℝ] V := PiLp.proj 2 (fun _ : Fin n => V) j
  let L (j : Fin n) := ContinuousLinearMap.compL ℝ (PiLp 2 fun _ : Fin n => V) V
    (PiLp 2 fun _ : Fin n => V) (single j) ∘L
      (ContinuousLinearMap.compL ℝ (PiLp 2 fun _ : Fin n => V) V V).flip (p j)
  let D (q : Fin n × Fin n) := -(single q.1 ∘L p q.2)
  refine ⟨1 + (∑ j, ‖L j‖₊ + ∑ q, ‖D q‖₊), fun k θ B z hθ h => ?_⟩
  have h0 := h.mono le_rfl (le_mul_of_one_le_left (zero_le (a := B))
    (le_self_add (a := 1) (b := ∑ j, ‖L j‖₊ + ∑ q, ‖D q‖₊)))
  refine ⟨h.mem_source, h0.component_le, fun i l hl => ?_, h0.leviCivita_le⟩
  have h1 : (fun y => F.forms.gaugeForm k i (θ y)) = fun y => (∑ j, L j (F.gaugeForm k i (θ y))) +
      ∑ q : Fin n × Fin n, T.leviCivita k i q.1 q.2 (θ y) • D q := by
    refine funext fun y => ContinuousLinearMap.ext fun a => PiLp.ext fun j => ?_
    rw [F.forms_gaugeForm_apply]
    simp [L, D, p, single_apply, Fintype.sum_prod_type, Finset.sum_apply, sub_eq_add_neg]
  have h2 (j : Fin n) : ContDiffAt ℝ ∞ (fun y => L j (F.gaugeForm k i (θ y))) z :=
    (L j).contDiff.contDiffAt.comp z (F.contDiffAt_gaugeForm_comp hθ h.mem_source i)
  have h3 (q : Fin n × Fin n) := T.contDiffAt_leviCivita_comp hθ h.mem_source i q.1 q.2
  rw [← enorm_le_coe, h1]
  refine (enorm_iteratedFDeriv_add_le (ContDiffAt.sum fun j _ => h2 j)
    (ContDiffAt.sum fun q _ => (h3 q).smul contDiffAt_const)).trans ?_
  refine (add_le_add (enorm_iteratedFDeriv_sum_le fun j _ => h2 j)
    (enorm_iteratedFDeriv_sum_le fun q _ => (h3 q).smul contDiffAt_const)).trans ?_
  refine (add_le_add (Finset.sum_le_sum (g := fun j => ‖L j‖ₑ * B) fun j _ =>
    (enorm_iteratedFDeriv_comp_left_le (L j) (F.contDiffAt_gaugeForm_comp hθ h.mem_source i)).trans
      (mul_le_mul' le_rfl (enorm_le_coe.2 (h.gaugeForm_le i hl))))
    (Finset.sum_le_sum (g := fun q => ‖D q‖ₑ * B) fun q _ =>
      (enorm_iteratedFDeriv_smul_const_le (h3 q) (D q)).trans
        (mul_le_mul' le_rfl (enorm_le_coe.2 (h.leviCivita_le i q.1 q.2 hl))))).trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul, ENNReal.coe_mul]
  refine mul_le_mul' ?_ le_rfl
  simp only [ENNReal.coe_add, ENNReal.ofNNReal_finsetSum, ← enorm_eq_nnnorm]
  exact le_add_self

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z] in
private theorem enorm_iteratedFDeriv_zero_read_comp (f : M → V) (z : Z) :
    ‖iteratedFDeriv ℝ 0 (fun z => F.read k f (θ z)) z‖ₑ = ‖f (θ z)‖ₑ := by
  rw [← ofReal_norm, norm_iteratedFDeriv_zero, ofReal_norm]
  exact (F.turn k (θ z)).enorm_map _

/-- The derivative of a section in a gauge along a map. -/
private theorem fderiv_read_comp {F : MetricBundle T V} {f : M → V}
    (hθ : MDifferentiableAt 𝓘(ℝ, Z) I θ z) (hz : θ z ∈ T.source k) (hf : F.IsDiffAt f (θ z)) :
    fderiv ℝ (fun z => F.read k f (θ z)) z = ∑ i, (T.component k θ i z).smulRight
      (F.forms.read k (F.gradient f) (θ z) i - F.gaugeForm k i (θ z) (F.read k f (θ z))) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : fderiv ℝ (fun z => F.read k f (θ z)) z v =
      mfderiv I 𝓘(ℝ, V) (F.read k f) (θ z) (mfderiv 𝓘(ℝ, Z) I θ z v) := by
    rw [← mfderiv_eq_fderiv]
    exact congrArg (fun L : Z →L[ℝ] V => L v) (mfderiv_comp z ((isDiffAt_iff hz).1 hf) hθ)
  have h2 := (T.isLocalFrameOn_gauge k).coeff_sum_eq
    (fun _ => (mfderiv 𝓘(ℝ, Z) I θ z v : E)) hz
  rw [h1, sum_apply]
  refine ((congrArg (mfderiv I 𝓘(ℝ, V) (F.read k f) (θ z)) h2).trans (map_sum _ _ _)).trans
    (Finset.sum_congr rfl fun i _ => ?_)
  rw [forms_read_gradient hz hf, add_sub_cancel_right]
  exact map_smul _ _ _

/-- **Derivatives along a map** are bounded by covariant derivatives. -/
theorem exists_enorm_iteratedFDeriv_read_le_of_isGaugeBound (m : ℕ) : ∃ (C : ℝ≥0) (N : ℕ),
    ∀ (k : T.Index) (θ : Z → M) (B : ℝ≥0) (z : Z), ContMDiff 𝓘(ℝ, Z) I ∞ θ → 1 ≤ B →
      F.IsGaugeBound k θ m B z → ∀ f, F.IsSmooth f → ∀ l ≤ m,
        ‖iteratedFDeriv ℝ l (fun y => F.read k f (θ y)) z‖ₑ ≤
          (C * B ^ N : ℝ≥0) * F.orderSize m f (θ z) := by
  induction m generalizing V with
  | zero =>
    refine ⟨1, 0, fun k θ B z _ _ _ f _ l hl => ?_⟩
    obtain rfl := Nat.le_zero.1 hl
    rw [pow_zero, mul_one, ENNReal.coe_one, one_mul]
    exact (F.enorm_iteratedFDeriv_zero_read_comp f z).le
  | succ m ih =>
    obtain ⟨C₁, N₁, h₁⟩ := ih F
    obtain ⟨C₂, N₂, h₂⟩ := ih F.forms
    obtain ⟨C₃, h₃⟩ := F.exists_isGaugeBound_forms (Z := Z) m
    refine ⟨1 + n * (2 ^ m * (C₂ * (1 + C₃) ^ N₂ + 2 ^ m * C₁)), N₁ + N₂ + 2,
      fun k θ B z hθ hB h f hf l hl => ?_⟩
    have hB' : 1 ≤ (1 + C₃) * B := one_le_mul_of_one_le_of_one_le le_self_add hB
    rcases l with _ | l
    · refine ((F.enorm_iteratedFDeriv_zero_read_comp f z).trans_le
        (F.enorm_le_orderSize (m + 1) f (θ z))).trans (le_mul_of_one_le_left zero_le ?_)
      exact_mod_cast one_le_mul_of_one_le_of_one_le le_self_add (one_le_pow₀ hB)
    have hl' : l ≤ m := Nat.le_of_succ_le_succ hl
    have hz := h.mem_source
    have hg := isSmooth_gradient hf
    set Ω := F.orderSize (m + 1) f (θ z) with hΩ
    have hR (j) (hj : j ≤ m) := (h₁ k θ B z hθ hB (h.mono (Nat.le_succ m) le_rfl) f hf j hj).trans
      (mul_le_mul' le_rfl (orderSize_le_orderSize (Nat.le_succ m)))
    have hF := (h₃ k θ B z hθ (h.mono (Nat.le_succ m) le_rfl)).mono le_rfl
      (mul_le_mul' (le_add_self (b := 1)) le_rfl)
    have hG (j) (hj : j ≤ m) := (h₂ k θ ((1 + C₃) * B) z hθ hB' hF _ hg j hj).trans
      (mul_le_mul' le_rfl (le_add_self (b := ‖f (θ z)‖ₑ)))
    have hΓ (i) := F.contDiffAt_gaugeForm_comp hθ hz i
    have hr := hf.contDiffAt_read_comp hθ hz
    let p (i : Fin n) : (PiLp 2 fun _ : Fin n => V) →L[ℝ] V := PiLp.proj 2 (fun _ : Fin n => V) i
    have hp (i) : ‖p i‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact (p i).opNorm_le_bound zero_le_one fun a => by
        rw [one_mul]
        exact PiLp.norm_apply_le a i
    let J := -ContinuousLinearMap.id ℝ (V →L[ℝ] V)
    have hJ : ‖J‖ ≤ 1 :=
      (norm_neg (ContinuousLinearMap.id ℝ (V →L[ℝ] V))).trans_le ContinuousLinearMap.norm_id_le
    -- the values of the covariant derivative
    have h4 (i) : ContDiffAt ℝ ∞ (fun y => p i (F.forms.read k (F.gradient f) (θ y))) z :=
      (p i).contDiff.contDiffAt.comp z (hg.contDiffAt_read_comp hθ hz)
    have h5 (i) : ContDiffAt ℝ ∞ (fun y => J (F.gaugeForm k i (θ y)) (F.read k f (θ y))) z :=
      (J.contDiff.contDiffAt.comp z (hΓ i)).clm_apply hr
    have h6 (i) (j) (hj : j ≤ m) : ‖iteratedFDeriv ℝ j (fun y =>
        p i (F.forms.read k (F.gradient f) (θ y)) +
          J (F.gaugeForm k i (θ y)) (F.read k f (θ y))) z‖ₑ ≤
        (C₂ * ((1 + C₃) * B) ^ N₂ : ℝ≥0) * Ω + 2 ^ m * (B * ((C₁ * B ^ N₁ : ℝ≥0) * Ω)) := by
      refine (enorm_iteratedFDeriv_add_le (h4 i) (h5 i)).trans (add_le_add ?_ ?_)
      · exact ((enorm_iteratedFDeriv_comp_left_le (p i) (hg.contDiffAt_read_comp hθ hz)).trans
          (mul_le_of_le_one_left zero_le (hp i))).trans (hG j hj)
      · exact enorm_iteratedFDeriv_bilinear_le hJ (hΓ i) hr
          (fun j hj => enorm_le_coe.2 (h.gaugeForm_le i (hj.trans (Nat.le_succ m)))) hR hj
    have h7 : fderiv ℝ (fun y => F.read k f (θ y)) =ᶠ[𝓝 z] fun y => ∑ i,
        ContinuousLinearMap.smulRightL ℝ Z V (T.component k θ i y)
          (p i (F.forms.read k (F.gradient f) (θ y)) +
            J (F.gaugeForm k i (θ y)) (F.read k f (θ y))) := by
      filter_upwards [((T.isOpen_source k).preimage hθ.continuous).mem_nhds hz] with y hy
      rw [fderiv_read_comp (hθ.mdifferentiable (by simp) y) hy (hf.isDiffAt _)]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (sub_eq_add_neg _ _)
    rw [← ofReal_norm, ← norm_iteratedFDeriv_fderiv, ofReal_norm,
      (h7.iteratedFDeriv ℝ l).eq_of_nhds]
    refine (enorm_iteratedFDeriv_sum_le fun i _ =>
      ((ContinuousLinearMap.smulRightL ℝ Z V).contDiff.contDiffAt.comp z
        (T.contDiffAt_component hθ hz i)).clm_apply ((h4 i).add (h5 i))).trans ?_
    refine (Finset.sum_le_sum fun i _ => enorm_iteratedFDeriv_bilinear_le
      ContinuousLinearMap.norm_smulRightL_le (T.contDiffAt_component hθ hz i) ((h4 i).add (h5 i))
        (fun j hj => enorm_le_coe.2 (h.component_le i (hj.trans (Nat.le_succ m)))) (h6 i)
          hl').trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h8 : n * (2 ^ m * (B * (C₂ * ((1 + C₃) * B) ^ N₂ + 2 ^ m * (B * (C₁ * B ^ N₁))))) ≤
        (1 + n * (2 ^ m * (C₂ * (1 + C₃) ^ N₂ + 2 ^ m * C₁))) * B ^ (N₁ + N₂ + 2) := calc
      _ = n * (2 ^ m * (C₂ * (1 + C₃) ^ N₂ * B ^ (N₂ + 1) + 2 ^ m * C₁ * B ^ (N₁ + 2))) := by
        rw [mul_pow]
        ring
      _ ≤ n * (2 ^ m * (C₂ * (1 + C₃) ^ N₂ * B ^ (N₁ + N₂ + 2) +
          2 ^ m * C₁ * B ^ (N₁ + N₂ + 2))) := by
        gcongr <;> first | exact hB | omega
      _ = n * (2 ^ m * (C₂ * (1 + C₃) ^ N₂ + 2 ^ m * C₁)) * B ^ (N₁ + N₂ + 2) := by ring
      _ ≤ _ := mul_le_mul' le_add_self le_rfl
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.coe_le_coe.2 h8) le_rfl)
    push_cast
    ring

/-- **Covariant derivatives** are bounded by derivatives along a local diffeomorphism. -/
theorem exists_orderSize_le (m : ℕ) : ∃ (C : ℝ≥0) (N : ℕ),
    ∀ (k : T.Index) (θ : Z → M) (w : Fin n → Z → Z) (B : ℝ≥0) (z : Z), ContMDiff 𝓘(ℝ, Z) I ∞ θ →
      1 ≤ B → F.IsGaugeBound k θ m B z → T.IsFieldBound k θ w m B z → ∀ f, F.IsSmooth f →
        F.orderSize m f (θ z) ≤ (C * B ^ N : ℝ≥0) *
          ∑ l ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ l (fun y => F.read k f (θ y)) z‖ₑ := by
  induction m generalizing V with
  | zero =>
    refine ⟨1, 0, fun k θ w B z _ _ _ _ f _ => ?_⟩
    rw [pow_zero, mul_one, ENNReal.coe_one, one_mul, Finset.sum_range_one]
    exact (F.enorm_iteratedFDeriv_zero_read_comp f z).ge
  | succ m ih =>
    obtain ⟨C₂, N₂, h₂⟩ := ih F.forms
    obtain ⟨C₃, h₃⟩ := F.exists_isGaugeBound_forms (Z := Z) m
    refine ⟨1 + C₂ * (1 + C₃) ^ N₂ * ((m + 1) * (n * (2 ^ m * 2))), N₂ + 1,
      fun k θ w B z hθ hB h hw f hf => ?_⟩
    have hB' : 1 ≤ (1 + C₃) * B := one_le_mul_of_one_le_of_one_le le_self_add hB
    have hz := h.mem_source
    have hg := isSmooth_gradient hf
    have hr := hf.contDiffAt_read_comp hθ hz
    set r : Z → V := fun y => F.read k f (θ y) with hr'
    set S := ∑ l ∈ Finset.range (m + 1 + 1), ‖iteratedFDeriv ℝ l r z‖ₑ with hS
    have hrS (l) (hl : l ≤ m + 1) : ‖iteratedFDeriv ℝ l r z‖ₑ ≤ S :=
      Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l r z‖ₑ) (fun _ _ => zero_le)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hl))
    have hr1 : ContDiffAt ℝ ∞ (fderiv ℝ r) z := hr.fderiv_right (by simp)
    have h4 (i) : ContDiffAt ℝ ∞ (fun y => fderiv ℝ r y (w i y)) z :=
      hr1.clm_apply (hw.contDiffAt i)
    have hΓ (i) := F.contDiffAt_gaugeForm_comp hθ hz i
    have h5 (i) : ContDiffAt ℝ ∞ (fun y => F.gaugeForm k i (θ y) (r y)) z := (hΓ i).clm_apply hr
    have h6 : (fun y => F.forms.read k (F.gradient f) (θ y)) =ᶠ[𝓝 z] fun y => WithLp.toLp 2
        fun i => fderiv ℝ r y (w i y) + F.gaugeForm k i (θ y) (r y) := by
      filter_upwards [((T.isOpen_source k).preimage hθ.continuous).mem_nhds hz, hw.mfderiv_eq]
        with y hy hwy
      refine PiLp.ext fun i => (forms_read_gradient hy (hf.isDiffAt _) i).trans
        (congrArg (· + _) ((congrArg (mfderiv I 𝓘(ℝ, V) (F.read k f) (θ y)) (hwy i).symm).trans ?_))
      rw [← mfderiv_eq_fderiv]
      exact (congrArg (fun L : Z →L[ℝ] V => L (w i y)) (mfderiv_comp y
        ((isDiffAt_iff hy).1 (hf.isDiffAt _)) (hθ.mdifferentiable (by simp) y))).symm
    have h7 (l) (hl : l ≤ m) : ‖iteratedFDeriv ℝ l (fun y =>
        F.forms.read k (F.gradient f) (θ y)) z‖ₑ ≤ n * (2 ^ m * (S * B) + 2 ^ m * (B * S)) := by
      rw [(h6.iteratedFDeriv ℝ l).eq_of_nhds]
      refine enorm_iteratedFDeriv_toLp_le (fun i => (h4 i).add (h5 i)) fun i =>
        (enorm_iteratedFDeriv_add_le (h4 i) (h5 i)).trans (add_le_add ?_ ?_)
      · refine enorm_iteratedFDeriv_bilinear_le (L := ContinuousLinearMap.id ℝ (Z →L[ℝ] V))
          ContinuousLinearMap.norm_id_le hr1 (hw.contDiffAt i) (fun j hj => ?_)
          (fun j hj => enorm_le_coe.2 (hw.norm_le i (hj.trans (Nat.le_succ m)))) hl
        rw [← ofReal_norm, norm_iteratedFDeriv_fderiv, ofReal_norm]
        exact hrS _ (Nat.succ_le_succ hj)
      · exact enorm_iteratedFDeriv_bilinear_le (L := ContinuousLinearMap.id ℝ (V →L[ℝ] V))
          ContinuousLinearMap.norm_id_le (hΓ i) hr
          (fun j hj => enorm_le_coe.2 (h.gaugeForm_le i (hj.trans (Nat.le_succ m))))
          (fun j hj => hrS j (hj.trans (Nat.le_succ m))) hl
    have h8 := h₂ k θ w ((1 + C₃) * B) z hθ hB' ((h₃ k θ B z hθ
      (h.mono (Nat.le_succ m) le_rfl)).mono le_rfl (mul_le_mul' le_add_self le_rfl))
        ((hw.mono (Nat.le_succ m) (le_mul_of_one_le_left zero_le le_self_add))) _ hg
    rw [orderSize_succ]
    refine (add_le_add ((F.enorm_iteratedFDeriv_zero_read_comp f z).symm.trans_le
      (hrS 0 (Nat.zero_le _))) (h8.trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun l hl =>
        h7 l (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)))))).trans ?_
    have h9 : 1 + C₂ * ((1 + C₃) * B) ^ N₂ * ((m + 1) * (n * (2 ^ m * 2 * B))) ≤
        (1 + C₂ * (1 + C₃) ^ N₂ * ((m + 1) * (n * (2 ^ m * 2)))) * B ^ (N₂ + 1) := calc
      _ = 1 + C₂ * (1 + C₃) ^ N₂ * ((m + 1) * (n * (2 ^ m * 2))) * B ^ (N₂ + 1) := by
        rw [mul_pow]
        ring
      _ ≤ B ^ (N₂ + 1) + C₂ * (1 + C₃) ^ N₂ * ((m + 1) * (n * (2 ^ m * 2))) * B ^ (N₂ + 1) :=
        add_le_add (one_le_pow₀ hB) le_rfl
      _ = _ := by ring
    refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.coe_le_coe.2 h9) le_rfl)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring

end MetricBundle

/-! ### Cylinders -/

/-- The Levi-Civita connection of the cylinder. -/
private theorem MetricFrame.cylinder_leviCivita [BoundarylessManifold I M] (T : MetricFrame I M n)
    {k : T.Index} {p : ℝ × M} (hk : p.2 ∈ T.source k) (i a b : Fin (n + 1)) :
    T.cylinder.leviCivita k i a b p =
      Fin.cases (motive := fun _ => ℝ) 0 (fun i => Fin.cases (motive := fun _ => ℝ) 0
        (fun a => Fin.cases (motive := fun _ => ℝ) 0
          (fun b => T.leviCivita k i a b p.2) b) a) i := by
  refine (T.cylinder.sum_turn_mul_connection k i a b p).symm.trans ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Finset.sum_eq_zero fun j _ => Fin.cases ?_ (fun j => zero_mul _) j
    exact mul_eq_zero_of_right _ (T.cylinder_connection_zero hk a b)
  · refine Fin.cases ?_ (fun a => Fin.cases ?_ (fun b => ?_) b) a
    · exact Finset.sum_eq_zero fun j _ =>
        mul_eq_zero_of_right _ (T.cylinder_connection_left_zero hk j b)
    · exact Finset.sum_eq_zero fun j _ =>
        mul_eq_zero_of_right _ (T.cylinder_connection_right_zero hk j a.succ)
    · refine (Fin.sum_univ_succ _).trans ((congrArg₂ (· + ·) (zero_mul _) (Finset.sum_congr rfl
        fun j _ => congrArg (T.turn k p.2 i j * ·) (T.cylinder_connection_succ hk j a b))).trans ?_)
      exact (zero_add _).trans (T.sum_turn_mul_connection k i a b p.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ Z] in
/-- The derivative of a map on the product with the line. -/
private theorem mfderiv_prod_map (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) (y v : ℝ × Z) :
    mfderiv 𝓘(ℝ, ℝ × Z) (𝓘(ℝ, ℝ).prod I) (fun y : ℝ × Z => (y.1, θ y.2)) y v =
      ((v.1, (mfderiv 𝓘(ℝ, Z) I θ y.2 v.2 : E)) : ℝ × E) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × Z) I (fun y : ℝ × Z => θ y.2) y :=
    ((hθ.comp contDiff_snd.contMDiff).mdifferentiable (by simp)) y
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × Z) 𝓘(ℝ, ℝ) (fun y : ℝ × Z => y.1) y :=
    (contDiff_fst.contMDiff.mdifferentiable (n := ∞) (by simp)) y
  have h3 := congrArg (fun L : ℝ × Z →L[ℝ] ℝ × E => L v) (mfderiv_prodMk h2 h1)
  refine h3.trans (Prod.ext ?_ ?_)
  · show mfderiv 𝓘(ℝ, ℝ × Z) 𝓘(ℝ, ℝ) (fun y : ℝ × Z => y.1) y v = v.1
    rw [mfderiv_eq_fderiv, fderiv_fst]
    rfl
  · have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ × Z)) (I' := 𝓘(ℝ, Z)) (I'' := I) y (g := θ)
      (f := fun y : ℝ × Z => y.2) (hθ.mdifferentiable (by simp) y.2)
      (contDiff_snd.contMDiff.mdifferentiable (n := ∞) (by simp) y)
    refine (congrArg (fun L : ℝ × Z →L[ℝ] E => L v) h4).trans ?_
    refine congrArg (mfderiv 𝓘(ℝ, Z) I θ y.2) ?_
    show mfderiv 𝓘(ℝ, ℝ × Z) 𝓘(ℝ, Z) (fun y : ℝ × Z => y.2) y v = v.2
    rw [mfderiv_eq_fderiv, fderiv_snd]
    rfl

omit [FiniteDimensional ℝ E] in
/-- The components of the derivative of a map on the product with the line. -/
private theorem component_cylinder (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) {y : ℝ × Z}
    (hy : θ y.2 ∈ T.source k) (i : Fin (n + 1)) :
    T.cylinder.component k (fun y : ℝ × Z => (y.1, θ y.2)) i y =
      Fin.cons (α := fun _ => ℝ × Z →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ Z)
        (fun i => T.component k θ i y.2 ∘L ContinuousLinearMap.snd ℝ ℝ Z) i := by
  refine ContinuousLinearMap.ext fun v => ?_
  let c : Fin (n + 1) → ℝ := Fin.cons v.1 fun i => T.component k θ i y.2 v.2
  have h1 : mfderiv 𝓘(ℝ, ℝ × Z) (𝓘(ℝ, ℝ).prod I) (fun y : ℝ × Z => (y.1, θ y.2)) y v =
      ∑ j, c j • T.cylinder.gauge k j (y.1, θ y.2) := by
    refine (mfderiv_prod_map hθ y v).trans ?_
    rw [T.cylinder_gauge k]
    refine Eq.trans (b := ((c 0, (∑ i, c i.succ • T.gauge k i (θ y.2) : E)) : ℝ × E))
      (Prod.ext rfl ?_) (sum_smul_cylinderFrame c (y.1, θ y.2)).symm
    exact (T.isLocalFrameOn_gauge k).coeff_sum_eq
      (fun _ => (mfderiv 𝓘(ℝ, Z) I θ y.2 v.2 : E)) hy
  refine ((congrArg ((T.cylinder.isLocalFrameOn_gauge k).coeff i (y.1, θ y.2)) h1).trans
    ((T.cylinder.isLocalFrameOn_gauge k).coeff_sum_smul (x := (y.1, θ y.2)) hy c i)).trans ?_
  exact Fin.cases rfl (fun _ => rfl) i

/-- The bounds on the cylinder. -/
theorem MetricBundle.IsGaugeBound.cylinder [BoundarylessManifold I M] {F : MetricBundle T V}
    (h : F.IsGaugeBound k θ m B z) (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) (t : ℝ) :
    F.cylinder.IsGaugeBound k (fun y : ℝ × Z => (y.1, θ y.2)) m (B + 1) (t, z) where
  mem_source := h.mem_source
  component_le i l hl := by
    have h1 : T.cylinder.component k (fun y : ℝ × Z => (y.1, θ y.2)) i =ᶠ[𝓝 (t, z)] fun y =>
        Fin.cons (α := fun _ => ℝ × Z →L[ℝ] ℝ) (ContinuousLinearMap.fst ℝ ℝ Z)
          (fun i => T.component k θ i y.2 ∘L ContinuousLinearMap.snd ℝ ℝ Z) i := by
      filter_upwards [(((T.isOpen_source k).preimage hθ.continuous).preimage
        continuous_snd).mem_nhds (x := (t, z)) h.mem_source] with y hy
      exact component_cylinder hθ hy i
    rw [← enorm_le_coe, (h1.iteratedFDeriv ℝ l).eq_of_nhds]
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (enorm_iteratedFDeriv_const_le _).trans (le_trans ?_
        (ENNReal.coe_le_coe.2 (le_add_self (a := 1))))
      rw [← ofReal_norm, ENNReal.coe_one, ENNReal.ofReal_le_one]
      exact ContinuousLinearMap.norm_fst_le ℝ ℝ Z
    · let L := (ContinuousLinearMap.compL ℝ (ℝ × Z) Z ℝ).flip (ContinuousLinearMap.snd ℝ ℝ Z)
      have hL : ‖L‖ ≤ 1 := by
        refine L.opNorm_le_bound zero_le_one fun X => (X.opNorm_comp_le _).trans ?_
        rw [one_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ Z)
      have h2 := enorm_iteratedFDeriv_comp_left_snd_le (l := l) hL
        (T.contDiffAt_component hθ h.mem_source i) t
      exact h2.trans (enorm_le_coe.2 ((h.component_le i hl).trans le_self_add))
  gaugeForm_le i l hl := by
    have h1 (p : ℝ × M) (v : V) := F.cylinder.gaugeForm_apply k i p v
    rw [← enorm_le_coe]
    revert h1
    refine Fin.cases (fun h1 => ?_) (fun i h1 => ?_) i
    · have h2 : (fun y : ℝ × Z => F.cylinder.gaugeForm k 0 (y.1, θ y.2)) = fun _ => 0 :=
        funext fun y => ContinuousLinearMap.ext fun v => (h1 _ v).trans (Finset.sum_eq_zero
          fun j _ => Fin.cases (smul_zero _) (fun _ => zero_smul _ _) j)
      rw [h2, enorm_iteratedFDeriv_zero]
      exact zero_le
    · have h2 : (fun y : ℝ × Z => F.cylinder.gaugeForm k i.succ (y.1, θ y.2)) =
          fun y => F.gaugeForm k i (θ y.2) :=
        funext fun y => ContinuousLinearMap.ext fun v => (h1 _ v).trans ((Fin.sum_univ_succ _).trans
          (((congrArg (· + _) (smul_zero _)).trans (zero_add _)).trans
            (F.gaugeForm_apply k i (θ y.2) v).symm))
      rw [h2]
      exact (enorm_iteratedFDeriv_comp_snd_le (F.contDiffAt_gaugeForm_comp hθ h.mem_source i)
        t).trans (enorm_le_coe.2 ((h.gaugeForm_le i hl).trans le_self_add))
  leviCivita_le i a b l hl := by
    have h1 : (fun y : ℝ × Z => T.cylinder.leviCivita k i a b (y.1, θ y.2)) =ᶠ[𝓝 (t, z)] fun y =>
        Fin.cases (motive := fun _ => ℝ) 0 (fun i => Fin.cases (motive := fun _ => ℝ) 0
          (fun a => Fin.cases (motive := fun _ => ℝ) 0
            (fun b => T.leviCivita k i a b (θ y.2)) b) a) i := by
      filter_upwards [(((T.isOpen_source k).preimage hθ.continuous).preimage
        continuous_snd).mem_nhds (x := (t, z)) h.mem_source] with y hy
      exact T.cylinder_leviCivita (p := (y.1, θ y.2)) hy i a b
    rw [← enorm_le_coe, (h1.iteratedFDeriv ℝ l).eq_of_nhds]
    have h0 : ‖iteratedFDeriv ℝ l (fun _ : ℝ × Z => (0 : ℝ)) (t, z)‖ₑ ≤ (B + 1 : ℝ≥0) :=
      (enorm_iteratedFDeriv_zero _).trans_le zero_le
    refine Fin.cases h0 (fun i => Fin.cases h0 (fun a => Fin.cases h0 (fun b => ?_) b) a) i
    exact (enorm_iteratedFDeriv_comp_snd_le (T.contDiffAt_leviCivita_comp hθ h.mem_source i a b)
      t).trans (enorm_le_coe.2 ((h.leviCivita_le i a b hl).trans le_self_add))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Z] in
/-- The fields on the cylinder. -/
theorem MetricFrame.IsFieldBound.cylinder {w : Fin n → Z → Z} (h : T.IsFieldBound k θ w m B z)
    (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) (t : ℝ) :
    T.cylinder.IsFieldBound k (fun y : ℝ × Z => (y.1, θ y.2))
      (Fin.cons (fun _ => (1, 0)) fun i y => (0, w i y.2)) m (B + 1) (t, z) where
  contDiffAt i := by
    refine Fin.cases contDiffAt_const (fun i => ?_) i
    exact contDiffAt_const.prodMk ((h.contDiffAt i).comp (t, z) contDiffAt_snd)
  mfderiv_eq := by
    filter_upwards [(continuous_snd (X := ℝ)).continuousAt.preimage_mem_nhds (x := (t, z))
      h.mfderiv_eq] with y hy i
    refine (mfderiv_prod_map hθ y _).trans ?_
    rw [T.cylinder_gauge k]
    refine Fin.cases (Prod.ext rfl ?_) (fun i => Prod.ext rfl (hy i)) i
    exact map_zero (mfderiv 𝓘(ℝ, Z) I θ y.2)
  norm_le i l hl := by
    rw [← enorm_le_coe]
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (enorm_iteratedFDeriv_const_le _).trans (le_trans ?_
        (ENNReal.coe_le_coe.2 (le_add_self (a := 1))))
      rw [← ofReal_norm]
      simp
    · have h2 := enorm_iteratedFDeriv_comp_left_snd_le (l := l)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Z) (h.contDiffAt i) t
      exact h2.trans (enorm_le_coe.2 ((h.norm_le i hl).trans le_self_add))

end FurtherProofs.InstantonKnot
