/-
An isomorphism of bundles, read in local gauges along a chart.
-/
import Canon.Lemmas.Gauge.ChartBridge.GaugedForm
import Canon.Lemmas.Gauge.ChartBridge.PullbackForm
import Canon.Lemmas.Gauge.EnergyQuantization.Quantization

/-!
# An isomorphism in local gauges

An isomorphism of `P'` with `P` over `O` becomes, in local gauges `σ` of `P` and `σ'` of `P'` over
`U`, a map `u` of `U ∩ O` to the group.  Where the pull-backs of connections `A k` converge
smoothly to `A'`, the transforms by these maps of the forms of `A k` in `σ` converge with all
derivatives to the form of `A'` in `σ'`.

## Main definitions

* `Gauge.EnergyQuantization.gaugeMap`: the map `u`.

## Main results

* `Gauge.EnergyQuantization.tendstoNear_gaugeAct_gaugeMap`: the convergence.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec pd)
open Gauge.ChartBridge Gauge.RadialGauge SmoothConvergence

set_option maxSynthPendingDepth 3

noncomputable section

universe w w'

namespace Gauge.EnergyQuantization

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)}
  {P' : MatrixBundle.{w'} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} {U O : Set M}
  {σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ} {σ' : P'.ι → M → Matrix (Fin 2) (Fin 2) ℂ}

/-- The map that carries the local gauge `σ` of `P` to the image of the local gauge `σ'` of `P'`
under an isomorphism. -/
def gaugeMap (Φ : MatrixBundle.IsomorphismOn P' P O) (σ : P.ι → M → Matrix (Fin 2) (Fin 2) ℂ)
    (σ' : P'.ι → M → Matrix (Fin 2) (Fin 2) ℂ) (y : M) : Matrix (Fin 2) (Fin 2) ℂ :=
  σ (P.exists_mem y).choose y * Φ.toFun (P.exists_mem y).choose (P'.exists_mem y).choose y *
    star (σ' (P'.exists_mem y).choose y)

/-- Elements of the special unitary group are unitary. -/
theorem mem_unitary {x : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : x ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  (Matrix.mem_specialUnitaryGroup_iff.1 hx).1

/-- In the special unitary group the inverse is the adjoint. -/
theorem ringInverse_eq_star {x : Matrix (Fin 2) (Fin 2) ℂ}
    (hx : x ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : x⁻¹ʳ = star x :=
  Ring.inverse_unit (⟨x, star x, (Unitary.mem_iff.1 (mem_unitary hx)).2,
    (Unitary.mem_iff.1 (mem_unitary hx)).1⟩ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ)

/-- The map is computed in any members of the covers. -/
theorem gaugeMap_eq (Φ : MatrixBundle.IsomorphismOn P' P O) (hσ : P.IsLocalGauge U σ)
    (hσ' : P'.IsLocalGauge U σ') {y : M} (hy : y ∈ U ∩ O) {i : P.ι} {a : P'.ι}
    (hi : y ∈ P.baseSet i) (ha : y ∈ P'.baseSet a) :
    gaugeMap Φ σ σ' y = σ i y * Φ.toFun i a y * star (σ' a y) := by
  unfold gaugeMap
  generalize (P.exists_mem y).choose_spec = hj
  revert hj
  generalize (P.exists_mem y).choose = j
  intro hj
  generalize (P'.exists_mem y).choose_spec = hb
  revert hb
  generalize (P'.exists_mem y).choose = b
  intro hb
  rw [Φ.compatible i j a b y ⟨⟨⟨hi, hj⟩, ha, hb⟩, hy.2⟩, ← hσ'.mul_eq a b y ⟨hy.1, ha, hb⟩,
    star_mul]
  simp only [mul_assoc]
  rw [← mul_assoc (P'.transition a b y) (star (P'.transition a b y)),
    (Unitary.mem_iff.1 (mem_unitary (P'.transition_mem a b y ⟨ha, hb⟩))).2, one_mul,
    ← mul_assoc (σ j y) (P.transition j i y), hσ.mul_eq j i y ⟨hy.1, hj, hi⟩]

/-- The map has values in the group. -/
theorem gaugeMap_mem (Φ : MatrixBundle.IsomorphismOn P' P O) (hσ : P.IsLocalGauge U σ)
    (hσ' : P'.IsLocalGauge U σ') {y : M} (hy : y ∈ U ∩ O) :
    gaugeMap Φ σ σ' y ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  obtain ⟨i, hi⟩ := P.exists_mem y
  obtain ⟨a, ha⟩ := P'.exists_mem y
  rw [gaugeMap_eq Φ hσ hσ' hy hi ha]
  exact mul_mem (mul_mem (hσ.mem i y ⟨hy.1, hi⟩) (Φ.mem i a y ⟨⟨hi, ha⟩, hy.2⟩))
    (Matrix.star_mem_specialUnitary (hσ'.mem a y ⟨hy.1, ha⟩))

variable {e : OpenPartialHomeomorph M (Space 4)}

/-- The map is smooth in the coordinates of a smooth chart. -/
theorem contDiffAt_gaugeMap (he : IsSmoothChart e) (hU : IsOpen U) (hO : IsOpen O)
    (Φ : MatrixBundle.IsomorphismOn P' P O) (hσ : P.IsLocalGauge U σ)
    (hσ' : P'.IsLocalGauge U σ') {z : Space 4} (hz : z ∈ e.target) (hy : e.symm z ∈ U ∩ O) :
    ContDiffAt ℝ ∞ (fun w => gaugeMap Φ σ σ' (e.symm w)) z := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  obtain ⟨a, ha⟩ := P'.exists_mem (e.symm z)
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hUa := hU.inter (P'.isOpen_baseSet a)
  have hUO := ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter hO
  refine (((he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz ⟨hy.1, hi⟩).mul
    (he.contDiffAt_comp_symm hUO (Φ.smoothOn i a) hz ⟨⟨hi, ha⟩, hy.2⟩)).mul
      (contDiff_star.contDiffAt.comp z
        (he.contDiffAt_comp_symm hUa (hσ'.contMDiffOn a) hz ⟨hy.1, ha⟩))).congr_of_eventuallyEq ?_
  filter_upwards [(e.symm.isOpen_inter_preimage ((hU.inter hO).inter
    ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)))).mem_nhds ⟨hz, hy, hi, ha⟩] with w hw
  exact gaugeMap_eq Φ hσ hσ' hw.2.1 hw.2.2.1 hw.2.2.2

/-- **The transform of the form in the first gauge is the form of the pull-back in the second.** -/
theorem gaugeAct_gaugeMap (he : IsSmoothChart e) (hU : IsOpen U) (hO : IsOpen O)
    (Φ : MatrixBundle.IsomorphismOn P' P O) (A : P.Connection) (hσ : P.IsLocalGauge U σ)
    (hσ' : P'.IsLocalGauge U σ') {z : Space 4} (hz : z ∈ e.target) (hy : e.symm z ∈ U ∩ O)
    {i : P.ι} {a : P'.ι} (hi : e.symm z ∈ P.baseSet i) (ha : e.symm z ∈ P'.baseSet a)
    (p : Fin 4) :
    gaugeAct (fun w => gaugeMap Φ σ σ' (e.symm w)) (coordGaugedForm A σ e) p z =
      transformed (fun w => star (σ' a (e.symm w))) (coordForm e (Φ.pullbackForm A i a) p)
        (basisVec p) z := by
  have hUi := hU.inter (P.isOpen_baseSet i)
  have hUa := hU.inter (P'.isOpen_baseSet a)
  have hUO := ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)).inter hO
  set s := fun w => σ i (e.symm w)
  set h := fun w => Φ.toFun i a (e.symm w)
  set t := fun w => star (σ' a (e.symm w))
  have hs : DifferentiableAt ℝ s z :=
    (he.contDiffAt_comp_symm hUi (hσ.contMDiffOn i) hz ⟨hy.1, hi⟩).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ h z :=
    (he.contDiffAt_comp_symm hUO (Φ.smoothOn i a) hz ⟨⟨hi, ha⟩, hy.2⟩).differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t z :=
    ((he.contDiffAt_comp_symm hUa (hσ'.contMDiffOn a) hz ⟨hy.1, ha⟩).differentiableAt
      (by simp)).star
  have hev : (fun w => gaugeMap Φ σ σ' (e.symm w)) =ᶠ[𝓝 z] fun w => s w * h w * t w :=
    eventually_of_mem ((e.symm.isOpen_inter_preimage ((hU.inter hO).inter
      ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)))).mem_nhds ⟨hz, hy, hi, ha⟩)
      fun w hw => gaugeMap_eq Φ hσ hσ' hw.2.1 hw.2.2.1 hw.2.2.2
  have hsu : ∀ w ∈ e.target ∩ e.symm ⁻¹' (U ∩ P.baseSet i),
      s w ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun w hw => mem_unitary (hσ.mem i _ hw.2)
  have hzi : z ∈ e.target ∩ e.symm ⁻¹' (U ∩ P.baseSet i) := ⟨hz, hy.1, hi⟩
  have hds := fderiv_star_apply_of_unitary (e.symm.isOpen_inter_preimage hUi) hs hsu hzi
    (basisVec p)
  have hss := (Unitary.mem_iff.1 (hsu z hzi)).1
  have hinv : (Φ.toFun i a (e.symm z))⁻¹ʳ = star (h z) :=
    ringInverse_eq_star (Φ.mem i a _ ⟨⟨hi, ha⟩, hy.2⟩)
  rw [gaugeAct, coordGaugedForm_eq (fun _ => mem_unitary) he A hU hσ hz hy.1 hi, pd, hev.fderiv_eq,
    show gaugeMap Φ σ σ' (e.symm z) = s z * h z * t z from hev.self_of_nhds,
    fderiv_mul_apply (a := fun w => s w * h w) (hs.mul hh) ht, fderiv_mul_apply hs hh]
  simp only [transformed, coordForm_pullbackForm he hO Φ A i a p hz ⟨⟨hi, ha⟩, hy.2⟩, hinv]
  change star (s z * h z * t z) * (star (star (s z)) * coordForm e (A.form i) p z * star (s z) +
      star (star (s z)) * fderiv ℝ (fun w => star (s w)) z (basisVec p)) * (s z * h z * t z) +
      star (s z * h z * t z) * (s z * h z * fderiv ℝ t z (basisVec p) +
        (s z * fderiv ℝ h z (basisVec p) + fderiv ℝ s z (basisVec p) * h z) * t z) =
    star (t z) * (star (h z) * (coordForm e (A.form i) p z * h z) +
      star (h z) * fderiv ℝ h z (basisVec p)) * t z + star (t z) * fderiv ℝ t z (basisVec p)
  have hhh : star (h z) * h z = 1 :=
    (Unitary.mem_iff.1 (mem_unitary (Φ.mem i a _ ⟨⟨hi, ha⟩, hy.2⟩))).1
  have c1 : ∀ x, star (s z) * (s z * x) = x := fun x => by rw [← mul_assoc, hss, one_mul]
  have c2 : ∀ x, star (h z) * (h z * x) = x := fun x => by rw [← mul_assoc, hhh, one_mul]
  rw [hds]
  simp only [star_mul, star_star, mul_add, add_mul, mul_neg, neg_mul, mul_assoc, c1, c2]
  abel

/-- **Convergence in gauges.** -/
theorem tendstoNear_gaugeAct_gaugeMap (he : IsSmoothChart e) (hU : IsOpen U) (hO : IsOpen O)
    {Φ : ℕ → MatrixBundle.IsomorphismOn P' P O} {A : ℕ → P.Connection} {A' : P'.Connection}
    (hconv : MatrixBundle.IsomorphismOn.ConvergesSmoothly Φ A A') (hσ : P.IsLocalGauge U σ)
    (hσ' : P'.IsLocalGauge U σ') (p : Fin 4) {z : Space 4} (hz : z ∈ e.target)
    (hy : e.symm z ∈ U ∩ O) :
    TendstoNear atTop
      (fun k => gaugeAct (fun w => gaugeMap (Φ k) σ σ' (e.symm w)) (coordGaugedForm (A k) σ e) p)
      (coordGaugedForm A' σ' e p) z := by
  obtain ⟨i, hi⟩ := P.exists_mem (e.symm z)
  obtain ⟨a, ha⟩ := P'.exists_mem (e.symm z)
  set W := e.target ∩ e.symm ⁻¹' (U ∩ O ∩ (P.baseSet i ∩ P'.baseSet a))
  have hW : IsOpen W := e.symm.isOpen_inter_preimage
    ((hU.inter hO).inter ((P.isOpen_baseSet i).inter (P'.isOpen_baseSet a)))
  have hzW : z ∈ W := ⟨hz, hy, hi, ha⟩
  set t := fun w => star (σ' a (e.symm w))
  have ht : ContDiffOn ℝ ∞ t W := fun w hw => (contDiff_star.contDiffAt.comp w
    (he.contDiffAt_comp_symm (hU.inter (P'.isOpen_baseSet a)) (hσ'.contMDiffOn a) hw.1
      ⟨hw.2.1.1, hw.2.2.2⟩)).contDiffWithinAt
  have key := ((tendstoNear_coordForm_pullbackForm he hO hconv i a p hz ⟨⟨hi, ha⟩, hy.2⟩).prodMk
    ((tendstoNear_const (l := atTop) (g := t) hW hzW ht).prodMk
      (tendstoNear_const (l := atTop) (g := fun w => fderiv ℝ t w (basisVec p)) hW hzW
        ((ht.fderiv_of_isOpen hW (by simp)).clm_apply contDiffOn_const)))).comp isOpen_univ
    (Φ := fun q : Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ =>
      star q.2.1 * q.1 * q.2.1 + star q.2.1 * q.2.2)
    ((((contDiff_star.comp contDiff_snd.fst).mul contDiff_fst).mul contDiff_snd.fst).add
      ((contDiff_star.comp contDiff_snd.fst).mul contDiff_snd.snd)).contDiffOn (mem_univ _)
  refine key.congr (hW.mem_nhds hzW) (Eventually.of_forall fun k w hw => ?_) fun w hw => ?_
  · exact gaugeAct_gaugeMap he hU hO (Φ k) (A k) hσ hσ' hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 p
  · exact coordGaugedForm_eq (fun _ => mem_unitary) he A' hU hσ' hw.1 hw.2.1.1 hw.2.2.2 p

/-- The convergence is uniform, with first derivatives, on compact sets of coordinates. -/
theorem tendstoUniformlyOn_gaugeAct_gaugeMap (he : IsSmoothChart e) (hU : IsOpen U)
    (hO : IsOpen O) {Φ : ℕ → MatrixBundle.IsomorphismOn P' P O} {A : ℕ → P.Connection}
    {A' : P'.Connection} (hconv : MatrixBundle.IsomorphismOn.ConvergesSmoothly Φ A A')
    (hσ : P.IsLocalGauge U σ) (hσ' : P'.IsLocalGauge U σ') {K : Set (Space 4)} (hK : IsCompact K)
    (hKU : K ⊆ e.target ∩ e.symm ⁻¹' (U ∩ O)) (p : Fin 4) :
    TendstoUniformlyOn
        (fun k => gaugeAct (fun w => gaugeMap (Φ k) σ σ' (e.symm w)) (coordGaugedForm (A k) σ e) p)
        (coordGaugedForm A' σ' e p) atTop K ∧
      ∀ q, TendstoUniformlyOn
        (fun k => fun w => pd q (gaugeAct (fun w => gaugeMap (Φ k) σ σ' (e.symm w))
          (coordGaugedForm (A k) σ e) p) w)
        (fun w => pd q (coordGaugedForm A' σ' e p) w) atTop K := by
  have h := fun z (hz : z ∈ K) =>
    tendstoNear_gaugeAct_gaugeMap he hU hO hconv hσ hσ' p (hKU hz).1 (hKU hz).2
  have hW : IsOpen (e.target ∩ e.symm ⁻¹' (U ∩ O)) :=
    e.symm.isOpen_inter_preimage (hU.inter hO)
  refine ⟨Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_,
    fun q => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  · filter_upwards [eventually_norm_iteratedFDeriv_lt hK h 0 hε] with k hk z hz
    rw [dist_eq_norm, ← norm_neg, neg_sub]
    simpa only [norm_iteratedFDeriv_zero, Pi.sub_apply] using hk z hz
  · filter_upwards [eventually_norm_iteratedFDeriv_lt hK h 1
      (div_pos hε (zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg (basisVec q)))))]
      with k hk z hz
    have hd : DifferentiableAt ℝ (gaugeAct (fun w => gaugeMap (Φ k) σ σ' (e.symm w))
        (coordGaugedForm (A k) σ e) p) z := by
      have hu : ContDiffOn ℝ ∞ (fun w => gaugeMap (Φ k) σ σ' (e.symm w))
          (e.target ∩ e.symm ⁻¹' (U ∩ O)) := fun w hw =>
        (contDiffAt_gaugeMap he hU hO (Φ k) hσ hσ' hw.1 hw.2).contDiffWithinAt
      have hs := (contDiff_star (𝔸 := Matrix (Fin 2) (Fin 2) ℂ)).comp_contDiffOn hu
      have := ((hs.mul ((contDiffOn_coordGaugedForm (fun _ => mem_unitary) he (A k) hU hσ p).mono
        fun w hw => ⟨hw.1, hw.2.1⟩)).mul hu).add (hs.mul (contDiffOn_pd hW (hu.of_le (by simp)) p))
      exact (this.contDiffAt (hW.mem_nhds (hKU hz))).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (coordGaugedForm A' σ' e p) z :=
      ((contDiffOn_coordGaugedForm (fun _ => mem_unitary) he A' hU hσ' p).contDiffAt
        ((e.symm.isOpen_inter_preimage hU).mem_nhds ⟨(hKU hz).1, (hKU hz).2.1⟩)).differentiableAt
          (by simp)
    have h1 := hk z hz
    rw [norm_iteratedFDeriv_one, fderiv_sub hd hd'] at h1
    rw [dist_eq_norm, ← norm_neg, neg_sub, pd, pd, ← _root_.sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans_lt
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)).trans_lt ?_)
    exact (lt_div_iff₀ (zero_lt_one.trans_le (le_add_of_nonneg_right (norm_nonneg _)))).1 h1

end Gauge.EnergyQuantization

end
