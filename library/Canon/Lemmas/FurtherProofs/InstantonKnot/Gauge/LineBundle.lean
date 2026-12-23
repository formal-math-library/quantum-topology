/-
Complex line bundles with connections, in frames that need not be continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Line
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ProductFrame
import Mathlib.Analysis.Complex.Isometry

/-!
# Complex line bundles

The gauges of a complex line bundle with a metric connection are phases, and its potentials are
imaginary numbers.  The line bundle `L` gives the bundle `ℂ + L j` of quaternion algebras, whose
imaginary part is the sum of a trivial line and of `L`.

## Main definitions

* `FurtherProofs.InstantonKnot.LineBundle T`: a line bundle.
* `FurtherProofs.InstantonKnot.LineBundle.toMetricBundle`: its sections as functions.
* `FurtherProofs.InstantonKnot.LineBundle.toQuaternionBundle`: the bundle of quaternion algebras.
* `FurtherProofs.InstantonKnot.LineBundle.prod`: the product of two line bundles over the product
  of their bases.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ}

/-- A complex line bundle with a metric connection over a Riemannian manifold.  Its fibres are
identified with `ℂ`, without continuity: `phase k` is the rotation from the identification to the
gauge `k`, and `rate k i` times the imaginary unit is the potential along the `i`-th vector of the
frame. -/
structure LineBundle (T : MetricFrame I M n) where
  /-- The rotation from the identification of the fibre to the gauge. -/
  phase : T.Index → M → Circle
  measurable_phase (k : T.Index) : @Measurable M ℂ (borel M) (borel ℂ) fun x => phase k x
  contMDiffOn_phase (k l : T.Index) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞
    (fun x => ((phase k x / phase l x : Circle) : ℂ)) (T.source k ∩ T.source l)
  /-- The potential of the connection in the gauge. -/
  rate : T.Index → Fin n → M → ℝ
  contMDiffOn_rate (k : T.Index) (i : Fin n) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => ∑ j, T.turn k x i j * rate k j x) (T.source k)
  /-- The law of the change of gauge. -/
  frameDeriv_phase (k l : T.Index) (i : Fin n) (x : M) : x ∈ T.source k → x ∈ T.source l →
    frameDeriv T.frame i (fun y => ((phase k y / phase l y : Circle) : ℂ)) x =
      ((rate l i x - rate k i x : ℝ) : ℂ) * Complex.I * ((phase k x / phase l x : Circle) : ℂ)

/-- The quaternion `w j` of a complex number `w`. -/
def timesJ : ℂ →ₗ[ℝ] ℍ[ℝ] where
  toFun := ofPair 0
  map_add' w w' := by ext <;> simp
  map_smul' r w := by ext <;> simp

/-- The complex number `w` of the quaternion `z + w j`. -/
def partJ : ℍ[ℝ] →ₗ[ℝ] ℂ where
  toFun p := ⟨p.imJ, p.imK⟩
  map_add' p q := by apply Complex.ext <;> simp
  map_smul' r p := by apply Complex.ext <;> simp

theorem lineTurn_timesJ (c : Circle) (w : ℂ) : lineTurn c (timesJ w) = timesJ (c * w) := rfl

theorem partJ_lineTurn (c : Circle) (p : ℍ[ℝ]) : partJ (lineTurn c p) = c * partJ p := rfl

/-- The quaternion `c w j` as a linear function of `c`. -/
private def timesPart (p : ℍ[ℝ]) : ℂ →L[ℝ] ℍ[ℝ] :=
  timesJ.toContinuousLinearMap ∘L (ContinuousLinearMap.mul ℝ ℂ).flip (partJ p)

private theorem lineTurn_eq (p : ℍ[ℝ]) (c : Circle) :
    lineTurn c p = timesPart p c + ofPair ⟨p.re, p.imI⟩ 0 := by
  have h : timesPart p c = ofPair 0 (c * partJ p) := rfl
  rw [h, lineTurn_apply]
  ext <;> simp [partJ]

variable {T : MetricFrame I M n}

namespace LineBundle

variable (L : LineBundle T)

private theorem mdifferentiableAt_phase {k l : T.Index} {x : M} (hk : x ∈ T.source k)
    (hl : x ∈ T.source l) : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun y => ((L.phase k y / L.phase l y : Circle) : ℂ)) x :=
  ((L.contMDiffOn_phase k l).contMDiffAt (((T.isOpen_source k).inter
    (T.isOpen_source l)).mem_nhds ⟨hk, hl⟩)).mdifferentiableAt (by simp)

private theorem rotation_rotation_symm (k l : T.Index) (x : M) (p : ℂ) :
    rotation (L.phase k x) ((rotation (L.phase l x)).symm p) =
      ((L.phase k x / L.phase l x : Circle) : ℂ) * p := by
  rw [rotation_symm, rotation_apply, rotation_apply, ← mul_assoc, ← Circle.coe_mul,
    ← div_eq_mul_inv]

/-- **The sections of a line bundle** as complex functions. -/
def toMetricBundle : MetricBundle T ℂ where
  turn k x := rotation (L.phase k x)
  measurable_turn k p := by
    borelize M
    have h := L.measurable_phase k
    rw [← BorelSpace.measurable_eq (α := ℂ)] at h ⊢
    exact h.mul_const p
  contMDiffOn_turn k l p :=
    (((ContinuousLinearMap.mul ℝ ℂ).flip p).contMDiff.comp_contMDiffOn
      (L.contMDiffOn_phase k l)).congr fun x _ => L.rotation_rotation_symm k l x p
  form k i x := L.rate k i x • LinearMap.mulLeft ℝ Complex.I
  contMDiffOn_form k i p := by
    refine ((L.contMDiffOn_rate k i).smul (contMDiffOn_const (c := Complex.I * p))).congr
      fun x _ => ?_
    simp [Finset.sum_smul, mul_assoc]
  inner_form k i x p q := by
    simp [Complex.inner]
    ring
  turn_form k l i x p hk hl := by
    simp only [L.rotation_rotation_symm]
    have h := frameDeriv_clm_apply T.frame i ((ContinuousLinearMap.mul ℝ ℂ).flip p)
      (L.mdifferentiableAt_phase hk hl)
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply'] at h
    rw [h, L.frameDeriv_phase k l i x hk hl]
    simp
    ring

private theorem lineTurn_lineTurn_symm (k l : T.Index) (x : M) (p : ℍ[ℝ]) :
    lineTurn (L.phase k x) ((lineTurn (L.phase l x)).symm p) =
      lineTurn (L.phase k x / L.phase l x) p := by
  have h : (lineTurn (L.phase l x)).symm p = lineTurn (L.phase l x)⁻¹ p := by
    rw [LinearIsometryEquiv.symm_apply_eq, lineTurn_lineTurn, mul_inv_cancel]
    ext <;> simp [lineTurn_apply]
  rw [h, lineTurn_lineTurn, div_eq_mul_inv]

/-- **The bundle `ℂ + L j` of quaternion algebras** of a line bundle `L`. -/
def toQuaternionBundle : QuaternionBundle T where
  turn k x := lineTurn (L.phase k x)
  measurable_turn k p := by
    borelize M ℍ[ℝ]
    have h := L.measurable_phase k
    rw [← BorelSpace.measurable_eq (α := ℂ)] at h
    simp only [lineTurn_eq]
    exact ((timesPart p).continuous.measurable.comp h).add_const _
  contMDiffOn_turn k l p := by
    simp only [L.lineTurn_lineTurn_symm, lineTurn_eq]
    exact ((timesPart p).contMDiff.comp_contMDiffOn (L.contMDiffOn_phase k l)).add contMDiffOn_const
  form k i x := L.rate k i x • timesJ ∘ₗ LinearMap.mulLeft ℝ Complex.I ∘ₗ partJ
  contMDiffOn_form k i p := by
    refine ((L.contMDiffOn_rate k i).smul (contMDiffOn_const
      (c := timesJ (Complex.I * partJ p)))).congr fun x _ => ?_
    simp [Finset.sum_smul, smul_smul]
  inner_form k i x p q := by
    simp [Quaternion.inner_def, timesJ, partJ]
    ring
  turn_form k l i x p hk hl := by
    have h1 := L.mdifferentiableAt_phase hk hl
    have h2 := frameDeriv_fun_add T.frame i ((timesPart p).mdifferentiableAt.comp x h1)
      (mdifferentiableAt_const (c := ofPair ⟨p.re, p.imI⟩ 0))
    have h3 := frameDeriv_clm_apply T.frame i (timesPart p) h1
    rw [L.frameDeriv_phase k l i x hk hl] at h3
    simp only [L.lineTurn_lineTurn_symm]
    simp only [lineTurn_eq p]
    refine Eq.trans ?_ (congrArg (· + _) (h2.trans (congrArg₂ (· + ·) h3
      (frameDeriv_fun_const T.frame i _ x))).symm)
    rw [← lineTurn_eq]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_smul,
      lineTurn_timesJ, partJ_lineTurn, add_zero]
    show _ = timesJ (_ * partJ p) + _
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [Complex.real_smul]
    push_cast
    ring
  turn_mul k x p q := lineTurn_mul _ p q
  form_mul k i x p q := by
    ext <;> simp [timesJ, partJ] <;> ring

section Prod

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {m : ℕ} {T' : MetricFrame I' N m} (L' : LineBundle T')

/-- **The product of two line bundles** over the product of their bases. -/
def prod : LineBundle (T.prod T') where
  phase k p := L.phase k.1 p.1 * L'.phase k.2 p.2
  measurable_phase k := by
    borelize (M × N)
    have h1 := @Measurable.comp _ _ _ (borel _) (borel M) (borel _) _ _ (L.measurable_phase k.1)
      (@Continuous.borel_measurable (M × N) M _ _ _ continuous_fst)
    have h2 := @Measurable.comp _ _ _ (borel _) (borel N) (borel _) _ _ (L'.measurable_phase k.2)
      (@Continuous.borel_measurable (M × N) N _ _ _ continuous_snd)
    rw [← BorelSpace.measurable_eq (α := ℂ)] at h1 h2 ⊢
    simp only [Circle.coe_mul]
    exact h1.mul h2
  contMDiffOn_phase k l := by
    have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => z.1 * z.2 := contDiff_mul
    refine (h1.contMDiff.comp_contMDiffOn (((L.contMDiffOn_phase k.1 l.1).comp
      contMDiff_fst.contMDiffOn fun p hp => ⟨hp.1.1, hp.2.1⟩).prodMk_space
        ((L'.contMDiffOn_phase k.2 l.2).comp contMDiff_snd.contMDiffOn
          fun p hp => ⟨hp.1.2, hp.2.2⟩))).congr fun p _ => ?_
    rw [mul_div_mul_comm, Circle.coe_mul]
    rfl
  rate k := Fin.append (fun i p => L.rate k.1 i p.1) fun j p => L'.rate k.2 j p.2
  contMDiffOn_rate k i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine ((L.contMDiffOn_rate k.1 i).comp contMDiff_fst.contMDiffOn fun p hp => hp.1).congr
        fun p _ => ?_
      simp [Fin.sum_univ_add, MetricFrame.prod]
    · refine ((L'.contMDiffOn_rate k.2 j).comp contMDiff_snd.contMDiffOn fun p hp => hp.2).congr
        fun p _ => ?_
      simp [Fin.sum_univ_add, MetricFrame.prod]
  frameDeriv_phase k l i p hk hl := by
    have h1 := L.mdifferentiableAt_phase hk.1 hl.1
    have h2 := L'.mdifferentiableAt_phase hk.2 hl.2
    have h3 : MDifferentiableAt (I.prod I') 𝓘(ℝ, ℂ) (fun q : M × N =>
        ((L.phase k.1 q.1 / L.phase l.1 q.1 : Circle) : ℂ) *
          ((L'.phase k.2 q.2 / L'.phase l.2 q.2 : Circle) : ℂ)) p :=
      (h1.comp p mdifferentiableAt_fst).mul (h2.comp p mdifferentiableAt_snd)
    simp only [mul_div_mul_comm, Circle.coe_mul]
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine (frameDeriv_productFrame_castAdd h3 i).trans
        ((frameDeriv_clm_apply T.frame i ((ContinuousLinearMap.mul ℝ ℂ).flip
          ((L'.phase k.2 p.2 / L'.phase l.2 p.2 : Circle) : ℂ)) h1).trans ?_)
      rw [L.frameDeriv_phase _ _ i _ hk.1 hl.1]
      simp
      ring
    · refine (frameDeriv_productFrame_natAdd h3 j).trans
        ((frameDeriv_clm_apply T'.frame j (ContinuousLinearMap.mul ℝ ℂ
          ((L.phase k.1 p.1 / L.phase l.1 p.1 : Circle) : ℂ)) h2).trans ?_)
      rw [L'.frameDeriv_phase _ _ j _ hk.2 hl.2]
      simp
      ring

end Prod

end LineBundle

end FurtherProofs.InstantonKnot
