/-
The covariant operators on forms in orbifold frames commute with the changes of charts.
-/
import Mathlib.Analysis.Matrix.PosDef
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ThreeJacobian
import Canon.Lemmas.GaugeAnalysis.BifoldSigns
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra

/-!
# Covariance of the operators on forms of a bifold

For a connection of a bifold bundle the covariant derivative, the covariant curl and, on an
oriented atlas with a metric, the Hodge star and the formal adjoint of the covariant derivative
carry smooth forms to smooth forms, once they are cut down to the domains of the charts.

## Main results

* `GaugeAnalysis.isOneForm_covDeriv`, `GaugeAnalysis.isTwoForm_covCurl`.
* `GaugeAnalysis.isOneForm_starTwo`, `GaugeAnalysis.isZeroForm_covAdjoint`.
-/

open Filter Set InstantonWeb Matrix
open scoped Topology ContDiff Manifold Matrix

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- The adjoint of a multiple of an endomorphism. -/
theorem star_smul_end3 (c : ℝ) (a : End3) : star (c • a) = c • star a :=
  map_smul (starL' ℝ : End3 ≃L[ℝ] End3) c a

/-- The adjoint of the zero endomorphism. -/
theorem star_zero_end3 : star (0 : End3) = 0 :=
  map_zero (starL' ℝ : End3 ≃L[ℝ] End3)

/-- The adjoint of a difference of endomorphisms. -/
theorem star_sub_end3 (a b : End3) : star (a - b) = star a - star b :=
  map_sub (starL' ℝ : End3 ≃L[ℝ] End3) a b

/-- The adjoint of a negative. -/
theorem star_neg_end3 (a : End3) : star (-a) = -star a :=
  map_neg (starL' ℝ : End3 ≃L[ℝ] End3) a

/-- The adjoint of a finite sum of endomorphisms. -/
theorem star_sum_end3 {ι : Type*} (s : Finset ι) (a : ι → End3) :
    star (∑ k ∈ s, a k) = ∑ k ∈ s, star (a k) :=
  map_sum (starL' ℝ : End3 ≃L[ℝ] End3) a s

/-- Zero times an endomorphism. -/
theorem zero_smul_end3 (a : End3) : (0 : ℝ) • a = 0 :=
  zero_smul ℝ a

/-- A product of two negatives. -/
theorem neg_mul_neg_end3 (a b : End3) : -a * -b = a * b :=
  neg_mul_neg a b

/-- A rotation cancels on the left. -/
theorem rotation_left_cancel {h a b : End3} (hh : IsRotation h) (e : h * a = h * b) : a = b := by
  simpa [← mul_assoc, hh.1] using congrArg (star h * ·) e

/-- Along a change of charts near a free point the changes of frames form a smooth field of
rotations. -/
theorem exists_frameChange (P : BifoldBundle A) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) :
    ∃ h : Coord n → End3, ContDiffAt ℝ ∞ h r ∧
      ∀ᶠ y in 𝓝 r, y ∈ U ∧ IsFree (A.axes i) y ∧ h y = P.transition i j y (ψ y) := by
  obtain ⟨h, hh, he⟩ := P.exists_extension i j U ψ hl
  refine ⟨h, hh.contDiffAt (hl.1.mem_nhds hr), ?_⟩
  filter_upwards [hl.1.mem_nhds hr, (isOpen_setOf_isFree _).mem_nhds hf]
      with y hy hyf
  exact ⟨hy, hyf, he y hy hyf⟩

/-- The change of frames at a free point is a rotation. -/
theorem isRotation_lift (P : BifoldBundle A) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U)
    (hf : IsFree (A.axes i) r) : IsRotation (P.transition i j r (ψ r)) := by
  refine P.isRotation i j r (ψ r) ⟨hl.2.1 hr, hf⟩ ⟨hl.2.2.1 hr, ?_⟩ (hl.2.2.2.2 r hr).symm
  by_contra h
  exact (A.chart_mem_iff i r (hl.2.1 hr)).1
    ((hl.2.2.2.2 r hr) ▸ (A.chart_mem_iff j (ψ r) (hl.2.2.1 hr)).2 h) hf

/-- A field that is skew everywhere has a skew partial derivative. -/
theorem star_pderiv {μ : Fin n} {f : Coord n → End3} (hf : ∀ y, star (f y) = -f y) (x : Coord n) :
    star (pderiv μ f x) = -pderiv μ f x := by
  rw [← pderiv_star, show (fun y => star (f y)) = fun y => -f y from funext hf, pderiv, pderiv,
    fderiv_fun_neg]
  rfl

/-- The covariant derivative of a skew field along a skew connection is skew. -/
theorem star_covAt {B : Coord n → Fin n → End3} {μ : Fin n} {f : Coord n → End3}
    (hB : ∀ y ν, star (B y ν) = -B y ν) (hf : ∀ y, star (f y) = -f y) (x : Coord n) :
    star (covAt B μ f x) = -covAt B μ f x := by
  rw [covAt, star_add_end3, star_sub_end3, star_mul, star_mul, star_pderiv hf, hB, hf, neg_mul_neg_end3,
    neg_mul_neg_end3]
  abel

/-- The covariant derivative of a smooth field along a smooth connection is smooth. -/
theorem contDiffOn_covAt {B : Coord n → Fin n → End3} {μ : Fin n} {f : Coord n → End3}
    {s : Set (Coord n)} (hs : IsOpen s) (hB : ContDiffOn ℝ ∞ (fun y => B y μ) s)
    (hf : ContDiffOn ℝ ∞ f s) : ContDiffOn ℝ ∞ (covAt B μ f) s :=
  ((hf.fderiv_of_isOpen hs le_rfl).clm_apply contDiffOn_const).add
    ((hB.mul hf).sub (hf.mul hB))

variable {P : BifoldBundle A} {B : FrameOneForm A}

/-- The connection law at a free point, in the form that `GaugeAnalysis.covAt_pullback` asks. -/
theorem connection_law (hB : P.IsConnection B) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) {r : Coord n} {h : Coord n → End3}
    (he : ∀ᶠ y in 𝓝 r, y ∈ U ∧ IsFree (A.axes i) y ∧ h y = P.transition i j y (ψ y)) (μ : Fin n) :
    (∑ ν, jacobian ψ r ν μ • B j (ψ r) ν) * h r = h r * B i r μ - pderiv μ h r := by
  obtain ⟨hr, hf, e⟩ := he.self_of_nhds
  rw [e, hB.2.2.2 i j U ψ hl r hr hf μ, pderiv_congr (he.mono fun y hy => hy.2.2)]

/-- The covariant derivative of a section is a 1-form. -/
theorem isOneForm_covDeriv (hB : P.IsConnection B) {γ : FrameZeroForm A} (hγ : P.IsZeroForm γ) :
    P.IsOneForm fun i => (A.domain i).indicator (covDeriv B γ i) := by
  classical
  have hval : ∀ i x μ, x ∈ A.domain i → (A.domain i).indicator (covDeriv B γ i) x μ =
      covAt (B i) μ (γ i) x := fun i x μ hx => by rw [indicator_of_mem hx]; rfl
  refine ⟨fun i μ => ?_, fun i x hx => indicator_of_notMem hx _, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · exact (contDiffOn_covAt (A.isOpen_domain i) (hB.1 i μ) (hγ.1 i)).congr fun x hx => hval i x μ hx
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i x μ hx]
      exact star_covAt (hB.2.2.1 i) (hγ.2.2.1 i) x
    · simp [indicator_of_notMem hx, star_zero_end3]
  · obtain ⟨h, hh, he⟩ := exists_frameChange P hl hr hf
    have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
    have key := covAt_pullback (ι := Unit) (μ := μ) (c := fun _ _ => 1) (φ := fun _ => γ j)
      (hψ.differentiableAt (by simp)) (hh.differentiableAt (by simp))
      (((hγ.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds (hl.2.1 hr))).differentiableAt (by simp))
      (fun _ => differentiableAt_const _)
      (fun _ => (((hγ.1 j).contDiffAt ((A.isOpen_domain j).mem_nhds (hl.2.2.1 hr))).differentiableAt
        (by simp)))
      (connection_law hB hl he μ) (f := γ i) <| he.mono fun y hy => by
        simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, hy.2.2]
        exact hγ.2.2.2 i j U ψ hl y hy.1 hy.2.1
    simp only [hval i r μ (hl.2.1 hr), hval j (ψ r) _ (hl.2.2.1 hr), ← he.self_of_nhds.2.2, key]
    simp [pderiv, zero_smul_end3]

/-- The covariant curl of a 1-form is a 2-form. -/
theorem isTwoForm_covCurl (hB : P.IsConnection B) {b : FrameOneForm A} (hb : P.IsOneForm b) :
    P.IsTwoForm fun i => (A.domain i).indicator (covCurl B b i) := by
  classical
  have hval : ∀ i x μ ν, x ∈ A.domain i → (A.domain i).indicator (covCurl B b i) x μ ν =
      covAt (B i) μ (fun y => b i y ν) x - covAt (B i) ν (fun y => b i y μ) x :=
    fun i x μ ν hx => by rw [indicator_of_mem hx]; simp only [covCurl, covAt]; abel
  refine ⟨fun i μ ν => ?_, fun i x hx => indicator_of_notMem hx _, fun i x μ ν => ?_,
    fun i x μ ν => ?_, fun i j U ψ hl r hr hf μ ν => ?_⟩
  · exact ((contDiffOn_covAt (A.isOpen_domain i) (hB.1 i μ) (hb.1 i ν)).sub
      (contDiffOn_covAt (A.isOpen_domain i) (hB.1 i ν) (hb.1 i μ))).congr fun x hx => hval i x μ ν hx
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i x μ ν hx]
      rw [star_sub_end3, star_covAt (hB.2.2.1 i) (fun y => hb.2.2.1 i y ν),
        star_covAt (hB.2.2.1 i) (fun y => hb.2.2.1 i y μ)]
      abel
    · simp [indicator_of_notMem hx, star_zero_end3]
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i x μ ν hx, hval i x ν μ hx, neg_sub]
    · simp [indicator_of_notMem hx]
  · obtain ⟨h, hh, he⟩ := exists_frameChange P hl hr hf
    have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
    have key : ∀ a c : Fin n, h r * covAt (B i) a (fun y => b i y c) r =
        (∑ α, (pderiv a (fun y => jacobian ψ y α c) r • b j (ψ r) α +
          jacobian ψ r α c • ∑ β, jacobian ψ r β a • covAt (B j) β (fun y => b j y α) (ψ r))) *
            h r := fun a c =>
      covAt_pullback (c := fun α y => jacobian ψ y α c) (φ := fun α y => b j y α)
        (hψ.differentiableAt (by simp)) (hh.differentiableAt (by simp))
        (((hb.1 i c).contDiffAt ((A.isOpen_domain i).mem_nhds (hl.2.1 hr))).differentiableAt
          (by simp))
        (fun α => (contDiffAt_jacobian hψ α c).differentiableAt (by simp))
        (fun α => (((hb.1 j α).contDiffAt
          ((A.isOpen_domain j).mem_nhds (hl.2.2.1 hr))).differentiableAt (by simp)))
        (connection_law hB hl he a) <| he.mono fun y hy => by
          simp only [hy.2.2]
          exact hb.2.2.2 i j U ψ hl y hy.1 hy.2.1 c
    simp only [hval i r μ ν (hl.2.1 hr), hval j (ψ r) _ _ (hl.2.2.1 hr), ← he.self_of_nhds.2.2]
    rw [mul_sub, key μ ν, key ν μ, ← sub_mul]
    congr 1
    simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul, pderiv_jacobian_comm hψ _ μ ν,
      smul_sub_end3, Finset.sum_sub_distrib]
    rw [add_sub_add_left_eq_sub, Finset.sum_comm]
    simp only [mul_comm]

/-- The volume density of a bifold metric is positive. -/
theorem sqrt_det_pos (g : BifoldMetric A) {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) :
    0 < Real.sqrt (g.gram i x).det :=
  Real.sqrt_pos.2 (Matrix.PosDef.det_pos (g.posDef_gram i x hx))

/-- The volume density of a bifold metric is smooth. -/
theorem contDiffOn_sqrt_det (g : BifoldMetric A) (i : A.Index) :
    ContDiffOn ℝ ∞ (fun x => Real.sqrt (g.gram i x).det) (A.domain i) := by
  refine ContDiffOn.sqrt ?_ fun x hx => (Matrix.PosDef.det_pos (g.posDef_gram i x hx)).ne'
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun k _ => g.contDiffOn_gram i (σ k) k)

/-- The inverse of a bifold metric is smooth. -/
theorem contDiffOn_inv_gram (g : BifoldMetric A) (i : A.Index) (a c : Fin n) :
    ContDiffOn ℝ ∞ (fun x => (g.gram i x)⁻¹ a c) (A.domain i) := by
  classical
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply, Matrix.det_apply']
  refine (ContDiffOn.inv ?_ fun x hx => ?_).mul ?_
  · exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun k _ => g.contDiffOn_gram i (σ k) k)
  · rw [← Matrix.det_apply']
    exact (Matrix.PosDef.det_pos (g.posDef_gram i x hx)).ne'
  · refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => ?_)
    simp only [Matrix.updateRow_apply]
    split
    · exact contDiffOn_const
    · exact g.contDiffOn_gram i (σ k) k

section Three

variable {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E H'} [ChartedSpace H' M]
  {A : BifoldAtlas 3 J' M S} {P : BifoldBundle A} {B : FrameOneForm A} {g : BifoldMetric A}

/-- The Hodge star of a 2-form on an oriented atlas is a 1-form. -/
theorem isOneForm_starTwo (g : BifoldMetric A) (hA : A.IsOriented) {β : FrameTwoForm A}
    (hβ : P.IsTwoForm β) : P.IsOneForm fun i => (A.domain i).indicator (starTwo g β i) := by
  classical
  have hval : ∀ i x μ, x ∈ A.domain i → (A.domain i).indicator (starTwo g β i) x μ =
      (Real.sqrt (g.gram i x).det)⁻¹ • ∑ d, g.gram i x μ d • β i x (d + 1) (d + 2) :=
    fun i x μ hx => by rw [indicator_of_mem hx]; rfl
  refine ⟨fun i μ => ?_, fun i x hx => indicator_of_notMem hx _, fun i x μ => ?_,
    fun i j U ψ hl r hr hf μ => ?_⟩
  · exact (((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne').smul
      (ContDiffOn.sum fun d _ => (g.contDiffOn_gram i μ d).smul (hβ.1 i _ _))).congr
        fun x hx => hval i x μ hx
  · by_cases hx : x ∈ A.domain i
    · simp only [hval i x μ hx, star_smul_end3, star_sum_end3, hβ.2.2.1]
      simp
    · simp [indicator_of_notMem hx, star_zero_end3]
  · set J := jacobian ψ r
    set h := P.transition i j r (ψ r)
    have hJ : 0 < J.det := hA i j U ψ hl r hr
    have hd : ∀ a, β j (ψ r) a a = 0 := fun a => by
      have e : β j (ψ r) a a + β j (ψ r) a a = 0 := eq_neg_iff_add_eq_zero.1 (hβ.2.2.2.1 j _ a a)
      exact (smul_right_injective End3 (two_ne_zero (α := ℝ))).eq_iff.1 (by simpa [two_smul] using e)
    have hlaw : ∀ d : Fin 3, (∑ α, J.adjugate d α • β j (ψ r) (α + 1) (α + 2)) * h =
        h * β i r (d + 1) (d + 2) := fun d => by
      rw [← sum_pullback_pair J _ (fun a c => hβ.2.2.2.1 j _ a c) hd d]
      exact hβ.2.2.2.2 i j U ψ hl r hr hf _ _
    have hg := (g.gram_lift i j U ψ hl r hr).symm
    have hmat : ∀ α, ∑ d, g.gram i r μ d * J.adjugate d α =
        J.det * ∑ ν, J ν μ * g.gram j (ψ r) ν α := fun α => by
      rw [← Matrix.mul_apply, hg, mul_adjugate_pullback]
      simp [J, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply]
    simp only [hval i r μ (hl.2.1 hr), hval j (ψ r) _ (hl.2.2.1 hr), mul_smul_end3, Finset.mul_sum,
      ← hlaw]
    simp only [← smul_mul_end3, ← Finset.sum_mul]
    congr 1
    simp only [Finset.smul_sum, smul_smul]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul]
    congr 1
    simp only [← Finset.mul_sum, hmat]
    rw [hg, sqrt_det_pullback J _ hJ]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    field_simp

/-- The raised components of a 1-form transform by the adjugate of the Jacobian. -/
theorem raised_law (g : BifoldMetric A) (hA : A.IsOriented) {b : FrameOneForm A}
    (hb : P.IsOneForm b) {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) (hf : IsFree (A.axes i) r) (μ : Fin 3) :
    (∑ α, (jacobian ψ r).adjugate μ α • raised g b j α (ψ r)) * P.transition i j r (ψ r) =
      P.transition i j r (ψ r) * raised g b i μ r := by
  set J := jacobian ψ r
  set h := P.transition i j r (ψ r)
  have hJ : 0 < J.det := hA i j U ψ hl r hr
  have hg := (g.gram_lift i j U ψ hl r hr).symm
  have hmat : ∀ β, J.det * ∑ ν, (g.gram i r)⁻¹ μ ν * J β ν =
      ∑ α, J.adjugate μ α * (g.gram j (ψ r))⁻¹ α β := fun β => by
    rw [← Matrix.mul_apply, ← inv_pullback_mul J _ hJ.ne', hg]
    simp [J, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply]
  have hlaw : ∀ ν, (∑ β, J β ν • b j (ψ r) β) * h = h * b i r ν :=
    fun ν => hb.2.2.2 i j U ψ hl r hr hf ν
  simp only [raised, mul_smul_end3, Finset.mul_sum, ← hlaw]
  simp only [← smul_mul_end3, ← Finset.sum_mul]
  congr 1
  simp only [Finset.smul_sum, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  congr 1
  rw [hg, sqrt_det_pullback J _ hJ, mul_comm J.det, ← hg]
  simp only [mul_assoc, ← Finset.mul_sum, hmat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

/-- The raised components of a 1-form are smooth. -/
theorem contDiffOn_raised {b : FrameOneForm A} (hb : P.IsOneForm b) (i : A.Index) (μ : Fin 3) :
    ContDiffOn ℝ ∞ (raised g b i μ) (A.domain i) :=
  (contDiffOn_sqrt_det g i).smul
    (ContDiffOn.sum fun ν _ => (contDiffOn_inv_gram g i μ ν).smul (hb.1 i ν))

/-- The formal adjoint of the covariant derivative of a 1-form on an oriented atlas is a
section. -/
theorem isZeroForm_covAdjoint (g : BifoldMetric A) (hA : A.IsOriented) (hB : P.IsConnection B)
    {b : FrameOneForm A} (hb : P.IsOneForm b) :
    P.IsZeroForm fun i => (A.domain i).indicator (covAdjoint g B b i) := by
  classical
  have hval : ∀ i x, x ∈ A.domain i → (A.domain i).indicator (covAdjoint g B b i) x =
      -((Real.sqrt (g.gram i x).det)⁻¹ • ∑ μ, covAt (B i) μ (raised g b i μ) x) :=
    fun i x hx => by rw [indicator_of_mem hx]; rfl
  have hskew : ∀ i μ y, star (raised g b i μ y) = -raised g b i μ y := fun i μ y => by
    simp [raised, star_sum_end3, hb.2.2.1]
  refine ⟨fun i => ?_, fun i x hx => indicator_of_notMem hx _, fun i x => ?_,
    fun i j U ψ hl r hr hf => ?_⟩
  · exact (((contDiffOn_sqrt_det g i).inv fun x hx => (sqrt_det_pos g hx).ne').smul
      (ContDiffOn.sum fun μ _ => contDiffOn_covAt (A.isOpen_domain i) (hB.1 i μ)
        (contDiffOn_raised hb i μ))).neg.congr fun x hx => hval i x hx
  · by_cases hx : x ∈ A.domain i
    · simp [hval i x hx, star_neg_end3, star_sum_end3, star_covAt (hB.2.2.1 i) (hskew i _)]
    · simp [indicator_of_notMem hx, star_zero_end3]
  · obtain ⟨h, hh, he⟩ := exists_frameChange P hl hr hf
    have hψ := hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)
    have hsum : h r * ∑ μ, covAt (B i) μ (raised g b i μ) r =
        ((jacobian ψ r).det • ∑ α, covAt (B j) α (raised g b j α) (ψ r)) * h r := by
      have hadj : ∀ μ α, DifferentiableAt ℝ (fun y => (jacobian ψ y).adjugate μ α) r := fun μ α => by
        have hJ := fun a c => (contDiffAt_jacobian hψ a c).differentiableAt (n := ∞) (by simp)
        fin_cases μ <;> fin_cases α <;> simp [Matrix.adjugate_fin_three] <;> fun_prop
      rw [Finset.mul_sum, Finset.sum_congr rfl fun μ _ => covAt_pullback (μ := μ)
        (c := fun α y => (jacobian ψ y).adjugate μ α) (φ := fun α => raised g b j α)
        (hψ.differentiableAt (by simp)) (hh.differentiableAt (by simp))
        ((((contDiffOn_raised hb i μ).contDiffAt
          ((A.isOpen_domain i).mem_nhds (hl.2.1 hr))).differentiableAt (by simp)))
        (hadj μ)
        (fun α => ((contDiffOn_raised hb j α).contDiffAt
          ((A.isOpen_domain j).mem_nhds (hl.2.2.1 hr))).differentiableAt (by simp))
        (connection_law hB hl he μ) (he.mono fun y hy => by
          simp only [hy.2.2]
          exact raised_law g hA hb hl hy.1 hy.2.1 μ), ← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm, Finset.sum_eq_zero fun α _ => ?_, zero_add, Finset.sum_comm]
      · refine Finset.sum_congr rfl fun α _ => ?_
        rw [Finset.sum_comm]
        simp only [← Finset.sum_smul, mul_comm ((jacobian ψ r).adjugate _ α), ← Matrix.mul_apply,
          Matrix.mul_adjugate, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
          mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      · rw [← Finset.sum_smul, sum_pderiv_adjugate_jacobian hψ, zero_smul]
    have hJ : 0 < (jacobian ψ r).det := hA i j U ψ hl r hr
    simp only [hval i r (hl.2.1 hr), hval j (ψ r) (hl.2.2.1 hr), ← he.self_of_nhds.2.2]
    rw [mul_neg_end3, neg_mul_end3, mul_smul_end3, hsum,
      (g.gram_lift i j U ψ hl r hr).symm, sqrt_det_pullback _ _ hJ]
    simp only [smul_mul_end3, smul_smul]
    congr 3
    field_simp

end Three

end GaugeAnalysis
