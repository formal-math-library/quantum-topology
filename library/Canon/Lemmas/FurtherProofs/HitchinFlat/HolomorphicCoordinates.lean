/-
The connection of a Kähler metric in holomorphic coordinates.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Wirtinger
import Canon.Lemmas.Manifold.KahlerKoszul
import Canon.Lemmas.Manifold.Pontryagin.PlaneTensor
import Canon.Lemmas.Manifold.VectorBundle.CurvatureMatrix
import Canon.Lemmas.Disproofs.HitchinConnection.ChartForm

/-!
# Kähler connections in holomorphic coordinates

Let `∇` be the connection of a Kähler metric with complex structure `J` and let `c` be a holomorphic
chart.  For a coordinate field `Z` the derivative `∇_v Z` is complex linear in `v`.  So for every
vector field `Y` the part of `∇Y` of type `(0, 1)` is the derivative of type `(0, 1)` of the
coordinates of `Y`, and the curvature `R(v, Jv)` on the coordinate fields is a derivative of type
`(0, 1)` of the connection.

## Main definitions

* `FurtherProofs.HitchinFlat.coordVec`: the vectors with given coordinates.
* `FurtherProofs.HitchinFlat.coord`: the coordinates of a vector field.

## Main results

* `FurtherProofs.HitchinFlat.cov_add_J_cov`: the part of type `(0, 1)`.
* `FurtherProofs.HitchinFlat.trace_J_R`: the trace of `J R(v, Jv)`.
-/

open Bundle Filter Manifold FurtherTheory.Faithful Disproofs
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.HitchinFlat

/-- The real trace of a map that commutes with a complex structure, in a complex basis. -/
theorem trace_eq_two_mul_re {E : Type*} [AddCommGroup E] [Module ℝ E] {m : ℕ}
    (T : (Fin m → ℂ) ≃ₗ[ℝ] E) (A : E →ₗ[ℝ] E)
    (hA : ∀ v, T.symm (A (T (Complex.I • v))) = Complex.I • T.symm (A (T v))) :
    LinearMap.trace ℝ E A = 2 * (∑ b, T.symm (A (T (Pi.single b 1))) b).re := by
  let B : (Fin m → ℂ) →ₗ[ℝ] (Fin m → ℂ) := T.symm.conj A
  have hB : ∀ v, B v = T.symm (A (T v)) := fun v => rfl
  let C : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := B
      map_add' := map_add B
      map_smul' := fun a v => by
        have h : a • v = a.re • v + a.im • Complex.I • v := by
          rw [← Complex.coe_smul a.re, ← Complex.coe_smul a.im, smul_smul, ← add_smul,
            Complex.re_add_im]
        rw [h, map_add, map_smul, map_smul, hB (Complex.I • v), hA, ← hB,
          ← Complex.coe_smul a.re, ← Complex.coe_smul a.im, smul_smul, ← add_smul,
          Complex.re_add_im]
        rfl }
  have h1 : LinearMap.trace ℝ E A = LinearMap.trace ℝ (Fin m → ℂ) (C.restrictScalars ℝ) :=
    (LinearMap.trace_conj' A T.symm).symm
  rw [h1, PlaneProjection.trace_restrictScalars,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m))]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  rfl

/-- A real linear map on a complex vector, in the real basis. -/
theorem apply_eq_sum {m : ℕ} {G : Type*} [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (A : (Fin m → ℂ) →L[ℝ] G) (w : Fin m → ℂ) :
    A w = ∑ b, ((w b).re • A (Pi.single b 1) + (w b).im • A (Complex.I • Pi.single b 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← map_smul, ← map_smul, ← map_add, ← Complex.coe_smul (w b).re,
    ← Complex.coe_smul (w b).im, smul_smul, ← add_smul, Complex.re_add_im]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

section Coordinates

variable {m : ℕ} {c : OpenPartialHomeomorph M (Fin m → ℂ)}

variable (I c) in
/-- The tangent vector at a point with given coordinates in a chart. -/
def coordVec (q : M) : (Fin m → ℂ) →L[ℝ] TangentSpace I q :=
  mfderiv 𝓘(ℝ, Fin m → ℂ) I c.symm (c q)

variable (c) in
/-- The coordinates of a vector field in a chart. -/
def coord (Y : Π x : M, TangentSpace I x) : (Fin m → ℂ) → Fin m → ℂ :=
  VectorField.mpullback 𝓘(ℝ, Fin m → ℂ) I c.symm Y

variable (he : ContMDiffOn I 𝓘(ℝ, Fin m → ℂ) ∞ c c.source)
  (hei : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) I ∞ c.symm c.target)
include he hei

/-- A smooth chart with smooth inverse is differentiable. -/
theorem mdifferentiable_chart : c.MDifferentiable I 𝓘(ℝ, Fin m → ℂ) :=
  ⟨he.mdifferentiableOn (by simp), hei.mdifferentiableOn (by simp)⟩

/-- A vector field has its coordinates. -/
theorem coordVec_coord (Y : Π x : M, TangentSpace I x) {q : M} (hq : q ∈ c.source) :
    coordVec I c q (coord c Y (c q)) = Y q := by
  have hc := (mdifferentiable_chart he hei).symm
  have hz := c.map_source hq
  have h1 : mfderiv 𝓘(ℝ, Fin m → ℂ) I c.symm (c q) (coord c Y (c q)) = Y (c.symm (c q)) := by
    rw [coord, VectorField.mpullback_apply]
    have h : mfderiv 𝓘(ℝ, Fin m → ℂ) I c.symm (c q) = (hc.mfderiv hz :
      TangentSpace 𝓘(ℝ, Fin m → ℂ) (c q) →L[ℝ] TangentSpace I (c.symm (c q))) := rfl
    rw [h, ContinuousLinearMap.inverse_equiv]
    exact (hc.mfderiv hz).apply_symm_apply _
  rw [c.left_inv hq] at h1
  exact h1

/-- The coordinates of a smooth vector field are smooth. -/
theorem contDiffAt_coord [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) {z : Fin m → ℂ} (hz : z ∈ c.target) :
    ContDiffAt ℝ ∞ (coord c Y) z :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  contMDiffAt_vectorSpace_iff_contDiffAt.1
    (ContMDiffAt.mpullback_vectorField_preimage (n := ∞) (m := ∞) (hY _)
      (hei.contMDiffAt (c.open_target.mem_nhds hz))
      ⟨(mdifferentiable_chart he hei).symm.mfderiv hz, rfl⟩ (by simp))

end Coordinates

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
  {Ω : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ} {K : KahlerStructure I Ω}
  (D : KahlerConnection K)

/-- The curvature of a Kähler connection commutes with the complex structure. -/
theorem R_J (x : M) (u v w : TangentSpace I x) :
    D.R x u v (K.J x w) = K.J x (D.R x u v w) := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_vectorField_eq I u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_vectorField_eq I v
  obtain ⟨Z, hZ, rfl⟩ := exists_contMDiff_vectorField_eq I w
  have h {V W : Π x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V)) :
      D.cov (fun y => D.cov (fun y => K.J y (Z y)) y (V y)) x (W x) =
        K.J x (D.cov (fun y => D.cov Z y (V y)) x (W x)) := by
    rw [← D.cov_J _ (D.contMDiff_cov V Z hV hZ)]
    congr 2
    funext y
    exact D.cov_J Z hZ y _
  rw [D.R_apply X Y Z hX hY hZ, D.R_apply X Y (fun y => K.J y (Z y)) hX hY (K.contMDiff_J Z hZ),
    h hY, h hX, D.cov_J Z hZ]
  simp only [map_sub]

/-- The covariant derivative of a combination of vector fields with complex coefficients. -/
theorem cov_eq_sum {ι : Type*} [Fintype ι] {X : ι → Π x : M, TangentSpace I x}
    (hX : ∀ b, CMDiff ∞ (T% (X b))) {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) {p : M}
    {f g : ι → M → ℝ} (hf : ∀ b, MDifferentiableAt I 𝓘(ℝ) (f b) p)
    (hg : ∀ b, MDifferentiableAt I 𝓘(ℝ) (g b) p)
    (h : ∀ᶠ q in 𝓝 p, Y q = ∑ b, (f b q • X b q + g b q • K.J q (X b q))) (v : TangentSpace I p) :
    D.cov Y p v = ∑ b, (f b p • D.cov (X b) p v + mvfderiv I (f b) p v • X b p +
      (g b p • K.J p (D.cov (X b) p v) + mvfderiv I (g b) p v • K.J p (X b p))) := by
  have hd {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z)) : MDiffAt (T% Z) p :=
    hZ.mdifferentiableAt (by simp)
  have h1 : ∀ b, MDiffAt (T% (f b • X b)) p := fun b => (hf b).smul_section (hd (hX b))
  have h2 : ∀ b, MDiffAt (T% (g b • fun q => K.J q (X b q))) p := fun b =>
    (hg b).smul_section (hd (K.contMDiff_J _ (hX b)))
  have h3 : ∀ b, MDiffAt (T% (f b • X b + g b • fun q => K.J q (X b q))) p := fun b =>
    mdifferentiableAt_add_section (h1 b) (h2 b)
  have h4 : MDiffAt (T% (∑ b, (f b • X b + g b • fun q => K.J q (X b q)))) p := by
    have h5 := MDifferentiableAt.sum_section (s := Finset.univ) fun b _ => h3 b
    convert h5 using 3
    simp
  have h6 : ∀ b, D.cov (f b • X b + g b • fun q => K.J q (X b q)) p v =
      f b p • D.cov (X b) p v + mvfderiv I (f b) p v • X b p +
      (g b p • K.J p (D.cov (X b) p v) + mvfderiv I (g b) p v • K.J p (X b p)) := fun b => by
    have hD := D.cov.isCovariantDerivativeOnUniv
    rw [hD.add (h1 b) (h2 b), hD.leibniz (hd (hX b)) (hf b),
      hD.leibniz (hd (K.contMDiff_J _ (hX b))) (hg b)]
    simp [D.cov_J _ (hX b)]
  rw [D.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hd hY) h4 univ_mem
    (h.mono fun q hq => by simpa using hq), D.cov.sum_apply _ fun b _ => h3 b, _root_.sum_apply]
  exact Finset.sum_congr rfl fun b _ => h6 b

variable {m : ℕ} {c : OpenPartialHomeomorph M (Fin m → ℂ)}
  (he : ContMDiffOn I 𝓘(ℝ, Fin m → ℂ) ∞ c c.source)
  (hei : ContMDiffOn 𝓘(ℝ, Fin m → ℂ) I ∞ c.symm c.target)
  (hJ : ∀ q ∈ c.source, ∀ v : Fin m → ℂ,
    coordVec I c q (Complex.I • v) = K.J q (coordVec I c q v)) {p : M} (hp : p ∈ c.source)
include he hei hJ hp

/-- The covariant derivative of a coordinate field is complex linear in the direction. -/
theorem cov_J_apply {b : Fin m → ℂ} {Z : Π x : M, TangentSpace I x} (hZ : CMDiff ∞ (T% Z))
    (hZb : ∀ᶠ q in 𝓝 p, Z q = coordVec I c q b) (e : Fin m → ℂ) :
    D.cov Z p (coordVec I c p (Complex.I • e)) = K.J p (D.cov Z p (coordVec I c p e)) := by
  obtain ⟨X, hX, hXe⟩ := exists_coordinateField he hei hp e
  have hd {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) p :=
    hW.mdifferentiableAt (by simp)
  have hJX : ∀ᶠ q in 𝓝 p, K.J q (X q) = coordVec I c q (Complex.I • e) := by
    filter_upwards [hXe, c.open_source.mem_nhds hp] with q hq hqc
    rw [hJ q hqc, hq]
    rfl
  have h1 := D.cov.torsion_eq_zero_iff.mp D.torsion_eq_zero (hd hX) (hd hZ)
  have h2 := D.cov.torsion_eq_zero_iff.mp D.torsion_eq_zero (hd (K.contMDiff_J X hX)) (hd hZ)
  rw [mlieBracket_coordinateField he hei hp hXe hZb, sub_eq_zero] at h1
  rw [mlieBracket_coordinateField he hei hp hJX hZb, sub_eq_zero, D.cov_J X hX] at h2
  have h3 : X p = coordVec I c p e := hXe.self_of_nhds
  rw [hJ p hp, ← h3, h1, ← h2]

/-- **The part of type `(0, 1)` of the derivative of a vector field** is the derivative of type
`(0, 1)` of its holomorphic coordinates. -/
theorem cov_add_J_cov {Y : Π x : M, TangentSpace I x} (hY : CMDiff ∞ (T% Y)) (e : Fin m → ℂ) :
    D.cov Y p (coordVec I c p e) + K.J p (D.cov Y p (coordVec I c p (Complex.I • e))) =
      coordVec I c p ((2 : ℂ) • dBar e (coord c Y) (c p)) := by
  have hc := mdifferentiable_chart he hei
  choose Z hZ hZb using fun b : Fin m => exists_coordinateField he hei hp (Pi.single b (1 : ℂ))
  have hγ : DifferentiableAt ℝ (coord c Y) (c p) :=
    (contDiffAt_coord he hei hY (c.map_source hp)).differentiableAt (by simp)
  -- the real coefficients
  have hf (L : ℂ →L[ℝ] ℝ) (b : Fin m) :
      MDifferentiableAt I 𝓘(ℝ) (fun q => L (coord c Y (c q) b)) p ∧
        ∀ v : Fin m → ℂ, mvfderiv I (fun q => L (coord c Y (c q) b)) p (coordVec I c p v) =
          L (fderiv ℝ (coord c Y) (c p) v b) := by
    let A : (Fin m → ℂ) →L[ℝ] ℝ := L ∘L ContinuousLinearMap.proj b
    have h := (A.hasFDerivAt.comp (c p) hγ.hasFDerivAt).hasMFDerivAt.comp p
      (hc.mdifferentiableAt hp).hasMFDerivAt
    refine ⟨h.mdifferentiableAt, fun v => ?_⟩
    exact (congrArg (fun B : TangentSpace I p →L[ℝ] ℝ => B (coordVec I c p v)) h.mfderiv).trans
      (congrArg (fun u => L (fderiv ℝ (coord c Y) (c p) u b))
        ((hc.mfderiv hp).apply_symm_apply v))
  have hev : ∀ᶠ q in 𝓝 p, Y q = ∑ b, (Complex.reCLM (coord c Y (c q) b) • Z b q +
      Complex.imCLM (coord c Y (c q) b) • K.J q (Z b q)) := by
    filter_upwards [eventually_all.2 hZb, c.open_source.mem_nhds hp] with q hq hqc
    have hq' : ∀ b, Z b q = coordVec I c q (Pi.single b 1) := hq
    rw [← coordVec_coord he hei Y hqc, apply_eq_sum]
    simp only [hJ q hqc, hq']
    rfl
  have h1 := cov_eq_sum D hZ hY (fun b => (hf Complex.reCLM b).1)
    (fun b => (hf Complex.imCLM b).1) hev
  have hZp : ∀ b, Z b p = coordVec I c p (Pi.single b 1) := fun b => (hZb b).self_of_nhds
  rw [h1, h1, map_sum (K.J p), ← Finset.sum_add_distrib,
    apply_eq_sum _ ((2 : ℂ) • dBar e (coord c Y) (c p))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [(hf _ b).2, (hf _ b).2, (hf _ b).2, (hf _ b).2, hZp,
    cov_J_apply D he hei hJ hp (hZ b) (hZb b)]
  have h2 : ((2 : ℂ) • dBar e (coord c Y) (c p)) b = fderiv ℝ (coord c Y) (c p) e b +
      Complex.I * fderiv ℝ (coord c Y) (c p) (Complex.I • e) b := by
    simp only [wirtinger, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  rw [h2, hJ p hp]
  simp only [map_add, map_smul, map_neg, K.J_J, Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im]
  module

variable {X : Π x : M, TangentSpace I x} {e : Fin m → ℂ} (hX : CMDiff ∞ (T% X))
  (hXe : ∀ᶠ q in 𝓝 p, X q = coordVec I c q e)
include hX hXe

/-- **The curvature of a Kähler connection in holomorphic coordinates.** -/
theorem R_coordVec {Z : Π x : M, TangentSpace I x} {b : Fin m → ℂ} (hZ : CMDiff ∞ (T% Z))
    (hZb : ∀ᶠ q in 𝓝 p, Z q = coordVec I c q b) :
    D.R p (coordVec I c p e) (coordVec I c p (Complex.I • e)) (coordVec I c p b) =
      coordVec I c p (Complex.I • (2 : ℂ) • dBar e (coord c fun q => D.cov Z q (X q)) (c p)) := by
  have hd {W : Π x : M, TangentSpace I x} (hW : CMDiff ∞ (T% W)) : MDiffAt (T% W) p :=
    hW.mdifferentiableAt (by simp)
  have hJX : ∀ᶠ q in 𝓝 p, K.J q (X q) = coordVec I c q (Complex.I • e) := by
    filter_upwards [hXe, c.open_source.mem_nhds hp] with q hq hqc
    rw [hJ q hqc, hq]
  have hY := D.contMDiff_cov X Z hX hZ
  have h1 : (fun y => D.cov Z y (K.J y (X y))) =ᶠ[𝓝 p] fun y => K.J y (D.cov Z y (X y)) := by
    filter_upwards [hZb.eventually_nhds, hXe, c.open_source.mem_nhds hp] with q hq hq' hqc
    rw [hq', ← hJ q hqc, cov_J_apply D he hei hJ hqc hZ hq e]
  have h2 := cov_add_J_cov D he hei hJ hp hY e
  rw [← hXe.self_of_nhds, ← hJX.self_of_nhds] at h2 ⊢
  rw [hJ p hp, ← h2, ← hZb.self_of_nhds, D.R_apply X _ Z hX (K.contMDiff_J X hX) hZ,
    mlieBracket_coordinateField he hei hp hXe hJX, map_zero, sub_zero,
    D.cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hd (D.contMDiff_cov _ Z (K.contMDiff_J X hX) hZ)) (hd (K.contMDiff_J _ hY)) univ_mem h1,
    D.cov_J _ hY, map_add, K.J_J, sub_eq_add_neg]

/-- **The trace of the curvature in holomorphic coordinates.** -/
theorem trace_J_R {Z : Fin m → Π x : M, TangentSpace I x} (hZ : ∀ b, CMDiff ∞ (T% (Z b)))
    (hZb : ∀ b, ∀ᶠ q in 𝓝 p, Z b q = coordVec I c q (Pi.single b 1)) :
    LinearMap.trace ℝ (TangentSpace I p)
        ((K.J p).comp (D.R p (coordVec I c p e) (coordVec I c p (Complex.I • e)))).toLinearMap =
      -4 * (∑ b, dBar e (coord c fun q => D.cov (Z b) q (X q)) (c p) b).re := by
  let T : (Fin m → ℂ) ≃ₗ[ℝ] TangentSpace I p :=
    ((mdifferentiable_chart he hei).symm.mfderiv (c.map_source hp)).toLinearEquiv
  have hT : ∀ v, T v = coordVec I c p v := fun _ => rfl
  have hTJ : ∀ v, T.symm (K.J p v) = Complex.I • T.symm v := fun v => by
    rw [LinearEquiv.symm_apply_eq, hT, hJ p hp, ← hT, LinearEquiv.apply_symm_apply]
  rw [trace_eq_two_mul_re T _ fun v => ?_]
  · have h1 : ∀ b, T.symm (K.J p (D.R p (coordVec I c p e) (coordVec I c p (Complex.I • e))
        (T (Pi.single b 1)))) =
          (-2 : ℂ) • dBar e (coord c fun q => D.cov (Z b) q (X q)) (c p) := fun b => by
      rw [hTJ, hT, R_coordVec D he hei hJ hp hX hXe (hZ b) (hZb b), ← hT,
        LinearEquiv.symm_apply_apply, smul_smul, smul_smul, Complex.I_mul_I]
      norm_num
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, h1, Pi.smul_apply,
      smul_eq_mul, ← Finset.mul_sum, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.re_ofNat, Complex.im_ofNat]
    ring
  · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hT, hJ p hp v, R_J, hTJ, hT]

end FurtherProofs.HitchinFlat
