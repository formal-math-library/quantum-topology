/-
The four-form of a connection on a vector space under changes of gauge and of coordinates.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Algebra
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointForm

/-!
# Changes of gauge and of coordinates

The four-form of a connection on a vector space, and the three-form for two connections, do not
change under gauge transformations, and they are carried back by smooth maps.

## Main results

* `FurtherProofs.InstantonKnot.pointForm_gauge`,
  `FurtherProofs.InstantonKnot.pointTransgression_gauge`: changes of gauge.
* `FurtherProofs.InstantonKnot.pointForm_pullback`,
  `FurtherProofs.InstantonKnot.pointTransgression_pullback`: changes of coordinates.
-/

open scoped ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A A' C C' : P → P →L[ℝ] ℍ[ℝ]}
  {g : P → ℍ[ℝ]} {p : P}

/-- The gauge transformation `g` carries the connection `C` to `A` near `p`. -/
structure IsGaugeAt (g : P → ℍ[ℝ]) (A C : P → P →L[ℝ] ℍ[ℝ]) (p : P) : Prop where
  ne_zero : g p ≠ 0
  contDiffAt : ContDiffAt ℝ 2 g p
  differentiableAt_left : DifferentiableAt ℝ A p
  differentiableAt_right : DifferentiableAt ℝ C p
  eventually : ∀ᶠ q in 𝓝 p, ∀ w, fderiv ℝ g q w + A q w * g q = g q * C q w

theorem IsGaugeAt.localCurvature_eq (h : IsGaugeAt g A C p) (s t : P) :
    localCurvature C univ p s t = (g p)⁻¹ * localCurvature A univ p s t * g p := by
  have h1 := Manifold3.KKT.localCurvature_gauge uniqueDiffOn_univ (mem_univ p) (by simp)
    h.contDiffAt.contDiffWithinAt h.differentiableAt_left.differentiableWithinAt
    h.differentiableAt_right.differentiableWithinAt
    (by simpa only [nhdsWithin_univ, fderivWithin_univ] using h.eventually) s t
  rw [mul_assoc, h1, inv_mul_cancel_left₀ h.ne_zero]

/-- Conjugation preserves the inner product. -/
theorem inner_conj {g : ℍ[ℝ]} (hg : g ≠ 0) (x y : ℍ[ℝ]) : ⟪g⁻¹ * x * g, g⁻¹ * y * g⟫ = ⟪x, y⟫ := by
  let L : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ] :=
    { toLinearMap := LinearMap.mulRight ℝ g ∘ₗ LinearMap.mulLeft ℝ g⁻¹
      norm_map' := fun x => by
        simp [norm_mul, mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)] }
  exact L.inner_map_map x y

/-- **The four-form does not depend on the gauge.** -/
theorem pointForm_gauge (h : IsGaugeAt g A C p) (s t u v : P) :
    pointForm C p s t u v = pointForm A p s t u v := by
  simp only [pointForm, h.localCurvature_eq, inner_conj h.ne_zero]

theorem IsGaugeAt.midpoint (h : IsGaugeAt g A C p) (h' : IsGaugeAt g A' C' p) :
    IsGaugeAt g ((1 / 2 : ℝ) • (A + A')) ((1 / 2 : ℝ) • (C + C')) p where
  ne_zero := h.ne_zero
  contDiffAt := h.contDiffAt
  differentiableAt_left :=
    (h.differentiableAt_left.add h'.differentiableAt_left).const_smul (1 / 2 : ℝ)
  differentiableAt_right :=
    (h.differentiableAt_right.add h'.differentiableAt_right).const_smul (1 / 2 : ℝ)
  eventually := by
    filter_upwards [h.eventually, h'.eventually] with q h1 h2 w
    simp only [Pi.smul_apply, Pi.add_apply, smul_apply, add_apply, mul_smul_comm, mul_add,
      ← h1, ← h2, smul_mul_assoc, add_mul]
    module

theorem curvatureProduct_gauge {a c : P → P →L[ℝ] ℍ[ℝ]} (h : IsGaugeAt g A C p)
    (hac : ∀ w, c p w = (g p)⁻¹ * a p w * g p) (s t u : P) :
    curvatureProduct C c p s t u = curvatureProduct A a p s t u := by
  simp only [curvatureProduct, h.localCurvature_eq, hac, inner_conj h.ne_zero]

/-- **The three-form does not depend on the gauge.** -/
theorem pointTransgression_gauge (h : IsGaugeAt g A C p) (h' : IsGaugeAt g A' C' p) (s t u : P) :
    pointTransgression C C' p s t u = pointTransgression A A' p s t u := by
  have hac (w : P) : (C' - C) p w = (g p)⁻¹ * (A' - A) p w * g p := by
    have h1 := h.eventually.self_of_nhds w
    have h2 := h'.eventually.self_of_nhds w
    rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ h.ne_zero]
    simp only [Pi.sub_apply, sub_apply, mul_sub, sub_mul, ← h1, ← h2]
    abel
  simp only [pointTransgression, curvatureProduct_gauge h hac, curvatureProduct_gauge h' hac,
    curvatureProduct_gauge (h.midpoint h') hac]

section Pullback

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {φ : Q → P} {q : Q}

/-- **The curvature is carried back by smooth maps.** -/
theorem localCurvature_pullback (hφ : ContDiffAt ℝ 2 φ q) (hA : DifferentiableAt ℝ A (φ q))
    (s t : Q) : localCurvature (fun r => (A (φ r)).comp (fderiv ℝ φ r)) univ q s t =
      localCurvature A univ (φ q) (fderiv ℝ φ q s) (fderiv ℝ φ q t) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) q :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 := (hA.hasFDerivAt.comp q (hφ.differentiableAt (by simp)).hasFDerivAt).clm_comp
    h1.hasFDerivAt
  have h3 := hφ.isSymmSndFDerivAt (by simp)
  have h4 (s t : Q) : fderiv ℝ (fun r => (A (φ r)).comp (fderiv ℝ φ r)) q s t =
      A (φ q) (fderiv ℝ (fderiv ℝ φ) q s t) + fderiv ℝ A (φ q) (fderiv ℝ φ q s) (fderiv ℝ φ q t) :=
    congrArg (fun L => L s t) h2.fderiv
  simp only [localCurvature, fderivWithin_univ, h4, h3.eq t s, ContinuousLinearMap.comp_apply]
  abel

/-- **The four-form is carried back by smooth maps.** -/
theorem pointForm_pullback (hφ : ContDiffAt ℝ 2 φ q) (hA : DifferentiableAt ℝ A (φ q))
    (s t u v : Q) : pointForm (fun r => (A (φ r)).comp (fderiv ℝ φ r)) q s t u v =
      pointForm A (φ q) (fderiv ℝ φ q s) (fderiv ℝ φ q t) (fderiv ℝ φ q u) (fderiv ℝ φ q v) := by
  simp only [pointForm, localCurvature_pullback hφ hA]

/-- **The three-form is carried back by smooth maps.** -/
theorem pointTransgression_pullback (hφ : ContDiffAt ℝ 2 φ q) (hA : DifferentiableAt ℝ A (φ q))
    (hA' : DifferentiableAt ℝ A' (φ q)) (s t u : Q) :
    pointTransgression (fun r => (A (φ r)).comp (fderiv ℝ φ r))
      (fun r => (A' (φ r)).comp (fderiv ℝ φ r)) q s t u =
      pointTransgression A A' (φ q) (fderiv ℝ φ q s) (fderiv ℝ φ q t) (fderiv ℝ φ q u) := by
  have h : (1 / 2 : ℝ) • ((fun r => (A (φ r)).comp (fderiv ℝ φ r)) +
      fun r => (A' (φ r)).comp (fderiv ℝ φ r)) =
      fun r => (((1 / 2 : ℝ) • (A + A')) (φ r)).comp (fderiv ℝ φ r) := rfl
  have hm := localCurvature_pullback hφ ((hA.add hA').const_smul (1 / 2 : ℝ))
  simp only [pointTransgression, curvatureProduct, h, localCurvature_pullback hφ hA,
    localCurvature_pullback hφ hA', hm]
  rfl

end Pullback

end FurtherProofs.InstantonKnot
