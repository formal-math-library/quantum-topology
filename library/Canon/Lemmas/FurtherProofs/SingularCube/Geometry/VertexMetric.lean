/-
Orbifold metrics along a link of the 3-sphere from local data.
-/
import Canon.InstantonFloer.Homology
import Canon.Lemmas.GaugeAnalysis.DefiningFunction
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.IsotopyExtension.Ambient

/-!
# Orbifold metrics from local data

A metric on the complement of a link of the 3-sphere is an orbifold metric with cone angle `π` along
the link if it is near each point the sum of a smooth metric and a multiple of the cone term of a
defining function.

## Main result

* `FurtherProofs.SingularCube.isOrbifoldMetric_of_cone`: the criterion.
-/

open Set Filter Topology Metric SingularInstanton
open scoped ContDiff Manifold Quaternion ComplexConjugate

noncomputable section

namespace FurtherProofs.SingularCube

/-- The derivative along the frame of the product of a smooth function near a point of the sphere
and a smooth function on the sphere. -/
theorem frameDeriv_mul_of_smoothOn {f ζ : ℍ[ℝ] → ℂ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (hf : DifferentiableAt ℝ f x) (hζ : SmoothOn ζ (sphere 0 1)) (a : Fin 3) :
    frameDeriv a (fun y => f y * ζ y) x =
      f x * frameDeriv a ζ x + ζ x * fderiv ℝ f x (x * imUnit a) := by
  have h1 := (GaugeAnalysis.differentiableAt_radial_of_smoothOn hζ hx).hasFDerivAt
  have h2 : frameDeriv a (fun y => f y * ζ y) x =
      frameDeriv a (fun y => f y * ζ (‖y‖⁻¹ • y)) x :=
    frameDeriv_congr_sphere a (fun y hy => by rw [hy, inv_one, one_smul]) hx
  rw [h2, frameDeriv_eq_of_hasFDerivAt a (hf.hasFDerivAt.fun_mul h1), ← frameDeriv_radial a ζ hx,
    frameDeriv_eq_of_hasFDerivAt a h1, hx, inv_one, one_smul]
  simp

/-- The quadratic form of the cone term of a function. -/
theorem sum_coneMetric_sub_one (g : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) (c : Fin 3 → ℝ) :
    ∑ a, ∑ b, (coneMetric g x - 1) a b * c a * c b =
      ‖∑ a, c a • frameDeriv a g x‖ ^ 2 / (4 * ‖g x‖) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [coneMetric, add_sub_cancel_left, Matrix.of_apply,
    Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The coordinates of a vector of `ℍ × ℂ`. -/
def coverCoords : ℍ[ℝ] × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) × ℂ :=
  Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap.prodMap
    (ContinuousLinearMap.id ℝ ℂ)

/-- The component along the `a`-th vector of the frame at `x` of the first part of a vector of
`ℍ × ℂ`, given by its coordinates. -/
def frameForm (x : ℍ[ℝ]) (a : Fin 3) : EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (Quaternion.linearIsometryEquivTuple (x * imUnit a))).comp
    (ContinuousLinearMap.fst ℝ _ ℂ)

/-- The form `z + w df(v) / (2 f)` on the vectors `(v, z)` at the point `(x, w)`. -/
def coneForm (f : ℍ[ℝ] → ℂ) (p : ℍ[ℝ] × ℂ) : EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.snd ℝ _ ℂ + (p.2 / (2 * f p.1)) • (fderiv ℝ f p.1).comp
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ _ ℂ))

/-- The metric at the point `(x, w)` of `ℍ × ℂ` that gives on the double cover `w² = ζ x` the sum of
the metric `M` and a multiple of the cone term of `f ζ`. -/
def coverForm (M : Gram) (κ : ℍ[ℝ] → ℝ) (f : ℍ[ℝ] → ℂ) (p : ℍ[ℝ] × ℂ) :
    EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] ℝ :=
  ∑ a, ∑ b, M p.1 a b • (frameForm p.1 a).smulRight (frameForm p.1 b) +
    (κ p.1 * ‖f p.1‖) • ((Complex.reCLM.comp (coneForm f p)).smulRight
      (Complex.reCLM.comp (coneForm f p)) + (Complex.imCLM.comp (coneForm f p)).smulRight
        (Complex.imCLM.comp (coneForm f p)))

/-- The value of the metric on the double cover. -/
theorem coverForm_apply (M : Gram) (κ : ℍ[ℝ] → ℝ) (f : ℍ[ℝ] → ℂ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1)
    (w : ℂ) (c : Fin 3 → ℝ) (z : ℂ) :
    coverForm M κ f (x, w) (coverCoords (∑ a, c a • (x * imUnit a), z))
        (coverCoords (∑ a, c a • (x * imUnit a), z)) =
      ∑ a, ∑ b, M x a b * c a * c b + κ x * ‖f x‖ *
        ‖z + w / (2 * f x) * ∑ a, c a • fderiv ℝ f x (x * imUnit a)‖ ^ 2 := by
  have h1 : ∀ a, frameForm x a (coverCoords (∑ a, c a • (x * imUnit a), z)) = c a := fun a =>
    (Quaternion.linearIsometryEquivTuple.inner_map_map (x * imUnit a) _).trans
      ((real_inner_comm _ _).trans (inner_sum_smul_mul_imUnit hx c a))
  have h2 : coneForm f (x, w) (coverCoords (∑ a, c a • (x * imUnit a), z)) =
      z + w / (2 * f x) * ∑ a, c a • fderiv ℝ f x (x * imUnit a) := by
    have h3 : Quaternion.linearIsometryEquivTuple.symm
        (coverCoords (∑ a, c a • (x * imUnit a), z)).1 = ∑ a, c a • (x * imUnit a) :=
      Quaternion.linearIsometryEquivTuple.symm_apply_apply _
    change z + w / (2 * f x) * fderiv ℝ f x (Quaternion.linearIsometryEquivTuple.symm
      (coverCoords (∑ a, c a • (x * imUnit a), z)).1) = _
    rw [h3, map_sum]
    simp only [map_smul]
  rw [← h2, Complex.sq_norm, Complex.normSq_apply]
  simp only [coverForm, add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, h1,
    ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul,
    mul_assoc]

/-- The metric on the double cover is smooth where `M`, `κ` and `f` are and `f` has no zeros. -/
theorem contDiffOn_coverForm {M : Gram} {κ : ℍ[ℝ] → ℝ} {f : ℍ[ℝ] → ℂ} {U : Set ℍ[ℝ]}
    (hU : IsOpen U) (hM : ∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U) (hκ : ContDiffOn ℝ ∞ κ U)
    (hf : ContDiffOn ℝ ∞ f U) (h0 : ∀ x ∈ U, f x ≠ 0) :
    ContDiffOn ℝ ∞ (coverForm M κ f) (U ×ˢ univ) := by
  have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℍ[ℝ] → F},
      ContDiffOn ℝ ∞ g U → ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × ℂ => g p.1) (U ×ˢ univ) := fun hg =>
    hg.comp contDiffOn_fst fun p hp => hp.1
  have h2 (a : Fin 3) : ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℂ => frameForm p.1 a := by
    refine contDiff_clm_apply_iff.2 fun v => ?_
    exact ((Quaternion.linearIsometryEquivTuple.contDiff.comp
      (contDiff_fst.mul contDiff_const)).inner ℝ contDiff_const)
  have h3 : ContDiffOn ℝ ∞ (coneForm f) (U ×ˢ univ) := by
    have h4 : ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × ℂ => p.2 / (2 * f p.1)) (U ×ˢ univ) := by
      simp only [div_eq_mul_inv]
      exact contDiffOn_snd.mul ((contDiffOn_const.mul (h1 hf)).inv fun p hp =>
        mul_ne_zero two_ne_zero (h0 _ hp.1))
    exact contDiffOn_const.add (h4.smul
      ((h1 (hf.fderiv_of_isOpen hU (m := ∞) (by simp))).clm_comp contDiffOn_const))
  have h4 : ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × ℂ => Complex.reCLM.comp (coneForm f p)) (U ×ˢ univ) :=
    contDiffOn_const.clm_comp h3
  have h5 : ContDiffOn ℝ ∞ (fun p : ℍ[ℝ] × ℂ => Complex.imCLM.comp (coneForm f p)) (U ×ˢ univ) :=
    contDiffOn_const.clm_comp h3
  exact (ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => (h1 (hM a b)).smul
    ((h2 a).contDiffOn.smulRight (h2 b).contDiffOn)).add
      (((h1 hκ).mul (h1 (hf.norm ℝ h0))).smul ((h4.smulRight h4).add (h5.smulRight h5)))

section Point

variable (M : Gram) {κ : ℍ[ℝ] → ℝ} {f ζ : ℍ[ℝ] → ℂ} {x : ℍ[ℝ]} (hx : ‖x‖ = 1) {w : ℂ}
  (hw : w ^ 2 = ζ x) (h0 : f x ≠ 0)
include hx hw h0

/-- On the double cover off the link, the metric is the sum of the metric `M` and a multiple of the
cone term. -/
theorem coverForm_apply_of_ne_zero (hf : DifferentiableAt ℝ f x) (hζ : SmoothOn ζ (sphere 0 1))
    (hw0 : w ≠ 0) (c : Fin 3 → ℝ) :
    coverForm M κ f (x, w) (coverCoords (∑ a, c a • (x * imUnit a),
        (∑ a, c a • frameDeriv a ζ x) / (2 * w))) (coverCoords (∑ a, c a • (x * imUnit a),
          (∑ a, c a • frameDeriv a ζ x) / (2 * w))) =
      ∑ a, ∑ b, (M x + κ x • (coneMetric (fun y => f y * ζ y) x - 1)) a b * c a * c b := by
  have h1 : ∑ a, ∑ b, (M x + κ x • (coneMetric (fun y => f y * ζ y) x - 1)) a b * c a * c b =
      ∑ a, ∑ b, M x a b * c a * c b +
        κ x * ∑ a, ∑ b, (coneMetric (fun y => f y * ζ y) x - 1) a b * c a * c b := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum, mul_assoc]
  have h2 : ∑ a, c a • frameDeriv a (fun y => f y * ζ y) x = 2 * w * f x *
      ((∑ a, c a • frameDeriv a ζ x) / (2 * w) +
        w / (2 * f x) * ∑ a, c a • fderiv ℝ f x (x * imUnit a)) := by
    simp only [frameDeriv_mul_of_smoothOn hx hf hζ, smul_add, Finset.sum_add_distrib,
      ← mul_smul_comm, ← Finset.mul_sum, ← hw]
    field_simp
  rw [coverForm_apply M κ f hx, h1, sum_coneMetric_sub_one, h2, mul_assoc (κ x), norm_mul, ← hw]
  congr 2
  have h3 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw0
  have h4 : ‖f x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  simp only [norm_mul, norm_pow, Complex.norm_ofNat]
  field_simp
  ring

/-- On the tangent vectors of the double cover, the metric is positive. -/
theorem coverForm_pos (hM : (M x).PosDef) (hκ : 0 ≤ κ x) (hκ0 : ζ x = 0 → 0 < κ x) (c : Fin 3 → ℝ)
    (z : ℂ) (hz : 2 * w * z = ∑ a, c a • frameDeriv a ζ x) (hcz : c ≠ 0 ∨ z ≠ 0) :
    0 < coverForm M κ f (x, w) (coverCoords (∑ a, c a • (x * imUnit a), z))
      (coverCoords (∑ a, c a • (x * imUnit a), z)) := by
  rw [coverForm_apply M κ f hx]
  rcases eq_or_ne c 0 with rfl | hc
  · have hz0 : z ≠ 0 := hcz.resolve_left (not_not.2 rfl)
    have hw0 : w = 0 := by simpa [hz0] using hz
    have h1 : 0 < κ x := hκ0 (by rw [← hw, hw0, zero_pow two_ne_zero])
    have h2 : 0 < ‖f x‖ := norm_pos_iff.2 h0
    have h3 : 0 < ‖z‖ := norm_pos_iff.2 hz0
    simp only [Pi.zero_apply, mul_zero, zero_smul, Finset.sum_const_zero, add_zero, zero_add]
    positivity
  · have h1 := hM.dotProduct_mulVec_pos hc
    have h2 : star c ⬝ᵥ (M x).mulVec c = ∑ a, ∑ b, M x a b * c a * c b := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [h2] at h1
    positivity

end Point

/-- The metrics on `ℍ × ℂ` at the point `p` that give on the double cover `w² = ζ x` the metric `G`
off the link, and that are positive on the tangent vectors of the double cover. -/
def coverMetrics (ζ : ℍ[ℝ] → ℂ) (G : Gram) (p : ℍ[ℝ] × ℂ) :
    Set (EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) × ℂ →L[ℝ] ℝ) :=
  {B | ‖p.1‖ = 1 → p.2 ^ 2 = ζ p.1 → (p.2 ≠ 0 → ∀ c : Fin 3 → ℝ,
    B (coverCoords (∑ a, c a • (p.1 * imUnit a), (∑ a, c a • frameDeriv a ζ p.1) / (2 * p.2)))
      (coverCoords (∑ a, c a • (p.1 * imUnit a), (∑ a, c a • frameDeriv a ζ p.1) / (2 * p.2))) =
        ∑ a, ∑ b, G p.1 a b * c a * c b) ∧ ∀ (c : Fin 3 → ℝ) (z : ℂ),
          2 * p.2 * z = ∑ a, c a • frameDeriv a ζ p.1 → c ≠ 0 ∨ z ≠ 0 →
            0 < B (coverCoords (∑ a, c a • (p.1 * imUnit a), z))
              (coverCoords (∑ a, c a • (p.1 * imUnit a), z))}

theorem convex_coverMetrics (ζ : ℍ[ℝ] → ℂ) (G : Gram) (p : ℍ[ℝ] × ℂ) :
    Convex ℝ (coverMetrics ζ G p) := by
  intro B hB B' hB' r r' hr hr' hrr hp1 hp2
  obtain ⟨h1, h2⟩ := hB hp1 hp2
  obtain ⟨h1', h2'⟩ := hB' hp1 hp2
  refine ⟨fun hp c => ?_, fun c z hz hcz => ?_⟩
  · simp only [add_apply, smul_apply, h1 hp, h1' hp, smul_eq_mul, ← add_mul, hrr, one_mul]
  · simp only [add_apply, smul_apply, smul_eq_mul]
    have h3 := h2 c z hz hcz
    have h3' := h2' c z hz hcz
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_add] at hrr
      simpa [hrr] using h3'
    · positivity

/-- A metric which extends smoothly to the double cover is an orbifold metric. -/
theorem isOrbifoldMetric_of_coverMetrics {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
    (hζ : IsDefiningFunction Γ ζ) {G : Gram} (hG : ∀ x, ‖x‖ = 1 → ζ x ≠ 0 → (G x).IsSymm)
    (h : ∀ p : ℍ[ℝ] × ℂ, ∃ U ∈ 𝓝 p, ∃ B, ContDiffOn ℝ ∞ B U ∧ ∀ y ∈ U, B y ∈ coverMetrics ζ G y) :
    IsOrbifoldMetric Γ G := by
  obtain ⟨B, h1, h2⟩ := IsotopyExtension.exists_contDiff_forall_mem_convex_of_local
    (convex_coverMetrics ζ G) h
  refine ⟨ζ, hζ, hG, fun p => B p.1 (coverCoords p.2) (coverCoords p.2),
    ((h1.comp contDiff_fst).clm_apply (coverCoords.contDiff.comp contDiff_snd)).clm_apply
      (coverCoords.contDiff.comp contDiff_snd), fun p ξ r => ?_, fun x w hx hw hw0 c => ?_,
    fun x w hx hw c z hz hcz => ?_⟩
  · simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  · have h3 := (h2 (x, w) hx hw).1 hw0 c
    exact h3.symm
  · have h3 := (h2 (x, w) hx hw).2 c z hz hcz
    exact h3

/-- **Orbifold metrics from local data.**  A field of Gram matrices is an orbifold metric along the
link if it is near each point the sum of a smooth metric and a multiple of the cone term of a
function which is the product of the defining function and a function without zeros. -/
theorem isOrbifoldMetric_of_cone {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
    (hζ : IsDefiningFunction Γ ζ) {G : Gram}
    (h : ∀ x₀ : ℍ[ℝ], ‖x₀‖ = 1 → ∃ (U : Set ℍ[ℝ]) (M : Gram) (κ : ℍ[ℝ] → ℝ) (f : ℍ[ℝ] → ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ (∀ a b, ContDiffOn ℝ ∞ (fun x => M x a b) U) ∧ ContDiffOn ℝ ∞ κ U ∧
        ContDiffOn ℝ ∞ f U ∧ ∀ x ∈ U, ‖x‖ = 1 → f x ≠ 0 ∧ (M x).PosDef ∧ 0 ≤ κ x ∧
          (ζ x = 0 → 0 < κ x) ∧
            (ζ x ≠ 0 → G x = M x + κ x • (coneMetric (fun y => f y * ζ y) x - 1))) :
    IsOrbifoldMetric Γ G := by
  refine isOrbifoldMetric_of_coverMetrics hζ (fun x hx hx0 => ?_) fun p => ?_
  · obtain ⟨U, M, κ, f, -, hxU, -, -, -, hall⟩ := h x hx
    obtain ⟨-, h1, -, -, h2⟩ := hall x hxU hx
    have h3 : (M x).IsSymm := by simpa using h1.1
    have h4 : (coneMetric (fun y => f y * ζ y) x).IsSymm := Matrix.IsSymm.ext fun a b => by
      simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, eq_comm,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [h2 hx0]
    exact h3.add ((h4.sub Matrix.isSymm_one).smul _)
  by_cases hp : ‖p.1‖ = 1
  · obtain ⟨U, M, κ, f, hU, hpU, hM, hκ, hf, hall⟩ := h p.1 hp
    have hV : IsOpen (U ∩ f ⁻¹' {0}ᶜ) :=
      hf.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    refine ⟨(U ∩ f ⁻¹' {0}ᶜ) ×ˢ univ, prod_mem_nhds (hV.mem_nhds ⟨hpU, (hall _ hpU hp).1⟩)
      univ_mem, coverForm M κ f, contDiffOn_coverForm hV (fun a b => (hM a b).mono
        inter_subset_left) (hκ.mono inter_subset_left) (hf.mono inter_subset_left)
          fun x hx => hx.2, fun y hy hy1 hy2 => ?_⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := hall _ hy.1.1 hy1
    refine ⟨fun hy0 c => ?_, fun c z hz hcz => coverForm_pos M hy1 hy2 h0 h1 h2 h3 c z hz hcz⟩
    rw [h4 (by rw [← hy2]; exact pow_ne_zero 2 hy0)]
    exact coverForm_apply_of_ne_zero M hy1 hy2 h0 ((hf.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds hy.1.1)) hζ.1 hy0 c
  · exact ⟨{y | ‖y.1‖ ≠ 1}, (isOpen_ne_fun (continuous_norm.comp continuous_fst)
      continuous_const).mem_nhds hp, fun _ => 0, contDiffOn_const, fun y hy hy1 => absurd hy1 hy⟩

end FurtherProofs.SingularCube
