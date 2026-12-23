/-
The 3-sphere as an orbifold on which the square roots of two functions are smooth.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Diffeomorph
import Canon.Lemmas.FurtherProofs.Orbifold.DoubleCover.Metric
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Basic

/-!
# The 3-sphere and two functions

Let the function `ζ` on the 3-sphere with simple zeros be the product of two functions without
common zeros.  Then the square roots of the two functions are smooth near each point of the double
cover of the sphere which is branched along the zeros of `ζ`.

## Main definitions

* `FurtherProofs.Orbifold.SimpleFunction.coneMetric`: the cone metric of a function.
* `FurtherProofs.Orbifold.coneSphereDiffeomorph`: the unit sphere of `ℝ⁴`.

## Main result

* `FurtherProofs.Orbifold.isHopfSpace_coneSphere`: the square roots.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric SingularInstanton Function Module

noncomputable section

namespace FurtherProofs.Orbifold

variable (ζ : SimpleFunction)

/-- The cone metric of a function. -/
def SimpleFunction.coneMetric : ConeMetric ζ where
  gram := SingularInstanton.coneMetric ζ.toFun
  form p := ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2
  contDiff_form := ((contDiff_norm_sq ℝ).comp (contDiff_fst.comp contDiff_snd)).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.comp contDiff_snd))
  form_smul p ξ r := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  isSymm_gram _ := Matrix.IsSymm.ext fun a b => by
    simp only [SingularInstanton.coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      eq_comm, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  sum_gram {y} c z hy hc := by
    have h1 : ‖y.root‖ ^ 2 = ‖ζ.toFun y.point‖ := by rw [← norm_pow, y.root_sq]
    have h2 : z = (∑ a, c a • frameDeriv a ζ.toFun y.point) / (2 * y.root) := by
      rw [eq_div_iff (mul_ne_zero two_ne_zero hy), mul_comm]
      exact hc
    show _ = ‖∑ a, c a • (y.point * imUnit a)‖ ^ 2 + ‖z‖ ^ 2
    rw [norm_sq_sum_smul_mul_imUnit y.norm_point, h2, norm_div, div_pow, norm_mul, mul_pow, h1,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [SingularInstanton.coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply,
      dotProduct, Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im, smul_eq_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    norm_num [Fin.ext_iff, Fin.reduceEq]
    ring
  form_pos {y} c z _ h := by
    show 0 < ‖∑ a, c a • (y.point * imUnit a)‖ ^ 2 + ‖z‖ ^ 2
    obtain h | h := h
    · have h1 : 0 < c ⬝ᵥ c := by simpa using Matrix.dotProduct_star_self_pos_iff.2 h
      rw [norm_sq_sum_smul_mul_imUnit y.norm_point]
      positivity
    · positivity

/-- The sphere with its usual charts. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (ConeSphere ζ) :=
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 3)) (sphere (0 : ℍ[ℝ]) 1))

instance : IsManifold (𝓡 3) ∞ (ConeSphere ζ) :=
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  inferInstanceAs (IsManifold (𝓡 3) ∞ (sphere (0 : ℍ[ℝ]) 1))

theorem contMDiff_coneSphere_val : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x : ConeSphere ζ => x.1 :=
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)

/-- The unit sphere of `ℝ⁴`. -/
def coneSphereDiffeomorph :
    ConeSphere ζ ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := (toConeSphere ζ).symm.toEquiv
  contMDiff_toFun :=
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    (Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coneSphere_val ζ)).codRestrict_sphere _
  contMDiff_invFun :=
    have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.contDiff.contMDiff.comp
      contMDiff_coe_sphere).codRestrict_sphere _

variable {ζ}

theorem toQuaternion_coneSphereDiffeomorph (x : ConeSphere ζ) :
    toQuaternion (coneSphereDiffeomorph ζ x) = x.1 :=
  congrArg Subtype.val ((toConeSphere ζ).apply_symm_apply x)

theorem DoubleCover.contMDiff_proj : ContMDiff (𝓡 3) (𝓡 3) ∞ (proj (ζ := ζ)) :=
  have : Fact (finrank ℝ ℍ[ℝ] = 3 + 1) := ⟨Quaternion.finrank_eq_four⟩
  contMDiff_point.codRestrict_sphere (fun y => mem_sphere_zero_iff_norm.2 y.norm_point)

/-- A smooth function has a smooth square root near a point where it is not zero. -/
private theorem exists_sqrt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℂ}
    (hf : ContDiff ℝ ∞ f) {x : V} (hx : f x ≠ 0) : ∃ (W : Set V) (b : V → ℂ), IsOpen W ∧ x ∈ W ∧
      ContDiffOn ℝ ∞ b W ∧ ∀ y ∈ W, b y ≠ 0 ∧ b y ^ 2 = f y := by
  obtain ⟨c, hc⟩ : ∃ c, c ^ 2 = f x := ⟨_, Complex.cpow_nat_inv_pow (f x) two_ne_zero⟩
  refine ⟨{y | f y / f x ∈ Complex.slitPlane},
    fun y => c * Complex.exp (Complex.log (f y / f x) / 2),
    Complex.isOpen_slitPlane.preimage (hf.continuous.div_const _), by simp [hx],
    fun y hy => ContDiffAt.contDiffWithinAt ?_, fun y hy => ⟨mul_ne_zero (fun h => hx ?_)
      (Complex.exp_ne_zero _), ?_⟩⟩
  · exact contDiffAt_const.mul ((((Complex.contDiffAt_log hy).restrict_scalars ℝ).comp y
      (hf.contDiffAt.div_const _)).div_const _).cexp
  · rw [← hc, h, zero_pow two_ne_zero]
  · rw [mul_pow, hc, ← Complex.exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero,
      Complex.exp_log (Complex.slitPlane_ne_zero hy), mul_div_cancel₀ _ hx]

/-- Two functions on the double cover whose product is the root determine tangent vectors. -/
private theorem injective_mfderiv {W : Set (DoubleCover ζ)} (hW : IsOpen W)
    {r : DoubleCover ζ → ℂ × ℂ} (hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℂ) ∞ r W)
    (h : ∀ y ∈ W, (r y).1 * (r y).2 = y.root) {z : DoubleCover ζ} (hz : z ∈ W) :
    Injective (mfderiv (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, ℂ × ℂ)) (fun z => (z.proj, r z)) z) := by
  let g (p : ConeSphere ζ × (ℂ × ℂ)) : ℍ[ℝ] × ℂ := (p.1.1, p.2.1 * p.2.2)
  have hg : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ g :=
    ((contMDiff_coneSphere_val ζ).comp contMDiff_fst).prodMk_space
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp contMDiff_snd)
  have h1 : DoubleCover.pair =ᶠ[𝓝 z] g ∘ fun z => (z.proj, r z) := by
    filter_upwards [hW.mem_nhds hz] with y hy using Prod.ext rfl (h y hy).symm
  have h2 := DoubleCover.injective_ambient z
  rw [DoubleCover.ambient, h1.mfderiv_eq, mfderiv_comp z (hg.mdifferentiable (by simp) _)
    ((DoubleCover.contMDiff_proj.contMDiffAt.prodMk (hr.contMDiffAt
      (hW.mem_nhds hz))).mdifferentiableAt (by simp))] at h2
  exact .of_comp (f := mfderiv ((𝓡 3).prod 𝓘(ℝ, ℂ × ℂ)) 𝓘(ℝ, ℍ[ℝ] × ℂ) g _) h2

/-- Square roots of two functions whose product is the root. -/
private theorem exists_roots {f g : ℍ[ℝ] → ℂ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ x, ‖x‖ = 1 → ζ.toFun x = f x * g x) {y : DoubleCover ζ} (hy : f y.point ≠ 0) :
    ∃ (W : Set (DoubleCover ζ)) (a b : DoubleCover ζ → ℂ), IsOpen W ∧ y ∈ W ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ a W ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ b W ∧
        ∀ z ∈ W, a z * b z = z.root ∧ a z ^ 2 = f z.point ∧ b z ^ 2 = g z.point := by
  obtain ⟨W, a, hW, hyW, ha, h1⟩ := exists_sqrt hf hy
  have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun z : DoubleCover ζ => a z.point)
      (DoubleCover.point ⁻¹' W) :=
    ha.contMDiffOn.comp DoubleCover.contMDiff_point.contMDiffOn fun _ hz => hz
  refine ⟨DoubleCover.point ⁻¹' W, fun z => a z.point, fun z => z.root * (a z.point)⁻¹,
    hW.preimage DoubleCover.contMDiff_point.continuous, hyW, h2,
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp_contMDiffOn
      (DoubleCover.contMDiff_root.contMDiffOn.prodMk_space fun z hz =>
        (contDiffAt_inv ℝ (h1 _ hz).1).contMDiffAt.comp_contMDiffWithinAt z (h2 z hz)),
    fun z hz => ⟨?_, (h1 _ hz).2, ?_⟩⟩
  · rw [mul_left_comm, mul_inv_cancel₀ (h1 _ hz).1, mul_one]
  · rw [mul_pow, inv_pow, (h1 _ hz).2, z.root_sq, h _ z.norm_point, mul_comm, inv_mul_cancel_left₀]
    exact fun h0 => (h1 _ hz).1 (sq_eq_zero_iff.1 ((h1 _ hz).2.trans h0))

/-- **The sphere is an orbifold on which the square roots of two functions are smooth.** -/
theorem isHopfSpace_coneSphere {Ψ : ℍ[ℝ] → ℂ × ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (h0 : ∀ x, ‖x‖ = 1 → Ψ x ≠ 0) (h : ∀ x, ‖x‖ = 1 → ζ.toFun x = (Ψ x).1 * (Ψ x).2) :
    IsHopfSpace (𝓡 3) fun x : ConeSphere ζ => Ψ x.1 where
  contMDiff_proj := DoubleCover.contMDiff_proj
  mem_regular_iff {y} := by
    have h1 (y : DoubleCover ζ) : y.root ≠ 0 ↔ (Ψ y.point).1 ≠ 0 ∧ (Ψ y.point).2 ≠ 0 := by
      rw [← pow_ne_zero_iff two_ne_zero, y.root_sq, h _ y.norm_point, mul_ne_zero_iff]
    exact (DoubleCover.mem_regular_iff (y := y)).trans (h1 y)
  exists_isRoot (y : DoubleCover ζ) := by
    by_cases hy : (Ψ y.point).1 = 0
    · have hy2 : (Ψ y.point).2 ≠ 0 := fun h1 => h0 _ y.norm_point (Prod.ext hy h1)
      obtain ⟨W, a, b, hW, hyW, ha, hb, h1⟩ :=
        exists_roots hΨ.snd (fun x hx => (h x hx).trans (mul_comm _ _)) hy2
      exact ⟨W, fun z => (b z, a z), hyW, ⟨hW, hb.prodMk_space ha, fun {z} hz =>
        Prod.ext (h1 z hz).2.2 (h1 z hz).2.1⟩, fun z hz => injective_mfderiv hW
          (hb.prodMk_space ha) (fun u hu => (mul_comm _ _).trans (h1 u hu).1) hz⟩
    · obtain ⟨W, a, b, hW, hyW, ha, hb, h1⟩ := exists_roots hΨ.fst h hy
      exact ⟨W, fun z => (a z, b z), hyW, ⟨hW, ha.prodMk_space hb, fun {z} hz =>
        Prod.ext (h1 z hz).2.1 (h1 z hz).2.2⟩, fun z hz => injective_mfderiv hW
          (ha.prodMk_space hb) (fun u hu => (h1 u hu).1) hz⟩

end FurtherProofs.Orbifold
