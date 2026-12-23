/-
The cover of the model half-plane by a compact set and horodiscs.
-/
import Canon.Lemmas.Kleinian.Gluing.Cusp
import Canon.Lemmas.Kleinian.Jordan.CuspData
import Canon.Lemmas.Kleinian.Jordan.Model
import Canon.Lemmas.Kleinian.Jordan.ModelLimits
import Canon.Lemmas.Kleinian.Tile.DeepCusp
import Canon.Lemmas.Kleinian.Univalent.HalfPlane

/-!
# The cover in the model

Let a simply connected region be covered by translates of a compact set and of finitely many
half-planes inside it, on each of which an element translates by `1`.  Read in the model, the
translation moves the image of a point at height `y` at most as far as the unit translation moves
a point at height `y`, by the lemma of Schwarz.  So the real matrix of the element is parabolic,
and in coordinates in which it translates by `±1` the half-plane above height `1` lands above
height `1`.  Hence translates of a compact set and of horodiscs cover the model half-plane.

## Main results

* `Kleinian.Jordan.dist_apply_le_of_mapsTo`: the lemma of Schwarz and Pick for distances.
* `Kleinian.Jordan.sq_add_eq_four_of_moves_little`: small displacements give a parabolic matrix.
* `Kleinian.Jordan.exists_model_cover`: the cover.
* `Kleinian.Jordan.exists_hasCuspData_model`: the cusp data of the Riemann map.
-/

open Complex Filter Topology Set Hyperbolic Kleinian.Uniformisation
open UpperHalfPlane (fixQuadratic)
open scoped MatrixGroups OnePoint UpperHalfPlane

noncomputable section

namespace Kleinian.Jordan

/-- **Schwarz and Pick**: a holomorphic map of the half-plane into itself shrinks distances. -/
theorem dist_apply_le_of_mapsTo {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ {z | 0 < z.im})
    (hm : MapsTo ψ {z | 0 < z.im} {z | 0 < z.im}) (w v : ℍ) :
    dist (⟨ψ v, hm v.im_pos⟩ : ℍ) ⟨ψ w, hm w.im_pos⟩ ≤ dist v w := by
  set σ : ℍ := ⟨ψ w, hm w.im_pos⟩
  set F : ℂ → ℂ := fun u =>
    (ψ (Univalent.discChart w u) - σ) / (ψ (Univalent.discChart w u) - starRingEnd ℂ (σ : ℂ))
  have hne : ∀ u : ℂ, 0 < u.im → u - starRingEnd ℂ (σ : ℂ) ≠ 0 := fun u hu e => by
    have := congrArg Complex.im e
    simp at this
    linarith [σ.im_pos]
  have hψd : DifferentiableOn ℂ (fun u => ψ (Univalent.discChart w u)) (Metric.ball 0 1) :=
    hd.comp (fun u hu => (Univalent.hasDerivAt_discChart w
      (mem_ball_zero_iff.1 hu)).differentiableAt.differentiableWithinAt)
      (Univalent.mapsTo_discChart w)
  have hFd : DifferentiableOn ℂ F (Metric.ball 0 1) :=
    (hψd.sub_const _).div (hψd.sub_const _) fun u hu =>
      hne _ (hm (Univalent.mapsTo_discChart w hu))
  have hFm : MapsTo F (Metric.ball 0 1) (Metric.closedBall 0 1) := fun u hu =>
    Metric.ball_subset_closedBall (Univalent.discCoord_mem_ball σ
      ⟨ψ (Univalent.discChart w u), hm (Univalent.mapsTo_discChart w hu)⟩)
  have hF0 : F 0 = 0 := by simp [F, σ, Univalent.discChart_zero]
  have h := Complex.norm_le_norm_of_mapsTo_ball hFd hFm hF0
    (mem_ball_zero_iff.1 (Univalent.discCoord_mem_ball w v))
  have hFv : F (Univalent.discCoord w v) = Univalent.discCoord σ ⟨ψ v, hm v.im_pos⟩ := by
    simp only [F, Univalent.discChart_discCoord]
    rfl
  rw [hFv, Univalent.norm_discCoord, Univalent.norm_discCoord] at h
  have h2 := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) (Real.tanh_lt_one _) h
  rw [Real.artanh_tanh, Real.artanh_tanh] at h2
  linarith

/-- The unit translation moves a point at height `y` by half sine `1 / (2 y)`. -/
theorem sinh_half_dist_vadd_one (w : ℍ) :
    Real.sinh (dist w ((1 : ℝ) +ᵥ w) / 2) = 1 / (2 * w.im) := by
  rw [UpperHalfPlane.sinh_half_dist, UpperHalfPlane.coe_vadd, UpperHalfPlane.vadd_im,
    Real.sqrt_mul_self w.im_pos.le, Complex.dist_eq]
  norm_num

/-- A matrix of infinite order in a discrete group which moves some points as little as one likes
is parabolic. -/
theorem sq_add_eq_four_of_moves_little {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ]
    {a : SL(2, ℝ)} (ha : a ∈ Γ) (hord : ∀ n : ℕ, 0 < n → a ^ n ≠ 1)
    (hsmall : ∀ ε > 0, ∃ z : ℍ, Real.sinh (dist z (a • z) / 2) ≤ ε) :
    (a 0 0 + a 1 1) ^ 2 = 4 := by
  have hdet : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact a.2
  rcases lt_trichotomy ((a 0 0 + a 1 1) ^ 2) 4 with hlt | heq | hgt
  · exfalso
    -- an elliptic element has finite order
    obtain ⟨z, hfix, -⟩ := (UpperHalfPlane.existsUnique_smul_eq_self_iff a).2 (by
      rw [Matrix.GeneralLinearGroup.IsElliptic, Matrix.IsElliptic, Matrix.discr_fin_two]
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.trace_fin_two,
        Matrix.SpecialLinearGroup.det_coe]
      linarith)
    have hpow : ∀ n : ℕ, a ^ n • z = z := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, hfix, ih]
    refine (Set.infinite_range_of_injective (f := fun n : ℕ => a ^ n) fun m n e => ?_).mono ?_
      (Gluing.finite_setOf_dist_le Γ z 0)
    · rcases lt_trichotomy m n with h | h | h
      · exact absurd (mul_left_cancel (a := a ^ m) (by
          rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]; exact e.symm))
          (hord (n - m) (by omega))
      · exact h
      · exact absurd (mul_left_cancel (a := a ^ n) (by
          rw [← pow_add, Nat.add_sub_cancel' h.le, mul_one]; exact e))
          (hord (m - n) (by omega))
    · rintro _ ⟨n, rfl⟩
      exact ⟨pow_mem ha n, by rw [hpow, dist_self]⟩
  · exact heq
  · exfalso
    set s := (a 0 0 + a 1 1) ^ 2 - 4 with hs
    have hs0 : 0 < s := by linarith
    obtain ⟨z, hz⟩ := hsmall (√s / 4) (by positivity)
    have hy : 0 < z.im * (a • z).im := mul_pos z.im_pos (a • z).im_pos
    have h1 := Tile.sq_trace_sub_four_mul_le a z
    rw [UpperHalfPlane.sinh_half_dist, Complex.dist_eq, div_le_iff₀ (by positivity),
      norm_sub_rev] at hz
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [show (√s / 4 * (2 * √(z.im * (a • z).im))) ^ 2 =
      √s ^ 2 * √(z.im * (a • z).im) ^ 2 / 4 by ring, Real.sq_sqrt hs0.le,
      Real.sq_sqrt hy.le] at h2
    nlinarith [mul_pos hs0 hy]

/-- A parabolic matrix other than `1` and `-1` translates by `1` or by `-1` in suitable
coordinates. -/
theorem exists_conj_translation {a : SL(2, ℝ)} (ht : (a 0 0 + a 1 1) ^ 2 = 4) (h1 : a ≠ 1)
    (h2 : a ≠ -1) :
    ∃ (M : SL(2, ℝ)) (e : ℝ), (e = 1 ∨ e = -1) ∧ (M⁻¹ * a * M) 1 0 = 0 ∧
      (M⁻¹ * a * M) 0 0 = (M⁻¹ * a * M) 1 1 ∧ (M⁻¹ * a * M) 0 0 * (M⁻¹ * a * M) 0 1 = e := by
  obtain ⟨N, hN⟩ := Gluing.exists_conj_apply_one_zero_eq_zero ht
  set x := N⁻¹ * a * N
  have hxt : (x 0 0 + x 1 1) ^ 2 = 4 := by
    have hd : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
      have h' := N.det_coe; rwa [Matrix.det_fin_two] at h'
    have e : x 0 0 + x 1 1 = a 0 0 + a 1 1 := by
      simp only [x, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (a 0 0 + a 1 1) * hd
    rw [e, ht]
  obtain ⟨had, ha2⟩ := Gluing.apply_eq_of_trace_sq hN hxt
  have hb : x 0 1 ≠ 0 := Gluing.apply_zero_one_ne_zero hN hxt
    (fun e => h1 (by simpa [x, mul_assoc, inv_mul_eq_iff_eq_mul] using e))
    fun e => h2 (by
      have e' : a = N * x * N⁻¹ := by simp [x, mul_assoc]
      rw [e', e]
      simp)
  set t := x 0 0 * x 0 1
  have ht0 : t ≠ 0 := mul_ne_zero (fun e => by simp [e] at ha2) hb
  have hr : √|t| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.2 ht0)
  set D := UpperHalfPlane.slDilation √|t| hr
  have hD : D⁻¹ * x * D =
      ⟨!![x 0 0, x 0 1 / |t|; 0, x 0 0], by simp [Matrix.det_fin_two, ← sq, ha2]⟩ := by
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    have hsq : √|t| * √|t| = |t| := Real.mul_self_sqrt (abs_nonneg t)
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
      Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;>
      simp [D, UpperHalfPlane.slDilation, Matrix.vecMul, dotProduct,
        Matrix.mul_apply, Fin.sum_univ_two, hN, ← had]
    · field_simp
    · rw [mul_comm (√|t|)⁻¹, mul_assoc, ← mul_inv, hsq, div_eq_mul_inv]
    · field_simp
  refine ⟨N * D, t / |t|, ?_, ?_⟩
  · rcases abs_choice t with e | e <;> rw [e]
    · exact Or.inl (div_self ht0)
    · exact Or.inr (by rw [div_neg, div_self ht0])
  · rw [show (N * D)⁻¹ * a * (N * D) = D⁻¹ * x * D by simp [x, mul_assoc], hD]
    simp [t, mul_div_assoc]

/-- A triangular conjugate with equal eigenvalues translates, also at infinity. -/
theorem apply_eq_add_of_conj {M a : SL(2, ℝ)} {e : ℝ} (h0 : (M⁻¹ * a * M) 1 0 = 0)
    (hd : (M⁻¹ * a * M) 0 0 = (M⁻¹ * a * M) 1 1)
    (he : (M⁻¹ * a * M) 0 0 * (M⁻¹ * a * M) 0 1 = e) :
    (∀ z : ℂ, moebiusAtInfinity (complexMatrix a) (moebiusAtInfinity (complexMatrix M) z) =
      moebiusAtInfinity (complexMatrix M) ((z + e : ℂ) : OnePoint ℂ)) ∧
      moebiusAtInfinity (complexMatrix a) (moebiusAtInfinity (complexMatrix M) ∞) =
        moebiusAtInfinity (complexMatrix M) ∞ := by
  set x := M⁻¹ * a * M
  have hx : complexMatrix a * complexMatrix M = complexMatrix M * complexMatrix x := by
    rw [← complexMatrix_mul, ← complexMatrix_mul]
    simp [x, mul_assoc]
  have hdet : x 0 0 * x 0 0 = 1 := by
    have := x.det_coe
    rwa [Matrix.det_fin_two, h0, mul_zero, sub_zero, ← hd] at this
  have hne : (x 0 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul_eq_one hdet)
  refine ⟨fun z => ?_, ?_⟩
  · rw [← moebiusAtInfinity_mul, hx, moebiusAtInfinity_mul,
      moebiusAtInfinity_coe_div (by simpa [complexMatrix_apply, h0, ← hd] using hne)]
    simp only [complexMatrix_apply, h0, ← hd, Complex.ofReal_zero, zero_mul, zero_add, ← he,
      Complex.ofReal_mul]
    congr 2
    field_simp
    have : ((x 0 0 : ℂ)) * x 0 0 = 1 := by exact_mod_cast hdet
    linear_combination (-(x 0 1 : ℂ)) * this
  · rw [← moebiusAtInfinity_mul, hx, moebiusAtInfinity_mul,
      moebiusAtInfinity_infty (complexMatrix x), if_pos (by simp [complexMatrix_apply, h0])]

/-- A triangular conjugate with equal eigenvalues and a non-trivial translation is parabolic. -/
theorem isParabolic_of_conj {M a : SL(2, ℝ)} {e : ℝ} (he0 : e ≠ 0)
    (h0 : (M⁻¹ * a * M) 1 0 = 0) (hd : (M⁻¹ * a * M) 0 0 = (M⁻¹ * a * M) 1 1)
    (he : (M⁻¹ * a * M) 0 0 * (M⁻¹ * a * M) 0 1 = e) :
    (complexMatrix a : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
  have htr := (apply_eq_add_of_conj h0 hd he).1
  refine ⟨?_, ?_⟩
  · rintro ⟨c, hc⟩
    have hfix : ∀ p, moebiusAtInfinity (complexMatrix a) p = p := fun p => by
      have hc10 : complexMatrix a 1 0 = 0 := by rw [← hc]; simp
      have hc01 : complexMatrix a 0 1 = 0 := by rw [← hc]; simp
      have hc00 : complexMatrix a 0 0 = complexMatrix a 1 1 := by rw [← hc]; simp
      have hd1 : complexMatrix a 1 1 ≠ 0 := fun e' => by
        have := (complexMatrix a).det_coe
        rw [Matrix.det_fin_two, hc10, hc00, e'] at this
        simp at this
      induction p using OnePoint.rec with
      | infty => rw [moebiusAtInfinity_infty, if_pos hc10]
      | coe w =>
        rw [moebiusAtInfinity_coe_div (by simpa [hc10] using hd1), hc10, hc01, hc00, zero_mul,
          zero_add, add_zero, mul_div_cancel_left₀ w hd1]
    have h := htr 0
    rw [hfix, zero_add] at h
    exact he0 (Complex.ofReal_eq_zero.1
      (OnePoint.coe_injective ((moebiusHomeomorph _).injective h)).symm)
  · set x := M⁻¹ * a * M with hx
    have hdM : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      have h' := M.det_coe; rwa [Matrix.det_fin_two] at h'
    have ha : a 0 0 * a 1 1 - a 0 1 * a 1 0 = 1 := by
      have h' := a.det_coe; rwa [Matrix.det_fin_two] at h'
    have htx : x 0 0 + x 1 1 = a 0 0 + a 1 1 := by
      simp only [hx, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
        Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination (a 0 0 + a 1 1) * hdM
    have hdx : x 0 0 * x 1 1 = 1 := by
      have := x.det_coe
      rwa [Matrix.det_fin_two, h0, mul_zero, sub_zero] at this
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    simp only [complexMatrix_apply]
    have : (a 0 0 + a 1 1) ^ 2 = 4 := by
      rw [← htx, ← hd]; rw [← hd] at hdx; linear_combination 4 * hdx
    have hC : ((a 0 0 : ℂ) + a 1 1) ^ 2 = 4 := by exact_mod_cast this
    have haC : (a 0 0 : ℂ) * a 1 1 - a 0 1 * a 1 0 = 1 := by exact_mod_cast ha
    linear_combination hC - 4 * haC

variable {U : Set (OnePoint ℂ)} {φ : OnePoint ℂ → OnePoint ℂ} {h : ℂ → ℂ} {m : SL(2, ℂ)}
  {H : Subgroup SL(2, ℂ)}

/-- The real side of the model group has discrete image in the real matrices. -/
theorem discreteTopology_map_fst [DiscreteTopology H]
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z) :
    DiscreteTopology ((modelGroup φ H).map (MonoidHom.fst SL(2, ℝ) SL(2, ℂ))) := by
  have := discreteTopology_range_of_tendsto (tendsto_modelLeft (H := H) hd hi hφ)
  refine DiscreteTopology.of_continuous_injective (β := (modelLeft φ H).range)
    (f := fun x => ⟨complexMatrix x.1, by
      obtain ⟨q, hq, e⟩ := Subgroup.mem_map.1 x.2
      exact ⟨⟨q, hq⟩, congrArg complexMatrix e⟩⟩) ?_ fun x y e => Subtype.ext ?_
  · refine Continuous.subtype_mk (continuous_induced_rng.2 ?_) _
    exact continuous_pi fun i => continuous_pi fun j => Complex.continuous_ofReal.comp
      (((continuous_subtype_val : Continuous fun g : SL(2, ℝ) =>
          (g : Matrix (Fin 2) (Fin 2) ℝ)).matrix_elem i j).comp
        (continuous_subtype_val
          (p := fun g => g ∈ (modelGroup φ H).map (MonoidHom.fst SL(2, ℝ) SL(2, ℂ)))))
  · exact Subtype.ext (Matrix.map_injective Complex.ofReal_injective
      (congrArg Subtype.val (congrArg Subtype.val e)))

/-- The compact sets of the image are images of compact sets of the half-plane. -/
theorem exists_isCompact_preimage (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKU : K ⊆ φ '' upperSphere) :
    IsCompact ((fun z : ℍ => φ ((z : ℂ) : OnePoint ℂ)) ⁻¹' K) := by
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  set C : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' (moebiusAtInfinity m '' K)
  have hsub : ∀ y ∈ moebiusAtInfinity m '' K, ∃ z : ℂ, 0 < z.im ∧ (h z : OnePoint ℂ) = y := by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := hKU hk
    exact ⟨z, hz, (hφ z hz).symm⟩
  have hC : IsCompact C := by
    refine OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage'
      (hK.image (continuous_moebiusAtInfinity m)) fun y hy => ?_
    obtain ⟨z, -, e⟩ := hsub y hy
    exact ⟨h z, e⟩
  have hCsub : C ⊆ h '' {z : ℂ | 0 < z.im} := fun w hw => by
    obtain ⟨z, hz, e⟩ := hsub _ hw
    exact ⟨z, hz, OnePoint.coe_injective e⟩
  have hT := hC.image_of_continuousOn
    ((differentiableOn_invFunOn ho hd hi).continuousOn.mono hCsub)
  refine UpperHalfPlane.isEmbedding_coe.isCompact_iff.2 ?_
  convert hT using 1
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨h u, ⟨_, hu, hφ _ u.im_pos⟩, hi.leftInvOn_invFunOn u.im_pos⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hCsub hw
    rw [hi.leftInvOn_invFunOn hu]
    refine ⟨⟨u, hu⟩, ?_, rfl⟩
    obtain ⟨k, hk, e⟩ := hw
    rw [← hφ u hu] at e
    have e' : k = φ (u : OnePoint ℂ) := (moebiusHomeomorph m).injective e
    rw [Set.mem_preimage, UpperHalfPlane.coe_mk, ← e']
    exact hk

/-- **The cover in the model.**  Translates of a compact set and of horodiscs at parabolic points
of the real side cover the half-plane, if translates of a compact set and of half-planes in the
image, each translated by an element, cover the image. -/
theorem exists_model_cover [DiscreteTopology H]
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (himg : φ '' upperSphere = U) (hinv : ∀ b ∈ H, ∀ x ∈ U, moebiusAtInfinity b x ∈ U)
    {K : Set (OnePoint ℂ)} (hK : IsCompact K) (hKU : K ⊆ U) {κ : Type*} (M τ : κ → SL(2, ℂ))
    (hτH : ∀ j, τ j ∈ H)
    (htrans : ∀ j (z : ℂ), moebiusAtInfinity (τ j) (moebiusAtInfinity (M j) z) =
      moebiusAtInfinity (M j) ((z + 1 : ℂ) : OnePoint ℂ))
    (hM : ∀ j (z : ℂ), 0 < z.im → moebiusAtInfinity (M j) z ∈ U)
    (hcov : ∀ u ∈ U, ∃ γ ∈ H, moebiusAtInfinity γ u ∈ K ∨
      ∃ j, ∃ z : ℂ, 1 ≤ z.im ∧ moebiusAtInfinity γ u = moebiusAtInfinity (M j) z) :
    ∃ (K' : Set ℍ) (N : κ → SL(2, ℝ)) (p : κ → modelGroup φ H), IsCompact K' ∧
      (∀ j, (modelRight φ H (p j) = τ j ∨ modelRight φ H (p j) = (τ j)⁻¹) ∧
        (modelLeft φ H (p j) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
        moebiusAtInfinity (modelLeft φ H (p j)) (moebiusAtInfinity (complexMatrix (N j)) ∞) =
          moebiusAtInfinity (complexMatrix (N j)) ∞ ∧
        ∀ z : ℂ, moebiusAtInfinity (modelLeft φ H (p j))
            (moebiusAtInfinity (complexMatrix (N j)) z) =
          moebiusAtInfinity (complexMatrix (N j)) ((z + 1 : ℂ) : OnePoint ℂ)) ∧
      ∀ w : ℍ, ∃ q : modelGroup φ H,
        q.1.1 • w ∈ K' ∨ ∃ j, 1 ≤ ((N j)⁻¹ • q.1.1 • w).im := by
  classical
  have ho : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hinj := injective_of_univalent hi hφ
  set Γ : Subgroup SL(2, ℝ) := (modelGroup φ H).map (MonoidHom.fst SL(2, ℝ) SL(2, ℂ))
  have hΓ : DiscreteTopology Γ := discreteTopology_map_fst hd hi hφ
  -- one cusp
  have hcusp : ∀ j, ∃ (N : SL(2, ℝ)) (p : modelGroup φ H),
      (modelRight φ H p = τ j ∨ modelRight φ H p = (τ j)⁻¹) ∧
      (modelLeft φ H p : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧
      moebiusAtInfinity (modelLeft φ H p) (moebiusAtInfinity (complexMatrix N) ∞) =
        moebiusAtInfinity (complexMatrix N) ∞ ∧
      (∀ z : ℂ, moebiusAtInfinity (modelLeft φ H p) (moebiusAtInfinity (complexMatrix N) z) =
        moebiusAtInfinity (complexMatrix N) ((z + 1 : ℂ) : OnePoint ℂ)) ∧
      ∀ u : ℍ, ∀ z : ℂ, 1 ≤ z.im → φ (u : ℂ) = moebiusAtInfinity (M j) z →
        1 ≤ (N⁻¹ • u).im := by
    intro j
    obtain ⟨a, ha⟩ := exists_mem_modelGroup hd hi hφ himg hinv (hτH j)
    set k := m * M j
    have hk : ∀ z : ℂ, 0 < z.im → ∃ u : ℂ, 0 < u.im ∧ φ u = moebiusAtInfinity (M j) z ∧
        moebiusAtInfinity k z = (h u : OnePoint ℂ) := fun z hz => by
      obtain ⟨_, ⟨u, hu, rfl⟩, e⟩ := himg.symm ▸ hM j z hz
      exact ⟨u, hu, e, by rw [moebiusAtInfinity_mul, ← e, hφ u hu]⟩
    have hden : ∀ z : ℂ, 0 < z.im → k 1 0 * z + k 1 1 ≠ 0 := fun z hz e => by
      obtain ⟨u, -, -, he⟩ := hk z hz
      rw [moebiusAtInfinity_coe_pole e] at he
      exact OnePoint.infty_ne_coe _ he
    set g : ℂ → ℂ := fun z => (k 0 0 * z + k 0 1) / (k 1 0 * z + k 1 1)
    have hg : ∀ z : ℂ, 0 < z.im →
        ∃ u : ℂ, 0 < u.im ∧ φ u = moebiusAtInfinity (M j) z ∧ g z = h u := fun z hz => by
      obtain ⟨u, hu, e, he⟩ := hk z hz
      rw [moebiusAtInfinity_coe_div (hden z hz), OnePoint.coe_eq_coe] at he
      exact ⟨u, hu, e, he⟩
    set ψ := Function.invFunOn h {z : ℂ | 0 < z.im} ∘ g
    have hψd : DifferentiableOn ℂ ψ {z | 0 < z.im} :=
      (differentiableOn_invFunOn ho hd hi).comp
        ((Differentiable.differentiableOn (by fun_prop)).div
          (Differentiable.differentiableOn (by fun_prop)) hden) fun z hz => by
          obtain ⟨u, hu, -, e⟩ := hg z hz
          exact ⟨u, hu, e.symm⟩
    have hψm : MapsTo ψ {z | 0 < z.im} {z | 0 < z.im} := fun z hz => by
      obtain ⟨u, hu, -, e⟩ := hg z hz
      exact Function.invFunOn_mem ⟨u, hu, e.symm⟩
    have hψ : ∀ z : ℂ, 0 < z.im → φ (ψ z) = moebiusAtInfinity (M j) z := fun z hz => by
      obtain ⟨u, hu, e, he⟩ := hg z hz
      simp only [ψ, Function.comp_apply]
      rw [he, hi.leftInvOn_invFunOn hu, e]
    have hmove : ∀ w : ℍ, Real.sinh (dist (⟨ψ w, hψm w.im_pos⟩ : ℍ)
        (a • ⟨ψ w, hψm w.im_pos⟩) / 2) ≤ 1 / (2 * w.im) := by
      intro w
      have e : a • (⟨ψ w, hψm w.im_pos⟩ : ℍ) =
          ⟨ψ ((1 : ℝ) +ᵥ w : ℍ), hψm ((1 : ℝ) +ᵥ w).im_pos⟩ := hinj (by
        simp only
        rw [ha.2, UpperHalfPlane.coe_mk, hψ _ w.im_pos, hψ _ ((1 : ℝ) +ᵥ w).im_pos, htrans,
          UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm])
      rw [← sinh_half_dist_vadd_one, e, Real.sinh_le_sinh]
      linarith [dist_apply_le_of_mapsTo hψd hψm ((1 : ℝ) +ᵥ w) w]
    have hord : ∀ n : ℕ, 0 < n → a ^ n ≠ 1 := fun n hn e => by
      have hm := pow_mem ha n
      have htn : ∀ z : ℂ, moebiusAtInfinity (τ j ^ n) (moebiusAtInfinity (M j) z) =
          moebiusAtInfinity (M j) ((z + n : ℂ) : OnePoint ℂ) := by
        clear hm e hn
        induction n with
        | zero => simp [moebiusAtInfinity_one]
        | succ n ih =>
          intro z
          rw [pow_succ', moebiusAtInfinity_mul, ih, htrans]
          push_cast
          ring_nf
      have := htn 0
      rcases eq_one_or_eq_neg_one_of_mem_modelGroup hi hφ hm
        (fun z => by rw [Prod.pow_fst, e, one_smul]) with e' | e' <;>
      · rw [Prod.pow_snd] at e'
        rw [e', zero_add] at this
        simp only [moebiusAtInfinity_one, moebiusAtInfinity_neg_one] at this
        have := OnePoint.coe_injective ((moebiusHomeomorph (M j)).injective this)
        exact hn.ne' (Nat.cast_eq_zero.1 this.symm)
    have ht := sq_add_eq_four_of_moves_little (Γ := Γ) (a := a)
      (Subgroup.mem_map.2 ⟨(a, τ j), ha, rfl⟩) hord fun ε hε => by
      refine ⟨⟨_, hψm (show 0 < ((1 / ε : ℝ) * I : ℂ).im by simp [hε])⟩,
        (hmove ⟨(1 / ε : ℝ) * I, by simp [hε]⟩).trans ?_⟩
      simp only [← UpperHalfPlane.coe_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_im, Complex.I_re, mul_one, mul_zero,
        add_zero]
      field_simp
      norm_num
    obtain ⟨N, e, he, h0, hdd, hN⟩ := exists_conj_translation ht
      (fun e => hord 1 one_pos (by simpa using e))
      (fun e => hord 2 two_pos (by rw [e]; simp))
    -- high points stay high
    have hhigh : ∀ u : ℍ, ∀ z : ℂ, 1 ≤ z.im → φ (u : ℂ) = moebiusAtInfinity (M j) z →
        1 ≤ (N⁻¹ • u).im := by
      intro u z hz hu
      set w : ℍ := ⟨z, one_pos.trans_le hz⟩
      have hu' : u = ⟨ψ w, hψm w.im_pos⟩ := hinj (by
        simp only
        rw [hu, hψ _ w.im_pos])
      have h1 := hmove w
      rw [← hu'] at h1
      have h2 : dist u (a • u) = dist (N⁻¹ • u) ((N⁻¹ * a * N) • N⁻¹ • u) := by
        rw [mul_smul, mul_smul, smul_inv_smul, dist_smul]
      rw [h2, Gluing.sinh_half_dist_smul_of_eq_zero h0 hdd] at h1
      have hb : |(N⁻¹ * a * N) 0 1| = 1 := by
        have hdet : (N⁻¹ * a * N) 0 0 * (N⁻¹ * a * N) 0 0 = 1 := by
          have := (N⁻¹ * a * N).det_coe
          rwa [Matrix.det_fin_two, h0, mul_zero, sub_zero, ← hdd] at this
        have habs : |(N⁻¹ * a * N) 0 0| = 1 :=
          by
          rcases mul_self_eq_one_iff.1 hdet with h' | h' <;> simp [h']
        have := congrArg abs hN
        rw [abs_mul, habs, one_mul] at this
        rcases he with rfl | rfl <;> simpa using this
      rw [hb, div_le_div_iff₀ (by have := (N⁻¹ • u).im_pos; positivity)
        (by have := w.im_pos; positivity)] at h1
      have : (w.im) = z.im := rfl
      linarith
    obtain ⟨htr, hfix⟩ := apply_eq_add_of_conj h0 hdd hN
    rcases he with rfl | rfl
    · refine ⟨N, ⟨(a, τ j), ha⟩, Or.inl rfl, isParabolic_of_conj one_ne_zero h0 hdd hN, hfix,
        fun z => ?_, hhigh⟩
      simpa [modelLeft_apply] using htr z
    · have hi' : (N⁻¹ * a⁻¹ * N) = (N⁻¹ * a * N)⁻¹ := by group
      have i0 : (N⁻¹ * a⁻¹ * N) 1 0 = 0 ∧
          (N⁻¹ * a⁻¹ * N) 0 0 = (N⁻¹ * a⁻¹ * N) 1 1 ∧
          (N⁻¹ * a⁻¹ * N) 0 0 * (N⁻¹ * a⁻¹ * N) 0 1 = 1 := by
        rw [hi']
        generalize N⁻¹ * a * N = x at h0 hdd hN
        simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, h0, ← hdd, hN]
      obtain ⟨htr', hfix'⟩ := apply_eq_add_of_conj i0.1 i0.2.1 i0.2.2
      refine ⟨N, ⟨(a, τ j), ha⟩⁻¹, Or.inr rfl, isParabolic_of_conj one_ne_zero i0.1 i0.2.1 i0.2.2,
        hfix', fun z => ?_, hhigh⟩
      simpa [modelLeft_apply] using htr' z
  choose N p hp1 hp2 hp3 hp4 hp5 using hcusp
  refine ⟨(fun z : ℍ => φ ((z : ℂ) : OnePoint ℂ)) ⁻¹' K, N, p,
    exists_isCompact_preimage hd hi hφ hK (himg ▸ hKU),
    fun j => ⟨hp1 j, hp2 j, hp3 j, hp4 j⟩, fun w => ?_⟩
  obtain ⟨γ, hγ, hc⟩ := hcov _ (himg ▸ mem_image_of_mem φ (coe_mem_upperSphere.2 w.im_pos))
  obtain ⟨b, hb⟩ := exists_mem_modelGroup hd hi hφ himg hinv hγ
  refine ⟨⟨(b, γ), hb⟩, ?_⟩
  rcases hc with hc | ⟨j, z, hz, e⟩
  · exact Or.inl (by simpa [hb.2 w] using hc)
  · exact Or.inr ⟨j, hp5 j _ z hz ((hb.2 w).trans e)⟩

/-- **The cusp data of the Riemann map.**  A cover of the model half-plane by translates of a
compact set and of horodiscs of height `1` at parabolic points makes cusp data for the map. -/
theorem exists_hasCuspData_model [DiscreteTopology H]
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im}) (hi : InjOn h {z : ℂ | 0 < z.im})
    (hφ : ∀ z : ℂ, 0 < z.im → moebiusAtInfinity m (φ z) = h z)
    (hnt : (φ '' upperSphere)ᶜ.Nontrivial) {K : Set ℍ} (hK : IsCompact K) {κ : Type*}
    (N : κ → SL(2, ℝ)) (p : κ → modelGroup φ H)
    (hp : ∀ j (z : ℂ), moebiusAtInfinity (modelLeft φ H (p j))
        (moebiusAtInfinity (complexMatrix (N j)) z) =
      moebiusAtInfinity (complexMatrix (N j)) ((z + 1 : ℂ) : OnePoint ℂ))
    (hcov : ∀ w : ℍ, ∃ q : modelGroup φ H, q.1.1 • w ∈ K ∨ ∃ j, 1 ≤ ((N j)⁻¹ • q.1.1 • w).im)
    (z₀ : ℍ) :
    ∃ (C : κ → Set (OnePoint ℂ)) (P : κ → OnePoint ℂ),
      HasCuspData (modelLeft φ H) (modelRight φ H) φ ((z₀ : ℂ) : OnePoint ℂ)
        ((fun z : ℍ => ((z : ℂ) : OnePoint ℂ)) '' K)
        (fun j => horodisc (complexMatrix (N j)) 1) C
        (fun j => moebiusAtInfinity (complexMatrix (N j)) ∞) P := by
  have := discreteTopology_map_fst (H := H) hd hi hφ
  have hτ : ∀ j (z : ℍ), (p j).1.1 • N j • z = N j • ((1 : ℝ) +ᵥ z) := fun j z => by
    refine UpperHalfPlane.ext (OnePoint.coe_injective ?_)
    rw [← moebiusAtInfinity_complexMatrix, ← moebiusAtInfinity_complexMatrix,
      ← moebiusAtInfinity_complexMatrix, ← modelLeft_apply, hp, UpperHalfPlane.coe_vadd,
      Complex.ofReal_one, add_comm]
  refine exists_hasCuspData (a := fun q : modelGroup φ H => q.1.1)
    (B := fun q => modelRight φ H q) (tendsto_modelLeft hd hi hφ) (tendsto_modelRight hi hφ)
    (fun g g' z => mul_smul _ _ z)
    (fun g g' x => by rw [map_mul, moebiusAtInfinity_mul]) hd hi hφ hnt
    (fun q z => q.2.2 z) (hK.image (OnePoint.continuous_coe.comp UpperHalfPlane.continuous_coe))
    (by rintro _ ⟨z, -, rfl⟩; exact coe_mem_upperSphere.2 z.im_pos) z₀ N p hτ
    (fun _ => one_pos) (fun j => ?_) fun w => ?_
  · set k := (N j)⁻¹ * (p j).1.1 * N j with hk
    have hkz : ∀ z : ℍ, k • z = (1 : ℝ) +ᵥ z := fun z => by
      rw [hk, mul_smul, mul_smul, hτ, inv_smul_smul]
    have hkc : ∀ z : ℂ, moebiusAtInfinity (complexMatrix k) z = ((z + 1 : ℂ) : OnePoint ℂ) :=
      fun z => by
        rw [hk, complexMatrix_mul, complexMatrix_mul, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
          ← modelLeft_apply, hp, complexMatrix_inv, moebiusAtInfinity_inv_apply]
    have hdet : k 0 0 * k 1 1 - k 0 1 * k 1 0 = 1 := by rw [← Matrix.det_fin_two]; exact k.2
    have hk10 : k 1 0 = 0 := by
      by_contra hc
      have h1 := hkc (-(k 1 1 : ℂ) / k 1 0)
      rw [moebiusAtInfinity_coe_pole (by
        rw [complexMatrix_apply, complexMatrix_apply]
        field_simp [Complex.ofReal_ne_zero.2 hc]
        ring)] at h1
      exact OnePoint.infty_ne_coe _ h1
    have hk11 : k 1 1 ≠ 0 := fun e => by simp [hk10, e] at hdet
    have hval : ∀ z : ℂ, (k 0 0 : ℂ) * z + k 0 1 = (z + 1) * k 1 1 := fun z => by
      have h1 := hkc z
      rw [moebiusAtInfinity_coe_div (by simpa [complexMatrix_apply, hk10] using hk11),
        OnePoint.coe_eq_coe] at h1
      simp only [complexMatrix_apply, hk10, Complex.ofReal_zero, zero_mul, zero_add] at h1
      rwa [div_eq_iff (Complex.ofReal_ne_zero.2 hk11)] at h1
    have h01 : k 0 1 = k 1 1 := Complex.ofReal_injective (by simpa using hval 0)
    have h00 : k 0 0 = k 1 1 := Complex.ofReal_injective (by
      have := hval 1
      rw [h01] at this
      linear_combination this)
    set Δ : Subgroup SL(2, ℝ) :=
      ((modelGroup φ H).map (MonoidHom.fst SL(2, ℝ) SL(2, ℂ))).comap
        (MulAut.conj (N j)).toMonoidHom
    have hΔ : DiscreteTopology Δ :=
      DiscreteTopology.preimage_of_continuous_injective (f := fun x => N j * x * (N j)⁻¹)
        (((modelGroup φ H).map (MonoidHom.fst SL(2, ℝ) SL(2, ℂ))) : Set SL(2, ℝ))
        (by fun_prop) fun a b e => by simpa using e
    have hmemΔ : ∀ q : modelGroup φ H, (N j)⁻¹ * q.1.1 * N j ∈ Δ := fun q =>
      Subgroup.mem_comap.2 (Subgroup.mem_map.2 ⟨q, q.2, by simp [mul_assoc]⟩)
    refine (Gluing.bddAbove_im_smul (hmemΔ (p j)) hk10 h00 (h01.symm ▸ hk11)
      ((N j)⁻¹ • z₀)).mono ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hmemΔ q, by simp [mul_smul]⟩
  · obtain ⟨q, hq⟩ := hcov w
    refine ⟨q⁻¹, ?_⟩
    rcases hq with hq | ⟨j, hj⟩
    · refine Or.inl ⟨_, mem_image_of_mem _ hq, ?_⟩
      rw [Function.comp_apply, moebiusAtInfinity_complexMatrix, ← mul_smul]
      simp
    · refine Or.inr ⟨j, _, hj, ?_⟩
      rw [smul_inv_smul, ← mul_smul]
      simp

end Kleinian.Jordan

end
