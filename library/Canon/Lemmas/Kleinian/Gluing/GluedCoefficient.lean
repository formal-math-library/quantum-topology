/-
The coefficients between glued deformations.
-/
import Canon.Lemmas.Kleinian.Gluing.Glued
import Canon.Lemmas.Kleinian.Gluing.FixedPointSolution
import Canon.Lemmas.Kleinian.Teichmueller.TransportParameter
import Canon.Lemmas.MeasurableRiemannMapping.ConformalConjugation

/-!
# Coefficients between glued deformations

If `z` is glued from `x` then on each disc the coefficient from `z` to a deformation glued from
`x'` is the coefficient from `x` to `x'` on the partner pulled back by the gluing map.  So gluing
does not increase invariant coefficients.

## Main definitions

* `Kleinian.Gluing.Setup.gluedMap`: the gluing map between two deformations, in the coordinates.
* `Kleinian.Gluing.Setup.IsCarried`: a coefficient is carried to another by gluing.

## Main results

* `Kleinian.Gluing.Setup.norm_le_of_forall_disc`: discs control invariant coefficients.
* `Kleinian.Gluing.Setup.IsGlued.exists_isCarried`: the coefficient between glued deformations.
* `Kleinian.Gluing.Setup.IsCarried.unique`: it is determined.
* `Kleinian.Gluing.Setup.IsCarried.norm_le`: it is no longer.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning

namespace Kleinian.Teichmueller

variable {A B : Frame} {m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {x x' : Deformation A}
  {y y' : Deformation B}

/-- The coefficient between transports is the transported coefficient. -/
theorem exists_between_transported (h : A.Carries B m) (hy : Transported m x y)
    (hy' : Transported m x' y') (v : coefficientSpace x) (hv : ‖v‖ < 1) {p : ℂ → ℂ}
    (hp : HasWeakWirtinger (x.map.symm.trans x'.map) p
      fun z => (v : Lp ℂ ⊤ (volume : Measure ℂ)) z * p z) :
    ∃ r, HasWeakWirtinger (y.map.symm.trans y'.map) r
      fun z => (coefficientTransport h hy v : Lp ℂ ⊤ (volume : Measure ℂ)) z * r z := by
  obtain ⟨c', hc'⟩ := Transported.intertwines hy.matrix_spec hy'
  obtain ⟨r, hr⟩ := exists_hasWeakWirtinger_of_moebius (c := c') (norm_nonneg v) hv
    (Lp.aestronglyMeasurable _) (ae_norm_coeFn_le _)
    (by simp [x.map.symm_apply_eq.2 x.map_zero.symm, x'.map_zero])
    (by simp [x.map.symm_apply_eq.2 x.map_one.symm, x'.map_one]) hp
    (F' := y.map.symm.trans y'.map) (g := hy.matrix)
    (by simp [y.map.symm_apply_eq.2 y.map_zero.symm, y'.map_zero])
    (by simp [y.map.symm_apply_eq.2 y.map_one.symm, y'.map_one])
    fun u => by rw [← hc', sphereMoebius_mk]
  exact ⟨r, hr.congr (ae_eq_refl _)
    ((coeFn_pullbackLp hy.matrix⁻¹ (v : Lp ℂ ⊤ (volume : Measure ℂ))).mono fun z hz => by
      change _ = (pullbackLp hy.matrix⁻¹ (v : Lp ℂ ⊤ (volume : Measure ℂ)) : ℂ → ℂ) z * r z
      rw [hz]
      rfl)⟩

end Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- The gluing map between two deformations, in the coordinates of a disc and its partner. -/
def gluedMap (S : Setup I J) (j : J) (xj : Deformation (S.side (S.τ j)))
    (zj : Deformation (S.side j)) : ℂ ≃ₜ ℂ :=
  zj.map.symm.trans ((S.glue j).trans xj.map)

/-- `u` is carried from `v` by gluing: on each disc it is `v` pulled back by the gluing map. -/
def IsCarried (hS : S.IsValid) (x z : ∀ i, Deformation (S.frame i))
    (v : ∀ i, coefficientSpace (x i)) (u : ∀ i, coefficientSpace (z i)) : Prop :=
  ∀ (j : J) (xj : Deformation (S.side (S.τ j))) (zj : Deformation (S.side j))
    (hxj : Transported (S.chart (S.τ j)) (x (S.piece (S.τ j))) xj)
    (hzj : Transported (S.chart j) (z (S.piece j)) zj),
    ∀ᵐ w, w ∈ zj.map '' S.disc j →
      (coefficientTransport (hS.carries j) hzj (u _) : Lp ℂ ⊤ (volume : Measure ℂ)) w =
        (coefficientTransport (hS.carries (S.τ j)) hxj (v _) : Lp ℂ ⊤ (volume : Measure ℂ))
            (S.gluedMap j xj zj w) *
          (conj (deriv (S.gluedMap j xj zj) w) / deriv (S.gluedMap j xj zj) w)

/-- **Discs control invariant coefficients.** -/
theorem norm_le_of_forall_disc [Countable J] (hS : S.IsValid) {z : ∀ i, Deformation (S.frame i)}
    (v : ∀ i, coefficientSpace (z i)) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ (j : J) (zj : Deformation (S.side j))
      (hzj : Transported (S.chart j) (z (S.piece j)) zj), ∀ᵐ w, w ∈ zj.map '' S.disc j →
        ‖(coefficientTransport (hS.carries j) hzj (v _) : Lp ℂ ⊤ (volume : Measure ℂ)) w‖ ≤ b)
    (i : I) : ‖v i‖ ≤ b := by
  have := hS.countable i
  obtain ⟨d, hd, hqc⟩ := (z i).exists_bound
  have hbase : ∀ j, S.piece j = i → ∀ᵐ w,
      ((z i).map.symm w : OnePoint ℂ) ∈ S.translate j 1 →
        ‖(v i : Lp ℂ ⊤ (volume : Measure ℂ)) w‖ ≤ b := by
    rintro j rfl
    obtain ⟨zj, hzj⟩ := exists_transported (hS.carries j) (z (S.piece j))
    have hmono := hqc.quasiMeasurePreserving_symm (tanh_nonneg hd) (Real.tanh_lt_one d)
    filter_upwards [ae_comp_moebiusMap hzj.matrix (h j zj hzj),
      ae_comp_moebiusMap hzj.matrix (coeFn_pullbackLp hzj.matrix⁻¹
        (v (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ))), ae_denom_ne_zero hzj.matrix]
      with w hw hval hden hmem
    have himg : moebiusMap hzj.matrix w ∈ zj.map '' S.disc j := by
      obtain ⟨a, ha, hae⟩ := hmem
      dsimp only at hae
      rw [mul_one] at hae
      refine ⟨a, ha, OnePoint.coe_injective ?_⟩
      rw [← onePointCongr_coe, hae, hzj.matrix_spec, sphereMoebius_mk, onePointCongr_coe,
        Homeomorph.apply_symm_apply, moebiusAtInfinity_coe_of_ne hden]
    have := hw himg
    change ‖(pullbackLp hzj.matrix⁻¹ (v (S.piece j) : Lp ℂ ⊤ (volume : Measure ℂ)) : ℂ → ℂ)
      (moebiusMap hzj.matrix w)‖ ≤ b at this
    rw [hval, beltramiPullback, (moebiusMap_inv_apply hden).2, norm_mul, norm_div, norm_conj,
      div_self (norm_ne_zero_iff.2 (moebiusDeriv_ne_zero (moebiusMap_inv_apply hden).1)),
      mul_one] at this
    exact this
  have hmove : ∀ (j : J) (a : (S.frame i).group), ∀ᵐ w, S.piece j = i →
      ((z i).map.symm w : OnePoint ℂ) ∈ S.translate j a →
        ‖(v i : Lp ℂ ⊤ (volume : Measure ℂ)) w‖ ≤ b := fun j a => by
    by_cases hj : S.piece j = i
    · obtain ⟨c, hc⟩ := (z i).exists_conjugates a a.2
      induction c using QuotientGroup.induction_on with | _ g => ?_
      filter_upwards [ae_comp_moebiusMap g (hbase j hj), (v i).2 a a.2 g hc, ae_denom_ne_zero g]
        with w hw hinv hden _ hmem
      have hg : (z i).map.onePointCongr (sphereMoebius a ((z i).map.symm w : OnePoint ℂ)) =
          ((moebiusMap g w : ℂ) : OnePoint ℂ) := by
        rw [hc, sphereMoebius_mk, onePointCongr_coe, Homeomorph.apply_symm_apply,
          moebiusAtInfinity_coe_of_ne hden]
      have hback : sphereMoebius a ((z i).map.symm w : OnePoint ℂ) =
          (((z i).map.symm (moebiusMap g w) : ℂ) : OnePoint ℂ) := by
        refine (z i).map.onePointCongr.injective ?_
        rw [hg, onePointCongr_coe, Homeomorph.apply_symm_apply]
      have h1 := hw (hback ▸ (S.mem_translate_mul).1 (by rwa [one_mul]))
      rw [hinv, beltramiPullback, norm_mul, norm_div, norm_conj,
        div_self (norm_ne_zero_iff.2 (moebiusDeriv_ne_zero hden)), mul_one]
      exact h1
    · exact ae_of_all _ fun w h => absurd h hj
  have hnull : ∀ᵐ w : ℂ, (((z i).map.symm w : ℂ) : OnePoint ℂ) ∉ (S.frame i).boundary :=
    (hqc.quasiMeasurePreserving_symm (tanh_nonneg hd) (Real.tanh_lt_one d)).ae
      (measure_eq_zero_iff_ae_notMem.1 (hS.null i))
  rw [← Submodule.norm_coe, Lp.norm_def, eLpNorm_exponent_top]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)).trans_eq
    (ENNReal.toReal_ofReal hb)
  filter_upwards [ae_all_iff.2 fun p : J × (S.frame i).group => hmove p.1 p.2, hnull]
    with w hw hn
  obtain ⟨j, hj, a, ha, hmem⟩ := hS.cover i _ hn
  exact hw (j, ⟨a, ha⟩) hj hmem

variable {x z x' z' : ∀ i, Deformation (S.frame i)} {v : ∀ i, coefficientSpace (x i)}

/-- **A carried coefficient is determined.** -/
theorem IsCarried.unique [Countable J] {hS : S.IsValid} {u u' : ∀ i, coefficientSpace (z i)}
    (h : IsCarried hS x z v u) (h' : IsCarried hS x z v u') : u = u' := by
  funext i
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (norm_le_of_forall_disc hS (fun i => u i - u' i) le_rfl
    (fun j zj hzj => ?_) i))
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  filter_upwards [h j xj zj hxj hzj, h' j xj zj hxj hzj, Lp.coeFn_sub
    (coefficientTransport (hS.carries j) hzj (u _) : Lp ℂ ⊤ (volume : Measure ℂ))
    (coefficientTransport (hS.carries j) hzj (u' _) : Lp ℂ ⊤ (volume : Measure ℂ))]
    with w h1 h2 h3 hw
  rw [map_sub, Submodule.coe_sub, h3, Pi.sub_apply, h1 hw, h2 hw, sub_self, norm_zero]

/-- **Gluing does not increase coefficients.** -/
theorem IsCarried.norm_le [Countable J] [Fintype I] {hS : S.IsValid}
    (hz : S.IsGlued x z) {u : ∀ i, coefficientSpace (z i)}
    (h : IsCarried hS x z v u) : ‖u‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
    (norm_le_of_forall_disc hS u (norm_nonneg v) fun j zj hzj => ?_)
  obtain ⟨xj, hxj⟩ := exists_transported (hS.carries (S.τ j)) (x (S.piece (S.τ j)))
  set Φ := S.gluedMap j xj zj
  have hV : IsOpen (zj.map '' S.disc j) := zj.map.isOpenMap _ (hS.isOpen j)
  filter_upwards [h j xj zj hxj hzj, ae_comp_of_injOn hV (hz j xj zj hxj hzj) Φ.injective.injOn
    (ae_norm_coeFn_le (coefficientTransport (hS.carries (S.τ j)) hxj (v _) :
      Lp ℂ ⊤ (volume : Measure ℂ)))] with w h1 h2 hw
  rw [h1 hw, norm_mul, norm_div, norm_conj]
  refine (mul_le_mul (h2 hw) (div_self_le_one _) (by positivity) (norm_nonneg _)).trans ?_
  rw [mul_one, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  exact norm_le_pi_norm v _

/-- **The coefficient between glued deformations is carried.** -/
theorem IsGlued.exists_isCarried [Countable J] [Fintype I] (hS : S.IsValid)
    (hz : S.IsGlued x z) (hz' : S.IsGlued x' z') (hv : ‖v‖ < 1)
    (hp : ∀ i, ∃ p : ℂ → ℂ, HasWeakWirtinger ((x i).map.symm.trans (x' i).map) p
      fun w => (v i : Lp ℂ ⊤ (volume : Measure ℂ)) w * p w) :
    ∃ u : ∀ i, coefficientSpace (z i), IsCarried hS x z v u ∧ ‖u‖ ≤ ‖v‖ ∧
      ∀ i, param (z i) (u i) = Space.mk (z' i) := by
  have hbet : ∀ i, ∃ w : coefficientSpace (z i), ‖w‖ < 1 ∧ ∃ p : ℂ → ℂ,
      HasWeakWirtinger ((z i).map.symm.trans (z' i).map) p
        fun u => (w : Lp ℂ ⊤ (volume : Measure ℂ)) u * p u := fun i => by
    obtain ⟨d, hd, hqz⟩ := (z i).exists_bound
    obtain ⟨e, he, hqz'⟩ := (z' i).exists_bound
    have hde : 0 ≤ d + e := add_nonneg hd he
    obtain ⟨μ, p, hμ, hb, hp⟩ :=
      (isNormalisedQC_trans hd he (hqz.symm (tanh_nonneg hd) (Real.tanh_lt_one d))
        hqz').exists_coefficient
    have hmem : MemLp μ ⊤ volume := memLp_top_of_bound hμ _ hb
    have hnorm : ‖hmem.toLp μ‖ ≤ Real.tanh (d + e) := by
      rw [Lp.norm_toLp, eLpNorm_exponent_top]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
        (ENNReal.toReal_ofReal (tanh_nonneg hde))
    refine ⟨⟨hmem.toLp μ, fun a ha g hg => ?_⟩, hnorm.trans_lt (Real.tanh_lt_one _), p,
      hp.congr (ae_eq_refl _) (hmem.coeFn_toLp.mono fun z hz => by simp only [hz])⟩
    filter_upwards [hmem.coeFn_toLp, beltramiPullback_congr_ae g hmem.coeFn_toLp,
      isInvariant_between (z i) (z' i) hde hμ hb hp a ha g hg] with z h1 h2 h3
    rw [h1, h2, h3]
  choose u hu q hq using hbet
  choose p hp using hp
  have hcar : IsCarried hS x z v u := fun j xj zj hxj hzj => by
    obtain ⟨x'j, hx'j⟩ := exists_transported (hS.carries (S.τ j)) (x' (S.piece (S.τ j)))
    obtain ⟨z'j, hz'j⟩ := exists_transported (hS.carries j) (z' (S.piece j))
    have hvn := (norm_le_pi_norm v (S.piece (S.τ j))).trans_lt hv
    obtain ⟨p', hp'⟩ := exists_between_transported (hS.carries (S.τ j)) hxj hx'j _ hvn (hp _)
    obtain ⟨q', hq'⟩ := exists_between_transported (hS.carries j) hzj hz'j _ (hu _) (hq _)
    refine coefficient_eq_pullback_of_conj (Φ := S.gluedMap j xj zj)
      (Φ' := S.gluedMap j x'j z'j) (k := max ‖v (S.piece (S.τ j))‖ ‖u (S.piece j)‖)
      ((norm_nonneg _).trans (le_max_left _ _)) (max_lt hvn (hu _))
      (Lp.aestronglyMeasurable _) ?_ (Lp.aestronglyMeasurable _) ?_
      (by simp [xj.map.symm_apply_eq.2 xj.map_zero.symm, x'j.map_zero])
      (by simp [xj.map.symm_apply_eq.2 xj.map_one.symm, x'j.map_one]) hp'
      (by simp [zj.map.symm_apply_eq.2 zj.map_zero.symm, z'j.map_zero])
      (by simp [zj.map.symm_apply_eq.2 zj.map_one.symm, z'j.map_one]) hq'
      (zj.map.isOpenMap _ (hS.isOpen j)) (hz j xj zj hxj hzj) ?_ fun w hw => ?_
    · refine (ae_norm_coeFn_le _).mono fun w hw => hw.trans ?_
      rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
      exact le_max_left _ _
    · refine (ae_norm_coeFn_le _).mono fun w hw => hw.trans ?_
      rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
      exact le_max_right _ _
    · rw [← image_comp, show (⇑(zj.map.symm.trans z'j.map) ∘ ⇑zj.map) = ⇑z'j.map from
        funext fun a => by simp]
      exact hz' j x'j z'j hx'j hz'j
    · simp [gluedMap]
  have hle := IsCarried.norm_le hz hcar
  exact ⟨u, hcar, hle, fun i => param_eq (u i) (hu i) ⟨q i, hq i⟩⟩

end Kleinian.Gluing.Setup
