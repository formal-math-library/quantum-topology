/-
Knots that run through the unit ball of Euclidean 3-space along a diameter.
-/
import Canon.Knot.Ambient
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Lemmas.Knot.Circle
import Canon.Lemmas.Knot.FibrewiseIsotopy
import Canon.Lemmas.Knot.StandardCap.Segment
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Knots that run through the unit ball along a diameter

A homeomorphism of `ℝ³` that carries the unit ball onto itself can be changed inside the ball so
that it carries radii to radii (`FoamCat.SweepAround.Witnesses.exists_homeomorph_cone`).  So if it
carries the outer arc of a knot into a plane through the centre, and the knot runs through the ball
along a diameter, then the changed map carries the whole knot into the plane, and by the theorem of
Schoenflies the knot is trivial
(`FoamCat.SweepAround.Witnesses.coarseEquivalent_unknot_of_diameter`).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric

noncomputable section

namespace FoamCat.SweepAround.Witnesses

section Arc

/-- An arc that is shorter than a period does not meet itself. -/
theorem injOn_of_lt {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) {a b : ℝ}
    (hb : b < a + 2 * Real.pi) : InjOn (L i) (Icc a b) := fun s hs t ht h => by
  obtain ⟨-, k, hk⟩ := L.injective h
  have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hs.2, ht.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith [hs.1, ht.2]
  have h1' := lt_of_mul_lt_mul_right h1 Real.two_pi_pos.le
  have h2' := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have hk0 : k = 0 := by
    have h3 : k < 1 := by exact_mod_cast h1'
    have h4 : -1 < k := by exact_mod_cast h2'
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  exact hk

/-- A point of a one-component link off the arc has a parameter on the rest of the period. -/
theorem exists_rest {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {a b θ : ℝ} {j : Fin 1}
    (h : L j θ ∉ L 0 '' Ioo a b) : ∃ k : ℤ, θ - k * (2 * Real.pi) ∈ Icc b (a + 2 * Real.pi) := by
  obtain rfl := Subsingleton.elim j 0
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ioc Real.two_pi_pos θ a
  rw [zsmul_eq_mul] at hk
  refine ⟨k, not_lt.1 fun hlt => h ⟨θ - k * (2 * Real.pi), ⟨hk.1, hlt⟩, ?_⟩, hk.2⟩
  exact (L.periodic 0).sub_int_mul_eq k

end Arc

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism that carries the unit ball onto itself carries the unit sphere into itself. -/
theorem norm_apply_eq_one {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) {u : E}
    (hu : ‖u‖ = 1) : ‖φ u‖ = 1 := by
  have hf : φ '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_closedBall (0 : E) one_ne_zero, φ.image_frontier, h]
  exact mem_sphere_zero_iff_norm.1 (hf ▸ mem_image_of_mem φ (mem_sphere_zero_iff_norm.2 hu))

/-- The cone of a map over the unit sphere. -/
def cone (φ : E → E) (x : E) : E := ‖x‖ • φ (‖x‖⁻¹ • x)

theorem cone_of_norm_eq_one (φ : E → E) {x : E} (hx : ‖x‖ = 1) : cone φ x = φ x := by
  simp [cone, hx]

theorem norm_inv_norm_smul {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

theorem norm_cone {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) (x : E) :
    ‖cone φ x‖ = ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [cone]
  · rw [cone, norm_smul, norm_norm, norm_apply_eq_one h (norm_inv_norm_smul hx), mul_one]

theorem continuous_cone {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) :
    Continuous (cone φ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show cone φ 0 = 0 by simp [cone], tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_cone h]
    exact tendsto_norm_zero
  · exact continuousAt_id.norm.smul (φ.continuous.continuousAt.comp
      ((continuousAt_id.norm.inv₀ (norm_ne_zero_iff.2 hx)).smul continuousAt_id))

theorem cone_smul (φ : E → E) {s : ℝ} (hs : 0 ≤ s) {u : E} (hu : ‖u‖ = 1) :
    cone φ (s • u) = s • φ u := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [cone]
  · rw [cone, norm_smul, hu, mul_one, Real.norm_of_nonneg hs.le, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]

/-- The cone of a map over the unit sphere, continued by the map outside the ball. -/
def capped (φ : E → E) (x : E) : E := if ‖x‖ ≤ 1 then cone φ x else φ x

theorem continuous_capped {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) :
    Continuous (capped φ) :=
  (continuous_cone h).if_le φ.continuous continuous_norm continuous_const
    fun _ hx => cone_of_norm_eq_one φ hx

theorem capped_capped {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) (x : E) :
    capped φ.symm (capped φ x) = x := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [capped, capped, if_pos hx, if_pos ((norm_cone h x).trans_le hx)]
    rcases eq_or_ne x 0 with rfl | h0
    · simp [cone]
    · rw [show cone φ x = ‖x‖ • φ (‖x‖⁻¹ • x) from rfl, cone_smul _ (norm_nonneg x)
        (norm_apply_eq_one h (norm_inv_norm_smul h0)), φ.symm_apply_apply, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  · have hφ : ¬ ‖φ x‖ ≤ 1 := fun hle => hx (by
      obtain ⟨y, hy, he⟩ := h.ge (mem_closedBall_zero_iff.2 hle)
      exact φ.injective he ▸ mem_closedBall_zero_iff.1 hy)
    rw [capped, capped, if_neg hx, if_neg hφ, φ.symm_apply_apply]

/-- **Alexander's trick.** A homeomorphism that carries the unit ball onto itself can be changed
inside the ball so that it carries radii to radii. -/
theorem exists_homeomorph_cone {φ : E ≃ₜ E} (h : φ '' closedBall 0 1 = closedBall 0 1) :
    ∃ ψ : E ≃ₜ E, (∀ x, 1 ≤ ‖x‖ → ψ x = φ x) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, ‖u‖ = 1 → ψ (s • u) = s • φ u := by
  have h' : φ.symm '' closedBall 0 1 = closedBall 0 1 :=
    (congrArg (φ.symm '' ·) h).symm.trans (φ.toEquiv.symm_image_image _)
  refine ⟨⟨⟨capped φ, capped φ.symm, capped_capped h, capped_capped (φ := φ.symm) h'⟩,
    continuous_capped h, continuous_capped h'⟩, fun x hx => ?_, fun s hs u hu => ?_⟩
  · show capped φ x = φ x
    by_cases h1 : ‖x‖ ≤ 1
    · rw [capped, if_pos h1, cone_of_norm_eq_one _ (h1.antisymm hx)]
    · rw [capped, if_neg h1]
  · show capped φ (s • u) = _
    rw [capped, if_pos (by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg hs.1]; exact hs.2),
      cone_smul _ hs.1 hu]

end Cone

/-- The inner product with a vector vanishes on a simple closed curve of space: the curve lies in a
plane, and some homeomorphism of space carries it onto the unit circle. -/
theorem coarseEquivalent_unknot_of_plane {γ : Circle → EuclideanSpace ℝ (Fin 3)}
    (hγ : Continuous γ) (hinj : Function.Injective γ) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    (h : ∀ ζ, ⟪γ ζ, v⟫ = 0) : Knot.CoarseEquivalent (range γ) Knot.unknot.carrier := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  let e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  let T := (ℝ ∙ (v - ‖v‖ • e))ᗮ.reflection
  have hT : T v = ‖v‖ • e := Submodule.reflection_sub (by simp [norm_smul, e])
  have hzero : ∀ ζ, T (γ ζ) 2 = 0 := fun ζ => by
    have h1 : ⟪T (γ ζ), T v⟫ = 0 := (T.inner_map_map _ _).trans (h ζ)
    rw [hT, inner_smul_right, EuclideanSpace.inner_single_right] at h1
    simpa [hnv] using h1
  let δ : Circle → ℂ := fun ζ => (Knot.spaceComplexReal (T (γ ζ))).1
  have hδ : ∀ ζ, Knot.spaceComplexReal (T (γ ζ)) = (δ ζ, 0) := fun ζ => Prod.ext rfl (hzero ζ)
  obtain ⟨H, hH⟩ := Jordan.IsJordanCurve.exists_homeomorph_image_eq_sphere (J := range δ)
    ⟨δ, continuous_fst.comp (Knot.spaceComplexReal.continuous.comp (T.continuous.comp hγ)),
      fun ζ ζ' he => hinj (T.injective (Knot.spaceComplexReal.injective (by rw [hδ, hδ, he]))), rfl⟩
  refine ⟨(T.toHomeomorph.trans Knot.spaceComplexReal).trans
    ((H.prodCongr (Homeomorph.refl ℝ)).trans Knot.spaceComplexReal.symm), ?_⟩
  have hmap : ∀ ζ, ((T.toHomeomorph.trans Knot.spaceComplexReal).trans
      ((H.prodCongr (Homeomorph.refl ℝ)).trans Knot.spaceComplexReal.symm)) (γ ζ) =
      Knot.spaceComplexReal.symm (H (δ ζ), 0) := fun ζ => by
    show Knot.spaceComplexReal.symm (H.prodCongr (Homeomorph.refl ℝ)
      (Knot.spaceComplexReal (T (γ ζ)))) = _
    rw [hδ]
    rfl
  have hexp : ∀ t : ℝ, Knot.spaceComplexReal.symm ((Circle.exp t : ℂ), 0) = Knot.unknotCurve t :=
    fun t => by
      show !₂[(Circle.exp t : ℂ).re, (Circle.exp t : ℂ).im, (0 : ℝ)] = _
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
  rw [← range_comp, Knot.carrier_unknot_eq_range]
  ext x
  constructor
  · rintro ⟨ζ, rfl⟩
    have h1 : H (δ ζ) ∈ sphere (0 : ℂ) 1 := hH ▸ mem_image_of_mem H (mem_range_self ζ)
    refine ⟨(H (δ ζ)).arg, ?_⟩
    rw [Function.comp_apply, hmap, ← hexp, Circle.coe_exp]
    conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (H (δ ζ)), mem_sphere_zero_iff_norm.1 h1,
      Complex.ofReal_one, one_mul]
  · rintro ⟨t, rfl⟩
    obtain ⟨_, ⟨ζ, rfl⟩, he⟩ : (Circle.exp t : ℂ) ∈ H '' range δ := hH ▸ (Circle.exp t).2
    refine ⟨ζ, ?_⟩
    rw [Function.comp_apply, hmap, he, hexp]

/-- **A knot that runs through the unit ball along a diameter is trivial if a homeomorphism that
carries the ball onto itself carries the rest of the knot into a plane through the centre.** -/
theorem coarseEquivalent_unknot_of_diameter
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    {φ : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
    (hφ : φ '' closedBall 0 1 = closedBall 0 1) {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0)
    {e : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1) (h1 : ⟪φ e, v⟫ = 0) (h2 : ⟪φ (-e), v⟫ = 0)
    (h : ∀ t, (1 ≤ ‖K 0 t‖ ∧ ⟪φ (K 0 t), v⟫ = 0) ∨ ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • e) :
    Knot.CoarseEquivalent K.carrier Knot.unknot.carrier := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_homeomorph_cone hφ
  have hK : K.carrier = range (K.toCircle 0) := by
    rw [Knot.Link.carrier_eq_iUnion_range_toCircle]
    exact ciSup_unique
  obtain ⟨H, hH⟩ := coarseEquivalent_unknot_of_plane (γ := ψ ∘ K.toCircle 0)
    (ψ.continuous.comp (K.contMDiff_toCircle 0).continuous)
    (ψ.injective.comp (K.injective_toCircle 0)) hv fun ζ => by
      obtain ⟨t, rfl⟩ := Circle.exp_surjective ζ
      rw [Function.comp_apply, K.toCircle_exp]
      rcases h t with ⟨hn, h0⟩ | ⟨s, hs, hst⟩
      · rw [hψ _ hn, h0]
      · rcases le_total 0 s with h0 | h0
        · rw [hst, hψ' s ⟨h0, hs.2⟩ e he, inner_smul_left, h1, mul_zero]
        · rw [hst, ← neg_smul_neg, hψ' (-s) ⟨by linarith, by linarith [hs.1]⟩ (-e)
            ((norm_neg e).trans he), inner_smul_left, h2, mul_zero]
  refine ⟨ψ.trans H, ?_⟩
  rw [hK, ← hH, range_comp, ← image_comp]
  rfl

/-- **A knotted arc.** Some trefoil runs through the unit ball along a diameter and is outside the
ball otherwise. -/
theorem exists_trefoil_diameter :
    ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (a b : ℝ), a < b ∧ b < a + 2 * Real.pi ∧
      K 0 a = EuclideanSpace.single 1 1 ∧ K 0 b = -EuclideanSpace.single 1 1 ∧
      (∀ t ∈ Ioo a b, 1 < ‖K 0 t‖) ∧
      (∀ t ∈ Icc b (a + 2 * Real.pi), ∃ s ∈ Icc (-1 : ℝ) 1, K 0 t = s • EuclideanSpace.single 1 1) ∧
      ¬ Knot.CoarseEquivalent K.carrier Knot.unknot.carrier := by
  obtain ⟨K, a, b, hK, ha, hb, hab, hax, hder, h0, hKa, hKb, hout, -⟩ :=
    Knot.exists_isotopic_segment Knot.leftTrefoil
  have hy : ContDiff ℝ ∞ fun t => K 0 t 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (K.contDiff 0)
  have hmono : StrictMonoOn (fun t => K 0 t 1) (Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hy.continuous.continuousOn fun t ht => by
      rw [interior_Icc] at ht
      exact hder t (Ioo_subset_Icc_self ht)
  have haxis : ∀ t ∈ Icc a b, K 0 t = K 0 t 1 • EuclideanSpace.single 1 1 := fun t ht => by
    ext i
    fin_cases i
    · simp [(hax t ht).1]
    · simp
    · simp [(hax t ht).2]
  obtain ⟨p, hp, hp1⟩ := intermediate_value_Icc hb.le hy.continuous.continuousOn
    (show (1 : ℝ) ∈ Icc (K 0 0 1) (K 0 b 1) from ⟨by rw [h0]; exact zero_le_one, hKb.le⟩)
  obtain ⟨q, hq, hq1⟩ := intermediate_value_Icc ha.le hy.continuous.continuousOn
    (show (-1 : ℝ) ∈ Icc (K 0 a 1) (K 0 0 1) from ⟨hKa.le, by rw [h0]; norm_num⟩)
  replace hp1 : K 0 p 1 = 1 := hp1
  replace hq1 : K 0 q 1 = -1 := hq1
  have hp' : p ∈ Icc a b := ⟨by linarith [hp.1], hp.2⟩
  have hq' : q ∈ Icc a b := ⟨hq.1, by linarith [hq.2]⟩
  have hpq : q < p := (hmono.lt_iff_lt hq' hp').1 (by
    simp only [hp1, hq1]
    norm_num)
  have hnorm : ∀ t ∈ Icc a b, ‖K 0 t‖ = |K 0 t 1| := fun t ht => by
    conv_lhs => rw [haxis t ht]
    simp [norm_smul]
  have hper : ∀ t, K 0 t = K 0 (t - 2 * Real.pi) := fun t => by
    conv_lhs => rw [← sub_add_cancel t (2 * Real.pi), K.periodic 0]
  refine ⟨K, p, q + 2 * Real.pi, by linarith [hp.2, hq.1], by linarith, ?_, ?_, fun t ht => ?_,
    fun t ht => ?_, fun h => ?_⟩
  · rw [haxis p hp', hp1, one_smul]
  · rw [K.periodic 0, haxis q hq', hq1, neg_one_smul]
  · rcases le_or_gt t b with h1 | h1
    · have ht' : t ∈ Icc a b := ⟨by linarith [ht.1, hp'.1], h1⟩
      have := hmono hp' ht' ht.1
      simp only [hp1] at this
      rw [hnorm t ht']
      exact this.trans_le (le_abs_self _)
    · rcases lt_or_ge t (a + 2 * Real.pi) with h2 | h2
      · exact hout t ⟨h1, h2⟩
      · have ht' : t - 2 * Real.pi ∈ Icc a b := ⟨by linarith, by linarith [ht.2, hq'.2]⟩
        have := hmono ht' hq' (by linarith [ht.2])
        simp only [hq1] at this
        rw [hper, hnorm _ ht']
        exact (by linarith : 1 < -K 0 (t - 2 * Real.pi) 1).trans_le (neg_le_abs _)
  · have ht' : t - 2 * Real.pi ∈ Icc a b := ⟨by linarith [ht.1, hq.1], by linarith [ht.2, hp.2]⟩
    have h1 := hmono.monotoneOn hq' ht' (by linarith [ht.1])
    have h2 := hmono.monotoneOn ht' hp' (by linarith [ht.2])
    simp only [hq1, hp1] at h1 h2
    exact ⟨_, ⟨h1, h2⟩, by rw [hper, ← haxis _ ht']⟩
  · obtain ⟨F, hF⟩ := h
    obtain ⟨G, hG⟩ := hK.symm.coarseEquivalent_carrier
    exact Knot.not_coarseEquivalent_leftTrefoil_unknot ⟨G.trans F, by
      rw [← hF, ← hG, ← image_comp]
      rfl⟩

end FoamCat.SweepAround.Witnesses

end
