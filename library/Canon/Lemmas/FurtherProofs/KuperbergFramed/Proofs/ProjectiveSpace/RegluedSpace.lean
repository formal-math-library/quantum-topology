/-
The glued manifold is a lens space.
-/
import Canon.Knot.DoublyPrimitive.Proofs.LensRecognition
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.ProjectiveSpace.RegluedCircles
import Canon.Lemmas.Topology.SphereDouble

/-!
# The homeomorphism type of the glued manifold

The glued manifold is made of two solid tori. The meridian of the upper one runs once around the
meridian and `m` times along the core of the lower one, if the twist has `m` turns. So the manifold
is the lens space `L(|m|, 1)`.

## Main results

* `IsRegluing.nonempty_homeomorph`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg Kuperberg.SphereCircle Manifold3

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

variable {G f : ℝ → ℝ} {m : ℤ}

/-- The point of the upper solid torus on its meridian. -/
theorem hemisphereProd_meridian (u : Circle) :
    ((Complex.hemisphereProd 1 (solidTorusMeridian u)).1 : EuclideanSpace ℝ (Fin 3)) =
      !₂[(u : ℂ).re, (u : ℂ).im, 0] := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · show ((1 : ℤˣ) : ℤ) * √(1 - ‖(u : ℂ)‖ ^ 2) = 0
    rw [u.norm_coe]
    simp

/-- The second coordinate of the twisted meridian. -/
theorem continuous_twist_meridian (h : IsTwist G) :
    Continuous fun u => (twist G (Complex.hemisphereProd 1 (solidTorusMeridian u))).2 := by
  refine continuous_snd.comp (continuous_iff_continuousAt.2 fun u => ?_)
  have h1 : ContinuousAt (twist G) (Complex.hemisphereProd 1 (solidTorusMeridian u)) :=
    (contMDiffAt_twist h.contDiff h.exp_eq_one (by
      rw [height, hemisphereProd_meridian]
      simp)).continuousAt
  refine ContinuousAt.comp (f := fun u => Complex.hemisphereProd 1 (solidTorusMeridian u)) h1 ?_
  exact ((Complex.isClosedEmbedding_hemisphereProd 1).continuous.comp
    (isEmbedding_torusToSolidTorus.continuous.comp
      (continuous_id.prodMk continuous_const))).continuousAt

/-- The twisted meridian runs along the core as often as the twist turns. -/
theorem degree_twist_meridian (h : IsTwist G) (hm : G 1 - G (-1) = m * Real.log 64) :
    Circle.degree ⟨_, continuous_twist_meridian h⟩ = m := by
  obtain ⟨F, hF⟩ := Circle.exists_lift ⟨_, continuous_twist_meridian h⟩
  have hπ := Real.pi_pos
  have h0 : ∀ t, 0 ≤ Real.sin t → Circle.exp (F t) = Circle.exp 0 := fun t ht => by
    rw [hF]
    show (twist G _).2 = _
    rw [twist, if_neg (by
      rw [hemisphereProd_meridian]
      simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using ht), Circle.exp_zero]
    rfl
  have h1 : ∀ t, Real.sin t ≤ 0 → Circle.exp (F t) = Circle.exp (G (Real.cos t) / logRate) :=
    fun t ht => by
    rcases ht.lt_or_eq with ht | ht
    · rw [hF]
      show (twist G _).2 = _
      have h2 : ((Complex.hemisphereProd 1 (solidTorusMeridian (Circle.exp t))).1 :
          EuclideanSpace ℝ (Fin 3)) 0 = Real.cos t := by
        rw [hemisphereProd_meridian]
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      rw [twist, if_pos (by
        rw [hemisphereProd_meridian]
        simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using ht), h2]
      exact one_mul _
    · rw [h0 t ht.ge, Circle.exp_zero, h.exp_eq_one _ ?_]
      have h2 := Real.sin_sq_add_cos_sq t
      rw [ht] at h2
      refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_)
      rw [sq_abs]
      linarith
  have h2 : F π = F 0 := by
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := 0) (b := π))
    have : Nonempty (Icc 0 π) := ⟨⟨π, hπ.le, le_rfl⟩⟩
    obtain ⟨n, hn⟩ := Circle.exists_int_of_exp_eq (A := Icc 0 π) (F := fun t => F t)
      (G := fun _ => 0) (F.continuous.comp continuous_subtype_val) continuous_const fun t =>
        h0 t (Real.sin_nonneg_of_mem_Icc t.2)
    exact (hn ⟨π, hπ.le, le_rfl⟩).trans (hn ⟨0, le_rfl, hπ.le⟩).symm
  have h3 : F (2 * π) - F π = m * (2 * π) := by
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := π) (b := 2 * π))
    have : Nonempty (Icc π (2 * π)) := ⟨⟨π, le_rfl, by linarith⟩⟩
    obtain ⟨n, hn⟩ := Circle.exists_int_of_exp_eq (A := Icc π (2 * π)) (F := fun t => F t)
      (G := fun t => G (Real.cos t) / logRate) (F.continuous.comp continuous_subtype_val)
      (by
        have := h.contDiff.continuous
        fun_prop) fun t => h1 t (by
          rw [← Real.sin_sub_two_pi]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [t.2.2]) (by linarith [t.2.1]))
    have h4 := hn ⟨π, le_rfl, by linarith⟩
    have h5 := hn ⟨2 * π, by linarith, le_rfl⟩
    simp only [Real.cos_pi, Real.cos_two_pi] at h4 h5
    have h6 : (m : ℝ) * (2 * π) = (G 1 - G (-1)) / logRate := by
      rw [hm, mul_div_assoc, log_div_logRate]
    rw [h4, h5, h6]
    ring
  refine Circle.degree_eq_of_lift F.continuous hF (t := 0) ?_
  rw [zero_add]
  linarith

/-- The halves of the product of the 2-sphere and the circle. -/
theorem range_hemisphereProd (ε : ℤˣ) :
    range (Complex.hemisphereProd ε) = {p | 0 ≤ (ε : ℤ) * height p} := by
  have hε : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    have : (ε : ℤ) * ε = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    exact_mod_cast this
  have h1 : ∀ δ : ℤˣ, ∀ p, height (Complex.hemisphereProd δ p) =
      (δ : ℤ) * √(1 - ‖(p.1 : ℂ)‖ ^ 2) := fun _ _ => rfl
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨p, rfl⟩
    show 0 ≤ ((ε : ℤ) : ℝ) * height _
    rw [h1, ← mul_assoc, hε, one_mul]
    exact Real.sqrt_nonneg _
  · obtain ⟨δ, z, hz⟩ := Complex.exists_hemisphere_eq p.1
    have h2 : Complex.hemisphereProd δ (z, p.2) = p := Prod.ext hz rfl
    refine ⟨(z, p.2), Eq.trans ?_ h2⟩
    rcases eq_or_ne ε δ with rfl | hne
    · rfl
    · refine Complex.hemisphereProd_eq_iff.2 ⟨rfl, .inr ?_⟩
      have h3 : ((δ : ℤ) : ℝ) = -(ε : ℤ) := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;>
          rcases Int.units_eq_one_or δ with rfl | rfl <;> simp_all
      have h4 : 0 ≤ ((ε : ℤ) : ℝ) * height p := hp
      rw [← h2, h1, h3, neg_mul, mul_neg, ← mul_assoc, hε, one_mul] at h4
      have h5 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have h6 := Real.sqrt_eq_zero'.1 (le_antisymm (by linarith) (Real.sqrt_nonneg _))
      have h7 := norm_nonneg (z : ℂ)
      exact le_antisymm h5 (by simp only at h6; nlinarith)

variable {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : Space → N.carrier} {k : N.carrier → ℝ}
  {F : (q : N.carrier) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) q}

/-- **The glued manifold is a lens space.** -/
theorem IsRegluing.nonempty_homeomorph (H : IsRegluing G f N j₁ j₂ k F) (h : IsTwist G)
    (hm : G 1 - G (-1) = m * Real.log 64) (hm0 : m ≠ 0) :
    Nonempty (N.carrier ≃ₜ LensSpace m.natAbs 1) := by
  have := isCompact_iff_compactSpace.1 (isCompact_closedBall (0 : ℂ) 1)
  have r1 : range (Complex.hemisphereProd (-1)) = {p | height p ≤ 0} := by
    simpa using range_hemisphereProd (-1)
  have r2 : range (Complex.hemisphereProd 1) = {p | 0 ≤ height p} := by
    simpa using range_hemisphereProd 1
  have hlow : ∀ p, height (Complex.hemisphereProd (-1) p) < 1 / 6 := fun p =>
    lt_of_le_of_lt (r1.le (mem_range_self p)) (by norm_num)
  have hupp : ∀ p, -(1 / 6) < height (Complex.hemisphereProd 1 p) := fun p =>
    lt_of_lt_of_le (by norm_num) (r2.le (mem_range_self p))
  have i1 : range (j₁ ∘ Complex.hemisphereProd (-1)) = {q | k q ≤ 0} := by
    rw [range_comp, r1]
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (H.apply_fst p (lt_of_le_of_lt hp (by norm_num))).trans_le hp
    · obtain ⟨p, hp, rfl⟩ := H.exists_fst q (lt_of_le_of_lt hq (by norm_num))
      exact ⟨p, (H.apply_fst p hp).symm.trans_le hq, rfl⟩
  have i2 : range (j₂ ∘ Complex.hemisphereProd 1) = {q | 0 ≤ k q} := by
    rw [range_comp, r2]
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp.trans_eq (H.apply_snd p (lt_of_lt_of_le (by norm_num) hp)).symm
    · obtain ⟨p, hp, rfl⟩ := H.exists_snd q (lt_of_lt_of_le (by norm_num) hq)
      exact ⟨p, hq.trans_eq (H.apply_snd p hp), rfl⟩
  have b1 : (j₁ ∘ Complex.hemisphereProd (-1)) '' {p | ‖(p.1 : ℂ)‖ = 1} = {q | k q = 0} := by
    rw [image_comp, ← Complex.range_hemisphereProd_inter, r1, r2]
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (H.apply_fst p (lt_of_le_of_lt hp.2 (by norm_num))).trans (le_antisymm hp.2 hp.1)
    · obtain ⟨p, hp, rfl⟩ := H.exists_eq_fst hq
      exact ⟨p, ⟨hp.ge, hp.le⟩, rfl⟩
  have b2 : (j₂ ∘ Complex.hemisphereProd 1) '' {p | ‖(p.1 : ℂ)‖ = 1} = {q | k q = 0} := by
    rw [image_comp, ← Complex.range_hemisphereProd_inter, r1, r2]
    refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact (H.apply_snd p (lt_of_lt_of_le (by norm_num) hp.1)).trans (le_antisymm hp.2 hp.1)
    · obtain ⟨p, hp, rfl⟩ := H.exists_snd q (lt_of_lt_of_le (by norm_num) (show 0 ≤ k q from hq.ge))
      have := (H.apply_snd p hp).symm.trans hq
      exact ⟨p, ⟨this.ge, this.le⟩, rfl⟩
  have c1 : Topology.IsClosedEmbedding (j₁ ∘ Complex.hemisphereProd (-1)) :=
    Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun p =>
      (H.isLocalDiffeomorphAt_fst _ (hlow p)).contMDiffAt.continuousAt.comp
        (Complex.isClosedEmbedding_hemisphereProd (-1)).continuous.continuousAt) fun p q hpq =>
      (Complex.isClosedEmbedding_hemisphereProd (-1)).injective (H.injOn_fst (hlow p) (hlow q) hpq)
  have c2 : Topology.IsClosedEmbedding (j₂ ∘ Complex.hemisphereProd 1) :=
    Continuous.isClosedEmbedding (continuous_iff_continuousAt.2 fun p =>
      (H.isLocalDiffeomorphAt_snd _ (hupp p)).contMDiffAt.continuousAt.comp
        (Complex.isClosedEmbedding_hemisphereProd 1).continuous.continuousAt) fun p q hpq =>
      (Complex.isClosedEmbedding_hemisphereProd 1).injective (H.injOn_snd (hupp p) (hupp q) hpq)
  let γ : C(Circle, Circle × Circle) := ⟨_, continuous_id.prodMk (continuous_twist_meridian h)⟩
  have h0 : Torus.loopClass γ 0 = 1 := Circle.degree_id
  have h1 : Torus.loopClass γ 1 = m := degree_twist_meridian h hm
  have hγ : ∀ u, (j₂ ∘ Complex.hemisphereProd 1) (solidTorusMeridian u) =
      (j₁ ∘ Complex.hemisphereProd (-1)) (torusToSolidTorus (γ u)) := fun u => by
    refine (H.snd_eq _ (by
      rw [height, hemisphereProd_meridian]
      simp)).trans (congrArg j₁ (Prod.ext ?_ rfl))
    rw [twist_fst]
    exact Complex.hemisphere_eq_iff.2 ⟨rfl, .inr u.norm_coe⟩
  obtain ⟨-, e, -⟩ := FloerLinks.Greene.exists_homeomorph_lensSpace c1 c2
    (by
      rw [i1, i2]
      exact eq_univ_of_forall fun q => le_total (k q) 0)
    (by
      rw [i1, i2, b1]
      exact Set.ext fun q => ⟨fun hq => le_antisymm hq.1 hq.2, fun hq => ⟨hq.le, hq.ge⟩⟩)
    (b2.trans b1.symm) γ hγ (by rwa [h1])
  rw [h0, h1] at e
  exact ⟨e⟩

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
