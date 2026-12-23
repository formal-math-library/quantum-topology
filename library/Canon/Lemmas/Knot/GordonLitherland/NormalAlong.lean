/-
Unit normal fields of a surface with edge along a closed curve.
-/
import Canon.Knot.GordonLitherlandForm
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.GordonLitherland.SignLift
import Canon.Lemmas.Knot.GordonLitherland.TangentCone
import Canon.Lemmas.Knot.SeifertMatrixPushOff

/-!
# Normal fields along curves

Along a smooth curve in a surface with edge, orientable or not, there is a smooth field of unit
normals of the surface; it is determined up to sign, so after a period of the curve it comes back
up to sign and after two periods it comes back.

## Main results

* `Knot.exists_localNormal`: near each point the unit normals are a smooth field and its opposite.
* `Knot.exists_isNormalAlong`: the field along a curve.
* `Knot.exists_pos_forall_add_smul_normal_notMem`: short normal segments leave the surface.
* `Knot.IsTransferLinkingNumber.IsNormalAlong.eq_or_eq_neg`: uniqueness up to sign.
* `Knot.IsTransferLinkingNumber.IsNormalAlong.periodic_double`: the period after doubling.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}

/-- Near each point of a surface with edge there is a smooth field of unit vectors which, at the
points of the surface, is with its opposite all that is orthogonal to the tangent cone and of
length one. -/
theorem exists_localNormal (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ F) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (n : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧
      ContDiffOn ℝ ∞ n U ∧
      (∃ r > 0, ∀ q ∈ F, dist q p < r → ∀ ε ∈ Ioo 0 r, q + ε • n q ∉ F ∧ q - ε • n q ∉ F) ∧
      ∀ q ∈ U ∩ F, ‖n q‖ = 1 ∧
        {a | ‖a‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ a w = 0} = {n q, -n q} := by
  obtain ⟨φ, hφ, hps, hcone⟩ : ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)),
      p ∈ φ.source ∧ ∀ q ∈ φ.source ∩ F,
        φ q 0 = 0 ∧ ∀ w, w ∈ tangentConeAt ℝ F q ↔ fderiv ℝ φ q w 0 = 0 := by
    by_cases hC : p ∈ C
    · obtain ⟨φ, hφ, hps, hF, -⟩ := hedge p hC
      exact ⟨φ, hφ, hps, fun q hq => ⟨(chart_mem_of_mem hF hq.1 hq.2).1,
        fun w => mem_tangentConeAt_iff_of_edgeChart hφ hF hq.1 hq.2⟩⟩
    · obtain ⟨φ, hφ, hps, hF⟩ := hint p ⟨hp, hC⟩
      exact ⟨φ, hφ, hps, fun q hq => ⟨chart_mem_of_mem hF hq.1 hq.2,
        fun w => mem_tangentConeAt_iff_of_surfaceChart hφ hF hq.1 hq.2⟩⟩
  set g := fun q => gradient (fun x => φ x 0) q with hgdef
  have hg : ContDiffOn ℝ ∞ g φ.source := by
    have h := contMDiffOn_of_mem_maximalAtlas hφ
    rw [contMDiffOn_iff_contDiffOn] at h
    have hc : ContDiffOn ℝ ∞ (fun q => (InnerProductSpace.toDual ℝ
        (EuclideanSpace ℝ (Fin 3))).symm ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).comp
          (fderiv ℝ φ q))) φ.source :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp_contDiffOn
        (contDiffOn_const.clm_comp (h.fderiv_of_isOpen φ.open_source (by simp)))
    refine hc.congr fun q hq => ?_
    simp only [hgdef]
    rw [gradient, (hasFDerivAt_chart_zero hφ hq).fderiv]
  have hne : ∀ q ∈ φ.source, ‖g q‖ ≠ 0 := fun q hq =>
    norm_ne_zero_iff.2 (gradient_chart_zero_ne_zero hφ hq)
  have hsm : ContDiffOn ℝ ∞ (fun q => ‖g q‖⁻¹ • g q) φ.source :=
    ((hg.norm ℝ fun q hq => norm_ne_zero_iff.1 (hne q hq)).inv hne).smul hg
  have hn1' : ∀ q ∈ φ.source, ‖‖g q‖⁻¹ • g q‖ = 1 := fun q hq => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne q hq)]
  have hc : ∀ x, inner ℝ (‖g p‖⁻¹ • g p) x = fderiv ℝ φ p x 0 * ‖g p‖⁻¹ := fun x => by
    rw [inner_smul_left, hgdef, inner_gradient_chart_zero hφ hps]
    simp only [conj_trivial]
    ring
  have hcont : ContinuousWithinAt (fun q => ‖g q‖⁻¹ • g q) F p :=
    (hsm.continuousOn.continuousAt (φ.open_source.mem_nhds hps)).continuousWithinAt
  obtain ⟨r₁, hr₁, h₁⟩ := exists_pos_forall_add_notMem_of_chart hφ hps hcont
    (fun q hq => (hcone q hq).1) hc one_half_pos
  obtain ⟨r₂, hr₂, h₂⟩ := exists_pos_forall_add_notMem_of_chart (c := -‖g p‖⁻¹) hφ hps hcont.neg
    (fun q hq => (hcone q hq).1) (fun x => by rw [Pi.neg_apply, inner_neg_left, hc]; ring)
    one_half_pos
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 φ.open_source p hps
  refine ⟨φ.source, fun q => ‖g q‖⁻¹ • g q, φ.open_source, hps, hsm,
    ⟨min r₀ (min r₁ r₂), by positivity, fun q hq hd ε hε => ?_⟩, fun q hq => ?_⟩
  · simp only [lt_min_iff] at hd
    simp only [mem_Ioo, lt_min_iff] at hε
    have hn := hn1' q (hball (Metric.mem_ball.2 hd.1))
    have hu : ‖ε • (‖g q‖⁻¹ • g q)‖ = ε := by
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg hε.1.le]
    refine ⟨h₁ q hq hd.2.1 _ (norm_ne_zero_iff.1 (by rw [hu]; exact hε.1.ne'))
      (by rw [hu]; exact hε.2.2.1) ?_, ?_⟩
    · rw [hu, inner_smul_right, real_inner_self_eq_norm_sq, hn]
      linarith [hε.1]
    · rw [sub_eq_add_neg]
      refine h₂ q hq hd.2.2 _ (norm_ne_zero_iff.1 (by rw [norm_neg, hu]; exact hε.1.ne'))
        (by rw [norm_neg, hu]; exact hε.2.2.2) ?_
      rw [norm_neg, hu, Pi.neg_apply, inner_neg_right, inner_neg_left, neg_neg, inner_smul_right,
        real_inner_self_eq_norm_sq, hn]
      linarith [hε.1]
  have hn1 := hn1' q hq.1
  refine ⟨hn1, Set.ext fun a => ⟨fun ⟨ha, hperp⟩ => ?_, fun ha => ?_⟩⟩
  · -- `a` kills the kernel of the differential of the first coordinate
    set e := fderiv ℝ φ.symm (φ q) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) with he
    have hac : a = inner ℝ a e • g q := by
      refine ext_inner_right ℝ fun x => ?_
      rw [inner_smul_left, hgdef, inner_gradient_chart_zero hφ hq.1]
      have hx : x - fderiv ℝ φ q x 0 • e ∈ tangentConeAt ℝ F q := by
        rw [(hcone q hq).2, map_sub, map_smul, he, fderiv_chart_comp_symm hφ hq.1]
        simp
      have := hperp _ hx
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at this
      rw [this]
      simp only [conj_trivial]
      ring
    have habs : |inner ℝ a e * ‖g q‖| = 1 := by
      rw [abs_mul, abs_norm, ← Real.norm_eq_abs, ← norm_smul, ← hac, ha]
    have han : a = (inner ℝ a e * ‖g q‖) • (‖g q‖⁻¹ • g q) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hne q hq.1), mul_one]
      exact hac
    rcases (abs_eq (zero_le_one' ℝ)).1 habs with h | h
    · exact Or.inl (by rw [han, h, one_smul])
    · exact Or.inr (by rw [mem_singleton_iff, han, h, neg_one_smul])
  · have hperp : ∀ w ∈ tangentConeAt ℝ F q, inner ℝ (‖g q‖⁻¹ • g q) w = 0 := fun w hw => by
      rw [inner_smul_left, hgdef, inner_gradient_chart_zero hφ hq.1, ((hcone q hq).2 w).1 hw,
        mul_zero]
    rcases ha with rfl | rfl
    · exact ⟨hn1, hperp⟩
    · exact ⟨by rw [norm_neg, hn1], fun w hw => by rw [inner_neg_left, hperp w hw, neg_zero]⟩

/-- Short segments along the unit normals of a compact surface with edge leave the surface. -/
theorem exists_pos_forall_add_smul_normal_notMem (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) :
    ∃ δ > (0 : ℝ), ∀ q ∈ F, ∀ a : EuclideanSpace ℝ (Fin 3),
      (‖a‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ a w = 0) →
        ∀ ε ∈ Ioo 0 δ, q + ε • a ∉ F := by
  have hev := hF.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε q => q ∈ F → 0 < ε → ∀ a ∈
      {a : EuclideanSpace ℝ (Fin 3) | ‖a‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F q, inner ℝ a w = 0},
      q + ε • a ∉ F) (fun p hp => by
      obtain ⟨U, n, hU, hpU, -, ⟨r, hr, hoff⟩, hn⟩ := exists_localNormal hint hedge hp
      filter_upwards [prod_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)
        (inter_mem (hU.mem_nhds hpU) (Metric.ball_mem_nhds p hr))]
      rintro ⟨ε, q⟩ ⟨hε, hqU, hqd⟩ hq h0 a ha
      replace ha : a ∈ ({n q, -n q} : Set _) := (hn q ⟨hqU, hq⟩).2 ▸ ha
      have hεr : ε < r := lt_of_le_of_lt (le_abs_self ε)
        (by simpa [Real.dist_eq] using Metric.mem_ball.1 hε)
      obtain ⟨h1, h2⟩ := hoff q hq (Metric.mem_ball.1 hqd) ε ⟨h0, hεr⟩
      rcases ha with rfl | rfl
      · exact h1
      · rwa [smul_neg, ← sub_eq_add_neg])
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun q hq a ha ε hε => h ?_ q hq hq hε.1 a ha⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]
  exact hε.2

/-- Along every smooth curve in a surface with edge there is a smooth field of unit normals. -/
theorem exists_isNormalAlong (hint : ∀ p ∈ F \ C, IsSurfaceAt F p)
    (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p) {b : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : ContDiff ℝ ∞ b) (hbF : ∀ t, b t ∈ F) :
    ∃ ν, IsTransferLinkingNumber.IsNormalAlong F b ν := by
  let L : ℝ → Set (EuclideanSpace ℝ (Fin 3)) := fun t =>
    {a | ‖a‖ = 1 ∧ ∀ w ∈ tangentConeAt ℝ F (b t), inner ℝ a w = 0}
  have hL : ∀ t, ∃ (U : Set ℝ) (n : ℝ → EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ t ∈ U ∧
      ContDiffOn ℝ ∞ n U ∧ ∀ s ∈ U, ‖n s‖ = 1 ∧ L s = {n s, -n s} := by
    intro t
    obtain ⟨U, n, hU, htU, hn, -, h⟩ := exists_localNormal hint hedge (hbF t)
    exact ⟨b ⁻¹' U, n ∘ b, hU.preimage hb.continuous, htU,
      hn.comp hb.contDiffOn (mapsTo_preimage b U), fun s hs => h (b s) ⟨hs, hbF s⟩⟩
  obtain ⟨U, n, -, h0, -, h⟩ := hL 0
  obtain ⟨ν, hν, -, hνL⟩ := exists_contDiff_section_of_pairs hL (a₀ := n 0)
    (by rw [(h 0 h0).2]; exact mem_insert _ _)
  exact ⟨ν, hν, hνL⟩

/-- Two fields of unit normals along a curve are equal or opposite. -/
theorem IsTransferLinkingNumber.IsNormalAlong.eq_or_eq_neg
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {b ν ν' : ℝ → EuclideanSpace ℝ (Fin 3)} (hbF : ∀ t, b t ∈ F)
    (h : IsTransferLinkingNumber.IsNormalAlong F b ν)
    (h' : IsTransferLinkingNumber.IsNormalAlong F b ν') : ν' = ν ∨ ν' = -ν := by
  have hor : ∀ t, ν' t = ν t ∨ ν' t = -ν t := fun t => by
    obtain ⟨U, n, -, htU, -, -, hn⟩ := exists_localNormal hint hedge (hbF t)
    have h1 : ν t ∈ ({n (b t), -n (b t)} : Set _) := (hn _ ⟨htU, hbF t⟩).2 ▸ h.2 t
    have h2 : ν' t ∈ ({n (b t), -n (b t)} : Set _) := (hn _ ⟨htU, hbF t⟩).2 ▸ h'.2 t
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp_all [Set.mem_singleton_iff]
  rcases hor 0 with h0 | h0
  · exact Or.inl (funext fun t => eqOn_of_eq_or_eq_neg isPreconnected_univ
      h.1.continuous.continuousOn h'.1.continuous.continuousOn (fun s _ => (h.2 s).1)
      (fun s _ => hor s) (mem_univ 0) h0 (mem_univ t))
  · exact Or.inr (funext fun t => eqOn_of_eq_or_eq_neg (f := -ν) isPreconnected_univ
      h.1.continuous.neg.continuousOn h'.1.continuous.continuousOn
      (fun s _ => by simp [(h.2 s).1])
      (fun s _ => by rcases hor s with h3 | h3 <;> simp [h3]) (mem_univ 0) h0 (mem_univ t))

/-- A field of unit normals along a closed curve, run at double speed, has the period of the
curve. -/
theorem IsTransferLinkingNumber.IsNormalAlong.periodic_double
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {b ν : ℝ → EuclideanSpace ℝ (Fin 3)} (hbF : ∀ t, b t ∈ F)
    (hper : Function.Periodic b (2 * Real.pi))
    (h : IsTransferLinkingNumber.IsNormalAlong F b ν) :
    Function.Periodic (fun t => ν (2 * t)) (2 * Real.pi) := by
  have h' : IsTransferLinkingNumber.IsNormalAlong F b fun t => ν (t + 2 * Real.pi) :=
    ⟨h.1.comp (contDiff_id.add contDiff_const), fun t => by
      simpa [hper t] using h.2 (t + 2 * Real.pi)⟩
  intro t
  have e : 2 * (t + 2 * Real.pi) = 2 * t + 2 * Real.pi + 2 * Real.pi := by ring
  show ν (2 * (t + 2 * Real.pi)) = ν (2 * t)
  rw [e]
  rcases h.eq_or_eq_neg hint hedge hbF h' with h1 | h1
  · rw [congrFun h1 (2 * t + 2 * Real.pi), congrFun h1 (2 * t)]
  · rw [congrFun h1 (2 * t + 2 * Real.pi), Pi.neg_apply, congrFun h1 (2 * t), Pi.neg_apply,
      neg_neg]

end Knot
