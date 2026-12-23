/-
The cusp ends of a branched developing map.
-/
import Canon.Lemmas.Hyperbolic.Branched.CuspTranslation
import Canon.Lemmas.Geometry.Metric.HypConvex.Parabolic
import Canon.Lemmas.Hyperbolic.AffineMatrix

/-!
# Cusp ends

Let two commuting isometries of the space of a branched developing map generate a group of rank
two that moves every point by some positive amount, let the first be developed to an isometry of
hyperbolic space, and let the balls of a fixed radius about the points that it moves less than that
radius miss the singular set.  It has a cusp function: a horofunction whose exponential is twice
the hyperbolic sine of half the displacement where that is small.  The deep sublevels develop
onto horoballs, on which the holonomy is a translation.  No finiteness of volume is needed.

## Main definitions

* `Hyperbolic.Branched.IsCuspFun`, determined by the isometry (`IsCuspFun.eq`).

## Main results

* `Hyperbolic.Branched.exists_cuspEnd`: the cusp function and the ends of its deep sublevels.
-/

open Real Set Metric Filter HypConvex
open scoped Topology MatrixGroups

noncomputable section

namespace Hyperbolic.Branched

open UpperHalfSpace Geodesic

variable {X : Type*} [MetricSpace X]

/-- The cusp function of an isometry `m`: a horofunction with `exp h ≤ 2 sinh (d(x, m x) / 2)`,
with equality where `exp h` is less than `δ / 4`. -/
structure IsCuspFun (m : X ≃ᵢ X) (δ : ℝ) (h : X → ℝ) : Prop where
  pos : 0 < δ
  horo : IsHoro h
  map_mer : ∀ x, h (m x) = h x
  le : ∀ x, exp (h x) / 2 ≤ sinh (dist x (m x) / 2)
  eq : ∀ x, exp (h x) < δ / 4 → sinh (dist x (m x) / 2) = exp (h x) / 2

namespace IsCuspFun

variable {m : X ≃ᵢ X} {δ δ' : ℝ} {h h' : X → ℝ}

/-- The sublevels are closed. -/
theorem isClosed_sublevel (hc : IsCuspFun m δ h) (c : ℝ) : IsClosed {x | h x ≤ c} :=
  isClosed_le (LipschitzWith.of_le_add hc.horo.lipschitz).continuous continuous_const

/-- A cusp function is determined by its isometry. -/
theorem le_of (hc : IsCuspFun m δ h) (hc' : IsCuspFun m δ' h') (x : X) : h' x ≤ h x := by
  obtain ⟨γ, h0, hγ⟩ := hc.horo.descend x
  obtain ⟨t, ht, ht0⟩ := (((tendsto_order.1 (tendsto_exp_neg_atTop_nhds_zero.const_mul
    (exp (h x)))).2 (δ / 4) (by rw [mul_zero]; linarith [hc.pos])).and
      (eventually_ge_atTop (0 : ℝ))).exists
  rw [← exp_add, ← sub_eq_add_neg, ← h0, ← hγ.2 t ht0] at ht
  have h1 := hc'.le (γ t)
  rw [hc.eq _ ht, hγ.2 t ht0, h0] at h1
  have h2 := exp_le_exp.1 (show exp (h' (γ t)) ≤ exp (h x - t) by linarith)
  have h3 := hc'.horo.lipschitz x (γ t)
  rw [← h0, hγ.1 0 t le_rfl ht0, zero_sub, abs_neg, abs_of_nonneg ht0, h0] at h3
  linarith

/-- A cusp function is determined by its isometry. -/
theorem unique (hc : IsCuspFun m δ h) (hc' : IsCuspFun m δ' h') : h = h' :=
  funext fun x => le_antisymm (hc'.le_of hc x) (hc.le_of hc' x)

/-- The cusp function of a conjugate isometry. -/
theorem map (hc : IsCuspFun m δ h) (g : X ≃ᵢ X) :
    IsCuspFun (g * m * g⁻¹) δ fun x => h (g⁻¹ x) := by
  have hd : ∀ x, dist x ((g * m * g⁻¹) x) = dist (g⁻¹ x) (m (g⁻¹ x)) := fun x => by
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← g.isometry.dist_eq (g⁻¹ x),
      IsometryEquiv.apply_inv_self]
  refine ⟨hc.pos, ⟨fun x y => ?_, fun x => ?_, fun {γ} hγ z t ht => ?_⟩, fun x => ?_,
    fun x => by rw [hd]; exact hc.le _, fun x hx => by rw [hd]; exact hc.eq _ hx⟩
  · have := hc.horo.lipschitz (g⁻¹ x) (g⁻¹ y)
    rwa [g⁻¹.isometry.dist_eq] at this
  · obtain ⟨γ, h0, hγ⟩ := hc.horo.descend (g⁻¹ x)
    refine ⟨fun t => g (γ t), by simp [h0], fun s t hs ht => ?_, fun t ht => ?_⟩
    · rw [g.isometry.dist_eq]; exact hγ.1 s t hs ht
    · simp only [IsometryEquiv.inv_apply_self]; exact hγ.2 t ht
  · have h1 : IsDescRay h fun t => g⁻¹ (γ t) :=
      ⟨fun s t hs ht => by rw [g⁻¹.isometry.dist_eq]; exact hγ.1 s t hs ht, hγ.2⟩
    have h2 := hc.horo.below h1 (g⁻¹ z) t ht
    simp only [g⁻¹.isometry.dist_eq] at h2
    exact h2
  · simp only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self]
    exact hc.map_mer _

end IsCuspFun

/-- The distance from a horoball about `∞` moved by `A`. -/
theorem infDist_horoball (A : SL(2, ℂ)) {R : ℝ} (hR : 0 < R) (p : UpperHalfSpace) :
    infDist p {q | R ≤ (A • q).t} = max 0 (log R - log (A • p).t) := by
  have hne : ({q : UpperHalfSpace | R ≤ (A • q).t}).Nonempty :=
    ⟨A⁻¹ • UpperHalfSpace.mk 0 R hR, by rw [mem_ofPred_eq, smul_inv_smul, mk_t]⟩
  refine le_antisymm ?_ ((le_infDist hne).2 fun q hq => max_le dist_nonneg ?_)
  · rcases le_total R (A • p).t with hp | hp
    · rw [infDist_zero_of_mem (s := {q : UpperHalfSpace | R ≤ (A • q).t}) hp]
      exact le_max_left _ _
    · refine (infDist_le_dist_of_mem (y := A⁻¹ • UpperHalfSpace.mk (A • p).z R hR)
        (by rw [mem_ofPred_eq, smul_inv_smul, mk_t])).trans (le_of_eq ?_)
      have hl : log (A • p).t ≤ log R := log_le_log (A • p).t_pos hp
      rw [max_eq_right (sub_nonneg.2 hl), ← dist_smul A, smul_inv_smul,
        show A • p = UpperHalfSpace.mk (A • p).z (A • p).t (A • p).t_pos from UpperHalfSpace.ext rfl rfl]
      simp only [mk_z, mk_t]
      rw [dist_mk_mk_of_z_eq, log_div hR.ne' (A • p).t_pos.ne', abs_of_nonneg (sub_nonneg.2 hl)]
  · have h1 := abs_log_t_sub_log_t_le (A • p) (A • q)
    rw [dist_smul] at h1
    have h2 : log R ≤ log (A • q).t := log_le_log hR hq
    linarith [neg_abs_le (log (A • p).t - log (A • q).t)]

/-- A horoball is connected. -/
theorem isPreconnected_horoball (A : SL(2, ℂ)) {R : ℝ} (hR : 0 < R) :
    IsPreconnected {q : UpperHalfSpace | R ≤ (A • q).t} := by
  set f : ℂ × ℝ → UpperHalfSpace :=
    fun p => A⁻¹ • UpperHalfSpace.mk p.1 (R + |p.2|) (by positivity) with hf
  have hcont : Continuous f := by
    refine (isometry_smul UpperHalfSpace A⁻¹).continuous.comp ?_
    refine isOpenEmbedding_coords.isInducing.continuous_iff.2 ?_
    exact continuous_fst.prodMk (continuous_const.add continuous_snd.abs)
  convert isPreconnected_range hcont
  ext q
  constructor
  · intro hq
    refine ⟨((A • q).z, (A • q).t - R), ?_⟩
    rw [hf]
    show A⁻¹ • UpperHalfSpace.mk _ _ _ = q
    rw [inv_smul_eq_iff]
    refine UpperHalfSpace.ext rfl ?_
    show R + |(A • q).t - R| = (A • q).t
    rw [abs_of_nonneg (sub_nonneg.2 hq)]; ring
  · rintro ⟨p, rfl⟩
    simp only [hf, mem_ofPred_eq, smul_inv_smul, mk_t]
    linarith [abs_nonneg p.2]

/-- The sublevels of a horofunction are convex. -/
theorem IsHoro.le_max_of_segment (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {b : X → ℝ}
    (hb : IsHoro b) {c : ℝ → X} {p q : X} (hc : IsSegment c p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    b (c t) ≤ max (b p) (b q) := by
  obtain ⟨γ, h0, hγ⟩ := hb.descend p
  set M := max (b p) (b q)
  set C := cosh (dist p p) + cosh (dist q p)
  have hlim : Tendsto (fun T : ℝ => 2 * C * exp (-(2 * T)) + exp (M - b p)) atTop
      (𝓝 (exp (M - b p))) := by
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (zero_lt_two (α := ℝ)))).const_mul (2 * C)).add_const
        (exp (M - b p))
  have key : exp (b (c t) - b p) ≤ exp (M - b p) := by
    refine ge_of_tendsto hlim ((eventually_ge_atTop (0 : ℝ)).mono fun T hT => ?_)
    have hmax := (below_of_forall_isHypBall hX hc (γ T)).dist_le_max hc ht
    have hlow : exp (b (c t) - b p + T) ≤ 2 * cosh (dist (γ T) (c t)) := by
      refine (exp_le_exp.2 ?_).trans (exp_le_two_mul_cosh _)
      have h1 := hb.lipschitz (c t) (γ T)
      rw [hγ.2 T hT, h0, dist_comm] at h1
      linarith
    have hup : ∀ z, b z ≤ M → cosh (dist z p) ≤ C →
        cosh (dist (γ T) z) ≤ exp (-T) * C + sinh T * exp (M - b p) := fun z hz hzC => by
      have h1 := hb.below hγ z T hT
      rw [h0] at h1
      rw [dist_comm]
      refine h1.trans (add_le_add (mul_le_mul_of_nonneg_left hzC (exp_pos _).le)
        (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (sinh_nonneg_iff.2 hT)))
    have h1 := hup p (le_max_left _ _) (le_add_of_nonneg_right (cosh_pos _).le)
    have h2 := hup q (le_max_right _ _) (le_add_of_nonneg_left (cosh_pos _).le)
    have h3 : cosh (dist (γ T) (c t)) ≤ exp (-T) * C + sinh T * exp (M - b p) := by
      rcases le_total (dist (γ T) p) (dist (γ T) q) with hle | hle
      · rw [max_eq_right hle] at hmax
        exact (cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])).trans h2
      · rw [max_eq_left hle] at hmax
        exact (cosh_le_cosh.2 (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg dist_nonneg])).trans h1
    rw [exp_add] at hlow
    have e1 : exp (-(2 * T)) * exp T = exp (-T) := by rw [← exp_add]; ring_nf
    rw [← mul_le_mul_iff_left₀ (exp_pos T), add_mul, mul_assoc _ (exp (-(2 * T))), e1]
    rw [sinh_eq] at h3
    nlinarith [mul_nonneg (exp_pos (-T)).le (exp_pos (M - b p)).le]
  linarith [exp_le_exp.1 key]

/-- **Cusp ends.**  An isometry of a free discrete group of rank two has a cusp function, and the
deep sublevels of that function are ends of the developing map, with a translation as holonomy. -/
theorem exists_cuspEnd [CompleteSpace X] [Nonempty X]
    (hX : ∀ (x : X) (r : ℝ), 0 < r → IsHypBall x r) {D : X → UpperHalfSpace} {Sing : Set X}
    (hD : IsDeveloping D Sing) (m n : X ≃ᵢ X) (hcomm : Commute m n)
    (hsep : ∀ x : X, ∃ ε > 0, ∀ i j : ℤ, (i, j) ≠ (0, 0) → ε ≤ dist x ((m ^ i * n ^ j) x))
    {δ : ℝ} (hδ : 0 < δ) (hfree : ∀ x, dist x (m x) < δ → ball x δ ⊆ Singᶜ)
    (G : UpperHalfSpace ≃ᵢ UpperHalfSpace) (hG : ∀ x, D (m x) = G (D x)) :
    ∃ (h : X → ℝ) (hol : SL(2, ℂ)), IsCuspFun m δ h ∧ (∀ x, h (n x) = h x) ∧
      (∀ u, hol • u = G u) ∧ ∀ c : ℝ, exp c < δ / 4 →
        IsEnd D Sing ⟨{x | h x ≤ c}, m, hol, exp c / 2, 0⟩ ∧
          ∀ x, infDist x {x | h x ≤ c} = max 0 (h x - c) := by
  obtain ⟨b, hb, hbm, hbn⟩ := exists_invariant_horo hX m n
    (fun x => DFunLike.congr_fun hcomm.eq x) hsep
  have hiso : ∀ {x}, dist x (m x) < δ → ∀ p ∈ ball x δ, ∀ q ∈ ball x δ,
      dist (D p) (D q) = dist p q := fun {x} hx p hp q hq => by
    obtain ⟨c, hc, hin⟩ := (hX x δ hδ).segment p hp q hq
    exact hD.dist_eq_of_segment hc fun t ht => hfree x hx (hin ht)
  obtain ⟨A, ψ, hV⟩ := exists_isVertical hb hbm hδ hiso
  obtain ⟨β, hβ, htr⟩ := hV.exists_translation hcomm hbn hsep
  have hβn : 0 < ‖β‖ := norm_pos_iff.2 hβ
  set h : X → ℝ := fun x => b x + log ‖β‖ with hh
  have hexp : ∀ x, exp (h x) = ‖β‖ * exp (b x) := fun x => by
    rw [hh, exp_add, exp_log hβn, mul_comm]
  have hnorm : ∀ x, ‖ψ x - ψ (m x)‖ = ‖β‖ := fun x => by
    rw [htr, sub_add_cancel_left, norm_neg]
  have hcusp : IsCuspFun m δ h := by
    refine ⟨hδ, ⟨fun x y => ?_, fun x => ?_, fun {γ} hγ z t ht => ?_⟩,
      fun x => by simp only [hh, hbm], fun x => ?_, fun x hx => ?_⟩
    · simp only [hh]; linarith [hb.lipschitz x y]
    · obtain ⟨γ, h0, hγ⟩ := hb.descend x
      exact ⟨γ, h0, hγ.1, fun t ht => by simp only [hh]; linarith [hγ.2 t ht]⟩
    · have h1 := hb.below (γ := γ) ⟨hγ.1, fun t ht => by
        have := hγ.2 t ht; simp only [hh] at this; linarith⟩ z t ht
      simp only [hh, add_sub_add_right_eq_sub]
      exact h1
    · have h1 := hV.le_sinh_half_dist (hbm x).symm
      rw [hnorm, ← hexp] at h1
      exact h1
    · rw [hexp] at hx ⊢
      refine (hV.sinh_half_dist_eq_of_small (hbm x).symm (by rw [hnorm]; exact hx)
        fun {γ γ'} hγ hγ' h0 h0' t ht hlt => ?_).trans (by rw [hnorm])
      rw [hb.eq_of_descRay hγ' (isDescRay_map hbm hγ) (by rw [h0', h0]) ht] at hlt ⊢
      exact ⟨hlt, by rwa [m.isometry.dist_eq]⟩
  set T := affineMatrix 0 β with hT
  set hol := A⁻¹ * T * A with hhol
  -- deep points and their images
  have hdeep : ∀ {x}, exp (h x) < δ / 4 → dist x (m x) < δ / 4 := fun {x} hx => by
    have h1 := self_le_sinh_iff.2 (show 0 ≤ dist x (m x) / 2 by positivity)
    rw [hcusp.eq x hx] at h1
    linarith
  have hAD : ∀ {x}, dist x (m x) < δ → A • D x = UpperHalfSpace.mk (ψ x) (exp (-b x)) (exp_pos _) :=
    fun {x} hx => hV.vertical hx
  -- the horoball of a deep sublevel
  have hsub : ∀ c : ℝ, exp c < δ / 4 →
      D '' {x | h x ≤ c} = {u | exp (log ‖β‖ - c) ≤ (A • u).t} ∧
        ∀ p ∈ {x | h x ≤ c}, ∀ q ∈ {x | h x ≤ c}, dist (D p) (D q) = dist p q := by
    intro c hc
    set K := {x | h x ≤ c} with hK
    have hKdeep : ∀ x ∈ K, dist x (m x) < δ / 4 := fun x hx =>
      hdeep ((exp_le_exp.2 hx).trans_lt hc)
    have hisoK : ∀ p ∈ K, ∀ q ∈ K, dist (D p) (D q) = dist p q := fun p hp q hq => by
      obtain ⟨σ, hσ, -⟩ := (hX p _ (show 0 < dist p q + 1 by positivity)).segment p
        (mem_ball_self (by positivity)) q (mem_ball.2 (by rw [dist_comm]; linarith))
      refine hD.dist_eq_of_segment hσ fun t ht => ?_
      have : h (σ t) ≤ c := (IsHoro.le_max_of_segment hX hcusp.horo hσ ht).trans (max_le hp hq)
      exact hfree _ ((hKdeep _ this).trans (by linarith)) (mem_ball_self hδ)
    refine ⟨Subset.antisymm ?_ ?_, hisoK⟩
    · rintro _ ⟨x, hx, rfl⟩
      rw [mem_ofPred_eq, hAD ((hKdeep x hx).trans (by linarith)), mk_t, exp_le_exp]
      have : h x ≤ c := hx
      simp only [hh] at this
      linarith
    have : CompleteSpace K := (hcusp.isClosed_sublevel c).completeSpace_coe
    have hclosed : IsClosed (D '' K) := by
      have := (Isometry.of_dist_eq (f := fun x : K => D x.1) fun p q =>
        hisoK _ p.2 _ q.2).isClosedEmbedding.isClosed_range
      rwa [← image_eq_range] at this
    -- near the image of the sublevel the horoball is in the image
    set O := {u : UpperHalfSpace | ∃ ε > 0, ball u ε ∩ {u | exp (log ‖β‖ - c) ≤ (A • u).t} ⊆ D '' K}
    have hOsub : D '' K ⊆ interior O := by
      rintro _ ⟨x, hx, rfl⟩
      have hxd : dist x (m x) < δ := (hKdeep x hx).trans (by linarith)
      obtain ⟨ε, hε, -, hεiso, hεimg⟩ := hD.chart x (hfree x hxd (mem_ball_self hδ))
      set ε' := min ε (δ / 4)
      have hε' : 0 < ε' := lt_min hε (by linarith)
      refine mem_interior.2 ⟨ball (D x) (ε' / 2), fun u hu => ⟨ε' / 2, half_pos hε', ?_⟩, isOpen_ball,
        mem_ball_self (half_pos hε')⟩
      rintro v ⟨hv, hvR⟩
      have hvx : dist v (D x) < ε' := (dist_triangle v u (D x)).trans_lt
        (by linarith [mem_ball.1 hu, mem_ball.1 hv])
      obtain ⟨y, hy, rfl⟩ : v ∈ D '' ball x ε := by
        rw [hεimg]; exact mem_ball.2 (hvx.trans_le (min_le_left _ _))
      rw [hεiso y hy x (mem_ball_self hε)] at hvx
      have hyd : dist y (m y) < δ := by
        have h1 := dist_triangle4 y x (m x) (m y)
        rw [m.isometry.dist_eq, dist_comm x y] at h1
        linarith [hKdeep x hx, min_le_right ε (δ / 4)]
      refine ⟨y, ?_, rfl⟩
      rw [mem_ofPred_eq, hAD hyd, mk_t, exp_le_exp] at hvR
      show h y ≤ c
      simp only [hh]
      linarith
    intro u hu
    by_contra hnu
    have hne : ({u | exp (log ‖β‖ - c) ≤ (A • u).t} ∩ interior O).Nonempty := by
      obtain ⟨o⟩ := ‹Nonempty X›
      obtain ⟨γ, h0, hγ⟩ := hcusp.horo.descend o
      have hk : γ (max 0 (h o - c)) ∈ K := by
        show h _ ≤ c
        rw [hγ.2 _ (le_max_left _ _), h0]
        linarith [le_max_right 0 (h o - c)]
      refine ⟨D _, ?_, hOsub (mem_image_of_mem D hk)⟩
      have hk' : h (γ (max 0 (h o - c))) ≤ c := hk
      rw [mem_ofPred_eq, hAD ((hKdeep _ hk).trans (by linarith)), mk_t, exp_le_exp]
      simp only [hh] at hk'
      linarith
    obtain ⟨v, hvS, hvO, hvn⟩ := isPreconnected_horoball A (exp_pos (log ‖β‖ - c)) (interior O)
      (D '' K)ᶜ isOpen_interior hclosed.isOpen_compl
      (fun v _ => (em (v ∈ D '' K)).imp (fun h => hOsub h) id) hne ⟨u, hu, hnu⟩
    obtain ⟨ε, hε, hball⟩ := interior_subset hvO
    exact hvn (hball ⟨mem_ball_self hε, hvS⟩)
  -- the holonomy is the translation
  have hTt : ∀ p : UpperHalfSpace, (T • p).t = p.t ∧ (T • p).z = p.z + β := fun p => by
    refine ⟨?_, by rw [hT, affineMatrix_smul_z, Complex.exp_zero, one_mul]⟩
    rw [hT, smul_t_of_lower_left_eq_zero _ (affineMatrix_apply 0 β).2.2.1,
      (affineMatrix_apply 0 β).2.2.2, zero_div, neg_zero, Complex.exp_zero, map_one, div_one]
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, exp c₀ < δ / 4 :=
    ⟨log (δ / 8), by rw [exp_log (by linarith)]; linarith⟩
  have hGK : ∀ u : UpperHalfSpace, exp (log ‖β‖ - c₀) ≤ (A • u).t → hol • u = G u := by
    intro u hu
    obtain ⟨x, hx, rfl⟩ : u ∈ D '' {x | h x ≤ c₀} := by rw [(hsub c₀ hc₀).1]; exact hu
    have hxd := hdeep ((exp_le_exp.2 hx).trans_lt hc₀)
    rw [← hG x, hhol, mul_smul, mul_smul, inv_smul_eq_iff, hAD (hxd.trans (by linarith)),
      hAD (by rw [m.isometry.dist_eq]; linarith)]
    refine UpperHalfSpace.ext ?_ ?_
    · rw [(hTt _).2, mk_z, mk_z, htr]
    · rw [(hTt _).1, mk_t, mk_t, hbm]
  have hholG : ∀ u : UpperHalfSpace, hol • u = G u := by
    intro u
    set U := G '' {v : UpperHalfSpace | exp (log ‖β‖ - c₀) < (A • v).t}
    have hUo : IsOpen U := G.toHomeomorph.isOpenMap _ <| isOpen_lt continuous_const
      ((continuous_snd.comp continuous_coords).comp (isometry_smul UpperHalfSpace A).continuous)
    have hUne : U.Nonempty := Set.Nonempty.image _ ⟨A⁻¹ • UpperHalfSpace.mk 0
      (exp (log ‖β‖ - c₀) + 1) (by positivity), by simp [smul_inv_smul]⟩
    refine eq_of_forall_dist_eq hUo hUne ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv' : exp (log ‖β‖ - c₀) ≤ (A • v).t := le_of_lt hv
    rw [G.isometry.dist_eq, ← hGK v hv', dist_smul]
  have hdisp : ∀ u : UpperHalfSpace, sinh (dist u (hol • u) / 2) = ‖β‖ / (2 * (A • u).t) := fun u => by
    have e : A • hol • u = UpperHalfSpace.mk ((A • u).z + β) (A • u).t (A • u).t_pos := by
      rw [hhol, mul_smul, mul_smul, smul_inv_smul]
      exact UpperHalfSpace.ext (hTt _).2 (hTt _).1
    rw [← dist_smul A, e]
    conv_lhs => rw [show A • u = UpperHalfSpace.mk (A • u).z (A • u).t (A • u).t_pos from
      UpperHalfSpace.ext rfl rfl]
    simp only [mk_z, mk_t]
    rw [sinh_half_dist_mk, sub_add_cancel_left, norm_neg]
  refine ⟨h, hol, hcusp, fun x => by simp only [hh, hbn], hholG, fun c hc => ?_⟩
  obtain ⟨himg, hisoK⟩ := hsub c hc
  have hinf : ∀ x, infDist x {x | h x ≤ c} = max 0 (h x - c) := fun x => by
    obtain ⟨γ, h0, hγ⟩ := hcusp.horo.descend x
    have hk : γ (max 0 (h x - c)) ∈ {x | h x ≤ c} := by
      rw [mem_ofPred_eq, hγ.2 _ (le_max_left _ _), h0]; linarith [le_max_right 0 (h x - c)]
    refine le_antisymm ((infDist_le_dist_of_mem hk).trans (le_of_eq ?_))
      ((le_infDist ⟨_, hk⟩).2 fun y hy => max_le dist_nonneg ?_)
    · have e := hγ.1 0 (max 0 (h x - c)) le_rfl (le_max_left _ _)
      rw [h0, zero_sub, abs_neg, abs_of_nonneg (le_max_left _ _)] at e
      exact e
    · have : h y ≤ c := hy
      linarith [hcusp.horo.lipschitz x y]
  obtain ⟨o⟩ := ‹Nonempty X›
  obtain ⟨γ, h0, hγ⟩ := hcusp.horo.descend o
  refine ⟨⟨⟨γ (max 0 (h o - c)), ?_⟩, hcusp.isClosed_sublevel c,
    fun {σ p q} hσ hp hq t ht =>
      (IsHoro.le_max_of_segment hX hcusp.horo hσ ht).trans (max_le hp hq),
    hisoK, ?_, fun x => by rw [hholG]; exact hG x, le_rfl, by positivity, by positivity, ?_,
    Or.inl ?_, fun u hu => ?_, fun u hu => ?_, fun a ha => ?_⟩, hinf⟩
  · show h _ ≤ c
    rw [hγ.2 _ (le_max_left _ _), h0]; linarith [le_max_right 0 (h o - c)]
  · ext x
    refine ⟨?_, fun hx => ⟨m⁻¹ x, ?_, IsometryEquiv.apply_inv_self m x⟩⟩
    · rintro ⟨y, hy, rfl⟩
      show h (m y) ≤ c
      rw [hcusp.map_mer]
      exact hy
    · show h (m⁻¹ x) ≤ c
      rw [← hcusp.map_mer, IsometryEquiv.apply_inv_self]
      exact hx
  · show (hol : Matrix (Fin 2) (Fin 2) ℂ).trace = _
    rw [hhol, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
      ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul,
      Matrix.trace_fin_two, hT, (affineMatrix_apply 0 β).1, (affineMatrix_apply 0 β).2.2.2]
    norm_num
  · refine Set.disjoint_left.2 fun x hx => ?_
    exact hfree x ((hdeep ((exp_le_exp.2 hx).trans_lt hc)).trans (by linarith)) (mem_ball_self hδ)
  · show _ = exp c / 2 * exp _ - 0 * exp _
    rw [himg, mem_ofPred_eq, not_le] at hu
    rw [himg, infDist_horoball A (exp_pos _), log_exp, zero_mul, sub_zero, hdisp,
      max_eq_right (sub_nonneg.2 ((log_lt_log (A • u).t_pos hu).le.trans_eq (log_exp _))),
      div_mul_eq_mul_div, ← exp_add,
      show c + (log ‖β‖ - c - log (A • u).t) = log ‖β‖ - log (A • u).t by ring, exp_sub,
      exp_log hβn, exp_log (A • u).t_pos]
    field_simp
  · rw [himg, mem_ofPred_eq] at hu
    show _ ≤ exp c / 2 - 0
    rw [sub_zero, hdisp]
    have h1 : exp (log ‖β‖ - c) = ‖β‖ / exp c := by rw [exp_sub, exp_log hβn]
    rw [h1, div_le_iff₀ (exp_pos c)] at hu
    rw [div_le_div_iff₀ (mul_pos two_pos (A • u).t_pos) two_pos]
    linarith
  · set κ := log (δ / 4) - c
    have hκ : 0 < κ := sub_pos.2 ((lt_log_iff_exp_lt (by linarith)).2 hc)
    refine ⟨κ, hκ, fun x hx => ?_⟩
    have hxc : exp (h x) < δ / 4 := by
      refine (lt_log_iff_exp_lt (by linarith)).1 ?_
      have h1 := hcusp.horo.lipschitz x a
      have h2 : h a ≤ c := ha
      have := mem_ball.1 hx
      simp only [κ] at this
      linarith
    have hxd := hdeep hxc
    show infDist x {x | h x ≤ c} = _ ∧ _
    rw [himg, hinf, infDist_horoball A (exp_pos _), log_exp, hAD (hxd.trans (by linarith)), mk_t,
      log_exp]
    refine ⟨by simp only [hh]; ring_nf, ?_⟩
    rw [hholG, ← hG]
    exact (hiso (hxd.trans (by linarith)) x (mem_ball_self hδ) _
      (mem_ball'.2 (hxd.trans (by linarith)))).symm

end Hyperbolic.Branched
