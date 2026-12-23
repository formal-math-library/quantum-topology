/-
The direction in which an oriented closure passes the seam.
-/
import Canon.Lemmas.Knot.TangleClosure.ClosureMap
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.Winding
import Mathlib.Analysis.Normed.Module.Ray

/-!
# Turns of oriented closures of downward tangles

An oriented closure of a tangle whose arcs all start at the top crosses the half-plane of angle
`0` only clockwise.  A closed plane curve with a ray that it crosses only counterclockwise, and
crosses at all, makes a positive number of turns.  As the number of turns is invariant, no code
whose path meets arcs that run counterclockwise alone is a diagram of such a closure.

## Main results

* `FurtherTheory.TangleClosure.advance_pos`: the turns of a curve crossing a ray one way.
* `FurtherTheory.TangleClosure.deriv_seam_neg`: the direction at the seam.
* `FurtherTheory.TangleClosure.not_isOrientedClosureDiagram_of_downward`: the codes refused.
-/

open Set Filter Topology
open Real (cos sin)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

namespace TangleClosure

open Knot Diagram FloerLinks.GrigsbyNi.Braiding

variable {n c : ℕ}

/-- If a function lies below its value to the right of a point, its derivative there is at most
zero; so it is if it lies above its value to the left. -/
theorem deriv_nonpos_of_side {f : ℝ → ℝ} {d a : ℝ} (hf : HasDerivAt f d a)
    (h : (∀ᶠ t in 𝓝[>] a, f t ≤ f a) ∨ ∀ᶠ t in 𝓝[<] a, f a ≤ f t) : d ≤ 0 := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hf
  rcases h with h | h
  · refine le_of_tendsto (hs.mono_left
      (nhdsWithin_mono a (show Ioi a ⊆ {a}ᶜ from fun t ht => ne_of_gt ht))) ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht hta
    rw [slope_def_field]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 (le_of_lt hta))
  · refine le_of_tendsto (hs.mono_left
      (nhdsWithin_mono a (show Iio a ⊆ {a}ᶜ from fun t ht => ne_of_lt ht))) ?_
    filter_upwards [h, self_mem_nhdsWithin] with t ht hta
    rw [slope_def_field]
    exact div_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.2 (le_of_lt hta))

/-- **A closed curve that meets a ray, and only counterclockwise, makes positive turns.** -/
theorem advance_pos {x y θ : ℝ → ℝ} (hθ : IsAngle x y θ) (hx : Differentiable ℝ x)
    (hy : Differentiable ℝ y) (hper : ∀ t, x (t + 2 * Real.pi) = x t ∧ y (t + 2 * Real.pi) = y t)
    {α a : ℝ} (ha : ∃ r > 0, x a = r * cos α ∧ y a = r * sin α)
    (hpos : ∀ t, (∃ r > 0, x t = r * cos α ∧ y t = r * sin α) →
      0 < deriv y t * cos α - deriv x t * sin α) : 0 < θ (2 * Real.pi) - θ 0 := by
  have hθ' : IsAngle x y fun t => θ (t + 2 * Real.pi) := by
    refine ⟨hθ.1.comp (continuous_id.add continuous_const), fun t => ?_⟩
    simpa only [(hper t).1, (hper t).2] using hθ.2 (t + 2 * Real.pi)
  have hD := hθ.sub_eq hθ' 0 a
  simp only [zero_add] at hD
  set c := θ a with hc
  obtain ⟨hcos, hsin⟩ : cos c = cos α ∧ sin c = sin α := by
    obtain ⟨r, hr, h1, h2⟩ := ha
    obtain ⟨r', hr', h1', h2'⟩ := hθ.2 a
    obtain rfl : r' = r := by
      refine (pow_left_inj₀ hr'.le hr.le two_ne_zero).1 ?_
      linear_combination (r' * cos (θ a) + r * cos α) * (h1'.symm.trans h1) +
        (r' * sin (θ a) + r * sin α) * (h2'.symm.trans h2) -
        r' ^ 2 * Real.sin_sq_add_cos_sq (θ a) + r ^ 2 * Real.sin_sq_add_cos_sq α
    exact ⟨mul_left_cancel₀ hr'.ne' (h1'.symm.trans h1),
      mul_left_cancel₀ hr'.ne' (h2'.symm.trans h2)⟩
  set g : ℝ → ℝ := fun t => y t * cos α - x t * sin α with hg
  have hgθ : ∀ t, ∃ r > 0, g t = r * sin (θ t - c) := fun t => by
    obtain ⟨r, hr, h1, h2⟩ := hθ.2 t
    exact ⟨r, hr, by simp only [hg, h1, h2, Real.sin_sub, hcos, hsin]; ring⟩
  have hslope : ∀ s, θ s = c → g s = 0 ∧ ∃ d > 0, HasDerivAt g d s := fun s hs => by
    obtain ⟨r, hr, h1, h2⟩ := hθ.2 s
    rw [hs, hcos] at h1
    rw [hs, hsin] at h2
    exact ⟨by simp only [hg, h1, h2]; ring, _, hpos s ⟨r, hr, h1, h2⟩,
      ((hy s).hasDerivAt.mul_const _).sub ((hx s).hasDerivAt.mul_const _)⟩
  have hnear : ∀ s, θ s = c → ∀ᶠ t in 𝓝 s, -Real.pi < θ t - c ∧ θ t - c < Real.pi := fun s hs =>
    ((hθ.1.sub continuous_const).continuousAt.eventually
      (Ioo_mem_nhds (show -Real.pi < θ s - c by linarith [Real.pi_pos])
        (show θ s - c < Real.pi by linarith [Real.pi_pos]))).mono fun _ h => h
  -- just after `a` the angle is beyond `c`
  obtain ⟨b, hcb, hab, hb2⟩ : ∃ b, c < θ b ∧ a < b ∧ b < a + 2 * Real.pi := by
    obtain ⟨hga, d, hd, hgd⟩ := hslope a rfl
    have h1 : ∀ᶠ t in 𝓝[>] a, 0 < slope g a t :=
      ((hasDerivAt_iff_tendsto_slope.1 hgd).mono_left (nhdsWithin_mono a
        (show Ioi a ⊆ {a}ᶜ from fun t ht => ne_of_gt ht))).eventually (lt_mem_nhds hd)
    obtain ⟨t, ⟨⟨h1t, h2t⟩, h3t⟩, hta⟩ := ((h1.and
      ((hnear a rfl).filter_mono nhdsWithin_le_nhds)).and
      ((eventually_lt_nhds (by linarith [Real.pi_pos] : a < a + 2 * Real.pi)).filter_mono
        nhdsWithin_le_nhds) |>.and self_mem_nhdsWithin).exists
    have hta' : a < t := hta
    rw [slope_def_field, hga, sub_zero] at h1t
    obtain ⟨r, hr, hgr⟩ := hgθ t
    have hgt : 0 < g t := (div_pos_iff_of_pos_right (sub_pos.2 hta')).1 h1t
    refine ⟨t, ?_, hta', h3t⟩
    by_contra hle
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (sub_nonpos.2 (not_lt.1 hle)) h2t.1.le
    rw [hgr] at hgt
    nlinarith
  by_contra hcon
  set S := Icc b (a + 2 * Real.pi) ∩ θ ⁻¹' Iic c with hS
  have hSne : S.Nonempty := ⟨a + 2 * Real.pi, ⟨hb2.le, le_rfl⟩, by
    show θ (a + 2 * Real.pi) ≤ c
    linarith⟩
  have hSc : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage hθ.1)
  have hSb : BddBelow S := bddBelow_Icc.mono inter_subset_left
  obtain ⟨⟨hbs, hs2⟩, hsc⟩ := hSc.csInf_mem hSne hSb
  set s := sInf S with hs
  change θ s ≤ c at hsc
  have hbs' : b < s := lt_of_le_of_ne hbs fun h => by rw [h] at hcb; linarith
  have habove : ∀ t ∈ Ioo b s, c < θ t := fun t ht => by
    by_contra h
    exact absurd (csInf_le hSb ⟨⟨ht.1.le, ht.2.le.trans hs2⟩, not_lt.1 h⟩) (not_le.2 ht.2)
  have hev : ∀ᶠ t in 𝓝[<] s, c < θ t := by
    filter_upwards [Ioo_mem_nhdsLT hbs'] with t ht using habove t ht
  have hsc' : θ s = c := le_antisymm hsc
    (ge_of_tendsto (hθ.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (hev.mono fun t h => h.le))
  obtain ⟨hgs, d, hd, hgd⟩ := hslope s hsc'
  refine absurd (deriv_nonpos_of_side hgd (Or.inr ?_)) (not_le.2 hd)
  filter_upwards [hev, (hnear s hsc').filter_mono nhdsWithin_le_nhds] with t ht htπ
  obtain ⟨r, hr, hgr⟩ := hgθ t
  rw [hgs, hgr]
  exact mul_nonneg hr.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) htπ.2.le)

/-- The coordinates of a differentiable curve in space have the coordinates of its velocity as
derivatives. -/
theorem hasDerivAt_coord {v : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (h : DifferentiableAt ℝ v s) (i : Fin 3) :
    HasDerivAt (fun u => v u i) (deriv v s i) s :=
  Knot.hasDerivAt_euclidean_iff.1 h.hasDerivAt i

/-- **An oriented closure of a tangle running downwards crosses the seam clockwise.** -/
theorem deriv_seam_neg {T : BalancedTangle n c}
    (hT : ∀ i, (T.arc i 0).2 = 1 ∧ (T.arc i 1).2 = 0) {m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (h : T.IsOrientedClosure L) {k : Fin m} {s : ℝ}
    (h1 : L k s 1 = 0) (h0 : 0 < L k s 0) : deriv (fun u => L k u 1) s < 0 := by
  obtain ⟨T', ⟨H, ⟨-, -, -, hfix⟩, harc, -⟩, hcar, hrun, -⟩ := h
  have hT' : ∀ i, (T'.arc i 0).2 = 1 ∧ (T'.arc i 1).2 = 0 := fun i => by
    have he : ∀ x ∈ endDiscs, x ∈ cylinder \ openCylinder := by
      rintro ⟨z, t⟩ ⟨hz, ht⟩
      refine ⟨⟨Metric.ball_subset_closedBall hz, ?_⟩, fun ho => ?_⟩
      · rcases ht with rfl | rfl <;> simp
      · rcases ht with rfl | rfl
        exacts [lt_irrefl _ ho.2.1, lt_irrefl _ ho.2.2]
    rw [harc i 0 (left_mem_Icc.2 zero_le_one), harc i 1 (right_mem_Icc.2 zero_le_one),
      hfix 1 (right_mem_Icc.2 zero_le_one) _ (he _ (T.arc_zero_mem i)),
      hfix 1 (right_mem_Icc.2 zero_le_one) _ (he _ (T.arc_one_mem i))]
    exact hT i
  have hball : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖(T'.arc i t).1‖ < 1 ∧ (T'.arc i t).2 ∈ Icc (0 : ℝ) 1 :=
    fun i t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact ⟨mem_ball_zero_iff.1 (T'.arc_zero_mem i).1, by simp [(hT' i).1]⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact ⟨mem_ball_zero_iff.1 (T'.arc_one_mem i).1, by simp [(hT' i).2]⟩
    have h := T'.arc_mem_openCylinder i t ⟨ht0, ht1⟩
    exact ⟨mem_ball_zero_iff.1 h.1, Ioo_subset_Icc_self h.2⟩
  obtain ⟨⟨z, u⟩, hx, hp⟩ : L k s ∈ closureMap '' T'.carrier :=
    hcar ▸ mem_iUnion.2 ⟨k, s, rfl⟩
  have hu : ∀ z u, ‖z‖ < 1 → u ∈ Icc (0 : ℝ) 1 → closureMap (z, u) = L k s → u = 0 ∨ u = 1 := by
    intro z u hz hu hp
    have hR := closureRadius_pos hz
    rw [← hp] at h1 h0
    simp only [closureMap, Matrix.cons_val_one, Matrix.cons_val_zero] at h1 h0
    have hs := (mul_eq_zero.1 h1).resolve_left hR.ne'
    have hc : 0 < cos (2 * Real.pi * u) := pos_of_mul_pos_right h0 hR.le
    obtain ⟨l, hl⟩ := (Real.cos_eq_one_iff _).1 (show cos (2 * Real.pi * u) = 1 by
      nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * u)])
    have hl' : (l : ℝ) = u := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
    have hl0 : 0 ≤ l := by exact_mod_cast hl'.symm ▸ hu.1
    have hl1 : l ≤ 1 := by exact_mod_cast hl'.symm ▸ hu.2
    rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl <;> simp [← hl']
  obtain ⟨i, t₀, ht₀, htp⟩ : ∃ i, ∃ t₀ : ℝ, (t₀ = 0 ∨ t₀ = 1) ∧
      closureMap (T'.arc i t₀) = L k s := by
    rcases hx with hx | hx
    · obtain ⟨i, t, ht, htx⟩ := mem_iUnion.1 hx
      refine ⟨i, t, ?_, by rw [htx, hp]⟩
      by_contra hne
      obtain ⟨h0', h1'⟩ := not_or.1 hne
      have hI := T'.arc_mem_openCylinder i t
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0'), lt_of_le_of_ne ht.2 h1'⟩
      rw [htx] at hI
      rcases hu z u (mem_ball_zero_iff.1 hI.1) (Ioo_subset_Icc_self hI.2) hp with rfl | rfl
      exacts [lt_irrefl _ hI.2.1, lt_irrefl _ hI.2.2]
    · obtain ⟨j, t, htx⟩ := mem_iUnion.1 hx
      have hI := T'.circle_mem_openCylinder j t
      rw [htx] at hI
      rcases hu z u (mem_ball_zero_iff.1 hI.1) (Ioo_subset_Icc_self hI.2) hp with rfl | rfl
      exacts [absurd hI.2.1 (lt_irrefl _), absurd hI.2.2 (lt_irrefl _)]
  set γ := closureMap ∘ T'.arc i with hγ
  have hγs : ContDiff ℝ ∞ γ := contDiff_closureMap.comp (T'.arc_contDiff i)
  -- the directions agree up to the ends of the arc
  have hray : ∃ k' s', L k' s' = γ t₀ ∧ SameRay ℝ (deriv (L k') s') (deriv γ t₀) := by
    set C := ⋃ k' : Fin m, Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (2 * Real.pi)) ∩
      {q | L k' q.2 = γ q.1 ∧ SameRay ℝ (deriv (L k') q.2) (deriv γ q.1)}) with hC
    have hC' : IsClosed C := by
      refine isClosed_iUnion_of_finite fun k' => (IsCompact.image
        ((isCompact_Icc.prod isCompact_Icc).inter_right ?_) continuous_fst).isClosed
      simp only [sameRay_iff_norm_smul_eq]
      have hd := ((L.contDiff k').continuous_deriv (by simp)).comp (continuous_snd (X := ℝ))
      have hd' := (hγs.continuous_deriv (by simp)).comp (continuous_fst (Y := ℝ))
      exact (isClosed_eq ((L.contDiff k').continuous.comp continuous_snd)
        (hγs.continuous.comp continuous_fst)).inter
        (isClosed_eq (hd.norm.smul hd') (hd'.norm.smul hd))
    have hsub : Ioo (0 : ℝ) 1 ⊆ C := fun t ht => by
      obtain ⟨k', s', hs'⟩ : ∃ k' s', L k' s' = γ t := by
        have hmem : γ t ∈ L.carrier := by
          rw [hcar]
          exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨i, t, Ioo_subset_Icc_self ht, rfl⟩))
        exact mem_iUnion.1 hmem |>.imp fun k' hk' => hk'
      obtain ⟨s'', hs'', he⟩ := (L.periodic k').exists_mem_Ico₀ Real.two_pi_pos s'
      have he' : L k' s'' = γ t := he.symm.trans hs'
      exact mem_iUnion.2 ⟨k', (t, s''), ⟨⟨Ioo_subset_Icc_self ht, Ico_subset_Icc_self hs''⟩,
        he', hrun i t ht k' s'' he'⟩, rfl⟩
    have ht₀C : t₀ ∈ C := closure_minimal hsub hC' (by
      rw [closure_Ioo zero_ne_one]; rcases ht₀ with rfl | rfl <;> simp)
    obtain ⟨k', ⟨t', s'⟩, ⟨-, he, hsr⟩, rfl⟩ := mem_iUnion.1 ht₀C
    exact ⟨k', s', he, hsr⟩
  obtain ⟨k', s', he, hsr⟩ := hray
  obtain ⟨rfl, l, hl⟩ := L.injective (show L k' s' = L k s from he.trans htp)
  have hd : deriv (L k') s = deriv (L k') s' := by
    rw [show s' = s + (l : ℤ) * (2 * Real.pi) by linarith, ← deriv_comp_add_const,
      show (fun v => L k' (v + (l : ℤ) * (2 * Real.pi))) = L k' from
        funext ((L.periodic k').int_mul l)]
  -- the velocity of the image of the arc at its end
  have hA : HasDerivAt (T'.arc i) (deriv (T'.arc i) t₀) t₀ :=
    ((T'.arc_contDiff i).differentiable (by simp) t₀).hasDerivAt
  have hh : HasDerivAt (fun v => (T'.arc i v).2) (deriv (T'.arc i) t₀).2 t₀ :=
    hA.hasFDerivAt.snd.hasDerivAt.congr_deriv (by simp)
  have hre : HasDerivAt (fun v => (T'.arc i v).1.re) (deriv (T'.arc i) t₀).1.re t₀ :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀
      (hA.hasFDerivAt.fst.hasDerivAt.congr_deriv (by simp) : HasDerivAt _ _ t₀))
  have hneg : (deriv (T'.arc i) t₀).2 < 0 := by
    rcases ht₀ with rfl | rfl
    · refine lt_of_le_of_ne (deriv_nonpos_of_side hh (Or.inl ?_)) (T'.arc_zero_transverse i)
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
      rw [(hT' i).1]
      exact (hball i v (Ioo_subset_Icc_self hv)).2.2
    · refine lt_of_le_of_ne (deriv_nonpos_of_side hh (Or.inr ?_)) (T'.arc_one_transverse i)
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
      rw [(hT' i).2]
      exact (hball i v (Ioo_subset_Icc_self hv)).2.1
  have hz : cos (2 * Real.pi * (T'.arc i t₀).2) = 1 ∧ sin (2 * Real.pi * (T'.arc i t₀).2) = 0 := by
    rcases ht₀ with rfl | rfl <;> simp [(hT' i).1, (hT' i).2]
  have hγd : deriv γ t₀ 1 < 0 := by
    have hc1 := hasDerivAt_coord (hγs.differentiable (by simp) t₀) 1
    have hc2 : HasDerivAt (fun v => γ v 1) ((deriv (T'.arc i) t₀).1.re / 2 *
        sin (2 * Real.pi * (T'.arc i t₀).2) + (3 / 2 + (T'.arc i t₀).1.re / 2) *
          (cos (2 * Real.pi * (T'.arc i t₀).2) * (2 * Real.pi * (deriv (T'.arc i) t₀).2))) t₀ :=
      ((hre.div_const 2).const_add (3 / 2)).mul (hh.const_mul (2 * Real.pi)).sin
    rw [hc1.unique hc2, hz.1, hz.2, mul_zero, zero_add, one_mul]
    have hI : t₀ ∈ Icc (0 : ℝ) 1 := by rcases ht₀ with rfl | rfl <;> simp
    exact mul_neg_of_pos_of_neg (closureRadius_pos (hball i t₀ hI).1)
      (mul_neg_of_pos_of_neg Real.two_pi_pos hneg)
  rw [(hasDerivAt_coord ((L.contDiff k').differentiable (by simp) s) 1).deriv, hd]
  obtain ⟨r, hr, hre'⟩ := hsr.exists_pos_left (L.deriv_ne_zero k' s')
    (fun h => by simp [h] at hγd)
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hre'
  simp only [PiLp.smul_apply, smul_eq_mul] at h2
  nlinarith

/-- If the path of a code meets only arcs whose darts it names arrive at their crossings, every
diagram with this code has a ray that it meets, and only counterclockwise. -/
theorem exists_ray_counterclockwise {A : AnnularPD} {o : A.toPD.Orientation} {l : ℕ}
    {P : PlaneDiagram l} (h : A.Presents o P) (hne : A.gamma ≠ [])
    (hside : ∀ σ ∈ A.gamma, ∃ d, σ = Sum.inl d ∧ o.out d = false) :
    ∃ α, (∃ i t, ∃ r > 0, P i t = AnnularPD.rayPoint α r) ∧
      ∀ i t, (∃ r > 0, P i t = AnnularPD.rayPoint α r) →
        planeDet (deriv (P i) t) (P i t) < 0 := by
  obtain ⟨-, comp, par, loop, -, -, α, hitComp, hitPar, -, hhit, hall, hne0, hmeet⟩ := h
  refine ⟨α, ⟨_, _, hhit ⟨0, List.length_pos_iff.2 hne⟩⟩, fun i t hit => ?_⟩
  obtain ⟨m, hi, l', hl'⟩ := hall i t hit
  subst hi
  have ht : t = hitPar m + (l' : ℤ) * (2 * Real.pi) := by linarith
  have hP : (fun v => P (hitComp m) (v + (l' : ℤ) * (2 * Real.pi))) = P (hitComp m) :=
    funext ((P.periodic (hitComp m)).int_mul l')
  rw [ht, ← deriv_comp_add_const, hP, congrFun hP (hitPar m)]
  obtain ⟨d, hd, hout⟩ := hside _ (A.gamma.get_mem m)
  have hm := hmeet m
  rw [hd] at hm
  by_contra hle
  have hpos := lt_of_le_of_ne (not_lt.1 hle) (hne0 m).symm
  have := hm.1
  rw [if_pos hpos, hout] at this
  exact Bool.false_ne_true this

/-- An annular curve has an angle. -/
theorem exists_isAngle {m : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : L.IsAnnular)
    (i : Fin m) : ∃ θ, IsAngle (fun t => L i t 0) (fun t => L i t 1) θ := by
  have hc := (L.contDiff i).continuous
  obtain ⟨G, hG, -⟩ := exists_family_angle (x := fun q : ℝ × ℝ => L i q.2 0)
    (y := fun q => L i q.2 1) (by fun_prop) (by fun_prop) (fun q => by linarith [(hL i q.2).1.1])
    (fun s t => by simp only [L.periodic i t, and_self])
  exact ⟨G 0, hG 0⟩

/-- **No code whose path meets only arcs running counterclockwise is a diagram of the oriented
closure of a tangle running downwards.** -/
theorem not_isOrientedClosureDiagram_of_downward {T : BalancedTangle n c}
    (hT : ∀ i, (T.arc i 0).2 = 1 ∧ (T.arc i 1).2 = 0) {A : AnnularPD}
    {o : A.toPD.Orientation} (hne : A.gamma ≠ [])
    (hside : ∀ σ ∈ A.gamma, ∃ d, σ = Sum.inl d ∧ o.out d = false) :
    ¬ T.IsOrientedClosureDiagram A o := by
  rintro ⟨m, L, hL, K, P, hiso, hP, hpres⟩
  obtain ⟨hLA, hKA⟩ : L.IsAnnular ∧ K.IsAnnular := by
    obtain ⟨σ, F, -, h0, h1, hA⟩ := hiso
    refine ⟨fun i t => ?_, h1 ▸ hA 1⟩
    have := hA 0 (σ.symm i) t
    simp only [h0, Link.reindex, Link.sublink] at this
    simpa using this
  obtain ⟨α, ⟨i, a, ha⟩, hneg⟩ := exists_ray_counterclockwise hpres hne hside
  obtain ⟨θ, hθ⟩ := exists_isAngle hKA i
  obtain ⟨σ, hσ⟩ := exists_increment_eq hiso
  obtain ⟨φ, hφ⟩ := exists_isAngle hLA (σ i)
  have heq := hσ i φ θ hφ hθ
  have hd : ∀ {m} (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (j : Fin m) (e : Fin 3),
      Differentiable ℝ fun t => J j t e := fun J j e t =>
    (hasDerivAt_coord ((J.contDiff j).differentiable (by simp) t) e).differentiableAt
  have hper : ∀ {m} (J : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) (j : Fin m) (t : ℝ),
      J j (t + 2 * Real.pi) 0 = J j t 0 ∧ J j (t + 2 * Real.pi) 1 = J j t 1 := fun J j t => by
    simp only [J.periodic j t, and_self]
  have hcoord : ∀ t, (∃ r > 0, K i t 0 = r * cos α ∧ K i t 1 = r * sin α) ↔
      ∃ r > 0, P i t = AnnularPD.rayPoint α r := fun t => by
    simp only [hP.1, AnnularPD.rayPoint, vertProj]
    refine exists_congr fun r => and_congr_right fun _ => ⟨fun ⟨e0, e1⟩ => by rw [e0, e1],
      fun e => ⟨?_, ?_⟩⟩
    · simpa using congrFun (congrArg WithLp.ofLp e) 0
    · simpa using congrFun (congrArg WithLp.ofLp e) 1
  have hpos : 0 < θ (2 * Real.pi) - θ 0 := advance_pos hθ (hd K i 0) (hd K i 1) (hper K i)
    ((hcoord a).2 ha) fun t ht => by
    obtain ⟨r, hr, h0, h1⟩ := ht
    have hneg' := hneg i t ((hcoord t).1 ⟨r, hr, h0, h1⟩)
    have hPi : deriv (P i) t = !₂[deriv (fun v => K i v 0) t, deriv (fun v => K i v 1) t] := by
      refine (Knot.hasDerivAt_euclidean_iff.2 fun e => ?_).deriv
      fin_cases e
      · simpa [hP.1, vertProj] using (hd K i 0 t).hasDerivAt
      · simpa [hP.1, vertProj] using (hd K i 1 t).hasDerivAt
    simp only [planeDet, hPi, hP.1, vertProj, Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1]
      at hneg'
    by_contra hle
    nlinarith
  rw [← heq] at hpos
  -- the closure meets the seam
  obtain ⟨j, hj⟩ : ∃ j : ℤ, φ (2 * Real.pi) - φ 0 = j * (2 * Real.pi) := by
    obtain ⟨r, hr, e0, e1⟩ := hφ.2 (2 * Real.pi)
    obtain ⟨r', hr', e0', e1'⟩ := hφ.2 0
    have hper0 := hper L (σ i) 0
    rw [zero_add] at hper0
    simp only [hper0.1, hper0.2] at e0 e1
    obtain rfl : r = r' := by
      refine (pow_left_inj₀ hr.le hr'.le two_ne_zero).1 ?_
      linear_combination (r * cos (φ (2 * Real.pi)) + r' * cos (φ 0)) * (e0.symm.trans e0') +
        (r * sin (φ (2 * Real.pi)) + r' * sin (φ 0)) * (e1.symm.trans e1') -
        r ^ 2 * Real.sin_sq_add_cos_sq (φ (2 * Real.pi)) + r' ^ 2 * Real.sin_sq_add_cos_sq (φ 0)
    exact Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq
      (mul_left_cancel₀ hr.ne' (e0.symm.trans e0')) (mul_left_cancel₀ hr.ne' (e1.symm.trans e1'))
  have hj1 : (1 : ℝ) ≤ j := by
    have : (0 : ℤ) < j := by exact_mod_cast pos_of_mul_pos_left (hj ▸ hpos) Real.two_pi_pos.le
    exact_mod_cast this
  set k := ⌈φ 0 / (2 * Real.pi)⌉ with hk
  have hk1 : φ 0 ≤ k * (2 * Real.pi) := (div_le_iff₀ Real.two_pi_pos).1 (Int.le_ceil _)
  have hk2 : (k : ℝ) * (2 * Real.pi) ≤ φ (2 * Real.pi) := by
    have := Int.ceil_lt_add_one (φ 0 / (2 * Real.pi))
    rw [← hk, ← sub_lt_iff_lt_add, lt_div_iff₀ Real.two_pi_pos] at this
    nlinarith [Real.two_pi_pos]
  obtain ⟨b, -, hb⟩ := intermediate_value_Icc Real.two_pi_pos.le hφ.1.continuousOn ⟨hk1, hk2⟩
  have hφ' : IsAngle (fun t => L (σ i) t 0) (fun t => -L (σ i) t 1) fun t => -φ t :=
    ⟨hφ.1.neg, fun t => by
      obtain ⟨r, hr, e0, e1⟩ := hφ.2 t
      exact ⟨r, hr, by simpa using e0, by simpa using e1⟩⟩
  have := advance_pos hφ' (hd L (σ i) 0) (hd L (σ i) 1).neg
    (fun t => by simp only [hper L (σ i) t, and_self]) (α := 0) (a := b) (by
      obtain ⟨r, hr, e0, e1⟩ := hφ.2 b
      rw [hb, Real.cos_int_mul_two_pi] at e0
      rw [hb, show sin ((k : ℝ) * (2 * Real.pi)) = 0 by
        simpa using Real.sin_add_int_mul_two_pi 0 k] at e1
      exact ⟨r, hr, by simpa using e0, by simpa using e1⟩)
    fun t ht => by
      obtain ⟨r, hr, e0, e1⟩ := ht
      simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero, neg_eq_zero] at e0 e1
      rw [deriv.fun_neg, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, sub_zero, neg_pos]
      exact deriv_seam_neg hT hL e1 (e0 ▸ hr)
  linarith

end TangleClosure

end FurtherTheory

end
