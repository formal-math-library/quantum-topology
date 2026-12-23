import Canon.Lemmas.FurtherNotions.CouponTurn.Extension
import Canon.RibbonGraph.InManifold
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Changes of parameters of the unit square

A smooth map of the plane that maps the unit square onto itself and keeps its four sides and its
orientation changes the parameters of a coupon of a ribbon diagram.  A map with such an inverse on
the square is one too, and one of the two coordinates may be replaced as long as the Jacobian
determinant stays positive.

## Main definitions

* `FurtherNotions.CouponTurn.jac`: the Jacobian determinant of two functions of the plane.
* `FurtherNotions.CouponTurn.IsSquareMap`: a change of parameters of the unit square.

## Main results

* `FurtherNotions.CouponTurn.IsSquareMap.exists_inverse`: the inverse change of parameters.
* `FurtherNotions.CouponTurn.IsSquareMap.of_snd`, `FurtherNotions.CouponTurn.IsSquareMap.of_fst`: one
  coordinate is replaced.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.CouponTurn

/-! ### Two functions of the plane -/

/-- The Jacobian determinant of two functions of the plane. -/
def jac (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ a q (1, 0) * fderiv ℝ b q (0, 1) - fderiv ℝ a q (0, 1) * fderiv ℝ b q (1, 0)

variable {a b a' b' f : ℝ × ℝ → ℝ} {ρ g : ℝ × ℝ → ℝ × ℝ} {q : ℝ × ℝ}

/-- A linear map of the plane in coordinates. -/
theorem apply_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : ℝ × ℝ →L[ℝ] F)
    (v : ℝ × ℝ) : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

/-- The derivative of a map along a horizontal line. -/
theorem hasDerivAt_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ × ℝ → F}
    (hk : DifferentiableAt ℝ k q) : HasDerivAt (fun s => k (s, q.2)) (fderiv ℝ k q (1, 0)) q.1 :=
  HasFDerivAt.comp_hasDerivAt (l := k) q.1 (show HasFDerivAt k _ (q.1, q.2) from hk.hasFDerivAt)
    ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))

/-- The derivative of a map along a vertical line. -/
theorem hasDerivAt_snd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℝ × ℝ → F}
    (hk : DifferentiableAt ℝ k q) : HasDerivAt (fun s => k (q.1, s)) (fderiv ℝ k q (0, 1)) q.2 :=
  HasFDerivAt.comp_hasDerivAt (l := k) q.2 (show HasFDerivAt k _ (q.1, q.2) from hk.hasFDerivAt)
    ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))

/-- The Jacobian determinant changes sign when the functions are exchanged. -/
theorem jac_swap (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : jac b a q = -jac a b q := by
  simp only [jac]
  ring

/-- Two smooth functions have a continuous Jacobian determinant. -/
theorem continuous_jac (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) : Continuous (jac a b) := by
  have h : ∀ {c : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ c → ∀ v, Continuous fun q => fderiv ℝ c q v :=
    fun hc v => (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  exact ((h ha _).mul (h hb _)).sub ((h ha _).mul (h hb _))

/-- The Jacobian determinant with a combination of two functions. -/
theorem jac_combination (hb : DifferentiableAt ℝ b q) (hb' : DifferentiableAt ℝ b' q) (s t : ℝ) :
    jac a (fun p => s * b p + t * b' p) q = s * jac a b q + t * jac a b' q := by
  have e : fderiv ℝ (fun p => s * b p + t * b' p) q = s • fderiv ℝ b q + t • fderiv ℝ b' q :=
    ((hb.hasFDerivAt.const_mul s).add (hb'.hasFDerivAt.const_mul t)).fderiv
  simp only [jac, e, add_apply, smul_apply, smul_eq_mul]
  ring

/-- The Jacobian determinant is the value of the second differential on the vector that the first
one takes to zero. -/
theorem fderiv_apply_eq_jac (a b : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    fderiv ℝ b q (-fderiv ℝ a q (0, 1), fderiv ℝ a q (1, 0)) = jac a b q := by
  rw [apply_eq]
  simp only [jac, smul_eq_mul]
  ring

/-- The Jacobian determinant of two functions in new parameters. -/
theorem jac_comp (ha : DifferentiableAt ℝ a (ρ q)) (hb : DifferentiableAt ℝ b (ρ q))
    (hρ : DifferentiableAt ℝ ρ q) : jac (fun p => a (ρ p)) (fun p => b (ρ p)) q =
      jac a b (ρ q) * jac (fun p => (ρ p).1) (fun p => (ρ p).2) q := by
  have e : ∀ {c : ℝ × ℝ → ℝ}, DifferentiableAt ℝ c (ρ q) → ∀ v, fderiv ℝ (fun p => c (ρ p)) q v =
      (fderiv ℝ ρ q v).1 * fderiv ℝ c (ρ q) (1, 0) + (fderiv ℝ ρ q v).2 * fderiv ℝ c (ρ q) (0, 1) :=
    fun {c} hc v => by
      rw [fderiv_fun_comp q hc hρ, ContinuousLinearMap.comp_apply, apply_eq]
      rfl
  simp only [jac, e ha, e hb, hρ.hasFDerivAt.fst.fderiv, hρ.hasFDerivAt.snd.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  ring

/-- The Jacobian determinant of two functions when the two coordinates are exchanged. -/
theorem jac_comp_swap (ha : DifferentiableAt ℝ a q.swap) (hb : DifferentiableAt ℝ b q.swap) :
    jac (fun p => a p.swap) (fun p => b p.swap) q = jac b a q.swap := by
  have hs : DifferentiableAt ℝ (Prod.swap : ℝ × ℝ → ℝ × ℝ) q :=
    differentiableAt_snd.prodMk differentiableAt_fst
  have e : jac (fun p : ℝ × ℝ => p.swap.1) (fun p => p.swap.2) q = -1 := by
    simp [jac, fderiv_fst, fderiv_snd]
  rw [jac_comp ha hb hs, e, jac_swap b]
  ring

/-- The differential of a pair of functions is injective exactly where their Jacobian determinant is
not zero. -/
theorem injective_fderiv_pair_iff (ha : DifferentiableAt ℝ a q) (hb : DifferentiableAt ℝ b q) :
    Injective (fderiv ℝ (fun p => (a p, b p)) q) ↔ jac a b q ≠ 0 := by
  rw [ha.fderiv_prodMk hb, injective_iff_map_eq_zero]
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero]
  refine ⟨fun h h0 => ?_, fun hj v hv => ?_⟩
  · have h1 := h (-fderiv ℝ a q (0, 1), fderiv ℝ a q (1, 0))
      ⟨(fderiv_apply_eq_jac a a q).trans (by simp only [jac]; ring),
        (fderiv_apply_eq_jac a b q).trans h0⟩
    have h2 := h (-fderiv ℝ b q (0, 1), fderiv ℝ b q (1, 0))
      ⟨(fderiv_apply_eq_jac b a q).trans (by rw [jac_swap, h0, neg_zero]),
        (fderiv_apply_eq_jac b b q).trans (by simp only [jac]; ring)⟩
    rw [Prod.mk_eq_zero] at h1 h2
    exact one_ne_zero (congrArg Prod.fst (h (1, 0) ⟨h1.2, h2.2⟩))
  · rw [apply_eq (fderiv ℝ a q), apply_eq (fderiv ℝ b q), smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul] at hv
    refine Prod.ext ((mul_eq_zero.1 ?_).resolve_right hj) ((mul_eq_zero.1 ?_).resolve_right hj)
    · simp only [jac]
      linear_combination fderiv ℝ b q (0, 1) * hv.1 - fderiv ℝ a q (0, 1) * hv.2
    · simp only [jac]
      linear_combination fderiv ℝ a q (1, 0) * hv.2 - fderiv ℝ b q (1, 0) * hv.1

/-- Two maps that agree on the unit square have one differential at its points. -/
theorem fderiv_eq_of_eqOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℝ × ℝ → F}
    (hk : DifferentiableAt ℝ k q) (hl : DifferentiableAt ℝ l q) (h : EqOn k l unitSquare)
    (hq : q ∈ unitSquare) : fderiv ℝ k q = fderiv ℝ l q := by
  have hU : UniqueDiffWithinAt ℝ unitSquare q :=
    (UniqueDiffOn.prod uniqueDiffOn_Icc_zero_one uniqueDiffOn_Icc_zero_one) _ hq
  rw [← hk.fderivWithin hU, ← hl.fderivWithin hU]
  exact fderivWithin_congr h (h hq)

/-- The Jacobian determinant of functions that are changed outside the unit square only. -/
theorem jac_congr (ha : DifferentiableAt ℝ a q) (ha' : DifferentiableAt ℝ a' q)
    (hb : DifferentiableAt ℝ b q) (hb' : DifferentiableAt ℝ b' q) (h : EqOn a a' unitSquare)
    (h' : EqOn b b' unitSquare) (hq : q ∈ unitSquare) : jac a b q = jac a' b' q := by
  simp only [jac]
  rw [fderiv_eq_of_eqOn ha ha' h hq, fderiv_eq_of_eqOn hb hb' h' hq]

/-- The Jacobian determinants of a smooth map and of a smooth inverse on the unit square. -/
theorem jac_mul_jac (hg : ContDiff ℝ ∞ g) (hρ : ContDiff ℝ ∞ ρ) (h : ∀ q ∈ unitSquare, g (ρ q) = q)
    (hq : q ∈ unitSquare) : jac (fun p => (g p).1) (fun p => (g p).2) (ρ q) *
      jac (fun p => (ρ p).1) (fun p => (ρ p).2) q = 1 := by
  have hgd := hg.differentiable (by simp) (ρ q)
  have hρd := hρ.differentiable (by simp) q
  have hd := hgd.comp q hρd
  rw [← jac_comp hgd.fst hgd.snd hρd]
  refine (jac_congr hd.fst differentiableAt_fst hd.snd differentiableAt_snd
    (fun p hp => congrArg Prod.fst (h p hp)) (fun p hp => congrArg Prod.snd (h p hp)) hq).trans ?_
  simp [jac, fderiv_fst, fderiv_snd]

/-! ### Changes of parameters -/

/-- A change of parameters of the unit square: a smooth map of the plane that maps the square onto
itself, each side to the same side, and keeps the orientation. -/
structure IsSquareMap (ρ : ℝ × ℝ → ℝ × ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ρ
  bijOn : BijOn ρ unitSquare unitSquare
  jac_pos : ∀ q ∈ unitSquare, 0 < jac (fun p => (ρ p).1) (fun p => (ρ p).2) q
  fst_iff : ∀ q ∈ unitSquare, ((ρ q).1 = 0 ↔ q.1 = 0) ∧ ((ρ q).1 = 1 ↔ q.1 = 1)
  snd_iff : ∀ q ∈ unitSquare, ((ρ q).2 = 0 ↔ q.2 = 0) ∧ ((ρ q).2 = 1 ↔ q.2 = 1)

/-- The identity is a change of parameters. -/
theorem isSquareMap_id : IsSquareMap id :=
  ⟨contDiff_id, bijOn_id _, fun q _ => by simp [jac, fderiv_fst, fderiv_snd],
    fun _ _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

/-- A function that keeps the unit interval and fixes one of its ends does not fall there. -/
theorem deriv_nonneg_of_mapsTo {c : ℝ → ℝ} {d e : ℝ} (he : e = 0 ∨ e = 1) (hd : HasDerivAt c d e)
    (hce : c e = e) (hc : MapsTo c (Icc 0 1) (Icc 0 1)) : 0 ≤ d := by
  have he' : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  have : (𝓝[Icc (0 : ℝ) 1 \ {e}] e).NeBot := accPt_principal_iff_nhdsWithin.1
    (uniqueDiffWithinAt_iff_accPt.1 (uniqueDiffOn_Icc_zero_one e he'))
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.1 (hd.hasDerivWithinAt (s := Icc 0 1)))
    (eventually_mem_nhdsWithin.mono fun s hs => ?_)
  rw [slope_def_field, hce]
  have h1 := hc hs.1
  rcases he with rfl | rfl
  · exact div_nonneg (sub_nonneg.2 h1.1) (sub_nonneg.2 hs.1.1)
  · exact div_nonneg_of_nonpos (sub_nonpos.2 h1.2) (sub_nonpos.2 hs.1.2)

/-- The derivatives at a base of a function that is constant along the base. -/
theorem fderiv_of_base (hb : DifferentiableAt ℝ b q) (hq : q ∈ unitSquare) (hq' : q.2 = 0 ∨ q.2 = 1)
    (hm : MapsTo b unitSquare (Icc 0 1)) (h : ∀ p ∈ unitSquare, p.2 = q.2 → b p = q.2) :
    fderiv ℝ b q (1, 0) = 0 ∧ 0 ≤ fderiv ℝ b q (0, 1) :=
  ⟨(uniqueDiffOn_Icc_zero_one q.1 hq.1).eq_deriv _ (hasDerivAt_fst hb).hasDerivWithinAt
    ((hasDerivWithinAt_const q.1 _ q.2).congr (fun s hs => h (s, q.2) ⟨hs, hq.2⟩ rfl) (h q hq rfl)),
    deriv_nonneg_of_mapsTo hq' (hasDerivAt_snd hb) (h q hq rfl)
      fun s hs => hm (x := (q.1, s)) ⟨hq.1, hs⟩⟩

namespace IsSquareMap

/-- On the two bases a change of parameters runs from left to right, and it keeps the direction
across them. -/
theorem base (H : IsSquareMap ρ) (hq : q ∈ unitSquare) (hq' : q.2 = 0 ∨ q.2 = 1) :
    (fderiv ℝ ρ q (1, 0)).2 = 0 ∧ 0 < (fderiv ℝ ρ q (1, 0)).1 ∧ 0 < (fderiv ℝ ρ q (0, 1)).2 := by
  have hd := H.smooth.differentiable (by simp) q
  have h1 := H.jac_pos q hq
  have h2 := fderiv_of_base hd.snd hq hq' (fun p hp => (H.bijOn.mapsTo hp).2) fun p hp e =>
    hq'.elim (fun e' => ((H.snd_iff p hp).1.2 (e.trans e')).trans e'.symm)
      fun e' => ((H.snd_iff p hp).2.2 (e.trans e')).trans e'.symm
  rw [jac, h2.1, mul_zero, sub_zero] at h1
  have h3 := h2.2.lt_of_ne fun e => by simp [← e] at h1
  have h4 := pos_of_mul_pos_left h1 h2.2
  rw [hd.hasFDerivAt.fst.fderiv] at h4
  rw [hd.hasFDerivAt.snd.fderiv] at h2 h3
  exact ⟨h2.1, h4, h3⟩

/-- The derivative of a function in the new parameters, across the bases. -/
theorem jac_eq (H : IsSquareMap ρ) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ unitSquare, g (ρ q) = q)
    (hf : ContDiff ℝ ∞ f) (hq : q ∈ unitSquare) : jac (fun p => (ρ p).1) f q =
      fderiv ℝ (fun p => f (g p)) (ρ q) (0, 1) * jac (fun p => (ρ p).1) (fun p => (ρ p).2) q := by
  have hρ := H.smooth.differentiable (by simp) q
  have hfg : DifferentiableAt ℝ (fun p => f (g p)) (ρ q) :=
    (hf.comp hg).differentiable (by simp) (ρ q)
  have e : jac Prod.fst (fun p => f (g p)) (ρ q) = fderiv ℝ (fun p => f (g p)) (ρ q) (0, 1) := by
    simp [jac, fderiv_fst]
  rw [← e, ← jac_comp differentiableAt_fst hfg hρ]
  exact jac_congr hρ.fst hρ.fst (hf.differentiable (by simp) q) (hfg.comp q hρ) (fun _ _ => rfl)
    (fun p hp => congrArg f (h p hp).symm) hq

/-- An inverse on the square of a change of parameters is one too. -/
theorem of_inverse (H : IsSquareMap ρ) (hg : ContDiff ℝ ∞ g) (h : ∀ q ∈ unitSquare, g (ρ q) = q) :
    IsSquareMap g := by
  have hp : ∀ p ∈ unitSquare, ∃ q ∈ unitSquare, ρ q = p ∧ g p = q := fun p hp => by
    obtain ⟨q, hq, rfl⟩ := H.bijOn.surjOn hp
    exact ⟨q, hq, rfl, h q hq⟩
  refine ⟨hg, ⟨fun p hp' => ?_, fun p hp' p' hp'' e => ?_, fun q hq => ?_⟩, fun p hp' => ?_,
    fun p hp' => ?_, fun p hp' => ?_⟩
  · obtain ⟨q, hq, -, e⟩ := hp p hp'
    exact e ▸ hq
  · obtain ⟨q, -, rfl, e1⟩ := hp p hp'
    obtain ⟨q', -, rfl, e2⟩ := hp p' hp''
    rw [← e1, e, e2]
  · exact ⟨ρ q, H.bijOn.mapsTo hq, h q hq⟩
  · obtain ⟨q, hq, rfl, -⟩ := hp p hp'
    exact pos_of_mul_pos_left ((jac_mul_jac hg H.smooth h hq).symm ▸ one_pos) (H.jac_pos q hq).le
  · obtain ⟨q, hq, rfl, e⟩ := hp p hp'
    rw [e]
    exact ⟨(H.fst_iff q hq).1.symm, (H.fst_iff q hq).2.symm⟩
  · obtain ⟨q, hq, rfl, e⟩ := hp p hp'
    rw [e]
    exact ⟨(H.snd_iff q hq).1.symm, (H.snd_iff q hq).2.symm⟩

/-- The inverse change of parameters. -/
theorem exists_inverse (H : IsSquareMap ρ) :
    ∃ g, IsSquareMap g ∧ ∀ q ∈ unitSquare, g (ρ q) = q ∧ ρ (g q) = q := by
  obtain ⟨g, hg, h⟩ := exists_leftInverse H.smooth (isCompact_Icc.prod isCompact_Icc) H.bijOn.injOn
    fun q hq => (injective_fderiv_pair_iff (H.smooth.differentiable (by simp) q).fst
      (H.smooth.differentiable (by simp) q).snd).2 (H.jac_pos q hq).ne'
  refine ⟨g, H.of_inverse hg h, fun q hq => ⟨h q hq, ?_⟩⟩
  obtain ⟨p, hp, rfl⟩ := H.bijOn.surjOn hq
  rw [h p hp]

/-- **The second coordinate of a change of parameters is replaced.** -/
theorem of_snd (H : IsSquareMap fun q => (a q, b q)) (hb' : ContDiff ℝ ∞ b')
    (hj : ∀ q ∈ unitSquare, 0 < jac a b' q) (h0 : ∀ q ∈ unitSquare, q.2 = 0 → b' q = 0)
    (h1 : ∀ q ∈ unitSquare, q.2 = 1 → b' q = 1) : IsSquareMap fun q => (a q, b' q) := by
  obtain ⟨g, G, hg⟩ := H.exists_inverse
  have hbg := hb'.comp G.smooth
  -- the new coordinate along a line
  have hmono : ∀ y ∈ Icc (0 : ℝ) 1, StrictMonoOn (fun s => b' (g (y, s))) (Icc 0 1) := fun y hy =>
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (hbg.comp (contDiff_prodMk_right y)).continuous.continuousOn fun s hs => by
        obtain ⟨q, hq, e⟩ := H.bijOn.surjOn (show (y, s) ∈ unitSquare from ⟨hy, interior_subset hs⟩)
        have h2 := H.jac_eq G.smooth (fun q hq => (hg q hq).1) hb' hq
        rw [show (a q, b q) = (y, s) from e] at h2
        exact (pos_of_mul_pos_left (h2 ▸ hj q hq) (H.jac_pos q hq).le).trans_eq
          (hasDerivAt_snd (hbg.differentiable (by simp) (y, s))).deriv.symm
  have hends : ∀ y ∈ Icc (0 : ℝ) 1, b' (g (y, 0)) = 0 ∧ b' (g (y, 1)) = 1 := fun y hy => by
    have e0 : ((y, 0) : ℝ × ℝ) ∈ unitSquare := ⟨hy, by simp⟩
    have e1 : ((y, 1) : ℝ × ℝ) ∈ unitSquare := ⟨hy, by simp⟩
    exact ⟨h0 _ (G.bijOn.mapsTo e0) ((G.snd_iff _ e0).1.2 rfl),
      h1 _ (G.bijOn.mapsTo e1) ((G.snd_iff _ e1).2.2 rfl)⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hat : ∀ q ∈ unitSquare, b' (g (a q, b q)) = b' q := fun q hq => congrArg b' (hg q hq).1
  refine ⟨H.smooth.fst.prodMk hb', ⟨fun q hq => ?_, fun q hq q' hq' hqq => ?_, fun x hx => ?_⟩, hj,
    H.fst_iff, fun q hq => ?_⟩
  · obtain ⟨hq1, hq2⟩ := H.bijOn.mapsTo hq
    refine ⟨hq1, ?_⟩
    show b' q ∈ Icc (0 : ℝ) 1
    rw [← hat q hq]
    nth_rw 1 [← (hends _ hq1).1, ← (hends _ hq1).2]
    exact ⟨(hmono _ hq1).monotoneOn h01 hq2 hq2.1, (hmono _ hq1).monotoneOn hq2 h11 hq2.2⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj hqq
    refine H.bijOn.injOn hq hq' (Prod.ext e1 ((hmono _ (H.bijOn.mapsTo hq).1).injOn
      (H.bijOn.mapsTo hq).2 (H.bijOn.mapsTo hq').2 ?_))
    show b' (g (a q, b q)) = b' (g (a q, b q'))
    rw [hat q hq, e1, hat q' hq', e2]
  · obtain ⟨s, hs, hsx⟩ := intermediate_value_Icc zero_le_one (f := fun s => b' (g (x.1, s)))
      (hbg.comp (contDiff_prodMk_right x.1)).continuous.continuousOn (show x.2 ∈ _ by
        simp only [(hends _ hx.1).1, (hends _ hx.1).2]
        exact hx.2)
    have hxs : (x.1, s) ∈ unitSquare := ⟨hx.1, hs⟩
    exact ⟨_, G.bijOn.mapsTo hxs, Prod.ext (Prod.mk.inj (hg _ hxs).2).1 hsx⟩
  · obtain ⟨hq1, hq2⟩ := H.bijOn.mapsTo hq
    have hi := (hmono _ hq1).injOn
    refine ⟨⟨fun e => (H.snd_iff q hq).1.1 (hi hq2 h01 ?_), h0 q hq⟩,
      ⟨fun e => (H.snd_iff q hq).2.1 (hi hq2 h11 ?_), h1 q hq⟩⟩
    · exact ((hat q hq).trans e).trans (hends _ hq1).1.symm
    · exact ((hat q hq).trans e).trans (hends _ hq1).2.symm

/-- A change of parameters with the two coordinates exchanged. -/
theorem swap (H : IsSquareMap ρ) : IsSquareMap fun q => (ρ q.swap).swap := by
  have hs : BijOn Prod.swap unitSquare unitSquare :=
    ⟨fun q hq => ⟨hq.2, hq.1⟩, Prod.swap_injective.injOn, fun q hq => ⟨q.swap, ⟨hq.2, hq.1⟩, rfl⟩⟩
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  refine ⟨hsw.comp (H.smooth.comp hsw), hs.comp (H.bijOn.comp hs), fun q hq => ?_,
    fun q hq => H.snd_iff _ (hs.mapsTo hq), fun q hq => H.fst_iff _ (hs.mapsTo hq)⟩
  have hd := H.smooth.differentiable (by simp) q.swap
  exact (jac_comp_swap hd.snd hd.fst).symm ▸ H.jac_pos _ (hs.mapsTo hq)

/-- **The first coordinate of a change of parameters is replaced.** -/
theorem of_fst (H : IsSquareMap fun q => (a q, b q)) (ha' : ContDiff ℝ ∞ a')
    (hj : ∀ q ∈ unitSquare, 0 < jac a' b q) (h0 : ∀ q ∈ unitSquare, q.1 = 0 → a' q = 0)
    (h1 : ∀ q ∈ unitSquare, q.1 = 1 → a' q = 1) : IsSquareMap fun q => (a' q, b q) := by
  have hsw : ContDiff ℝ ∞ (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  exact (H.swap.of_snd (b' := fun q => a' q.swap) (ha'.comp hsw) (fun q hq => (jac_comp_swap
    (H.smooth.snd.differentiable (by simp) _) (ha'.differentiable (by simp) _)).symm ▸
      hj q.swap ⟨hq.2, hq.1⟩) (fun q hq => h0 q.swap ⟨hq.2, hq.1⟩)
    fun q hq => h1 q.swap ⟨hq.2, hq.1⟩).swap

end IsSquareMap

end FurtherNotions.CouponTurn

end
