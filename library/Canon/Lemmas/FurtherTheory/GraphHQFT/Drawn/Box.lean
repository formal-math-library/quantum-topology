/-
The boxes of drawn coupons and arcs, as boxes of the sphere.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Drawn.Arc
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.LoopPresentation

/-!
# Drawn boxes in the sphere

In cylinder coordinates about the axis a drawn coupon or arc moves its box to a bent box whose
angle decreases upwards, so it keeps the orientation of space.

## Main results

* `ShortProofs.SurgeryHQFT.isBoxEmbedding_drawnArc`: drawn arcs are boxes of the sphere.
* `ShortProofs.SurgeryHQFT.isBoxEmbedding_page`, `isBoxEmbedding_drawnCoupon`: so are flat boxes on
  a page, and drawn coupons.
* `ShortProofs.SurgeryHQFT.drawnCoupon_ne`: coupons side by side are apart.
* `ShortProofs.SurgeryHQFT.drawnArc_start_eq`, `drawnArc_end_eq`: arcs continue the coupons at their
  ends.
-/

open Set Manifold RibbonGraphB DefectTQFT Braid Braid.ClosedBraid
open FieldTheoryResults.SurgeryHQFT
open scoped Manifold ContDiff Topology

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- Cylinder coordinates of a box with the radius `R`, the angle `Θ` and the height `Z + z / 8`,
where `R`, `Θ` and `Z` depend on its first two coordinates. -/
def bentCoord (R Z Θ : ℝ → ℝ → ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (R q.1 q.2.1 * Real.cos (Θ q.1 q.2.1), R q.1 q.2.1 * Real.sin (Θ q.1 q.2.1),
    Z q.1 q.2.1 + q.2.2 / 8)

/-- The derivatives of a function of two variables. -/
theorem fderiv_uncurry {f : ℝ → ℝ → ℝ} {s t : ℝ}
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (s, t)) :
    fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (s, t) (1, 0) = deriv (f · t) s ∧
      fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (s, t) (0, 1) = deriv (f s) t :=
  ⟨(hf.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))).deriv.symm,
    (hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv.symm⟩

/-- The orientation of a bent box. -/
theorem det3_bentCoord {R Z Θ : ℝ → ℝ → ℝ} {q : ℝ × ℝ × ℝ}
    (hR : DifferentiableAt ℝ (fun p : ℝ × ℝ => R p.1 p.2) (q.1, q.2.1))
    (hZ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Z p.1 p.2) (q.1, q.2.1))
    (hΘ : DifferentiableAt ℝ (fun p : ℝ × ℝ => Θ p.1 p.2) (q.1, q.2.1)) :
    det3 (fderiv ℝ (bentCoord R Z Θ) q (1, 0, 0)) (fderiv ℝ (bentCoord R Z Θ) q (0, 1, 0))
      (fderiv ℝ (bentCoord R Z Θ) q (0, 0, 1)) =
        R q.1 q.2.1 * (deriv (R · q.2.1) q.1 * deriv (Θ q.1) q.2.1 -
          deriv (R q.1) q.2.1 * deriv (Θ · q.2.1) q.1) / 8 := by
  obtain ⟨⟨r₁, r₂⟩, θ₁, θ₂⟩ := And.intro (fderiv_uncurry hR) (fderiv_uncurry hΘ)
  let T : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have key {f : ℝ → ℝ → ℝ} (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (q.1, q.2.1)) :
      HasFDerivAt (fun q : ℝ × ℝ × ℝ => f q.1 q.2.1)
        ((fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (q.1, q.2.1)).comp T) q :=
    hf.hasFDerivAt.comp (f := T) q T.hasFDerivAt
  have hh : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2 / 8) ((8 : ℝ)⁻¹ •
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) q := by
    simpa [div_eq_inv_mul] using (hasFDerivAt_snd (𝕜 := ℝ) (p := q)).snd.const_mul (8 : ℝ)⁻¹
  have hf : fderiv ℝ (bentCoord R Z Θ) q = _ :=
    (((key hR).mul (key hΘ).cos).prodMk
      (((key hR).mul (key hΘ).sin).prodMk ((key hZ).add hh))).fderiv
  rw [hf, ← r₁, ← r₂, ← θ₁, ← θ₂]
  have h0 (f : ℝ × ℝ →L[ℝ] ℝ) : f (0, 0) = 0 := map_zero f
  simp only [T, ContinuousLinearMap.prod_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
    Function.comp_apply, smul_eq_mul, det3, h0]
  linear_combination (R q.1 q.2.1 * (fderiv ℝ (fun p : ℝ × ℝ => R p.1 p.2) (q.1, q.2.1) (1, 0) *
    fderiv ℝ (fun p : ℝ × ℝ => Θ p.1 p.2) (q.1, q.2.1) (0, 1) -
      fderiv ℝ (fun p : ℝ × ℝ => R p.1 p.2) (q.1, q.2.1) (0, 1) *
        fderiv ℝ (fun p : ℝ × ℝ => Θ p.1 p.2) (q.1, q.2.1) (1, 0)) / 8) *
          Real.cos_sq_add_sin_sq (Θ q.1 q.2.1)

/-- A map of a box into space that is a bent box on an open set about the box, one to one there and
of positive orientation, is a box of the sphere. -/
theorem isBoxEmbedding_bent {e : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {R Z Θ : ℝ → ℝ → ℝ}
    (he : ∀ q, e q = cyl (R q.1 q.2.1, Z q.1 q.2.1 + q.2.2 / 8) (Θ q.1 q.2.1))
    (hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => R p.1 p.2) (hZ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Z p.1 p.2)
    (hΘ : ContDiff ℝ ∞ fun p : ℝ × ℝ => Θ p.1 p.2) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hbox : box ⊆ U) (hinj : InjOn e U) (hρ : ∀ q ∈ U, 0 < R q.1 q.2.1)
    (hdet : ∀ q ∈ U, 0 < deriv (R · q.2.1) q.1 * deriv (Θ q.1) q.2.1 -
      deriv (R q.1) q.2.1 * deriv (Θ · q.2.1) q.1) :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (e q) := by
  have hT : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => (q.1, q.2.1) := by fun_prop
  have hcd : ContDiff ℝ ∞ (bentCoord R Z Θ) :=
    ((hR.comp hT).mul (Real.contDiff_cos.comp (hΘ.comp hT))).prodMk
      (((hR.comp hT).mul (Real.contDiff_sin.comp (hΘ.comp hT))).prodMk
        ((hZ.comp hT).add (by fun_prop)))
  have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (bentCoord R Z Θ) q :=
    fun q => (hcd.differentiable (by simp) q).mdifferentiableAt
  have hfun : (fun q => spaceSphere (e q)) =
      fun q => spaceSphere (toSpace (bentCoord R Z Θ q)) :=
    funext fun q => congrArg spaceSphere (he q)
  refine ⟨U, hU, hbox, ?_, spaceSphere_injective.comp_injOn hinj,
    fun p _ => (BoundarylessManifold.isInteriorPoint :
      (𝓡∂ 3).IsInteriorPoint (M := SphereCobordism.Sphere) _), fun p hp => ?_⟩
  · rw [hfun]
    exact (contMDiff_spaceSphere.comp (toSpace.contDiff.comp hcd).contMDiff).contMDiffOn
  · rw [hfun]
    have h₀ := (div_pos (mul_pos (hρ p hp) (hdet p hp)) (by norm_num)).trans_eq
      (det3_bentCoord (hR.differentiable (by simp) _) (hZ.differentiable (by simp) _)
        (hΘ.differentiable (by simp) _)).symm
    have h := (preserves_spaceSphere _).comp ((preservesAt_toSpace _).comp
      (preservesAt_space_of_det3_pos h₀)
      toSpace.differentiableAt.mdifferentiableAt (hd p))
      (contMDiff_spaceSphere.mdifferentiableAt (by simp))
      (toSpace.differentiableAt.mdifferentiableAt.comp _ (hd p))
    change Manifold.Orientation.PreservesAt _
      (SphereCobordism.ofOrientation SphereCobordism.orientation).toOrientation _ p
    rw [SphereCobordism.toOrientation_ofOrientation]
    exact h

variable {n : ℕ}

/-- **A drawn arc is a box of the sphere** if its strand is back at the first slot only at its
end. -/
theorem isBoxEmbedding_drawnArc (w : List (Fin (n - 1) × Bool)) (k : Fin n) {r : ℕ} (hr : 0 < r)
    (hb : ∀ i, 0 < i → i < r → (strandPerm w ^ i) k ≠ k) :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (drawnArc w k r q) := by
  have hθ : ContDiff ℝ ∞ fun t : ℝ => drawnAngle r (1 - t) :=
    (Exact.contDiff_drawnAngle r).comp (contDiff_const.sub contDiff_id)
  have hp := (Exact.contDiff_drawnPoint w k).comp hθ
  refine isBoxEmbedding_bent
    (R := fun s t => (n : ℝ) - (drawnPoint w k (drawnAngle r (1 - t))).re + 1 / 8 - 1 / 4 * s)
    (Z := fun _ t => -(drawnPoint w k (drawnAngle r (1 - t))).im)
    (Θ := fun _ t => drawnAngle r (1 - t)) (fun q => ?_)
    (((contDiff_const.sub ((Complex.reCLM.contDiff.comp hp).comp contDiff_snd)).add
      contDiff_const).sub (contDiff_const.mul contDiff_fst))
    ((Complex.imCLM.contDiff.comp hp).neg.comp contDiff_snd) (hθ.comp contDiff_snd)
    Exact.isOpen_arcDomain Exact.box_subset_arcDomain ?_ (fun q hq => ?_) fun q _ => ?_
  · rw [Exact.drawnArc_eq_cyl]
    congr 2
    ring
  · exact fun q hq q' hq' e => (Exact.drawnArc_eq_imp (ι := Unit) w (σ := fun _ => k)
      (r := fun _ => r) (Function.injective_of_subsingleton _) (fun _ => hr)
      (fun _ i h0 h1 _ => hb i h0 h1) (a := ()) (a' := ()) hq hq' e).2
  · have := Exact.drawnArc_radius_pos w k (drawnAngle r (1 - q.2.1)) hq
    linarith
  · have h := ((Exact.hasDerivAt_drawnAngle r (1 - q.2.1)).comp q.2.1
      ((hasDerivAt_id q.2.1).const_sub 1)).deriv
    have h' := Exact.deriv_drawnAngle_pos hr (1 - q.2.1)
    rw [(Exact.hasDerivAt_drawnAngle r (1 - q.2.1)).deriv] at h'
    have h₁ : deriv (fun t => drawnAngle r (1 - t)) q.2.1 < 0 := lt_of_eq_of_lt h (by linarith)
    simpa using by linarith

/-- The radius and height of a point of a flat box on a page, and its angle. -/
theorem page_eq_cyl (n : ℕ) (a β : ℝ) (q : ℝ × ℝ × ℝ) :
    spacePoint n ((a + q.1 * β : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I)
      (Real.pi / 4 * (1 - 2 * q.2.1)) =
        cyl ((n : ℝ) - a - β * q.1, 0 + q.2.2 / 8) (Real.pi / 4 * (1 - 2 * q.2.1)) := by
  simp only [spacePoint, pagePos]
  refine congrArg (cyl · _) (Prod.ext ?_ (by simp))
  simp
  ring

/-- **A flat box on a page is a box of the sphere.** -/
theorem isBoxEmbedding_page {a β : ℝ} (hβ : 0 < β) (h : a + β < n) :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (spacePoint n
      ((a + q.1 * β : ℝ) - (q.2.2 / 8 : ℝ) * Complex.I) (Real.pi / 4 * (1 - 2 * q.2.1))) := by
  have hpi := Real.pi_pos
  refine isBoxEmbedding_bent (R := fun s _ => (n : ℝ) - a - β * s) (Z := fun _ _ => 0)
    (Θ := fun _ t => Real.pi / 4 * (1 - 2 * t)) (page_eq_cyl n a β) (by fun_prop) contDiff_const
    (by fun_prop) (U := {q | 0 < (n : ℝ) - a - β * q.1 ∧ -(1 / 16) < q.2.1 ∧ q.2.1 < 17 / 16})
    ?_ ?_ ?_ (fun q hq => hq.1) fun q _ => ?_
  · simp only [ofPred_and]
    refine .inter (isOpen_lt ?_ ?_) (.inter (isOpen_lt ?_ ?_) (isOpen_lt ?_ ?_)) <;> fun_prop
  · rintro q ⟨⟨-, a2⟩, ⟨b1, b2⟩, -⟩
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro q hq q' hq' e
    have e := (page_eq_cyl n a β q).symm.trans (e.trans (page_eq_cyl n a β q'))
    obtain ⟨e', m, hm⟩ := cyl_eq_cyl hq.1 hq'.1 e
    simp only [Prod.mk.injEq] at e'
    obtain ⟨-, b1, b2⟩ := hq
    obtain ⟨-, b1', b2'⟩ := hq'
    have hm0 : m = 0 := by
      have hlt : (m : ℝ) < 1 := by nlinarith
      have hgt : (-1 : ℝ) < m := by nlinarith
      have hlt' : m < 1 := by exact_mod_cast hlt
      have hgt' : -1 < m := by exact_mod_cast hgt
      omega
    subst hm0
    push_cast at hm
    refine Prod.ext (mul_left_cancel₀ hβ.ne' (by linarith [e'.1]))
      (Prod.ext ?_ (by linarith [e'.2]))
    nlinarith
  · have h : HasDerivAt (fun t : ℝ => Real.pi / 4 * (1 - 2 * t)) (Real.pi / 4 * -(2 * 1)) q.2.1 :=
      (((hasDerivAt_id _).const_mul 2).const_sub 1).const_mul _
    simp [h.deriv]
    positivity

/-- The radius and height of a point of a drawn coupon, and its angle. -/
theorem drawnCoupon_eq_cyl (n p r : ℕ) (q : ℝ × ℝ × ℝ) :
    drawnCoupon n p r q = cyl ((n : ℝ) - p + 3 / 8 - ((r : ℝ) - 1 / 4) * q.1, 0 + q.2.2 / 8)
      (Real.pi / 4 * (1 - 2 * q.2.1)) := by
  refine (page_eq_cyl n _ _ q).trans (congrArg (cyl · _) (Prod.ext ?_ rfl))
  ring

/-- **A drawn coupon is a box of the sphere.** -/
theorem isBoxEmbedding_drawnCoupon {p r : ℕ} (hr : 0 < r) (hpr : p + r ≤ n) :
    IsBoxEmbedding sphereBare.toCobordism fun q => spaceSphere (drawnCoupon n p r q) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
  exact isBoxEmbedding_page (a := (p : ℝ) - 3 / 8) (β := (r : ℝ) - 1 / 4) (by linarith)
    (by linarith)

variable {w : List (Fin (n - 1) × Bool)}

/-- The point at a port of a drawn coupon is on the strand of its slot. -/
theorem drawnCoupon_port (p r : ℕ) (i : Fin r) (s t z : ℝ) :
    drawnCoupon n p r (portPlace r i s, t, z) =
      spacePoint n (((p + i : ℕ) : ℂ) + (((s - 1 / 2) / 4 : ℝ) : ℂ) - (z / 8 : ℝ) * Complex.I)
        (Real.pi / 4 * (1 - 2 * t)) := by
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.ne_of_gt i.pos)
  have hne : 4 * (r : ℝ) - 1 ≠ 0 := by linarith
  have e : (p : ℝ) - 3 / 8 + portPlace r i s * ((r : ℝ) - 1 / 4) =
      ((p + i : ℕ) : ℝ) + (s - 1 / 2) / 4 := by
    rw [portPlace]
    push_cast
    field_simp
    ring
  simp only [drawnCoupon, e, Complex.ofReal_add, Complex.ofReal_natCast]

/-- Two points of drawn coupons that are equal stand at one place across the slots. -/
theorem drawnCoupon_re_eq {p r p' r' : ℕ} (hr : 0 < r) (hr' : 0 < r') (hpr : p + r ≤ n)
    (hpr' : p' + r' ≤ n) {q q' : ℝ × ℝ × ℝ} (hq : q ∈ box) (hq' : q' ∈ box)
    (e : drawnCoupon n p r q = drawnCoupon n p' r' q') :
    (p : ℝ) - 3 / 8 + q.1 * ((r : ℝ) - 1 / 4) = (p' : ℝ) - 3 / 8 + q'.1 * ((r' : ℝ) - 1 / 4) := by
  have hpos : ∀ {p r : ℕ}, 0 < r → p + r ≤ n → ∀ {q : ℝ × ℝ × ℝ}, q ∈ box →
      0 < (n : ℝ) - p + 3 / 8 - ((r : ℝ) - 1 / 4) * q.1 := fun {p r} hr hpr {q} hq => by
    have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (p : ℝ) + r ≤ n := by exact_mod_cast hpr
    nlinarith [hq.1.2]
  rw [drawnCoupon_eq_cyl, drawnCoupon_eq_cyl] at e
  obtain ⟨e', -⟩ := cyl_eq_cyl (hpos hr hpr hq) (hpos hr' hpr' hq') e
  simp only [Prod.mk.injEq] at e'
  linarith [e'.1]

/-- Boxes of coupons side by side are apart. -/
theorem drawnCoupon_ne {p r p' r' : ℕ} (hr : 0 < r) (hr' : 0 < r') (hpr : p + r ≤ n)
    (hpr' : p' + r' ≤ n) (h : p + r ≤ p' ∨ p' + r' ≤ p) {q q' : ℝ × ℝ × ℝ} (hq : q ∈ box)
    (hq' : q' ∈ box) : drawnCoupon n p r q ≠ drawnCoupon n p' r' q' := fun e => by
  have h₀ := drawnCoupon_re_eq hr hr' hpr hpr' hq hq' e
  have h1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2 : (1 : ℝ) ≤ r' := by exact_mod_cast hr'
  rcases h with h | h
  · have : (p : ℝ) + r ≤ p' := by exact_mod_cast h
    nlinarith [hq.1.2, hq'.1.1]
  · have : (p' : ℝ) + r' ≤ p := by exact_mod_cast h
    nlinarith [hq'.1.2, hq.1.1]

/-- The start of a drawn arc continues the coupon at the slot from which it starts. -/
theorem drawnArc_start_eq {k : Fin n} {p r : ℕ} {i : Fin r} (hk : (k : ℕ) = p + i) (m : ℕ)
    (s z : ℝ) {t : ℝ} (ht : |t| < 1 / 12) :
    drawnArc w k m (s, 1 + t, z) = drawnCoupon n p r (portPlace r i s, 3 * t, z) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  have hang : drawnAngle m (1 - (1 + t)) = Real.pi / 4 * (1 - 2 * (3 * t)) := by
    rw [(Exact.drawnAngle_near_ends _).1 _ (by linarith)]
    ring
  have habs : |Real.pi / 4 * (1 - 2 * (3 * t))| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_le.2 (⟨by linarith, by linarith⟩ :
      -(2 : ℝ) ≤ 1 - 2 * (3 * t) ∧ 1 - 2 * (3 * t) ≤ 2)]
  rw [drawnCoupon_port, drawnArc, hang, Exact.drawnPoint_of_abs_le w _ habs, hk]

/-- The end of a drawn arc continues the coupon at the slot in which it ends. -/
theorem drawnArc_end_eq {k : Fin n} {m p r : ℕ} {i : Fin r}
    (hk : ((strandPerm w ^ m) k : ℕ) = p + i) (s z : ℝ) {t : ℝ} (ht : |t| < 1 / 12) :
    drawnArc w k m (s, t, z) = drawnCoupon n p r (portPlace r i s, 1 + 3 * t, z) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ht
  have hpi := Real.pi_pos
  set φ := Real.pi / 4 * (1 - 2 * (1 + 3 * t)) with hφ
  have habs : |φ| ≤ Real.pi / 2 := by
    rw [hφ, abs_mul, abs_of_pos (by positivity)]
    nlinarith [abs_le.2 (⟨by linarith, by linarith⟩ :
      -(2 : ℝ) ≤ 1 - 2 * (1 + 3 * t) ∧ 1 - 2 * (1 + 3 * t) ≤ 2)]
  have hang : drawnAngle m (1 - t) = φ + (m : ℤ) * (2 * Real.pi) := by
    rw [(Exact.drawnAngle_near_ends _).2 _ (by linarith), hφ]
    push_cast
    ring
  rw [drawnCoupon_port, drawnArc, hang, Exact.drawnPoint_add_int_mul, zpow_natCast,
    Exact.drawnPoint_of_abs_le w _ habs, spacePoint_add_int_mul, hk]

/-- The sphere over the half-space seen as the round sphere. -/
def sphereBack : C(SphereCobordism.Sphere, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨(Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞).symm,
    (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      ∞).symm.continuous⟩

/-- A point of space is itself. -/
theorem sphereBack_spaceSphere (p : EuclideanSpace ℝ (Fin 3)) :
    sphereBack (spaceSphere p) = Knot.stereoInv p :=
  (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    ∞).symm_apply_apply _

/-- The surgery map of the sphere is undone. -/
theorem sphereSurgery_sphereBack (y : SphereCobordism.Sphere) :
    sphereSurgery (sphereBack y) = y :=
  (Manifold.OverHalfSpace.diffeomorph 3 (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    ∞).apply_symm_apply _

end ShortProofs.SurgeryHQFT

end
