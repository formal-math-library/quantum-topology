/-
The triangle cut off by a rising curve in a band.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Attain.Proofs.SpiralRotation
import Canon.Lemmas.FloerAnalysis.ISO.BandPair
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.CutFactor

/-!
# Rising triangles

In a positive band a curve `s = C t` with `C` monotone cuts, with the core and a radius `s = L`, a
triangle out of the strip.  In the coordinates sheared along the curve the curve is a radius and
the radius a falling curve, so after one turn of the vertices this is a cut triangle: the
conformal triangle with the sides on the radius, the core and the curve, in this order, is a
factor, also when it winds several times round the band.

## Main results

* `FloerTheory.NegativeDefinite.HasCutSides`: the vertices and sides.
* `FloerTheory.NegativeDefinite.isBand_bandShear`: the sheared band.
* `FloerTheory.NegativeDefinite.exists_risingTriangle`: the factor.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis Manifold3 HeegaardFloer
open FloerAnalysis.Isotopy (IsBand IsPositiveAt IsCutSides cutTriangle cutPeriods bandDeriv
  IsLiftedTriangle)

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The coordinates slid along the curve `s = C t`. -/
def bandShear (C : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + C p.2, p.2)

/-- The slid triangle. -/
theorem bandShear_mem_cutTriangle {C : ℝ → ℝ} {L θ : ℝ} (p : ℝ × ℝ) :
    bandShear C p ∈ cutTriangle C L θ ↔ p ∈ cutTriangle (fun t => L - C t) 0 θ := by
  simp only [bandShear, cutTriangle, mem_ofPred_eq, uIcc, mem_Icc]
  refine and_congr_right fun _ => ?_
  rcases le_total L (C p.2) with h | h
  · rw [inf_eq_left.2 h, sup_eq_right.2 h, inf_eq_right.2 (sub_nonpos.2 h),
      sup_eq_left.2 (sub_nonpos.2 h)]
    constructor <;> intro g <;> constructor <;> linarith [g.1, g.2]
  · rw [inf_eq_right.2 h, sup_eq_left.2 h, inf_eq_left.2 (sub_nonneg.2 h),
      sup_eq_right.2 (sub_nonneg.2 h)]
    constructor <;> intro g <;> constructor <;> linarith [g.1, g.2]

/-- The shear is a bijection of the triangles. -/
theorem bijOn_bandShear (C : ℝ → ℝ) (L θ : ℝ) :
    BijOn (bandShear C) (cutTriangle (fun t => L - C t) 0 θ) (cutTriangle C L θ) := by
  refine ⟨fun p hp => (bandShear_mem_cutTriangle p).2 hp, fun p _ q _ h => ?_, fun q hq => ?_⟩
  · simp only [bandShear, Prod.mk.injEq] at h
    exact Prod.ext (by rw [h.2] at h; linarith [h.1]) h.2
  · have e : bandShear C (q.1 - C q.2, q.2) = q := by simp [bandShear]
    exact ⟨_, (bandShear_mem_cutTriangle _).1 (e.symm ▸ hq), e⟩

/-- The slid periods. -/
theorem bandShear_mem_cutPeriods {C : ℝ → ℝ} {L θ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ cutPeriods (fun t => L - C t) 0 θ) : bandShear C p ∈ cutPeriods C L θ := by
  obtain ⟨k, hk⟩ := hp
  refine ⟨k, ?_⟩
  have h := (bandShear_mem_cutTriangle (p.1 + k * (2 * π), p.2)).2 hk
  simp only [bandShear] at h ⊢
  rwa [add_right_comm] at h

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {C : ℝ → ℝ}

/-- **The sheared band.** -/
theorem isBand_bandShear (hG : IsBand G) (hC : ContDiff ℝ ∞ C) : IsBand (G ∘ bandShear C) := by
  have hs : ContDiff ℝ ∞ (bandShear C) :=
    (contDiff_fst.add (hC.comp contDiff_snd)).prodMk contDiff_snd
  refine ⟨hG.contMDiff.comp hs.contMDiff, fun s t => ?_, fun p hp => ?_, fun p q hp hq h => ?_⟩
  · simp only [comp_apply, bandShear, add_right_comm s]
    exact hG.periodic _ _
  · let e : (ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ)⟯ (ℝ × ℝ) :=
      { toFun := bandShear C
        invFun := fun q => (q.1 - C q.2, q.2)
        left_inv := fun q => by simp [bandShear]
        right_inv := fun q => by simp [bandShear]
        contMDiff_toFun := hs.contMDiff
        contMDiff_invFun :=
          ((contDiff_fst.sub (hC.comp contDiff_snd)).prodMk contDiff_snd).contMDiff }
    exact (e.isLocalDiffeomorph p).comp _ _ (hG.isLocalDiffeomorphAt (e p) hp)
  · obtain ⟨h2, k, hk⟩ := hG.injective (bandShear C p) (bandShear C q) hp hq h
    refine ⟨h2, k, ?_⟩
    simp only [bandShear] at h2 hk
    rw [h2] at hk
    linarith

/-- The derivative of the shear. -/
theorem hasFDerivAt_bandShear (hC : Differentiable ℝ C) (p : ℝ × ℝ) :
    HasFDerivAt (bandShear C) ((ContinuousLinearMap.fst ℝ ℝ ℝ +
      deriv C p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
  (hasFDerivAt_fst.add ((hC p.2).hasDerivAt.comp_hasFDerivAt p hasFDerivAt_snd)).prodMk
    hasFDerivAt_snd

variable [RiemannSurface S]

/-- The derivative of the sheared band. -/
theorem bandDeriv_bandShear (hG : IsBand G) (hC : ContDiff ℝ ∞ C) (p v : ℝ × ℝ) :
    bandDeriv (G ∘ bandShear C) p v =
      bandDeriv G (bandShear C p) (v.1 + deriv C p.2 * v.2, v.2) := by
  have h := ((isBand_bandShear hG hC).hasFDerivAt_bandDeriv p).unique
    (((hG.hasFDerivAt_bandDeriv (bandShear C p))).comp p
      (hasFDerivAt_bandShear (hC.differentiable (by simp)) p))
  rw [h]
  simp

/-- The sheared band is positive. -/
theorem isPositiveAt_bandShear (hG : IsBand G) (hC : ContDiff ℝ ∞ C)
    (hpos : ∀ s, IsPositiveAt G s) : IsPositiveAt (G ∘ bandShear C) 0 := by
  have hd := hasFDerivAt_bandShear (hC.differentiable (by simp)) (0, 0)
  refine (hG.isPositiveAt_comp hd.differentiableAt (by simp [bandShear]) ?_).2 (hpos 0)
  rw [hd.fderiv]
  simp

/-- The vertices and straight sides of a cut triangle, in the order of a triangle factor: the
radius on the right half, the core below and the curve above on the left. -/
def HasCutSides (C : ℝ → ℝ) (L θ : ℝ) (Φ : ℂ → ℝ × ℝ) : Prop :=
  Φ (-Complex.I) = (L, 0) ∧ Φ (-1) = (C 0, 0) ∧ Φ Complex.I = (L, θ) ∧
    (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → (Φ z).1 = L) ∧
    (∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → z.im ≤ 0 → (Φ z).2 = 0) ∧
    ∀ z : ℂ, ‖z‖ = 1 → z.re ≤ 0 → 0 ≤ z.im → (Φ z).1 = C (Φ z).2

/-- **The triangle of a rising curve**: the conformal triangle with the vertices at the ends of the
segment of the core and at the crossing, its sides on the radius, the core and the curve. -/
theorem exists_risingTriangle (hG : IsBand G) (hpos : ∀ s, IsPositiveAt G s) {L θ : ℝ}
    (hC : ContDiff ℝ ∞ C) (hmono : Monotone C) (hθ : ∀ t, C t = L ↔ t = θ) (hd : 0 < deriv C θ)
    (hθ0 : θ ≠ 0) (hθ1 : |θ| < 1) {A B C₀ : Set S} (hs : IsCutSides G C L θ A C₀ B)
    {α β γ : Circle → S}
    (hα : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => α (Circle.exp x))
    (hβ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => β (Circle.exp x))
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => γ (Circle.exp x))
    (hrunA : ∀ t ∈ uIcc 0 θ, ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ α u = G (L, t) ∧
      velocity α u = r * bandDeriv G (L, t) (0, 1))
    (hrunB : ∀ s ∈ uIcc L (C 0), ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ β u = G (s, 0) ∧
      velocity β u = r * bandDeriv G (s, 0) (1, 0))
    (hrunC : ∀ t ∈ uIcc 0 θ, ∃ (u : Circle) (r : ℝ), r ≠ 0 ∧ γ u = G (C t, t) ∧
      velocity γ u = r * bandDeriv G (C t, t) (deriv C t, 1)) :
    ∃ Φ : ℂ → ℝ × ℝ, ContinuousOn Φ (closedBall 0 1) ∧
      BijOn Φ (closedBall 0 1) (cutTriangle C L θ) ∧
      HasCutSides C L θ Φ ∧
      (∀ z ∈ ball (0 : ℂ) 1, deriv (fun w => chartAt ℂ (G (Φ z)) (G (Φ w))) z ≠ 0) ∧
      IsTriangleFactor A B C₀ (G ∘ Φ) ∧ HasFactorTurns α β γ (G ∘ Φ) := by
  have hG' := isBand_bandShear hG hC
  have hdiff : Differentiable ℝ C := hC.differentiable (by simp)
  have hD : ContDiff ℝ 1 fun t => L - C t :=
    (contDiff_const.sub hC).of_le (by exact_mod_cast le_top)
  have hanti : Antitone fun t => L - C t := fun a b hab => by
    simp only
    linarith [hmono hab]
  have hθ' : ∀ t, (fun t => L - C t) t = 0 ↔ t = θ := fun t => by
    rw [← hθ t, sub_eq_zero, eq_comm]
  have hdD : ∀ t, deriv (fun t => L - C t) t = -deriv C t := fun t => deriv_const_sub _
  have hpos' := isPositiveAt_bandShear hG hC hpos
  have hd' : deriv (fun t => L - C t) θ < 0 := by rw [hdD]; linarith
  obtain ⟨Ψ, hΨ⟩ := hG'.exists_cutTriangle hpos' (hD.differentiable one_ne_zero) hanti hθ' hd'
    hθ0 hθ1
  have hcs : Continuous (bandShear C) :=
    ((contDiff_fst.add (hC.comp contDiff_snd)).prodMk contDiff_snd).continuous
  have hs' : IsCutSides (G ∘ bandShear C) (fun t => L - C t) 0 θ C₀ A B := by
    refine ⟨fun s w hsc hwc hw hA z hz z' hz' => ?_, fun s w hsc hwc hw hA z hz z' hz' => ?_,
      fun p hp hB => hs.core (bandShear C p) (bandShear_mem_cutPeriods hp) hB⟩
    · have h := hs.curve s (fun x => bandShear C (w x)) hsc
        (hcs.comp_continuousOn hwc) (fun x hx => bandShear_mem_cutPeriods (hw x hx)) hA z hz z' hz'
      simp only [bandShear] at h
      linarith
    · have h := hs.radius s (fun x => bandShear C (w x)) hsc
        (hcs.comp_continuousOn hwc) (fun x hx => bandShear_mem_cutPeriods (hw x hx)) hA z hz z' hz'
      simp only [bandShear] at h
      linarith
  have hF := hG'.isTriangleFactor_cut hD hanti hθ' hθ0 hθ1 hΨ hs'
  have hT : HasFactorTurns γ α β ((G ∘ bandShear C) ∘ Ψ) := by
    refine hG'.hasFactorTurns_cut hD hθ1 hΨ hpos' hd' hγ hα hβ (fun t ht => ?_) (fun t ht => ?_)
      fun s hs0 => ?_
    · obtain ⟨u, r, hr, he, hv⟩ := hrunC t ht
      exact ⟨u, r, hr, by simpa [bandShear] using he, by
        simpa [bandDeriv_bandShear hG hC, bandShear] using hv⟩
    · obtain ⟨u, r, hr, he, hv⟩ := hrunA t ht
      exact ⟨u, r, hr, by simpa [bandShear] using he, by
        simpa [bandDeriv_bandShear hG hC, bandShear, hdD] using hv⟩
    · have hm : s + C 0 ∈ uIcc L (C 0) := by
        have h := (bandShear_mem_cutTriangle (C := C) (L := L) (θ := θ) (s, 0)).2
          ⟨left_mem_uIcc, hs0⟩
        exact h.2
      obtain ⟨u, r, hr, he, hv⟩ := hrunB _ hm
      exact ⟨u, r, hr, by simpa [bandShear] using he, by
        simpa [bandDeriv_bandShear hG hC, bandShear] using hv⟩
  obtain ⟨e1, e2, e3⟩ := cornerTurn_vertices
  have hbT : BijOn cornerTurn (closedBall 0 1) (closedBall 0 1) := by
    refine ⟨mapsTo_cornerTurn, fun a ha b hb h => ?_, fun z hz =>
      ⟨_, mapsTo_cornerTurn (mapsTo_cornerTurn hz),
        cornerTurn_cornerTurn_cornerTurn (mem_closedBall_zero_iff.1 hz)⟩⟩
    rw [← cornerTurn_cornerTurn_cornerTurn (mem_closedBall_zero_iff.1 ha),
      ← cornerTurn_cornerTurn_cornerTurn (mem_closedBall_zero_iff.1 hb), h]
  refine ⟨bandShear C ∘ Ψ ∘ cornerTurn,
    hcs.comp_continuousOn (hΨ.continuousOn.comp continuousOn_cornerTurn mapsTo_cornerTurn),
    (bijOn_bandShear C L θ).comp (hΨ.bijOn.comp hbT), ⟨?_, ?_, ?_, fun z hz hre => ?_,
      fun z hz hre him => ?_, fun z hz hre him => ?_⟩,
    fun z hz => ?_, isTriangleFactor_comp_cornerTurn hF, hasFactorTurns_comp_cornerTurn hT⟩
  · simp [e1, hΨ.apply_y, bandShear]
  · simp [e2, hΨ.apply_v, bandShear]
  · simp [e3, hΨ.apply_x, bandShear, (hθ θ).2 rfl]
  · obtain ⟨h1, h2⟩ := (cornerTurn_sides hz).1 hre
    have h : (Ψ (cornerTurn z)).1 = L - C (Ψ (cornerTurn z)).2 :=
      hΨ.mem_b _ ((norm_cornerTurn hz.le).2.2 hz) h1 h2
    simp only [comp_apply, bandShear, h, sub_add_cancel]
  · obtain ⟨h1, h2⟩ := (cornerTurn_sides hz).2.1 hre him
    exact hΨ.mem_c _ ((norm_cornerTurn hz.le).2.2 hz) h1 h2
  · have h : (Ψ (cornerTurn z)).1 = 0 :=
      hΨ.mem_a _ ((norm_cornerTurn hz.le).2.2 hz) ((cornerTurn_sides hz).2.2 hre him)
    simp only [comp_apply, bandShear, h, zero_add]
  · have hzn := (mem_ball_zero_iff.1 hz).le
    have hz' := mapsTo_cornerTurn_ball hz
    set q := G (bandShear C (Ψ (cornerTurn z)))
    have hg : DifferentiableAt ℂ (fun w => chartAt ℂ q (G (bandShear C (Ψ w)))) (cornerTurn z) :=
      mdifferentiableAt_iff_differentiableAt.1 ((mdifferentiableAt_atlas (chart_mem_atlas ℂ q)
        (mem_chart_source ℂ q)).comp (cornerTurn z) (hΨ.mdifferentiableAt _ hz'))
    have hc : deriv cornerTurn z ≠ 0 := by
      have h : HasDerivAt cornerTurn (((-((2 + Complex.I) * 1)) * (z + 2 - Complex.I) -
          -((2 + Complex.I) * z + 1) * 1) / (z + 2 - Complex.I) ^ 2) z :=
        (((hasDerivAt_id' z).const_mul (2 + Complex.I)).add_const 1).neg.div
          (((hasDerivAt_id' z).add_const (2 : ℂ)).sub_const Complex.I) (cornerTurn_den_ne_zero hzn)
      rw [h.deriv]
      refine div_ne_zero ?_ (pow_ne_zero _ (cornerTurn_den_ne_zero hzn))
      intro h0
      have := Complex.I_mul_I
      simp at h0
      have h4 : (-4 : ℂ) = 0 := by linear_combination h0 - this
      norm_num at h4
    show deriv ((fun w => chartAt ℂ q (G (bandShear C (Ψ w)))) ∘ cornerTurn) z ≠ 0
    rw [deriv_comp z hg (differentiableAt_cornerTurn hzn)]
    exact mul_ne_zero (hΨ.deriv_ne_zero _ hz') hc

end FloerTheory.NegativeDefinite

end
