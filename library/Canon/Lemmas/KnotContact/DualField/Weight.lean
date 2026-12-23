/-
The classes of the boundary arcs of a disc give its intersection number with rays.
-/
import Canon.Lemmas.KnotContact.DualField.AdaptedChords
import Canon.Lemmas.KnotContact.DualField.RaySign
import Canon.Lemmas.KnotContact.DualField.SameDisc

/-!
# Intersection numbers with the rays of a dual field

A disc that is transverse to the rays of a dual field meets them in finitely many points, and the
signs of these points are given by the derivative of the disc.  With adapted framed paths the
intersection number is the sum of all classes of the boundary arcs, the first two of which count the
turns along the knot and about it.

## Main results

* `KnotContact.ConeDisc.intersectionNumber_eq_sum_meeting`: intersection numbers as sums of
  signs.
* `KnotContact.ConeDisc.intersectionNumber_eq_sum_classes`: intersection numbers as sums of
  classes.
* `KnotContact.LinkCoordinates.exists_framedPaths`: adapted framed paths of all chords.
-/

open Complex Function Manifold Metric Module Quaternion Set
open scoped ContDiff Manifold Quaternion Real RealInnerProductSpace

noncomputable section

namespace KnotContact

namespace ConeDisc

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {S : LinkCoordinates K p}
  (D : ConeDisc K J) {w : Space → Space}

theorem differentiableAt {z : ℂ} (hz : 0 < z.im) : DifferentiableAt ℝ D.toFun z := by
  refine (D.contDiffOn.contDiffAt ?_).differentiableAt (by simp)
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz]
    with v (hv : 0 < v.im)
  exact ⟨hv.le, fun i h => by simp [h] at hv⟩

/-- **The sign of a meeting with rays.** -/
theorem intersectionSign_eq_meeting (hw : Differentiable ℝ w) {a : ℝ × ℝ} {b : ℝ × Space}
    (h : D.toFun ⟨a.1, Real.exp a.2⟩ = (b.2, Real.exp b.1 • w b.2)) (hb : w b.2 ≠ 0) :
    intersectionSign
        (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod spaceBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, Phase) (spaceBasis.orientation.prod spaceBasis.orientation))
        (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
        (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) a b =
      -SignType.sign (meeting D.toFun w ⟨a.1, Real.exp a.2⟩) := by
  have h1 : HasFDerivAt (fun a : ℝ × ℝ => (⟨a.1, Real.exp a.2⟩ : ℂ))
      ((equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) ∘L ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (Real.exp a.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))) a :=
    equivRealProdCLM.symm.hasFDerivAt.comp a (hasFDerivAt_fst.prodMk hasFDerivAt_snd.exp)
  have h2 := (D.differentiableAt (z := ⟨a.1, Real.exp a.2⟩) (Real.exp_pos _)).hasFDerivAt.comp a h1
  have h3 : (equivRealProdCLM.symm (1, Real.exp a.2 • 0) : ℂ) = 1 := by
    apply Complex.ext <;> simp
  have h4 : (equivRealProdCLM.symm (0, Real.exp a.2 • 1) : ℂ) = Real.exp a.2 • I := by
    apply Complex.ext <;> simp [exp_ofReal_re]
  refine (intersectionSign_rays h2 (hw b.2).hasFDerivAt h orientation_spaceBasis).trans ?_
  have hdet (x y z : Space) : (Matrix.of ![⇑x, ⇑y, ⇑z]).det = ⟪z, cross x y⟫ := by
    simp [Matrix.det_fin_three, cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hdet]
  have h5 := congrArg Prod.fst h
  have h6 : Real.exp b.1 = ‖(D.toFun ⟨a.1, Real.exp a.2⟩).2‖ / ‖w b.2‖ := by
    rw [h, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hb)]
  have hc : ∀ (c : ℝ) (x y q v : Space), ⟪x, cross y (c • q - Real.exp b.1 • c • v)⟫ =
      c * ⟪x, cross y (q - Real.exp b.1 • v)⟫ := fun c x y q v => by
    simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have key : ∀ (u' : ℂ →L[ℝ] Phase) (w' : Space →L[ℝ] Space) (u₁ u₂ : Phase), u₁ = u' 1 →
      u₂ = Real.exp a.2 • u' I → (SignType.sign ⟪w b.2, cross (u₁.2 - Real.exp b.1 • w' u₁.1)
        (u₂.2 - Real.exp b.1 • w' u₂.1)⟫) = SignType.sign ⟪w b.2, cross
          ((u' 1).2 - Real.exp b.1 • w' (u' 1).1) ((u' I).2 - Real.exp b.1 • w' (u' I).1)⟫ := by
    rintro u' w' _ _ rfl rfl
    rw [Prod.smul_fst, Prod.smul_snd, map_smul, hc, sign_mul, sign_pos (Real.exp_pos _), one_mul]
  rw [meeting, h5, ← h6]
  set u' := fderiv ℝ D.toFun ⟨a.1, Real.exp a.2⟩
  exact congrArg (fun s : SignType => -(s : ℤ)) (key u' _ _ _ (congrArg u' h3)
    ((congrArg u' h4).trans (map_smul u' _ _)))

/-- A meeting with rays in coordinates. -/
theorem toFun_eq_of_direction_eq {z : ℂ} (hz : 0 < z.im) (hw₀ : w (D.toFun z).1 ≠ 0)
    (h : direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1) :
    D.toFun ⟨z.re, Real.exp (Real.log z.im)⟩ = ((D.toFun z).1,
      Real.exp (Real.log (‖(D.toFun z).2‖ / ‖w (D.toFun z).1‖)) • w (D.toFun z).1) := by
  have h1 := norm_pos_iff.2 (D.fibre_ne_zero z ⟨hz.le, fun i h => by simp [h] at hz⟩)
  have h2 := norm_pos_iff.2 hw₀
  rw [Real.exp_log hz]
  refine Prod.ext rfl ?_
  rw [Real.exp_log (div_pos h1 h2), div_eq_mul_inv, mul_smul, ← h, direction,
    smul_inv_smul₀ h1.ne']

/-- The signs of transverse meetings are not zero. -/
theorem meeting_ne_zero (hw : Differentiable ℝ w)
    (hT : Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
      (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
      fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) {a : ℝ × ℝ} {b : ℝ × Space}
    (h : D.toFun ⟨a.1, Real.exp a.2⟩ = (b.2, Real.exp b.1 • w b.2)) (hb : w b.2 ≠ 0) :
    meeting D.toFun w ⟨a.1, Real.exp a.2⟩ ≠ 0 := fun h0 => by
  have h1 : Bijective (sumDeriv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
      (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
      (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) a b) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_prod_prod).2 (hT a b h),
      hT a b h⟩
  have h2 := D.intersectionSign_eq_meeting hw h hb
  rw [h0, sign_zero, SignType.coe_zero, neg_zero] at h2
  exact absurd h2 (intersectionSign_ne_zero_iff.2 ⟨h, h1⟩)

/-- **The intersection number with rays** as a sum over the meetings. -/
theorem intersectionNumber_eq_sum_meeting (hw : Differentiable ℝ w) (hw₀ : ∀ q, w q ≠ 0)
    {Z : Finset ℂ} (hZ : ∀ z, z ∈ Z ↔ 0 < z.im ∧
      direction (D.toFun z) = ‖w (D.toFun z).1‖⁻¹ • w (D.toFun z).1) :
    intersectionNumber
        (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod spaceBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, Phase) (spaceBasis.orientation.prod spaceBasis.orientation))
        (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
        (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) =
      -∑ z ∈ Z, (SignType.sign (meeting D.toFun w z) : ℤ) := by
  classical
  let φ (z : ℂ) : (ℝ × ℝ) × (ℝ × Space) := ((z.re, Real.log z.im),
    (Real.log (‖(D.toFun z).2‖ / ‖w (D.toFun z).1‖), (D.toFun z).1))
  have hz : ∀ z ∈ Z, (⟨(φ z).1.1, Real.exp (φ z).1.2⟩ : ℂ) = z := fun z hz =>
    Complex.ext rfl (Real.exp_log ((hZ z).1 hz).1)
  have hmeet : ∀ (a : ℝ × ℝ) (b : ℝ × Space),
      D.toFun ⟨a.1, Real.exp a.2⟩ = (b.2, Real.exp b.1 • w b.2) →
        (a, b) ∈ Z.image φ := fun a b h => by
    have h1 := norm_pos_iff.2 (hw₀ b.2)
    have h2 := Real.exp_pos b.1
    refine Finset.mem_image.2 ⟨⟨a.1, Real.exp a.2⟩, (hZ _).2 ⟨Real.exp_pos _, ?_⟩, ?_⟩
    · rw [direction, h, norm_smul, Real.norm_of_nonneg h2.le, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ h2.ne', one_mul]
    · simp only [φ, h, norm_smul, Real.norm_of_nonneg h2.le, mul_div_cancel_right₀ _ h1.ne',
        Real.log_exp]
  refine (finsum_eq_sum_of_support_subset _ (s := Z.image φ) fun x hx => ?_).trans ?_
  · by_contra h
    exact hx (intersectionSign_of_ne fun h1 => h (hmeet _ _ h1))
  · rw [Finset.sum_image fun z h z' h' e => by rw [← hz z h, ← hz z' h', e],
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z h => ?_
    obtain ⟨h1, h2⟩ := (hZ z).1 h
    rw [D.intersectionSign_eq_meeting hw (D.toFun_eq_of_direction_eq h1 (hw₀ _) h2) (hw₀ _), hz z h]

/-- **The classes give the intersection number.** -/
theorem intersectionNumber_eq_sum_classes {Q : Space → sphere (0 : ℍ[ℝ]) 1} {L : ℝ × ℝ → ℂ}
    (hL : S.IsFrameLog Q L) (hQ : Continuous Q) (hw : Differentiable ℝ w) (hw₀ : ∀ q, w q ≠ 0)
    (hQw : ∀ q, (adPair (Q q)).1 = imQuat (-(‖w q‖⁻¹ • w q)))
    {e : Fin D.arity → S.FramedChord} {c : S.FramedChord}
    (hD : S.IsFramedDisc D.toFun D.puncture e c)
    (he : ∀ i, (adPair (e i).frame).1 = imQuat (D.negative i).start.2 ∧ (e i).IsAdapted Q L)
    (hc : (adPair c.frame).1 = imQuat D.positive.start.2 ∧ c.IsAdapted Q L)
    {A : Fin (D.arity + 1) → Fin 3 → ℤ} (hA : S.HasClasses D.toFun D.puncture e c A)
    (hT : Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
      (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
      fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) :
    intersectionNumber
        (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod spaceBasis.orientation))
        (Orientation.ofModel 𝓘(ℝ, Phase) (spaceBasis.orientation.prod spaceBasis.orientation))
        (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
        (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) = ∑ j, ∑ l, A j l := by
  obtain ⟨Z, hZ, h⟩ := D.exists_sum_classes_eq hL hQ hw hw₀ hQw hD he hc hA fun z hz h => by
    have h1 := D.meeting_ne_zero (a := (z.re, Real.log z.im))
      (b := (Real.log (‖(D.toFun z).2‖ / ‖w (D.toFun z).1‖), (D.toFun z).1)) hw hT
      (D.toFun_eq_of_direction_eq hz (hw₀ _) h) (hw₀ _)
    rwa [Real.exp_log hz] at h1
  rw [h, D.intersectionNumber_eq_sum_meeting hw hw₀ hZ]

end ConeDisc

/-- **Framed paths for a dual field.**  Coordinates of the ends of all chords belong to framed
paths for which the classes of a disc have its intersection number with the rays of the field as
their sum. -/
theorem LinkCoordinates.exists_framedPaths {K : SpaceKnot} {p : Space} (S : LinkCoordinates K p)
    {w : Space → Space} (hw : ContDiff ℝ ∞ w) (hw₀ : ∀ q, w q ≠ 0)
    (hneg : ∀ s, ⟪w (K 0 s), deriv (K 0) s⟫ < 0)
    (hmiss : ∀ c : ReebChord K, ∀ τ ∈ Icc 0 c.length,
      reebFlow τ c.start ∉ range fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2))
    (hlk : ∃ v : Space → Space, ContDiff ℝ ∞ v ∧ (∀ q, v q ≠ 0 ∧ ⟪v q, w q⟫ = 0) ∧
      ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, Knot.lk (K 0) (fun s => K 0 s + ε • v (K 0 s)) = -1)
    {a b : ReebChord K → ℝ × ℝ} (ha : ∀ c, torusPoint K S.normal (a c).1 (a c).2 = c.start)
    (hb : ∀ c, torusPoint K S.normal (b c).1 (b c).2 = c.finish) :
    ∃ path : ∀ c, FramedPath K S.normal c,
      (∀ c, (path c).startCoord = a c ∧ (path c).finishCoord = b c) ∧
      ∀ {J : Phase → Phase →L[ℝ] Phase} (D : ConeDisc K J) {A : Fin (D.arity + 1) → Fin 3 → ℤ},
        S.HasClasses D.toFun D.puncture (fun i => (path (D.negative i)).framedChord S)
          ((path D.positive).framedChord S) A →
        Transverse 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase)
          (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
          (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) →
        intersectionNumber
          (Orientation.ofModel 𝓘(ℝ, ℝ × ℝ) (lineBasis.orientation.prod lineBasis.orientation))
          (Orientation.ofModel 𝓘(ℝ, ℝ × Space)
            (lineBasis.orientation.prod spaceBasis.orientation))
          (Orientation.ofModel 𝓘(ℝ, Phase) (spaceBasis.orientation.prod spaceBasis.orientation))
          (fun a : ℝ × ℝ => D.toFun ⟨a.1, Real.exp a.2⟩)
          (fun b : ℝ × Space => (b.2, Real.exp b.1 • w b.2)) = ∑ j, ∑ l, A j l := by
  obtain ⟨v, hv, hvw, hlk⟩ := hlk
  obtain ⟨Q, hQ, hQw⟩ := exists_spaceFrame hw.continuous hv.continuous fun q => ⟨hw₀ q, hvw q⟩
  obtain ⟨L, h1, h2, h3, h4⟩ := S.isTorusFrame.exists_log S.isSeifertNormal hv hvw hneg hlk hQ hQw
  have hL : S.IsFrameLog Q L := ⟨h1, h2, h3, h4⟩
  choose path hstart hfinish hpath using fun c => hL.exists_framedPath hQ (ha c) (hb c)
    fun g hg τ hτ h => hmiss c τ hτ (by
      have h5 := (complexPart_eq_zero_iff hg (congrArg Prod.fst (hQw _))).1 h
      have h6 := norm_pos_iff.2 (hw₀ (c.start.1 + τ • c.start.2))
      refine ⟨(Real.log ‖w (c.start.1 + τ • c.start.2)‖⁻¹, c.start.1 + τ • c.start.2),
        Prod.ext rfl ?_⟩
      exact (congrArg (· • w _) (Real.exp_log (inv_pos.2 h6))).trans h5.symm)
  refine ⟨path, fun c => ⟨hstart c, hfinish c⟩, fun D A hA hT => ?_⟩
  exact D.intersectionNumber_eq_sum_classes hL hQ (hw.differentiable (by simp)) hw₀
    (fun q => congrArg Prod.fst (hQw q)) (D.isFramedDisc S path)
    (fun i => ⟨(path _).adPair_frameAt S, hpath _⟩) ⟨(path _).adPair_frameAt S, hpath _⟩ hA hT

end KnotContact
