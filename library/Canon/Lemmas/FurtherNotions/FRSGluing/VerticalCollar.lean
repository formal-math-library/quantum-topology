/-
A collar of balls that is vertical near the poles.
-/
import Canon.DefectTQFT.FRS.GluingMap
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.CouponWidth
import Canon.Lemmas.FurtherTheory.FRSGluing.ArcReading
import Canon.Lemmas.FurtherTheory.FRSGluing.TwicePieces
import Canon.Lemmas.Manifold.CollarOfGerm
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ImmersionFactor

/-!
# A collar of balls that is vertical near the poles

There is a smooth vector field of space that points out of the unit ball along the unit sphere and
has a constant vertical value near each pole.  So the end of a filling by balls with outward arcs
has a collar whose lines start in the direction of this field.

The coordinates of such a filling may be composed with a diffeomorphism of the filling that keeps
the end and the graph, or changed so that the coupons have another width.

## Main definitions

* `FurtherNotions.FRSGluing.poleField k`: the field, with the values `± k` near the poles.

## Main results

* `FurtherNotions.FRSGluing.sub_smul_poleField_mem`: against the field one stays in the ball for some
  time.
* `FurtherNotions.FRSGluing.isArcReading_comp_symm`: coordinates after a diffeomorphism.
* `FurtherNotions.FRSGluing.exists_isArcReading_width`: coordinates for another width of the coupons.
* `FurtherNotions.FRSGluing.exists_verticalCollar`: the collar of the balls.
-/

open CategoryTheory MonoidalCategory BordismB DGGPR RibbonGraphB Manifold Set Filter
open DefectTQFT DefectTQFT.FRS FurtherTheory.FRSGluing
open DefectTQFT.RoundSheets (spacePoint sqLength_spacePoint)
open DefectTQFT.RoundSphere (S2)
open scoped ContDiff Topology

noncomputable section

universe v u

namespace FurtherNotions.FRSGluing

section Field

/-- A vector field that points out of the ball and has height `± k` near the poles. -/
def poleField (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (Real.smoothTransition (2 - 4 * p.2.2 ^ 2) * p.1,
    Real.smoothTransition (2 - 4 * p.2.2 ^ 2) * p.2.1,
    k * (Real.smoothTransition (2 * p.2.2) - Real.smoothTransition (-(2 * p.2.2))))

variable {k : ℝ} {p : ℝ × ℝ × ℝ}

/-- The field is smooth. -/
theorem contDiff_poleField (k : ℝ) : ContDiff ℝ ∞ (poleField k) := by
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.snd
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition (2 - 4 * p.2.2 ^ 2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul (hz.pow 2)))
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition (2 * p.2.2) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hz)
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => Real.smoothTransition (-(2 * p.2.2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hz).neg
  exact (ha.mul contDiff_fst).prodMk ((ha.mul contDiff_snd.fst).prodMk
    (contDiff_const.mul (h1.sub h2)))

/-- Near the poles the field is vertical. -/
theorem poleField_eq {b : Bool} (hp : 3 / 4 ≤ side b * p.2.2) :
    poleField k p = (0, 0, side b * k) := by
  have h2 : p.2.2 ^ 2 = (side b * p.2.2) ^ 2 := by cases b <;> simp [side]
  have ha : Real.smoothTransition (2 - 4 * p.2.2 ^ 2) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by rw [h2]; nlinarith)
  rw [poleField, ha]
  cases b
  · have hz : p.2.2 ≤ -(3 / 4) := by
      simp only [side] at hp
      norm_num at hp
      linarith
    rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * p.2.2 ≤ 0),
      Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -(2 * p.2.2))]
    simp [side]
  · have hz : 3 / 4 ≤ p.2.2 := by simpa [side] using hp
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * p.2.2),
      Real.smoothTransition.zero_of_nonpos (by linarith : -(2 * p.2.2) ≤ 0)]
    simp [side]

/-- Along the sphere the field points out of the ball. -/
theorem le_inner_poleField (hk : 0 < k) (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) :
    min (3 / 4) (k / 2) ≤ p.1 * (poleField k p).1 + p.2.1 * (poleField k p).2.1 +
      p.2.2 * (poleField k p).2.2 := by
  have hσ : 0 ≤ p.2.2 * (Real.smoothTransition (2 * p.2.2) -
      Real.smoothTransition (-(2 * p.2.2))) := by
    rcases le_total 0 p.2.2 with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : -(2 * p.2.2) ≤ 0), sub_zero]
      exact mul_nonneg h (Real.smoothTransition.nonneg _)
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * p.2.2 ≤ 0), zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos h (neg_nonpos.2 (Real.smoothTransition.nonneg _))
  have ha := Real.smoothTransition.nonneg (2 - 4 * p.2.2 ^ 2)
  simp only [poleField]
  rcases le_or_gt (4 * p.2.2 ^ 2) 1 with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - 4 * p.2.2 ^ 2)]
    refine (min_le_left _ _).trans ?_
    nlinarith [mul_nonneg hk.le hσ]
  · have h1 : 1 / 2 ≤ p.2.2 * (Real.smoothTransition (2 * p.2.2) -
        Real.smoothTransition (-(2 * p.2.2))) := by
      rcases le_total 0 p.2.2 with h' | h'
      · have hz : 1 / 2 ≤ p.2.2 := by nlinarith
        rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * p.2.2),
          Real.smoothTransition.zero_of_nonpos (by linarith : -(2 * p.2.2) ≤ 0)]
        linarith
      · have hz : p.2.2 ≤ -(1 / 2) := by nlinarith
        rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * p.2.2 ≤ 0),
          Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -(2 * p.2.2))]
        linarith
    refine (min_le_right _ _).trans ?_
    nlinarith [mul_nonneg ha (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1)),
      mul_le_mul_of_nonneg_left h1 hk.le]

/-- **Against the field one stays in the ball for some time.** -/
theorem sub_smul_poleField_mem (hk : 0 < k) (hp : p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1) {t : ℝ}
    (h0 : 0 ≤ t) (ht : t ≤ 2 * min (3 / 4) (k / 2) / (1 + k ^ 2)) :
    p - t • poleField k p ∈ roundBall := by
  have h1 := le_inner_poleField hk hp
  have hσ : (Real.smoothTransition (2 * p.2.2) - Real.smoothTransition (-(2 * p.2.2))) ^ 2 ≤ 1 := by
    have h1 := Real.smoothTransition.nonneg (2 * p.2.2)
    have h2 := Real.smoothTransition.nonneg (-(2 * p.2.2))
    have h3 := Real.smoothTransition.le_one (2 * p.2.2)
    have h4 := Real.smoothTransition.le_one (-(2 * p.2.2))
    exact (sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 : (poleField k p).1 ^ 2 + (poleField k p).2.1 ^ 2 + (poleField k p).2.2 ^ 2 ≤
      1 + k ^ 2 := by
    have ha := Real.smoothTransition.nonneg (2 - 4 * p.2.2 ^ 2)
    have ha' := Real.smoothTransition.le_one (2 - 4 * p.2.2 ^ 2)
    have ha2 : Real.smoothTransition (2 - 4 * p.2.2 ^ 2) ^ 2 ≤ 1 := by nlinarith
    simp only [poleField, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right ha2 (add_nonneg (sq_nonneg p.1) (sq_nonneg p.2.1)),
      mul_le_mul_of_nonneg_left hσ (sq_nonneg k), sq_nonneg p.2.2]
  have h3 : t * (1 + k ^ 2) ≤ 2 * min (3 / 4) (k / 2) := (le_div_iff₀ (by positivity)).1 ht
  have h4 := mul_le_mul_of_nonneg_left h2 h0
  show (p.1 - t * (poleField k p).1) ^ 2 + (p.2.1 - t * (poleField k p).2.1) ^ 2 +
    (p.2.2 - t * (poleField k p).2.2) ^ 2 ≤ 1
  nlinarith [mul_le_mul_of_nonneg_left (h4.trans (h3.trans (mul_le_mul_of_nonneg_left h1
    zero_le_two))) h0]

end Field

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {H : DecoratedSurface C} {ι : Type} {sphere : ι → S2 → H.surface.carrier} {U U' : ι → C}
  {coupon : ∀ i, (U' i)ᘁ ⟶ U i} {B : DecoratedCobordism DecoratedSurface.empty H}
  {Ψ : B.toBordismB.carrier → ι × (ℝ × ℝ × ℝ)} {δ : ℝ}

/-- The coordinates in space are immersed. -/
theorem injective_mfderiv_snd (hB : IsArcReading sphere U U' coupon B Ψ δ)
    (x : B.toBordismB.carrier) : Function.Injective
      (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) x) := by
  obtain ⟨A, hA, -⟩ := hB.preserves x
  exact fun v w e => A.injective ((hA v).trans (Eq.trans e (hA w).symm))

/-- **The coordinates after a diffeomorphism that keeps the end and the graph.** -/
theorem isArcReading_comp_symm (hB : IsArcReading sphere U U' coupon B Ψ δ)
    (Φ : B.toBordismB.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ B.toBordismB.carrier)
    (ho : B.toBordismB.orientation.Preserves B.toBordismB.orientation Φ)
    (h0 : ∀ y, Φ (B.toBordismB.outEnd y) = B.toBordismB.outEnd y)
    (hf : B.graph.figure.map Φ = B.graph.figure) :
    IsArcReading sphere U U' coupon B (Ψ ∘ Φ.symm) δ := by
  have hs := hB.contMDiff
  have hchain : ∀ z (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => ((Ψ ∘ Φ.symm) x).2) (Φ z)
        (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) Φ z v) =
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z v := fun z v => by
    refine (mfderiv_comp_apply z ((hs.comp Φ.symm.contMDiff).mdifferentiableAt (by simp))
      (Φ.mdifferentiable (by simp) z) v).symm.trans ?_
    rw [show ((fun x => (Ψ x).2) ∘ Φ.symm) ∘ Φ = fun x => (Ψ x).2 from
      funext fun x => by simp]
  refine ⟨fun i => (hB.isOpen i).preimage Φ.symm.continuous, hB.injective.comp Φ.symm.injective,
    (Φ.symm.surjective.range_comp Ψ).trans hB.range_eq, hs.comp Φ.symm.contMDiff, fun x => ?_,
    fun i u => ?_, ?_, hB.width, ?_⟩
  · exact (hB.preserves (Φ.symm x)).comp (ho.diffeomorph_symm x) (hs.mdifferentiableAt (by simp))
      (Φ.symm.mdifferentiable (by simp) x)
  · refine (congrArg Ψ ?_).trans (hB.outEnd i u)
    exact Φ.symm_apply_eq.2 (h0 _).symm
  · refine (congrArg Prod.fst hf).symm.trans (Set.ext fun z => ?_)
    show z ∈ _ '' B.graph.figure.1 ↔ _
    rw [hB.figure_fst]
    constructor
    · rintro ⟨w, ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hν⟩, rfl⟩
      exact ⟨i, b, r, hr, a, ha, d, hd, c, (congrArg Ψ (Φ.symm_apply_apply _)).trans hp, hX,
        (hchain _ _).trans hτ, (hchain _ _).trans hν⟩
    · obtain ⟨x, τ, ν, X⟩ := z
      rintro ⟨i, b, r, hr, a, ha, d, hd, c, hp, hX, hτ, hν⟩
      obtain ⟨z, rfl⟩ := Φ.surjective x
      obtain ⟨τ, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) z).surjective τ
      obtain ⟨ν, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) z).surjective ν
      exact ⟨⟨z, τ, ν, X⟩, ⟨i, b, r, hr, a, ha, d, hd, c,
        (congrArg Ψ (Φ.symm_apply_apply _)).symm.trans hp, hX, (hchain _ _).symm.trans hτ,
        (hchain _ _).symm.trans hν⟩, rfl⟩
  · refine (congrArg Prod.snd hf).symm.trans (Set.ext fun w => ?_)
    show w ∈ _ '' B.graph.figure.2 ↔ _
    rw [hB.figure_snd]
    constructor
    · rintro ⟨w, ⟨i, hi, ρ, hρ, hρ'⟩, rfl⟩
      exact ⟨i, hi, ρ, fun q => (congrArg Ψ (Φ.symm_apply_apply _)).trans (hρ q), hρ'⟩
    · rintro ⟨i, hi, ρ, hρ, hρ'⟩
      exact ⟨(Φ.symm ∘ w.1, w.2), ⟨i, hi, ρ, hρ, hρ'⟩,
        Prod.ext (funext fun q => Φ.apply_symm_apply _) rfl⟩

/-- **The coordinates for another width of the coupons.** -/
theorem exists_isArcReading_width (hB : IsArcReading sphere U U' coupon B Ψ δ) {δ' : ℝ}
    (hδ' : δ' ∈ Ioo (0 : ℝ) 1) : ∃ Ψ', IsArcReading sphere U U' coupon B Ψ' δ' := by
  obtain ⟨Φ, ho, hout, hband, haxis⟩ := ArcBall.exists_resizing hB.width hδ'
  have hs := hB.contMDiff
  have hmem : ∀ p, Φ p ∈ roundBall ↔ p ∈ roundBall := fun p => by
    constructor <;> intro hp <;> by_contra hn
    · exact hn (hout p (not_le.1 hn).le ▸ hp)
    · exact hn ((Φ.injective (hout _ (not_le.1 hn).le)).symm ▸ hp)
  have hd : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ p) := fun p =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) p).injective
  have hchain : ∀ z (v : TangentSpace (𝓡∂ (2 + 1)) z),
      mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => Φ (Ψ x).2) z v =
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ (Ψ z).2
        (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) z v) := fun z v =>
    mfderiv_comp_apply z (Φ.mdifferentiable (by simp) _) (hs.mdifferentiableAt (by simp)) v
  refine ⟨fun x => ((Ψ x).1, Φ (Ψ x).2), hB.isOpen, fun x y e => hB.injective ?_, ?_,
    Φ.contMDiff.comp hs, fun x => ?_, fun i u => ?_, ?_, hδ', ?_⟩
  · exact Prod.ext (congrArg Prod.fst e :) (Φ.injective (congrArg Prod.snd e :))
  · ext ⟨i, p⟩
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      exact ⟨trivial, (hmem _).2 (hB.range_eq.subset (mem_range_self x)).2⟩
    · rintro ⟨-, hp⟩
      obtain ⟨x, hx⟩ := hB.range_eq.superset
        (show (i, Φ.symm p) ∈ univ ×ˢ roundBall from
          ⟨trivial, (hmem _).1 (by rwa [Φ.apply_symm_apply])⟩)
      exact ⟨x, by simp [hx]⟩
  · exact (ho _).comp (hB.preserves x) (Φ.mdifferentiable (by simp) _)
      (hs.mdifferentiableAt (by simp))
  · show ((Ψ _).1, Φ (Ψ _).2) = _
    rw [hB.outEnd]
    exact Prod.ext rfl (hout _ (sqLength_spacePoint u).ge)
  · rw [hB.figure_fst]
    ext ⟨x, τ, ν, X⟩
    constructor
    · rintro ⟨i, b, r, hr, a, ha, d, hd', c, hp, hX, hτ, hν⟩
      refine ⟨i, b, r, hr, a, ha, d, hd', c, ?_, hX, ?_, ?_⟩
      · show ((Ψ x).1, Φ (Ψ x).2) = _
        rw [hp]
        exact Prod.ext rfl (haxis _ (0, 0)).1
      · rw [hchain, hτ, hp]
        exact (haxis _ _).2
      · rw [hchain, hν, hp]
        exact (haxis _ _).2
    · rintro ⟨i, b, r, hr, a, ha, d, hd', c, hp, hX, hτ, hν⟩
      have hp2 : (Ψ x).2 = (0, 0, side b * r) :=
        Φ.injective ((congrArg Prod.snd hp).trans (haxis _ (0, 0)).1.symm)
      refine ⟨i, b, r, hr, a, ha, d, hd', c, Prod.ext (congrArg Prod.fst hp :) hp2, hX, hd _ ?_,
        hd _ ?_⟩
      · refine ((hchain x τ).symm.trans hτ).trans ?_
        rw [hp2]
        exact (haxis _ _).2.symm
      · refine ((hchain x ν).symm.trans hν).trans ?_
        rw [hp2]
        exact (haxis _ _).2.symm
  · rw [hB.figure_snd]
    ext w
    constructor
    · rintro ⟨i, hi, ρ, hρ, hρ'⟩
      refine ⟨i, hi, ρ, fun q => ?_, hρ'⟩
      show ((Ψ (w.1 q)).1, Φ (Ψ (w.1 q)).2) = _
      rw [show Ψ (w.1 q) = _ from hρ q]
      exact Prod.ext rfl (hband (ρ q))
    · rintro ⟨i, hi, ρ, hρ, hρ'⟩
      refine ⟨i, hi, ρ, fun q => ?_, hρ'⟩
      exact Prod.ext (congrArg Prod.fst (hρ q) :)
        (Φ.injective ((congrArg Prod.snd (hρ q) :).trans (hband (ρ q)).symm))

/-- The depth in the collar of a glued collar has positive derivative. -/
theorem hasDerivAt_profile {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t => collarProfile (collarProfile t)) (1 / (1 + 4 * t) ^ 2) t := by
  have h : HasDerivAt (fun t : ℝ => t / (1 + 4 * t))
      ((1 * (1 + 4 * t) - t * (4 * 1)) / (1 + 4 * t) ^ 2) t :=
    (hasDerivAt_id t).div (((hasDerivAt_id t).const_mul 4).const_add 1) (by positivity)
  refine (h.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show -(1 / 4) < t by linarith)] with s hs
  have h1 : 1 + 2 * s ≠ 0 := by linarith
  have h2 : 1 + 2 * (s / (1 + 2 * s)) = (1 + 4 * s) / (1 + 2 * s) := by
    field_simp
    ring
  rw [collarProfile, collarProfile, h2, div_div_div_cancel_right₀ h1]

/-- The depth in the collar of a glued collar is smooth. -/
theorem contMDiff_profile : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
    fun t : EuclideanHalfSpace 1 => collarProfile (collarProfile (halfLineCoord t)) := fun t => by
  have h : ∀ s : ℝ, 0 ≤ s → ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ collarProfile s := fun s hs =>
    (contDiffOn_collarProfile.contDiffAt (Ioi_mem_nhds (by linarith))).contMDiffAt
  have h0 := halfLineCoord_nonneg t
  exact (h _ (collarProfile_nonneg h0)).comp t
    ((h _ h0).comp t contMDiff_halfLineCoord.contMDiffAt)

/-- A map into the balls is smooth when its coordinates are. -/
theorem contMDiff_of_reading (hB : IsArcReading sphere U U' coupon B Ψ δ) {E G N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G] {J : ModelWithCorners ℝ E G}
    [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N] {F : N → B.toBordismB.carrier}
    (h1 : ∀ i, IsOpen {n | (Ψ (F n)).1 = i})
    (h2 : ContMDiff J 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun n => (Ψ (F n)).2) :
    ContMDiff J (𝓡∂ (2 + 1)) ∞ F := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hc : Continuous Ψ := (continuous_discrete_rng.2 fun i => hB.isOpen i).prodMk
    hB.contMDiff.continuous
  have hF : Continuous F :=
    (hc.isClosedEmbedding hB.injective).isEmbedding.continuous_iff.2
      ((continuous_discrete_rng.2 fun i => h1 i).prodMk h2.continuous)
  exact fun n => contMDiffAt_of_comp_eq_of_injective_mfderiv hB.contMDiff h2 hF (fun _ => rfl)
    (injective_mfderiv_snd hB _)

/-- **A collar of the balls that is vertical near the poles.** -/
theorem exists_verticalCollar (hB : IsArcReading sphere U U' coupon B Ψ δ)
    (hS : ∀ y, ∃ i u, sphere i u = y) {k : ℝ} (hk : 0 < k) :
    ∃ c : EuclideanHalfSpace 1 × H.surface.carrier → B.toBordismB.carrier,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c ∧ Function.Injective c ∧
      (∀ y, c (halfLineMk 0, y) = B.toBordismB.outEnd y) ∧ ∃ ε > (0 : ℝ), ∀ t i u b,
        halfLineCoord t < ε → 3 / 4 ≤ side b * height u → Ψ (c (t, sphere i u)) =
          (i, (spacePoint u).1, (spacePoint u).2.1, (spacePoint u).2.2 -
            side b * k * collarProfile (collarProfile (halfLineCoord t))) := by
  set p : H.surface.carrier → ℝ × ℝ × ℝ := fun y => (Ψ (B.toBordismB.outEnd y)).2 with hp
  have hps : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ p := hB.contMDiff.comp B.toBordismB.contMDiff_outEnd
  have hp1 : ∀ y, (p y).1 ^ 2 + (p y).2.1 ^ 2 + (p y).2.2 ^ 2 = 1 := fun y => by
    obtain ⟨i, u, rfl⟩ := hS y
    simp only [hp, hB.outEnd]
    exact sqLength_spacePoint u
  have hτ : 0 < 2 * min (3 / 4) (k / 2) / (1 + k ^ 2) := by positivity
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hτ
  set τ' := 2 * min (3 / 4) (k / 2) / (1 + k ^ 2)
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  set r : EuclideanHalfSpace 1 → ℝ := fun t => κ (collarProfile (collarProfile (halfLineCoord t)))
  have hr : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ r := hκ.contMDiff.comp contMDiff_profile
  have hr0 : r (halfLineMk 0) = 0 := by
    simp only [r, halfLineCoord_mk_of_nonneg le_rfl, collarProfile_zero, hκ0]
  have hrnn : ∀ t, 0 ≤ r t := fun t => hκ0 ▸ (strictMono_of_deriv_pos hκd).monotone
    (collarProfile_nonneg (collarProfile_nonneg (halfLineCoord_nonneg t)))
  have hG : ∀ q : EuclideanHalfSpace 1 × H.surface.carrier, ∃ x, Ψ x =
      ((Ψ (B.toBordismB.outEnd q.2)).1, p q.2 - r q.1 • poleField k (p q.2)) := fun q =>
    hB.range_eq.superset ⟨trivial, sub_smul_poleField_mem hk (hp1 _) (hrnn _) (hκlt _).le⟩
  choose c₀ hc₀ using hG
  have hG2 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun q => (Ψ (c₀ q)).2 := by
    simp only [hc₀]
    exact (hps.comp contMDiff_snd).sub ((hr.comp contMDiff_fst).smul
      ((contDiff_poleField k).contMDiff.comp (hps.comp contMDiff_snd)))
  have hc₀s : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀ :=
    contMDiff_of_reading hB (fun i => by
      simp only [hc₀]
      exact (hB.isOpen i).preimage (B.toBordismB.contMDiff_outEnd.continuous.comp
        continuous_snd)) hG2
  have hc₀0 : ∀ y, c₀ (halfLineMk 0, y) = B.toBordismB.outEnd y := fun y =>
    hB.injective ((hc₀ _).trans (by rw [hr0, zero_smul, sub_zero]))
  have hinj : ∀ y, Function.Injective
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c₀ (halfLineMk 0, y)) := fun y => by
    set D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c₀ (halfLineMk 0, y)
    set A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ × ℝ := mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) p y
    have hAi : Function.Injective A := by
      have h : (A : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ × ℝ) =
          mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => (Ψ x).2) (B.toBordismB.outEnd y) ∘
            mfderiv (𝓡 2) (𝓡∂ (2 + 1)) B.toBordismB.outEnd y :=
        funext fun w => mfderiv_comp_apply y (hB.contMDiff.mdifferentiableAt (by simp))
          (B.toBordismB.contMDiff_outEnd.mdifferentiableAt (by simp)) w
      rw [h]
      exact (injective_mfderiv_snd hB _).comp (B.toBordismB.injective_mfderiv_outEnd y)
    have hA0 : ∀ w, (p y).1 * (A w).1 + (p y).2.1 * (A w).2.1 + (p y).2.2 * (A w).2.2 = 0 := by
      intro w
      have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := p y)).pow 2).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p y)).fst.pow 2)).add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := p y)).snd.pow 2)
      have h2 := hasMFDerivAt_unique
        (h1.hasMFDerivAt.comp y (hps.mdifferentiableAt (by simp)).hasMFDerivAt)
        ((hasMFDerivAt_const (1 : ℝ) y).congr_of_eventuallyEq (Filter.Eventually.of_forall hp1))
      have h3 : 2 * (p y).1 * (A w).1 + 2 * (p y).2.1 * (A w).2.1 + 2 * (p y).2.2 * (A w).2.2 = 0 :=
        Eq.trans (by simp; rfl) (congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ => L w) h2)
      linarith
    refine (injective_iff_map_eq_zero D).2 ?_
    rintro ⟨τ, w⟩ h
    have hsum : A w = τ 0 • poleField k (p y) := by
      have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q => (Ψ (c₀ q)).2)
          (halfLineMk 0, y) (τ, w) = 0 :=
        (mfderiv_comp_apply (halfLineMk 0, y) (g := fun x => (Ψ x).2)
          (hB.contMDiff.mdifferentiableAt (by simp)) (hc₀s.mdifferentiableAt (by simp)) _).trans
          ((congrArg _ h).trans (map_zero _))
      have h2 := (mfderiv_prod_eq_add_apply (hG2.mdifferentiableAt (by simp))
        (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) (halfLineMk 0, y)))).symm.trans h1
      have h2' : (fun z => (Ψ (c₀ (halfLineMk 0, z))).2) = p := funext fun z => by rw [hc₀0]
      have h3 : HasDerivAt
          (fun s => p y - κ (collarProfile (collarProfile s)) • poleField k (p y))
          (-poleField k (p y)) 0 := by
        have h : HasDerivAt κ 1 (collarProfile (collarProfile 0)) := by
          rw [collarProfile_zero, collarProfile_zero]
          refine (hasDerivAt_id 0).congr_of_eventuallyEq ?_
          filter_upwards [Iio_mem_nhds (show 0 < τ' / 4 by positivity)] with t ht
          exact hκid t (le_of_lt ht)
        simpa using ((h.comp 0 (hasDerivAt_profile le_rfl)).smul_const
          (poleField k (p y))).const_sub (p y)
      have h4 : HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => (Ψ (c₀ (t, y))).2) (halfLineMk 0)
          ((ContinuousLinearMap.toSpanSingleton ℝ (-poleField k (p y))).comp
            (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)) := by
        have h := (halfLineCoord_mk_of_nonneg (le_refl (0 : ℝ))).symm ▸ h3.hasFDerivAt.hasMFDerivAt
        exact (h.comp (halfLineMk 0) (hasMFDerivAt_halfLineCoord _)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by simp only [hc₀]; rfl)
      have h5 : (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t => (Ψ (c₀ (t, y))).2) (halfLineMk 0) τ :
          ℝ × ℝ × ℝ) = -(τ 0 • poleField k (p y)) := by
        rw [h4.mfderiv, ← smul_neg]
        rfl
      have h6 : (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun z => (Ψ (c₀ (halfLineMk 0, z))).2) y w :
          ℝ × ℝ × ℝ) = A w := by
        rw [h2']
        rfl
      exact (neg_add_eq_zero.1 ((congrArg₂ (· + ·) h5 h6).symm.trans h2)).symm
    have hV := (lt_min (by norm_num) (half_pos hk)).trans_le (le_inner_poleField hk (hp1 y))
    have hτ0 : τ 0 = 0 := by
      have h1 := hA0 w
      rw [hsum] at h1
      refine (mul_eq_zero.1 (?_ : τ 0 * _ = 0)).resolve_right hV.ne'
      rw [← h1]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have hτ1 : τ = 0 := by
      ext i
      fin_cases i
      exact hτ0
    rw [hτ0, zero_smul] at hsum
    exact Prod.ext hτ1 (hAi (hsum.trans (map_zero A).symm))
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by simp
  have hloc : ∀ y, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ c₀
      (halfLineMk 0, y) := fun y => by
    let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 + 1)) :=
      mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ (2 + 1)) c₀ (halfLineMk 0, y)
    refine isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc₀s y
      ⟨hinj y, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap)
        hrank).1 (hinj y)⟩ (Filter.Eventually.of_forall fun y' => ?_)
    rw [hc₀0, ← B.toBordismB.range_sumElim_ends]
    exact ⟨Sum.inr y', rfl⟩
  obtain ⟨c, hc, hci, ε, hε, he⟩ := exists_collar_eq_germ hc₀s.continuous
    (fun y y' h => B.toBordismB.isClosedEmbedding_outCollar_zero.injective
      ((hc₀0 y).symm.trans (Eq.trans h (hc₀0 y')))) hloc
  refine ⟨c, hc, hci, fun y => (he _ (by rwa [halfLineCoord_mk_of_nonneg le_rfl])).trans (hc₀0 y),
    min ε (τ' / 4), by positivity, fun t i u b ht hu => ?_⟩
  have hu' : 3 / 4 ≤ side b * (spacePoint u).2.2 := hu
  have hφ : ∀ {s : ℝ}, 0 ≤ s → collarProfile s ≤ s := fun {s} hs =>
    div_le_self hs (by linarith)
  have h0 := halfLineCoord_nonneg t
  have h1 : collarProfile (collarProfile (halfLineCoord t)) ≤ τ' / 4 :=
    (hφ (collarProfile_nonneg h0)).trans ((hφ h0).trans (ht.trans_le (min_le_right _ _)).le)
  rw [he _ (ht.trans_le (min_le_left _ _)), hc₀]
  simp only [hp, hB.outEnd, r, poleField_eq hu', hκid _ h1]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp
  · simp
  · simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    ring

end FurtherNotions.FRSGluing

end
