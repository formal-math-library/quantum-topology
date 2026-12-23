/-
Framed links for the slide of a round circle over another one.
-/
import Canon.Lemmas.Kirby.CircleBandSum
import Canon.Lemmas.Links2.FramedLinks.PlaneKnot
import Canon.Lemmas.Links2.LevelDiagram.ThinTube
import Canon.Published2.BandSum

/-!
# Framed links for the slide of a round circle over another one

The unit circles of the plane `z = 0` of `ℝ³` with the centres `(0, 0, 0)` and `(3, 0, 0)` have a
band sum, the stadium `Kirby.CircleBand.curve`.  This file has framed links, given by thin solid
tori, with which the first circle is slid over a circle a little below the second one, and a third
circle that does not take part.

## Main results

* `Published2.Links.LevelDiagram.isFramedBandSum_curve`: the stadium as a framed band sum.
* `Published2.Links.LevelDiagram.exists_slideTubes`: the solid tori before and after the slide.
-/

open scoped Manifold ContDiff
open Function Real Published2.FramedLinks

noncomputable section

namespace Published2.Links.LevelDiagram

open Published2.LevelDiagram Kirby

/-- The vertical unit vector. -/
def vertical : Space := !₂[0, 0, 1]

/-! ### Discs along a curve -/

/-- Discs along the curve `c` that are spanned by the vectors `u` and `v`. -/
def discMap (c u v : ℝ → Space) (p : ℝ × ℂ) : Space := c p.1 + p.2.re • u p.1 + p.2.im • v p.1

theorem discMap_zero (c u v : ℝ → Space) (t : ℝ) : discMap c u v (t, 0) = c t := by
  simp [discMap]

variable {c u v : ℝ → Space}

theorem contDiff_discMap (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (discMap c u v) :=
  ((hc.comp contDiff_fst).add ((Complex.reCLM.contDiff.comp contDiff_snd).smul
    (hu.comp contDiff_fst))).add ((Complex.imCLM.contDiff.comp contDiff_snd).smul
      (hv.comp contDiff_fst))

theorem fderiv_discMap (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (t a : ℝ)
    (w : ℂ) : fderiv ℝ (discMap c u v) (t, 0) (a, w) = a • deriv c t + w.re • u t + w.im • v t := by
  have hf : HasFDerivAt (Prod.fst : ℝ × ℂ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℂ) (t, 0) :=
    hasFDerivAt_fst
  have h1 : HasFDerivAt (fun p : ℝ × ℂ => c p.1)
      (((ContinuousLinearMap.fst ℝ ℝ ℂ)).smulRight (deriv c t)) (t, 0) := by
    refine (((hc.differentiable (by simp)) t).hasDerivAt.hasFDerivAt.comp
      ((t, 0) : ℝ × ℂ) hf).congr_fderiv ?_
    ext x <;> simp
  have h2 := (Complex.reCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
    (((hu.differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf)
  have h3 := (Complex.imCLM.hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hasFDerivAt_snd).smul
    (((hv.differentiable (by simp)) t).hasFDerivAt.comp ((t, 0) : ℝ × ℂ) hf)
  rw [show fderiv ℝ (discMap c u v) (t, 0) = _ from ((h1.add h2).add h3).fderiv]
  simp

/-- The first of the two vectors that span the discs is the derivative in the direction of the real
axis. -/
theorem tangentMap_discMap (hc : ContDiff ℝ ∞ c) (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (t : ℝ) : tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (discMap c u v) ⟨(t, 0), (0, 1)⟩ =
      ⟨c t, u t⟩ := by
  refine Bundle.TotalSpace.ext (discMap_zero c u v t) (heq_of_eq ?_)
  change mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (discMap c u v) (t, 0) (0, 1) = u t
  rw [Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
  exact (fderiv_discMap hc hu hv t 0 1).trans (by simp)

/-! ### Discs along a curve in a horizontal plane -/

/-- Discs along the curve `c` of a horizontal plane, spanned by the vertical vector and the
horizontal normal on the right. -/
def planeDisc (c : ℝ → Space) : ℝ × ℂ → Space :=
  discMap c (fun _ => vertical) fun t => !₂[deriv c t 1, -deriv c t 0, 0]

theorem contDiff_rightNormal (hc : ContDiff ℝ ∞ c) :
    ContDiff ℝ ∞ fun t => (!₂[deriv c t 1, -deriv c t 0, 0] : Space) := by
  have h := contDiff_euclidean.1 (contDiff_infty_iff_deriv.1 hc).2
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h 1, (h 0).neg, contDiff_const]

theorem contDiff_planeDisc (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (planeDisc c) :=
  contDiff_discMap hc contDiff_const (contDiff_rightNormal hc)

theorem planeDisc_add_two_pi (hc : Periodic c (2 * π)) (t : ℝ) (w : ℂ) :
    planeDisc c (t + 2 * π, w) = planeDisc c (t, w) := by
  have h : deriv c (t + 2 * π) = deriv c t := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun f => deriv f t) (funext hc)
  simp only [planeDisc, discMap, hc t, h]

theorem injective_fderiv_planeDisc (hc : ContDiff ℝ ∞ c) (h2 : ∀ t, c t 2 = 0) {t : ℝ}
    (h0 : deriv c t ≠ 0) : Injective (fderiv ℝ (planeDisc c) (t, 0)) := by
  have hd : deriv c t 2 = 0 := by
    rw [deriv_euclidean_apply (hc.differentiable (by simp) t) 2, funext h2, deriv_const]
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  rw [← Prod.mk.eta (p := p), planeDisc,
    fderiv_discMap hc contDiff_const (contDiff_rightNormal hc)] at hp
  have e0 : p.1 * deriv c t 0 + p.2.im * deriv c t 1 = 0 := by
    simpa [vertical] using congrArg (fun x : Space => x 0) hp
  have e1 : p.1 * deriv c t 1 - p.2.im * deriv c t 0 = 0 := by
    simpa [vertical, ← sub_eq_add_neg] using congrArg (fun x : Space => x 1) hp
  have e2 : p.2.re = 0 := by
    simpa [vertical, hd] using congrArg (fun x : Space => x 2) hp
  have hn : deriv c t 0 ^ 2 + deriv c t 1 ^ 2 ≠ 0 := fun h => h0 <| by
    obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h
    ext i
    fin_cases i
    exacts [pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2, hd]
  refine Prod.ext (mul_right_cancel₀ hn ?_) (Complex.ext e2 (mul_right_cancel₀ hn ?_))
  · simp only [Prod.fst_zero, zero_mul]
    linear_combination deriv c t 0 * e0 + deriv c t 1 * e1
  · simp only [Prod.snd_zero, Complex.zero_im, zero_mul]
    linear_combination deriv c t 1 * e0 - deriv c t 0 * e1

/-! ### The stadium -/

/-- The unit circle with the centre `(0, 0, 0)` as a knot. -/
def leftKnot : Knot.Link (𝓡 3) Space 1 := (Knot.unlink 2).component 0

/-- The unit circle with the centre `(3, 0, 0)` as a knot. -/
def rightKnot : Knot.Link (𝓡 3) Space 1 := (Knot.unlink 2).component 1

theorem leftKnot_apply (t : ℝ) : leftKnot 0 t = Knot.xyCircle 0 t := by
  rw [leftKnot, CircleBand.unlink_zero_apply, Knot.xyCircle, zero_add]

theorem rightKnot_apply (t : ℝ) : rightKnot 0 t = Knot.xyCircle 3 t := by
  rw [rightKnot, CircleBand.unlink_one_apply, Knot.xyCircle]

/-- **The stadium is a framed band sum** of the two circles, all with the vertical field. -/
theorem isFramedBandSum_curve :
    BandSum.IsFramedBandSum (CircleBand.band (π / 3))
      leftKnot (constField vertical (Knot.xyCircle 0))
      rightKnot (constField vertical (Knot.xyCircle 3))
      CircleBand.knot (constField vertical CircleBand.curve) := by
  have hs : IsBandSum (CircleBand.band (π / 3)) leftKnot rightKnot CircleBand.knot := by
    have ha : 0 < π / 3 := by positivity
    have ha' : π / 3 < π / 2 := by linarith [pi_pos]
    simp only [IsBandSum, IsBand, leftKnot, rightKnot, CircleBand.carrier_unlink_zero,
      CircleBand.carrier_unlink_one, CircleBand.carrier_knot]
    exact ⟨⟨CircleBand.contMDiff_band _, CircleBand.injOn_band ha ha',
      fun p hp => CircleBand.mfderiv_band_injective ha ha' hp,
      fun p hp => CircleBand.band_mem_range_xyCircle_zero_iff ha ha' hp,
      fun p hp => CircleBand.band_mem_range_xyCircle_three_iff ha ha' hp⟩,
      CircleBand.disjoint_range_xyCircle, CircleBand.range_curve_subset,
      CircleBand.range_xyCircle_zero_diff_subset, CircleBand.range_xyCircle_three_diff_subset,
      CircleBand.disjoint_range_curve⟩
  have key : ∀ (x : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) (c : ℝ → Space) (t : ℝ),
      tangentMap 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (CircleBand.band (π / 3)) x ≠ constField vertical c t :=
    fun x c t hx => by
      have h := tangentMap_apply_two (CircleBand.contDiff_band (π / 3))
        (fun p => by rw [CircleBand.band_eq]; rfl) x
      rw [hx] at h
      exact one_ne_zero h
  have heq : ∀ {x y : Space}, x = y →
      (⟨x, vertical⟩ : TangentBundle (𝓡 3) Space) = ⟨y, vertical⟩ := fun h => by rw [h]
  have hl : leftKnot 0 = Knot.xyCircle 0 := funext leftKnot_apply
  have hr : rightKnot 0 = Knot.xyCircle 3 := funext rightKnot_apply
  refine ⟨hs, ?_, ?_, isNormalFraming_constField (fun _ => rfl) one_ne_zero,
    fun x _ t => ⟨key x _ _, key x _ _, key x _ _⟩,
    fun s t hst => heq (hst.trans (leftKnot_apply t)),
    fun s t hst => heq (hst.trans (rightKnot_apply t))⟩
  · rw [← hl]
    exact isNormalFraming_constField (fun t => by rw [leftKnot_apply]; rfl) one_ne_zero
  · rw [← hr]
    exact isNormalFraming_constField (fun t => by rw [rightKnot_apply]; rfl) one_ne_zero

/-! ### The solid tori before and after the slide -/

/-- The vector of a map of `ℝ × ℂ` in the direction of the real axis of the discs. -/
abbrev discVector (f : ℝ × ℂ → Space) (t : ℝ) (w : ℂ) : TangentBundle (𝓡 3) Space :=
  tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) f ⟨(t, w), (0, 1)⟩

theorem tangentMap_planeDisc (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    discVector (planeDisc c) t 0 = constField vertical c t :=
  tangentMap_discMap hc contDiff_const (contDiff_rightNormal hc) t

/-- **The solid tori of a slide.** Let the closed curve `t ↦ D (t, 0)` miss the unit circles with
the centres `(0, 0, 0)` and `(3, 0, 0)` and the stadium around them. There are solid tori `T 0`, `T
1` and `T 2` around the first circle, around a circle a little below the second one, and around the
curve, and solid tori `T' 0`, `T' 1` and `T' 2` around the stadium and the same two other circles,
with the same framings of these. The vertical framing of `T 1` points to the second circle, which is
the parallel `t ↦ T 1 (t, 1)`. A point `x` off the curves may be avoided. -/
theorem exists_slideTubes {D : ℝ × ℂ → Space} (hD : ContDiff ℝ ∞ D)
    (hper : ∀ t w, D (t + 2 * π, w) = D (t, w))
    (hinj : ∀ s t, D (s, 0) = D (t, 0) → ∃ k : ℤ, s - t = k * (2 * π))
    (hd : ∀ t, Injective (fderiv ℝ D (t, 0))) (h₀ : ∀ s t, D (s, 0) ≠ Knot.xyCircle 0 t)
    (h₁ : ∀ s t, D (s, 0) ≠ Knot.xyCircle 3 t) (h₂ : ∀ s t, D (s, 0) ≠ CircleBand.curve t)
    {x : Space} (hx₀ : ∀ t, Knot.xyCircle 0 t ≠ x) (hx₁ : ∀ t, Knot.xyCircle 3 t ≠ x)
    (hx₂ : ∀ t, CircleBand.curve t ≠ x) (hx : ∀ t, D (t, 0) ≠ x) :
    ∃ T T' : Fin 3 → ℝ × ℂ → Space, IsFramedLink (𝓡 3) {x}ᶜ T ∧ IsFramedLink (𝓡 3) {x}ᶜ T' ∧
      (∀ t, discVector (T 0) t 0 = constField vertical (Knot.xyCircle 0) t) ∧
      (∀ t, discVector (T 1) t 1 = constField vertical (Knot.xyCircle 3) t) ∧
      (∀ t, discVector (T 2) t 0 = discVector D t 0) ∧
      (∀ t, discVector (T' 0) t 0 = constField vertical CircleBand.curve t) ∧
      (∀ k ≠ 0, ∀ t, discVector (T' k) t 0 = discVector (T k) t 0) ∧
      (∀ p t w, ‖w‖ < 1 → CircleBand.band (π / 3) p ≠ T 1 (t, w)) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, T 1 (π, 1 + Complex.I / 2) = !₂[2 - r, 0, 0] := by
  have hc := Knot.contDiff_xyCircle
  have hdc : ∀ c t, Injective (fderiv ℝ (planeDisc (Knot.xyCircle c)) (t, 0)) := fun c t =>
    injective_fderiv_planeDisc (hc c) (fun _ => rfl) (Knot.deriv_xyCircle_ne_zero c t)
  -- the solid tori before the slide, the second one around the second circle
  let Φ : Fin 3 → ℝ × ℂ → Space := ![planeDisc (Knot.xyCircle 0), planeDisc (Knot.xyCircle 3), D]
  have hΦ : ∀ i, ContDiff ℝ ∞ (Φ i) := fun i => by
    fin_cases i
    exacts [contDiff_planeDisc (hc 0), contDiff_planeDisc (hc 3), hD]
  have hΦp : ∀ i t w, Φ i (t + 2 * π, w) = Φ i (t, w) := fun i => by
    fin_cases i
    exacts [planeDisc_add_two_pi (Knot.periodic_xyCircle 0),
      planeDisc_add_two_pi (Knot.periodic_xyCircle 3), hper]
  have hΦd : ∀ i t, Injective (fderiv ℝ (Φ i) (t, 0)) := fun i => by
    fin_cases i
    exacts [hdc 0, hdc 3, hd]
  have hcirc : ∀ c t, planeDisc (Knot.xyCircle c) (t, 0) = Knot.xyCircle c t := fun c =>
    discMap_zero _ _ _
  have h03 := CircleBand.xyCircle_zero_ne_xyCircle_three
  obtain ⟨ε, hε, hV⟩ := exists_isFramedLink_thin hΦ hΦp (fun i j s t h => by
    fin_cases i <;> fin_cases j
    · exact ⟨rfl, Knot.xyCircle_injective (by simpa [Φ, hcirc] using h)⟩
    · exact absurd (by simpa [Φ, hcirc] using h) (h03 s t)
    · exact absurd (by simpa [Φ, hcirc] using h.symm) (h₀ t s)
    · exact absurd (by simpa [Φ, hcirc] using h.symm) (h03 t s)
    · exact ⟨rfl, Knot.xyCircle_injective (by simpa [Φ, hcirc] using h)⟩
    · exact absurd (by simpa [Φ, hcirc] using h.symm) (h₁ t s)
    · exact absurd (by simpa [Φ, hcirc] using h) (h₀ s t)
    · exact absurd (by simpa [Φ, hcirc] using h) (h₁ s t)
    · exact ⟨rfl, hinj s t h⟩) hΦd (U := {x}ᶜ) isOpen_compl_singleton (fun i t => by
      fin_cases i
      · simpa [Φ, hcirc] using hx₀ t
      · simpa [Φ, hcirc] using hx₁ t
      · exact hx t)
  have hz := hasFDerivAt_thin hε
  -- the second one lowered
  let g : Fin 3 → ℂ → ℂ := ![id, fun w => w - 1, id]
  have hg : ∀ i w, HasFDerivAt (g i) (ContinuousLinearMap.id ℝ ℂ) w := fun i w => by
    fin_cases i
    exacts [hasFDerivAt_id w, (hasFDerivAt_id w).sub_const 1, hasFDerivAt_id w]
  have hT := isFramedLink_comp_disc hV (g := g)
    (fun i => by
      fin_cases i
      exacts [contDiff_id, contDiff_id.sub contDiff_const, contDiff_id])
    (fun i => by
      fin_cases i
      exacts [injective_id, sub_left_injective, injective_id])
    fun i w => by
      rw [(hg i w).fderiv]
      exact injective_id
  set T : Fin 3 → ℝ × ℂ → Space := fun i p => Φ i (p.1, thin ε (g i p.2)) with hTdef
  have hTs : ∀ i, ContDiff ℝ ∞ (T i) := fun i => (hΦ i).comp
    (contDiff_fst.prodMk ((contDiff_thin ε).comp ((by
      fin_cases i
      exacts [contDiff_id, contDiff_id.sub contDiff_const, contDiff_id] :
        ContDiff ℝ ∞ (g i)).comp contDiff_snd)))
  have hTd : ∀ i p, Injective (fderiv ℝ (T i) p) := fun i p => by
    rw [← Knot.Tube.mfderiv_eq_fderiv_of_euclidean]
    exact hT.mfderiv_injective i p
  have hlow : ∀ t w, (w - 1).re < 0 → T 1 (t, w) 2 < 0 := fun t w hw => by
    obtain ⟨r, hr, -, e⟩ := exists_thin_eq_smul hε (w - 1)
    have e1 : T 1 (t, w) 2 = (thin ε (w - 1)).re := by
      simp [hTdef, Φ, g, planeDisc, discMap, vertical, Knot.xyCircle]
    rw [e1, e, Complex.real_smul, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg hr hw
  have hT2 : ∀ t, T 2 (t, 0) = D (t, 0) := fun t => by simp [hTdef, Φ, g, thin_zero]
  -- the solid tori after the slide
  let Ψ : Fin 3 → ℝ × ℂ → Space := ![planeDisc CircleBand.curve, T 1, T 2]
  have hKc := CircleBand.contDiff_curve
  have hK0 : ∀ t, planeDisc CircleBand.curve (t, 0) = CircleBand.curve t := discMap_zero _ _ _
  have hK1 : ∀ s t, CircleBand.curve s ≠ T 1 (t, 0) := fun s t h => by
    have h1 := hlow t 0 (by simp)
    rw [← h] at h1
    exact lt_irrefl _ h1
  have hK2 : ∀ s t, CircleBand.curve s ≠ T 2 (t, 0) := fun s t h =>
    h₂ t s ((hT2 t).symm.trans h.symm)
  have hTi : ∀ i j s t, T i (s, 0) = T j (t, 0) → i = j ∧ ∃ k : ℤ, s - t = k * (2 * π) :=
    fun i j s t h => ⟨(hT.injective i j s t 0 0 h).1, (hT.injective i j s t 0 0 h).2.2⟩
  obtain ⟨δ, hδ, hW⟩ := exists_isFramedLink_thin (Φ := Ψ)
    (fun i => by
      fin_cases i
      exacts [contDiff_planeDisc hKc, hTs 1, hTs 2])
    (fun i => by
      fin_cases i
      exacts [planeDisc_add_two_pi CircleBand.periodic_curve, hT.periodic 1, hT.periodic 2])
    (fun i j s t h => by
      fin_cases i <;> fin_cases j
      · exact ⟨rfl, CircleBand.curve_injective (by simpa [Ψ, hK0] using h)⟩
      · exact absurd (by simpa [Ψ, hK0] using h) (hK1 s t)
      · exact absurd (by simpa [Ψ, hK0] using h) (hK2 s t)
      · exact absurd (by simpa [Ψ, hK0] using h.symm) (hK1 t s)
      · exact ⟨rfl, (hTi 1 1 s t h).2⟩
      · exact absurd (hTi 1 2 s t h).1 (by decide)
      · exact absurd (by simpa [Ψ, hK0] using h.symm) (hK2 t s)
      · exact absurd (hTi 2 1 s t h).1 (by decide)
      · exact ⟨rfl, (hTi 2 2 s t h).2⟩)
    (fun i t => by
      fin_cases i
      exacts [injective_fderiv_planeDisc hKc (fun _ => rfl) (CircleBand.deriv_curve_ne_zero t),
        hTd 1 _, hTd 2 _]) (U := {x}ᶜ) isOpen_compl_singleton (fun i t => by
      fin_cases i
      · simpa [Ψ, hK0] using hx₂ t
      · exact hT.mem 1 _
      · exact hT.mem 2 _)
  have hTf : ∀ i w t, g i w = 0 → discVector (T i) t w = discVector (Φ i) t 0 :=
    fun i w t h => by
      have h1 : HasFDerivAt (thin ε) (ContinuousLinearMap.id ℝ ℂ) (g i w) := by rwa [h]
      refine (tangentMap_comp_disc (Knot.Tube.contMDiff_of_contDiff (hΦ i)) (h1.comp w (hg i w)) t
        1).trans ?_
      have h2 : (thin ε ∘ g i) w = 0 := by rw [comp_apply, h, thin_zero]
      rw [h2]
      rfl
  have hTf' : ∀ i t, ContDiff ℝ ∞ (Ψ i) → discVector (fun p => Ψ i (p.1, thin δ p.2)) t 0 =
      discVector (Ψ i) t 0 := fun i t h => by
    refine (tangentMap_comp_disc (Knot.Tube.contMDiff_of_contDiff h) (hasFDerivAt_thin hδ) t
      1).trans ?_
    rw [thin_zero]
    rfl
  refine ⟨T, fun i p => Ψ i (p.1, thin δ p.2), hT, hW, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun k hk t => ?_, fun p t w hw e => ?_, ?_⟩
  · exact (hTf 0 0 t rfl).trans (tangentMap_planeDisc (hc 0) t)
  · exact (hTf 1 1 t (sub_self 1)).trans (tangentMap_planeDisc (hc 3) t)
  · exact hTf 2 0 t rfl
  · exact (hTf' 0 t (contDiff_planeDisc hKc)).trans (tangentMap_planeDisc hKc t)
  · fin_cases k
    exacts [absurd rfl hk, hTf' 1 t (hTs 1), hTf' 2 t (hTs 2)]
  · have h := hlow t w (by
      rw [Complex.sub_re, Complex.one_re, sub_neg]
      exact (Complex.re_le_norm w).trans_lt hw)
    rw [← e, CircleBand.band_eq] at h
    exact lt_irrefl _ h
  · obtain ⟨r, hr, hr1, e⟩ := exists_thin_eq_smul hε (Complex.I / 2)
    refine ⟨r / 2, ⟨half_pos hr, by linarith⟩, ?_⟩
    have e1 : T 1 (π, 1 + Complex.I / 2) =
        planeDisc (Knot.xyCircle 3) (π, r • (Complex.I / 2)) := by
      simp [hTdef, Φ, g, ← e]
    rw [e1, planeDisc, discMap, (Knot.hasDerivAt_xyCircle 3 π).deriv]
    ext i
    fin_cases i <;> simp [Knot.xyCircle, vertical]
    ring

/-- The solid tori of a slide, with the unit circle with the centre `(6, 0, 0)` as the third circle.
-/
theorem exists_slideTubes_row {x : Space} (hx₀ : ∀ t, Knot.xyCircle 0 t ≠ x)
    (hx₁ : ∀ t, Knot.xyCircle 3 t ≠ x) (hx₂ : ∀ t, CircleBand.curve t ≠ x)
    (hx : ∀ t, Knot.xyCircle 6 t ≠ x) :
    ∃ T T' : Fin 3 → ℝ × ℂ → Space, IsFramedLink (𝓡 3) {x}ᶜ T ∧ IsFramedLink (𝓡 3) {x}ᶜ T' ∧
      (∀ t, discVector (T 0) t 0 = constField vertical (Knot.xyCircle 0) t) ∧
      (∀ t, discVector (T 1) t 1 = constField vertical (Knot.xyCircle 3) t) ∧
      (∀ t, discVector (T 2) t 0 = constField vertical (Knot.xyCircle 6) t) ∧
      (∀ t, discVector (T' 0) t 0 = constField vertical CircleBand.curve t) ∧
      (∀ k ≠ 0, ∀ t, discVector (T' k) t 0 = discVector (T k) t 0) ∧
      (∀ p ∈ Set.Icc (0 : ℝ × ℝ) 1, ∀ k ≠ 0, ∀ t, CircleBand.band (π / 3) p ≠ T k (t, 0)) ∧
      (∀ p t w, ‖w‖ < 1 → CircleBand.band (π / 3) p ≠ T 1 (t, w)) ∧
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, T 1 (π, 1 + Complex.I / 2) = !₂[2 - r, 0, 0] := by
  have hD : ∀ t, planeDisc (Knot.xyCircle 6) (t, 0) = Knot.xyCircle 6 t := discMap_zero _ _ _
  have hc := Knot.contDiff_xyCircle 6
  have key : ∀ {s : ℝ} {y : Space}, y 0 ≤ 4 → planeDisc (Knot.xyCircle 6) (s, 0) ≠ y :=
    fun {s y} h e => by
      rw [← e, hD, Knot.xyCircle_apply_zero] at h
      linarith [neg_one_le_cos s]
  have hK : ∀ t, CircleBand.curve t 0 ≤ 4 := fun t => by
    rw [CircleBand.curve_apply_zero]
    nlinarith [CircleBand.step_nonneg (cos t), CircleBand.step_le_one (cos t),
      neg_one_le_cos (5 * π / 6 * sin t), cos_le_one (5 * π / 6 * sin t)]
  obtain ⟨T, T', hT, hT', h₀, h₁, h₂, h₀', hk, hb, h⟩ := exists_slideTubes (contDiff_planeDisc hc)
    (planeDisc_add_two_pi (Knot.periodic_xyCircle 6))
    (fun s t h => Knot.xyCircle_injective (by rwa [hD, hD] at h))
    (fun t => injective_fderiv_planeDisc hc (fun _ => rfl) (Knot.deriv_xyCircle_ne_zero 6 t))
    (fun s t => key (by rw [Knot.xyCircle_apply_zero]; linarith [cos_le_one t]))
    (fun s t => key (by rw [Knot.xyCircle_apply_zero]; linarith [cos_le_one t]))
    (fun s t => key (hK t)) hx₀ hx₁ hx₂ fun t => by rw [hD]; exact hx t
  refine ⟨T, T', hT, hT', h₀, h₁, fun t => (h₂ t).trans (tangentMap_planeDisc hc t), h₀', hk,
    fun p hp k hk t => ?_, hb, h⟩
  fin_cases k
  · exact absurd rfl hk
  · exact hb p t 0 (by simp)
  · have e : T 2 (t, 0) = planeDisc (Knot.xyCircle 6) (t, 0) :=
      congrArg Bundle.TotalSpace.proj (h₂ t)
    refine fun h => key (s := t) ?_ (e.symm.trans h.symm)
    rw [CircleBand.band_apply_zero]
    have h0 : 0 ≤ p.1 := hp.1.1
    have h1 : p.1 ≤ 1 := hp.2.1
    nlinarith [neg_one_le_cos (π / 3 * (2 * p.2 - 1)), cos_le_one (π / 3 * (2 * p.2 - 1))]

end Published2.Links.LevelDiagram
