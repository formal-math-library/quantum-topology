import Canon.Bridge.Proofs.Knot.Link
import Canon.HandleCalculus.KirbyDiagram
import Canon.Trisection.Proofs.Evaluation.PlumbedLink

/-!
# Plumbed links with dotted circles as Kirby diagrams

A plumbed link with circles of dots at some of its handles is a Kirby diagram in the 3-sphere, for
any framings of its other components.  The circle at a handle bounds a disc over a square of the
chart at the handle, and the squares of different handles are disjoint.

## Main results

* `Published3.Links.PlumbedDiagram.exists_kirbyDiagram`
-/

open HandleCalculus Set Function Metric
open scoped ContDiff Manifold

noncomputable section

namespace Published3.Links.PlumbedDiagram

variable {n : ℕ} (P : PlumbingCharts n) (i : Fin n)

/-- The coordinates of the disc at a handle. -/
def discShape (z : ℂ) : ℝ × ℝ := (z.im * (1 + 2 * z.re ^ 2), z.re / 8)

/-- The disc at a handle that the circle of the dot bounds. -/
def dotDisc (z : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(P.map i (discShape z)).1, (P.map i (discShape z)).2,
    P.level i - P.depth i * Real.smoothTransition (z.re + 1 / 2)]

theorem contDiff_discShape : ContDiff ℝ ∞ discShape := by
  have h1 : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
  exact (h2.mul (contDiff_const.add (contDiff_const.mul (h1.pow 2)))).prodMk (h1.div_const 8)

theorem contDiff_dotDisc : ContDiff ℝ ∞ (dotDisc P i) := by
  have h := (P.contDiff_map i).comp contDiff_discShape
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j
  · exact h.fst
  · exact h.snd
  · exact contDiff_const.sub (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (Complex.reCLM.contDiff.add contDiff_const)))

theorem discShape_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : discShape z ∈ closedSquare 2 := by
  have hn : z.re ^ 2 + z.im ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.1 hz
    rw [← sq_le_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
    linarith
  have hr := abs_le_of_sq_le_sq' (show z.re ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg z.im]) zero_le_one
  have hi := abs_le_of_sq_le_sq' (show z.im ^ 2 ≤ 1 ^ 2 by nlinarith [sq_nonneg z.re]) zero_le_one
  refine PlumbingCharts.mem_closedSquare_iff.2 ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
    simp only [discShape]
  · nlinarith [mul_nonneg (sq_nonneg (z.im + 7 / 10)) (show 0 ≤ 14 / 10 - z.im by linarith)]
  · nlinarith [mul_nonneg (sq_nonneg (z.im - 7 / 10)) (show 0 ≤ z.im + 14 / 10 by linarith)]
  · linarith
  · linarith

theorem discShape_injective : Injective discShape := by
  intro z w h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hr : z.re = w.re := (div_left_inj' (by norm_num)).1 h2
  simp only [discShape, hr] at h1
  exact Complex.ext hr (mul_right_cancel₀ (by positivity) h1)

theorem fderiv_discShape_injective (z : ℂ) : Injective (fderiv ℝ discShape z) := by
  have h1 : HasFDerivAt Complex.re Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt Complex.im Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have h := (h2.mul (((h1.pow 2).const_mul 2).const_add 1)).prodMk (h1.mul_const (8⁻¹ : ℝ))
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  obtain ⟨hi, hr⟩ := Prod.ext_iff.1 ((DFunLike.congr_fun h.fderiv v).symm.trans hv)
  have hr' : v.re = 0 := by simpa using hr
  have hz : 1 + 2 * z.re ^ 2 ≠ 0 := by positivity
  exact Complex.ext hr' (by simpa [hr', hz] using hi)

/-- The disc is bounded by the circle of the dot. -/
theorem dotDisc_exp (t : ℝ) :
    dotDisc P i (Complex.exp (t * Complex.I)) = P.dot 0 i ((2 * Real.pi)⁻¹ * t) := by
  simp [dotDisc, discShape, PlumbingCharts.dot, dotShape, dotOffset, dotHeight, -mul_inv_rev,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The disc lies over a square at its handle. -/
theorem dotDisc_mem_over {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : dotDisc P i z ∈ P.over i 2 :=
  ⟨discShape z, discShape_mem hz, by simp [dotDisc]⟩

theorem injOn_dotDisc : InjOn (dotDisc P i) (closedBall 0 1) := fun z hz w hw h => by
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  refine discShape_injective (P.injOn_map i ?_ ?_ (Prod.ext h0 h1))
  exacts [PlumbingCharts.closedSquare_subset (by norm_num) (discShape_mem hz),
    PlumbingCharts.closedSquare_subset (by norm_num) (discShape_mem hw)]

theorem fderiv_dotDisc_injective {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    Injective (fderiv ℝ (dotDisc P i) z) := by
  let π : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))
  have h1 := π.hasFDerivAt.comp z ((contDiff_dotDisc P i).differentiable (by simp) z).hasFDerivAt
  have h2 := ((P.contDiff_map i).differentiable (by simp) (discShape z)).hasFDerivAt.comp z
    (contDiff_discShape.differentiable (by simp) z).hasFDerivAt
  have h : π.comp (fderiv ℝ (dotDisc P i) z) = _ := h1.unique h2
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine (injective_iff_map_eq_zero _).1 (fderiv_discShape_injective z) v
    ((injective_iff_map_eq_zero _).1 (P.injective_fderiv_map i
      (PlumbingCharts.closedSquare_subset (by norm_num) (discShape_mem hz))) _ ?_)
  exact (DFunLike.congr_fun h v).symm.trans ((congrArg π hv).trans π.map_zero)

variable {P} {M : Canon.Link} (h : IsPlumbed P M) {q : ℕ} (d : Fin q → Fin n) (hd : Injective d)

/-- **Plumbed links with dots.** A plumbed link with circles of dots at some handles is a Kirby
diagram in the 3-sphere, for any framings of the components of the plumbed link; its dotted
components are the circles of the dots. -/
theorem exists_kirbyDiagram (f : Fin M.numComponents → ℤ) :
    ∃ (D : KirbyDiagram) (e : Fin D.numComponents ≃ Fin (h.dottedLink d hd).numComponents),
      D.link.toLink = (Knot.Link.ofPeriodOne (h.dottedLink d hd) e).toSphere ∧
        (∀ j, D.link.framing (e.symm (Fin.castAdd q j)) = f j) ∧
        D.dotted = range fun j => e.symm (Fin.natAdd M.numComponents j) := by
  let L := (Knot.Link.ofPeriodOne (h.dottedLink d hd) (Equiv.refl _)).toSphere
  let Δ : Fin (M.numComponents + q) → ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    Fin.append (fun _ _ => Knot.stereoInv 0) fun j => Knot.stereoInv ∘ dotDisc P (d j)
  have hΔ : ∀ j, Δ (Fin.natAdd M.numComponents j) = Knot.stereoInv ∘ dotDisc P (d j) := fun j =>
    Fin.append_right _ _ j
  have hL : ∀ j t, L (Fin.natAdd M.numComponents j) t =
      Knot.stereoInv (P.dot 0 (d j) ((2 * Real.pi)⁻¹ * t)) := fun j t =>
    congrArg (fun c : ℝ → EuclideanSpace ℝ (Fin 3) => Knot.stereoInv (c ((2 * Real.pi)⁻¹ * t)))
      (h.dottedLink_curve_natAdd d hd j)
  have hdisc : IsSpanningDiscFamily L (range (Fin.natAdd M.numComponents)) Δ := by
    constructor
    · rintro _ ⟨j, rfl⟩
      have hs := contDiff_dotDisc P (d j)
      rw [hΔ]
      refine ⟨Knot.contMDiff_stereoInv.comp hs.contMDiff,
        Knot.stereoInv_injective.comp_injOn (injOn_dotDisc P (d j)), fun z hz => ?_, fun t => ?_⟩
      · rw [mfderiv_comp z (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
          (hs.contMDiff.mdifferentiable (by simp) z), mfderiv_eq_fderiv]
        exact (Knot.mfderiv_stereoInv_injective _).comp (fderiv_dotDisc_injective P (d j) hz)
      · rw [hL, ← dotDisc_exp]
        rfl
    · rintro _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hjk
      rw [hΔ, hΔ, image_comp, image_comp, disjoint_image_iff Knot.stereoInv_injective]
      refine disjoint_left.2 ?_
      rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hzw⟩
      have hw' := dotDisc_mem_over P (d k) hw
      rw [hzw] at hw'
      exact disjoint_left.1 (P.disjoint (hd.ne (ne_of_apply_ne _ hjk)))
        (dotDisc_mem_over P (d j) hz) hw'
  let D : KirbyDiagram :=
    { numComponents := M.numComponents + q
      link := ⟨L, Fin.append f 0⟩
      dotted := range (Fin.natAdd M.numComponents)
      framing_dotted := by
        rintro _ ⟨j, rfl⟩
        exact Fin.append_right f 0 j
      exists_discs := ⟨Δ, hdisc⟩ }
  exact ⟨D, Equiv.refl _, rfl, Fin.append_left f 0, rfl⟩

end Published3.Links.PlumbedDiagram
