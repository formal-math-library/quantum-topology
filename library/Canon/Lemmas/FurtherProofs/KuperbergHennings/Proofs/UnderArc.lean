/-
The images of the vertical lines of the page under the monodromy of a framed pure braid.
-/
import Canon.Lemmas.Analysis.Sard
import Canon.Lemmas.Khovanov.FrontBound.OfPlane
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.PageFlow

/-!
# The arcs of a planar open book

The page of the open book of a framed pure braid is a disc with holes about the slots.  The vertical
lines above the slots are arcs from the holes to the outer circle.  The monodromy carries parallel
lines to arcs which, for almost every distance between the lines, cross the vertical lines above
the slots transversely.

## Main definitions

* `FurtherProofs.KuperbergHennings.underArc w κ x`: the image of the vertical line at `x`.

## Main results

* `exists_shift`: the lines at almost all small distances from the slots have images which are
  transverse to the vertical lines through the slots.
* `finite_crossings`: they meet these lines in finitely many points.
-/

open scoped ContDiff Topology
open Complex (I)
open Filter Set DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ)

/-- The image under the monodromy of the vertical line of the points with the real part `x`. -/
def underArc (x s : ℝ) : ℂ :=
  framedMonodromy w κ (x + s * I)

variable {w κ}

theorem underArc_eq_pageFlow (x s : ℝ) : underArc w κ x s = pageFlow w κ 1 (x + s * I) :=
  (pageFlow_one w κ _).symm

theorem contDiff_column {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x s : E → ℝ}
    (hx : ContDiff ℝ ∞ x) (hs : ContDiff ℝ ∞ s) : ContDiff ℝ ∞ fun y => (x y : ℂ) + s y * I :=
  (Complex.ofRealCLM.contDiff.comp hx).add ((Complex.ofRealCLM.contDiff.comp hs).mul
    contDiff_const)

/-- The image of a line is smooth. -/
theorem contDiff_underArc (x : ℝ) : ContDiff ℝ ∞ (underArc w κ x) := by
  rw [show underArc w κ x = fun s : ℝ => pageFlow w κ 1 (x + s * I) from
    funext fun s => underArc_eq_pageFlow x s]
  exact contDiff_pageFlow contDiff_const (contDiff_column contDiff_const contDiff_id)

theorem hasDerivAt_column (x s : ℝ) : HasDerivAt (fun s : ℝ => (x : ℂ) + s * I) I s := by
  simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I).const_add (x : ℂ)

/-- The velocity of the image of a line along the flow. -/
theorem hasDerivAt_pageFlow_column (t x s : ℝ) :
    HasDerivAt (fun s : ℝ => pageFlow w κ t (x + s * I))
      (fderiv ℝ (pageFlow w κ t) (x + s * I) I) s :=
  (((contDiff_pageFlow contDiff_const contDiff_id).differentiable
    (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_column x s)

/-- The differentials of the flow are injective. -/
theorem fderiv_pageFlow_ne_zero (t : ℝ) (p : ℂ) {v : ℂ} (hv : v ≠ 0) :
    fderiv ℝ (pageFlow w κ t) p v ≠ 0 := fun h => by
  have hdet := det_fderiv_pageFlow_pos (w := w) (κ := κ) t p
  refine hdet.ne' ?_
  exact LinearMap.det_eq_zero_iff_ker_ne_bot.2 fun hk => hv (by
    have : v ∈ LinearMap.ker (fderiv ℝ (pageFlow w κ t) p : ℂ →ₗ[ℝ] ℂ) := h
    rwa [hk] at this)

theorem deriv_underArc (x s : ℝ) :
    deriv (underArc w κ x) s = fderiv ℝ (pageFlow w κ 1) (x + s * I) I := by
  rw [← (hasDerivAt_pageFlow_column 1 x s).deriv]
  exact congrArg (fun f => deriv f s) (funext fun s => underArc_eq_pageFlow x s)

/-- The image of a line is immersed. -/
theorem deriv_underArc_ne_zero (x s : ℝ) : deriv (underArc w κ x) s ≠ 0 := by
  rw [deriv_underArc]
  exact fderiv_pageFlow_ne_zero 1 _ Complex.I_ne_zero

/-- Above and below the box the monodromy fixes the line. -/
theorem underArc_of_one_le {x s : ℝ} (h : 1 ≤ |s|) : underArc w κ x s = x + s * I := by
  rw [underArc_eq_pageFlow, pageFlow_of_one_le (by simpa using h)]

/-- Near a slot the monodromy of a pure braid fixes the line. -/
theorem underArc_of_near (hw : Braid.strandPerm w = 1) (k : Fin n) {x s : ℝ}
    (h : ‖((x - k.val : ℝ) : ℂ) + s * I‖ ≤ 1 / 15) : underArc w κ x s = x + s * I := by
  refine framedMonodromy_of_near κ hw (k := k) ?_
  rwa [show (x : ℂ) + s * I - k.val = ((x - k.val : ℝ) : ℂ) + s * I by push_cast; ring]

/-- A point of the image of a line determines the line and the point. -/
theorem eq_of_underArc_eq {x x' s s' : ℝ} (h : underArc w κ x s = underArc w κ x' s') :
    x = x' ∧ s = s' := by
  have := framedMonodromy_injective κ h
  exact ⟨by simpa using congrArg Complex.re this, by simpa using congrArg Complex.im this⟩

/-- **The lines at almost all small distances from the slots** have images which are transverse to
the vertical lines through the slots. -/
theorem exists_shift (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d, 0 < d ∧ d < ε ∧ ∀ (k j : Fin n) (s : ℝ), (underArc w κ (k.val + d) s).re = j.val →
      (deriv (underArc w κ (k.val + d)) s).re ≠ 0 := by
  let g : ℂ → ℂ := fun q => holeTurn κ (-1) (turnInv w w.length q)
  have hg : ContDiff ℝ ∞ g := (contDiff_holeTurn κ).comp
    ((contDiff_turnInv w contDiff_const contDiff_id).prodMk contDiff_const)
  have hgl : ∀ p, g (pageFlow w κ 1 p) = p := fun p => by
    rw [pageFlow, mul_one]
    exact (congrArg _ (turnInv_turn w _ _)).trans (holeTurn_neg κ 1 p)
  let f : Fin n → ℝ → ℝ := fun j s => (g (j.val + s * I)).re
  have hf : ∀ j, ContDiff ℝ ∞ (f j) := fun j => by
    have := Complex.reCLM.contDiff.comp (hg.comp (contDiff_column (E := ℝ)
      (contDiff_const (c := (j.val : ℝ))) contDiff_id))
    simpa [f, Function.comp_def] using this
  have hnull : MeasureTheory.volume (⋃ (k : Fin n) (j : Fin n),
      (fun d : ℝ => k.val + d) ⁻¹' (f j '' {s | s ∈ univ ∧ fderiv ℝ (f j) s = 0})) = 0 := by
    refine MeasureTheory.measure_iUnion_null fun k => MeasureTheory.measure_iUnion_null fun j => ?_
    rw [MeasureTheory.measure_preimage_add]
    exact Sard.volume_image_setOf_fderiv_eq_zero isOpen_univ (hf j).contDiffOn
  have hpos : MeasureTheory.volume (Ioo 0 ε) ≠ 0 := by simpa using hε
  obtain ⟨d, hd, hd'⟩ : ∃ d ∈ Ioo 0 ε, d ∉ ⋃ (k : Fin n) (j : Fin n),
      (fun d : ℝ => k.val + d) ⁻¹' (f j '' {s | s ∈ univ ∧ fderiv ℝ (f j) s = 0}) := by
    by_contra hcon
    push Not at hcon
    exact hpos (MeasureTheory.measure_mono_null hcon hnull)
  refine ⟨d, hd.1, hd.2, fun k j s hs h0 => hd' (mem_iUnion₂.2 ⟨k, j,
    (underArc w κ (k.val + d) s).im, ⟨mem_univ _, ?_⟩, ?_⟩)⟩
  all_goals
    set p : ℂ := ((k.val + d : ℝ) : ℂ) + s * I with hpdef
    have hp : (j.val : ℂ) + ((underArc w κ (k.val + d) s).im : ℝ) * I = pageFlow w κ 1 p := by
      rw [← underArc_eq_pageFlow]
      exact Complex.ext (by simpa using hs.symm) (by simp)
  · rw [deriv_underArc, ← hpdef] at h0
    have hcI : fderiv ℝ (pageFlow w κ 1) p I = (fderiv ℝ (pageFlow w κ 1) p I).im • I :=
      Complex.ext (by simpa using h0) (by simp)
    have hc0 : (fderiv ℝ (pageFlow w κ 1) p I).im ≠ 0 := fun h =>
      fderiv_pageFlow_ne_zero (w := w) (κ := κ) 1 p Complex.I_ne_zero (by rw [hcI, h, zero_smul])
    have hcomp : fderiv ℝ g (pageFlow w κ 1 p) (fderiv ℝ (pageFlow w κ 1) p I) = I := by
      have h1 : HasFDerivAt (g ∘ pageFlow w κ 1)
          ((fderiv ℝ g (pageFlow w κ 1 p)).comp (fderiv ℝ (pageFlow w κ 1) p)) p :=
        ((hg.differentiable (by simp)) _).hasFDerivAt.comp p
          (((contDiff_pageFlow contDiff_const contDiff_id).differentiable (by simp)) _).hasFDerivAt
      rw [show g ∘ pageFlow w κ 1 = id from funext hgl] at h1
      exact congrArg (fun L : ℂ →L[ℝ] ℂ => L I) (h1.unique (hasFDerivAt_id p))
    rw [hcI, map_smul] at hcomp
    have hz : (fderiv ℝ g (pageFlow w κ 1 p) I).re = 0 := by
      have h1 := congrArg Complex.re hcomp
      rw [Complex.smul_re, Complex.I_re, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left hc0
    have hd0 : HasDerivAt (f j) (fderiv ℝ g (pageFlow w κ 1 p) I).re
        (underArc w κ (k.val + d) s).im := by
      have h1 : HasFDerivAt g (fderiv ℝ g (pageFlow w κ 1 p))
          (((j.val : ℝ) : ℂ) + ((underArc w κ (k.val + d) s).im : ℝ) * I) := by
        rw [Complex.ofReal_natCast, hp]
        exact ((hg.differentiable (by simp)) _).hasFDerivAt
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
        (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((j.val : ℝ) : ℂ) + s * I) _ h1
          (hasDerivAt_column (j.val : ℝ) (underArc w κ (k.val + d) s).im))
    rw [hz] at hd0
    simpa using hd0.hasFDerivAt.fderiv
  · change (g _).re = _
    rw [hp, hgl]
    simp [hpdef]

/-- Images of lines which are transverse to the vertical lines through the slots meet them in
finitely many points. -/
theorem finite_crossings {d : ℝ} (hd : 0 < d) (hd1 : d < 1) (h : ∀ (k j : Fin n) (s : ℝ),
    (underArc w κ (k.val + d) s).re = j.val → (deriv (underArc w κ (k.val + d)) s).re ≠ 0)
    (k j : Fin n) : {s : ℝ | (underArc w κ (k.val + d) s).re = j.val}.Finite := by
  have hdf : ∀ t, HasDerivAt (fun s => (underArc w κ (k.val + d) s).re - j.val)
      (deriv (underArc w κ (k.val + d)) t).re t := fun t =>
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
      (((contDiff_underArc (k.val + d)).differentiable (by simp)) t).hasDerivAt).sub_const _
  refine (Diagram.finite_zeros_Icc hdf (fun t ht => h k j t (sub_eq_zero.1 ht)) (-1) 1).subset
    fun s hs => ⟨abs_le.1 ?_, sub_eq_zero.2 hs⟩
  by_contra hcon
  have hs' : (underArc w κ (k.val + d) s).re = j.val := hs
  rw [underArc_of_one_le (not_le.1 hcon).le] at hs'
  have h1 : (k.val : ℝ) + d = j.val := by simpa using hs'
  rcases lt_trichotomy j.val k.val with h2 | h2 | h2
  · have : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast h2
    linarith
  · rw [h2] at h1
    linarith
  · have : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h2
    linarith

end FurtherProofs.KuperbergHennings

end
