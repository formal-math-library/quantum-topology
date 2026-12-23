/-
The movie of the spun annulus of a knot in top-standard position.
-/
import Canon.Lemmas.Knot.Concordance.UpsideDown
import Canon.Lemmas.Knot.RibbonMovie
import Canon.Lemmas.Knot.SpunAnnulusSum
import Canon.Lemmas.Knot.SpunRibbon
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The movie of the spun annulus

The spun annulus of a knot in top-standard position runs from the sum of the knot and its
reflection to a round circle.  Turned upside down it has no maxima, and it has as many saddles as
the first coordinate of the knot has local maxima in the window, if that coordinate is Morse
there.  So its movie is one of a ribbon concordance from the unknot to the sum.

## Main results

* `Knot.exists_planeMovie_of_topStandard`: the movie.
-/

open Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Knot

/-- A function whose height turned upside down has a minimum has a maximum there. -/
private theorem not_isMaxAt_flipHeight {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (h : ¬ IsMinAt g (flipStrip p)) : ¬ IsMaxAt (flipHeight g) p := fun hp => by
  refine h ⟨(fderiv_flipHeight_eq_zero_iff (hg.differentiable (by simp)) p).1 hp.1, fun v hv => ?_⟩
  have hv' : flipStripL v ≠ 0 := fun h0 => hv (by rw [← flipStripL_flipStripL v, h0, map_zero])
  have h2 := hp.2 _ hv'
  rw [fderiv_fderiv_flipHeight hg, flipStripL_flipStripL] at h2
  linarith

/-- A saddle of a height turned upside down is one of the height. -/
private theorem isSaddleAt_of_flipHeight {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (hp : IsSaddleAt (flipHeight g) p) : IsSaddleAt g (flipStrip p) := by
  obtain ⟨h0, ⟨v, hv⟩, w, hw⟩ := hp
  rw [fderiv_fderiv_flipHeight hg] at hv hw
  exact ⟨(fderiv_flipHeight_eq_zero_iff (hg.differentiable (by simp)) p).1 h0,
    ⟨flipStripL w, by linarith⟩, flipStripL v, by linarith⟩

/-- A height turned upside down has non-degenerate critical points if the height has. -/
private theorem injective_flipHeight {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {p : ℝ × ℝ}
    (h : Function.Injective (fderiv ℝ (fderiv ℝ g) (flipStrip p))) :
    Function.Injective (fderiv ℝ (fderiv ℝ (flipHeight g)) p) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h2 : fderiv ℝ (fderiv ℝ g) (flipStrip p) (flipStripL v) = 0 := by
    refine ContinuousLinearMap.ext fun w => ?_
    have h3 : fderiv ℝ (fderiv ℝ (flipHeight g)) p v (flipStripL w) = 0 := by rw [hv]; rfl
    rw [fderiv_fderiv_flipHeight hg, flipStripL_flipStripL] at h3
    simpa using h3
  rw [← flipStripL_flipStripL v, (injective_iff_map_eq_zero _).1 h _ h2, map_zero]

open Annulus in
/-- **The movie of the spun annulus of a knot in top-standard position.**  If the first
coordinate of the knot is Morse in the window and has at most `m` local maxima there, a movie
without deaths, with at most `m` saddles, runs from an unknot to the sum of the knot and its
reflection. -/
theorem exists_planeMovie_of_topStandard
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {b₁ b₂ r₀ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hb₂ : b₂ < 1) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hstd : ∀ s, ¬(Real.cos s < 0 ∧ b₁ < Real.sin s ∧ Real.sin s < b₂) → k 0 s = unknotCurve s)
    (hslab : ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
      -r₀ < (k 0 s) 0 ∧ (k 0 s) 0 < 0)
    (hnd : ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
      deriv (fun t => (k 0 t) 0) s = 0 → deriv (deriv fun t => (k 0 t) 0) s ≠ 0)
    {m : ℕ} (hm : {s | s ∈ Ico 0 (2 * Real.pi) ∧ Real.cos s < 0 ∧ b₁ < Real.sin s ∧
      Real.sin s < b₂ ∧ IsLocalMax (fun t => (k 0 t) 0) s}.encard ≤ m) :
    ∃ (S U : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1),
      IsSumPosition (k 0) (SliceSum.reflect k 0) (S 0) ∧ U.IsotopicB unknot ∧
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨1, D₁⟩ ∧ D₀.IsDiagramOf U ∧
      D₁.IsDiagramOf S ∧ M.euler = 0 ∧ M.IsConnected ∧ (∀ i a, ∃ b, (M.step i).Rel a b) ∧
      Nat.card {i // (M.step i).euler = -1} ≤ m := by
  obtain ⟨Ξ, Y, Z, hA, key⟩ := exists_spinArc k hb₁ hb hb₂ hr₀ hr₁ hstd hslab
  -- near the window the first coordinate is that of the arc
  have hev : ∀ s, Real.cos s < 0 →
      (fun t => (k 0 t) 0) =ᶠ[𝓝 s] fun t => Ξ (Real.sin t) * Real.cos t := fun s hs =>
    Filter.eventually_of_mem ((isOpen_lt Real.continuous_cos continuous_const).mem_nhds hs)
      fun t ht => by simp [key t (le_of_lt ht)]
  have hcos : ∀ s ∈ Ioo (Real.pi / 2) Real.pi, Real.cos s < 0 := fun s hs =>
    Real.cos_neg_of_pi_div_two_lt_of_lt hs.1 (by linarith [hs.2, Real.pi_pos])
  -- the local maxima in the window
  have hn : {s | s ∈ Ioo (Real.pi / 2) Real.pi ∧ b₁ < Real.sin s ∧ Real.sin s < b₂ ∧
      deriv (fun s => Ξ (Real.sin s) * Real.cos s) s = 0 ∧
        deriv (deriv fun s => Ξ (Real.sin s) * Real.cos s) s < 0}.encard ≤ m := by
    refine (encard_le_encard ?_).trans hm
    rintro s ⟨hs, hw₁, hw₂, hx, hx'⟩
    have he := hev s (hcos s hs)
    exact ⟨⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩, hcos s hs, hw₁, hw₂,
      isLocalMax_of_deriv_deriv_neg (by rw [he.deriv.deriv_eq]; exact hx')
        (by rw [he.deriv_eq, hx])
        ((contDiff_euclidean.1 (k.contDiff 0) 0).continuous.continuousAt)⟩
  obtain ⟨F, r, hr, hF, hper, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hheight, hinj, hfd, hcrit, hsad⟩ :=
    hA.exists_morseAnnulus (fun s hs hw₁ hw₂ hx => by
      have he := hev s (hcos s hs)
      rw [← he.deriv.deriv_eq]
      exact hnd s (hcos s hs) hw₁ hw₂ (by rw [he.deriv_eq, hx])) hn
  obtain ⟨S, hsum, hSform⟩ := exists_isSumPosition_of_topStandard k hb₁ hb hb₂ hstd hslab key
  obtain ⟨U, hU, hUf⟩ := Link.exists_isotopic_smul unknot hr
  have hUform : ∀ t, U 0 t = !₂[r * Real.cos t, r * Real.sin t, 0] := by
    intro t
    rw [hUf]
    ext i
    fin_cases i <;> simp [unknot, unknotCurve]
  have hC : IsConcordance S U F :=
    ⟨contMDiff_of_contDiff hF, hper, ⟨ε₀, hε₀, fun t u hu => by rw [h0 t u hu, hSform]⟩,
      ⟨ε₁, hε₁, fun t u hu => by rw [h1 t u hu, hUform]⟩, hheight, hinj,
      fun p => injective_mfderiv_of_injective_fderiv (hF.differentiable (by simp) p) (hfd p)⟩
  have hgs : ContDiff ℝ ∞ fun q => (F q).2 := contDiff_snd.comp hF
  have hcrit' : ∀ p, fderiv ℝ (flipHeight fun q => (F q).2) p = 0 →
      Function.Injective (fderiv ℝ (fderiv ℝ (flipHeight fun q => (F q).2)) p) ∧
        ¬ IsMaxAt (flipHeight fun q => (F q).2) p := fun p hp =>
    have h := hcrit _ ((fderiv_flipHeight_eq_zero_iff (hgs.differentiable (by simp)) p).1 hp)
    ⟨injective_flipHeight hgs h.1, not_isMaxAt_flipHeight hgs h.2⟩
  obtain ⟨F', hF', hM, hsub⟩ := hC.symm.exists_isMorseHeight_of_nondegenerate (by
    rw [snd_rescale_neg_one]
    exact fun p hp => (hcrit' p hp).1)
  simp only [snd_rescale_neg_one] at hsub
  obtain ⟨M, D₀, D₁, hrest⟩ := hF'.exists_planeMovie_of_forall_not_isMaxAt hM
    (fun p hp => by
      obtain ⟨hc, h2⟩ := hsub p hp.1
      exact (hcrit' p hc).2 ⟨hc, h2 ▸ hp.2⟩)
    (k := m) (by
      refine le_trans (Set.encard_le_encard_of_injOn (f := flipStrip) ?_
        fun p _ q _ h => by rw [← flipStrip_flipStrip p, h, flipStrip_flipStrip]) hsad
      rintro p ⟨hpI, hp0, hp2⟩
      obtain ⟨hc, h2⟩ := hsub p hp0
      exact ⟨hpI, isSaddleAt_of_flipHeight hgs ⟨hc, h2 ▸ hp2⟩⟩)
  exact ⟨S, U, M, D₀, D₁, hsum, hU.symm, hrest⟩

end Knot
