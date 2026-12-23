/-
A slide read in coordinates about a circle.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.Detour
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Level.SameCurves
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.NodeSlide

/-!
# A slide read in coordinates

When coordinates near a square less a disc show one component of a framed link as the line below
the disc and another as its rim, a link in which the first component runs over the disc instead
draws a diagram related by moves.

## Main results

* `HandleCalculus.areMoveRelated_of_coordinates`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff
open Canon (SpatialFramedLink)

namespace HandleCalculus

open Cerf Detour

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private abbrev Model := (ℝ × ℝ) × ℝ

/-- A time in `[a, 1 - a]` has a window parameter of size at least `32 π a`. -/
theorem le_abs_windowX_of_mem {t a : ℝ} (ha : 0 ≤ a) (ht : t ∈ Icc a (1 - a)) :
    32 * π * a ≤ |windowX t| := by
  rw [windowX, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 32 * π)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_or_gt (round t) 0 with hn | hn
  · have : ((round t : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.1]
  · have : (1 : ℝ) ≤ ((round t : ℤ) : ℝ) := by exact_mod_cast hn
    rw [abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.2]

variable {U U' : SpatialFramedLink} {i j : Fin U.numComponents} {O : Set Model}
  {q₀ : Model → E3} {η : ℝ}

/-- **A slide in coordinates relates the diagrams** by moves, whatever the dots off the
component that moves. -/
theorem areMoveRelated_of_coordinates (hij : i ≠ j) (hO : IsOpen O) (hq : ContDiffOn ℝ ∞ q₀ O)
    (hqi : InjOn q₀ O) (hqd : ∀ p ∈ O, Injective (fderiv ℝ q₀ p)) (hη : 0 < η)
    (hplate : ∀ P ∈ plate η, ((P, 0) : Model) ∈ O)
    (hline : ∀ t, |windowX t| < 8 → ((windowX t, -3), (0 : ℝ)) ∈ O →
      U.curve i t = q₀ ((windowX t, -3), 0) ∧
      U.framing i t = fderiv ℝ q₀ ((windowX t, -3), 0) ((0, 1 / 8), 0))
    (hcirc : ∀ t, U.curve j t = q₀ ((cos (2 * π * t), sin (2 * π * t)), 0) ∧
      U.framing j t = fderiv ℝ q₀ ((cos (2 * π * t), sin (2 * π * t)), 0)
        ((cos (2 * π * t) / 8, sin (2 * π * t) / 8), 0))
    (hmeet : ∀ P ∈ plate η, ∀ l t, U.curve l t = q₀ (P, 0) →
      l = j ∨ (l = i ∧ |windowX t| ≤ 5))
    (e : Fin U.numComponents ≃ Fin U'.numComponents)
    (hkeep : ∀ l, l ≠ i → U'.curve (e l) = U.curve l ∧ U'.framing (e l) = U.framing l)
    (hgraph : ∀ t, |windowX t| < 5 →
      U'.curve (e i) t = q₀ ((windowX t, slideGraph (windowX t)), 0) ∧
      U'.framing (e i) t = fderiv ℝ q₀ ((windowX t, slideGraph (windowX t)), 0) ((0, 1 / 8), 0))
    (hfar : ∀ t, 5 ≤ |windowX t| →
      U'.curve (e i) t = U.curve i t ∧ U'.framing (e i) t = U.framing i t)
    {s : Set (Fin U.numComponents)} {s' : Set (Fin U'.numComponents)} (hi : i ∉ s)
    (hs : ∀ l, l ∈ s' ↔ e.symm l ∈ s) : AreMoveRelated U s U' s' := by
  let W₀ : ℝ → ℝ := fun ν => (5 + min ν 1) / (32 * π)
  let A : ℝ → Set E3 := fun ν => (⋃ l ∈ ({i, j}ᶜ : Set (Fin U.numComponents)),
    range (U.curve l)) ∪ U.curve i '' Icc (W₀ ν) (1 - W₀ ν)
  have hA : ∀ ν, 0 < ν → IsClosed (A ν) := fun ν _ =>
    ((toFinite _).isClosed_biUnion fun l _ =>
      ((U.periodic l).compact_of_continuous one_ne_zero (U.smooth l).continuous).isClosed).union
        (isCompact_Icc.image (U.smooth i).continuous).isClosed
  have hAq : ∀ ν, 0 < ν → ∀ P ∈ plate η, q₀ (P, 0) ∉ A ν := by
    intro ν hν P hP hm
    rcases hm with hm | ⟨x, hx, e'⟩
    · obtain ⟨l, hl, x, e'⟩ := mem_iUnion₂.1 hm
      rcases hmeet P hP l x e' with h | h
      exacts [hl (.inr h), hl (.inl h.1)]
    · rcases hmeet P hP i x e' with h | ⟨-, h⟩
      · exact hij h
      · have h1 := le_abs_windowX_of_mem (by positivity) hx
        simp only [W₀] at h1
        rw [mul_div_cancel₀ _ (by positivity)] at h1
        linarith [lt_min hν one_pos]
  obtain ⟨q, δ, ν, hch, hν, hjets, hbox, hext⟩ :=
    exists_isModelChart hO hq hqi hqd hη hplate hA hAq
  have hgr : ∀ (f : ℝ → ℝ), Profile f → ∀ X : ℝ, |X| < 5 → ((X, f X) : ℝ × ℝ) ∈ plate η :=
    fun f hf X hX => ⟨by linarith [hf.one_lt X], hX.le, (hf.abs_lt X).le⟩
  have hsite : IsSite U i j η δ q :=
    { chart := hch
      ne := hij
      line := fun X hX => by
        have hw : windowX (X / (32 * π)) = X := by simpa using windowX_add_int hX 0
        obtain ⟨h1, h2⟩ := hjets _ (hgr _ profile_line X hX)
        have h3 := hline (X / (32 * π)) (by rw [hw]; linarith)
          (by rw [hw]; exact hplate _ (hgr _ profile_line X hX))
        rw [hw] at h3
        rw [h1, h2]
        exact h3
      window := fun t hm => by
        by_contra h5
        rw [not_lt] at h5
        rcases lt_or_ge |windowX t| (5 + min ν 1) with h6 | h6
        · obtain ⟨hp, hnot⟩ := hext _ h5 (h6.trans_le (by gcongr; exact min_le_left _ _))
          refine hnot ?_
          rw [← (hline t (h6.trans_le (by linarith [min_le_right ν 1])) hp).1]
          exact hm
        · obtain ⟨n, htn⟩ := mem_middle_of_le_abs_windowX (t := t) (a := W₀ ν)
            (by rwa [mul_div_cancel₀ _ (by positivity)])
          refine disjoint_left.1 hbox hm (.inr ⟨_, htn, ?_⟩)
          simpa using (U.periodic i).sub_int_mul_eq n
      circle := fun t => by
        obtain ⟨h1, h2⟩ := hjets (cos (2 * π * t), sin (2 * π * t))
          ⟨by show 1 - η ≤ cos _ ^ 2 + sin _ ^ 2; rw [cos_sq_add_sin_sq]; linarith,
            (abs_cos_le_one _).trans (by norm_num), (abs_sin_le_one _).trans (by norm_num)⟩
        rw [h1, h2]
        exact hcirc t
      others := fun l h1 h2 t hm => disjoint_left.1 hbox hm
        (.inl (mem_iUnion₂.2 ⟨l, fun h => h.elim h1 fun h => h2 h, t, rfl⟩)) }
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine (hsite.areMoveRelated_slideGraph h0 hi).trans
    (areMoveRelated_of_isIsotopicVia (e := e)
      (isIsotopicVia_of_curve_eq (U := hsite.stage profile_slideGraph 0 h0) e (fun l => ?_)
        fun l => ?_) hs)
  all_goals change Fin U.numComponents at l
  · show U'.curve (e l) = hsite.stageCurve slideGraph 0 l
    rcases eq_or_ne l j with rfl | hj
    · rw [hsite.stageCurve_circle, hsite.circleCurve_zero.1]
      exact (hkeep l (Ne.symm hij)).1
    rcases eq_or_ne l i with rfl | hi'
    · rw [hsite.stageCurve_line]
      funext t
      rw [lineCurve]
      split_ifs with h5
      · rw [(hjets _ (hgr _ profile_slideGraph _ h5)).1]
        exact (hgraph t h5).1
      · exact (hfar t (not_lt.1 h5)).1
    · rw [hsite.stageCurve_of_ne _ _ hi' hj]
      exact (hkeep l hi').1
  · show U'.framing (e l) = hsite.stageField slideGraph 0 0 l
    rcases eq_or_ne l j with rfl | hj
    · rw [hsite.stageField_circle, hsite.circleCurve_zero.2]
      exact (hkeep l (Ne.symm hij)).2
    rcases eq_or_ne l i with rfl | hi'
    · rw [hsite.stageField_line]
      funext t
      rw [lineField]
      split_ifs with h5
      · rw [(hjets _ (hgr _ profile_slideGraph _ h5)).2,
          show lineVector 0 (windowX t) = ((0, 1 / 8), 0) by simp [lineVector]]
        exact (hgraph t h5).2
      · exact (hfar t (not_lt.1 h5)).2
    · rw [hsite.stageField_of_ne _ _ _ hi' hj]
      exact (hkeep l hi').2

end HandleCalculus

end
