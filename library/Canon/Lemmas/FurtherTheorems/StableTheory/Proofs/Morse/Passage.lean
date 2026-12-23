/-
The levels of a function on a five-manifold on both sides of a critical value.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.LevelIsotopy
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.SaddleSlope
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.TubeExchange

/-!
# Passing a critical value

Levels of a function on a five-manifold over a space without a critical value between them are
equivalent.  If there is one critical point between them they differ by an exchange of tubes.

## Main results

* `FurtherTheorems.StableTheory.IsLevel.equiv_of_regular`: no critical value.
* `FurtherTheorems.StableTheory.IsSaddle.exists_passage`: one critical point.
-/

open Set Function Metric Filter BordismB
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.StableTheory

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (4 + 1)) X] [IsManifold (𝓡∂ (4 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (4 + 1)) X} {F : X → ℝ} {a b : ℝ} {A B : ClosedOrientedManifold 4}
  {α : ℝ × A.carrier → X} {β : ℝ × B.carrier → X} {ηa ηb : ℝ} {K : Type*} [TopologicalSpace K]

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (4 + 1)) ∞ X] in
/-- A constant does not change the differential. -/
theorem mfderiv_eq_of_eventually {g : X → ℝ} {x : X} {c : ℝ}
    (hF : MDifferentiableAt (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x) (h : ∀ᶠ y in 𝓝 x, g y = F y + c) :
    mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) g x = mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x := by
  have h1 := hF.hasMFDerivAt.add (hasMFDerivAt_const (I' := 𝓘(ℝ, ℝ)) c x)
  exact (h1.congr_of_eventuallyEq h).mfderiv.trans (add_zero _)

/-- **Levels without a critical value between them.** -/
theorem IsLevel.equiv_of_regular (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F) (hab : a ≤ b)
    (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hreg : ∀ x, F x ∈ Icc a b → mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hA : IsLevel o (fun x => F x - a) A α ηa) (hB : IsLevel o (fun x => F x - b) B β ηb)
    (G : C(X, K)) :
    (FourOver.ofClosed A (G.comp hA.incl)).Equiv (FourOver.ofClosed B (G.comp hB.incl)) := by
  let H : ℝ → X → ℝ := fun t x => F x - (a + t * (b - a))
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (4 + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry H) :=
    (hF.comp contMDiff_snd).sub (contMDiff_const.add (contMDiff_fst.mul contMDiff_const))
  have hm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → F x ∈ Icc a b := fun t ht x hx => by
    have h1 : F x = a + t * (b - a) := sub_eq_zero.1 hx
    rw [h1]
    constructor <;> nlinarith [ht.1, ht.2]
  have h0 : H 0 = fun x => F x - a := funext fun x => by simp [H]
  have h1 : H 1 = fun x => F x - b := funext fun x => by simp [H]
  obtain ⟨u, hu, hG⟩ := IsLevel.exists_diffeomorph_of_family hH
    (fun t ht x hx => hint x (hm t ht x hx)) (fun t ht x hx => by
      rw [mfderiv_eq_of_eventually (c := -(a + t * (b - a))) (hF.mdifferentiableAt (by simp))
        (Eventually.of_forall fun y => sub_eq_add_neg _ _)]
      exact hreg x (hm t ht x hx)) (h0 ▸ hA) (h1 ▸ hB) G
  exact equiv_ofClosed u hu hG

variable {p q : ℕ} {φ : OpenPartialHomeomorph X
    (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1)))} {e R : ℝ} {x₀ : X}

omit [CompactSpace X] [IsManifold (𝓡∂ (4 + 1)) ∞ X] in
/-- The levels of a function with a bump at a saddle are regular. -/
theorem IsSaddle.regular (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hreg : ∀ x, F x ∈ Icc a b → x ≠ x₀ → mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x ≠ 0)
    (h : IsSaddle 4 (fun y => F y - F x₀) φ R) (hs : x₀ ∈ φ.source) (h0 : φ x₀ = 0)
    (hsub : φ.source ⊆ F ⁻¹' Icc a b) (he : 0 < e) (heR : 6 * e < R) {t c : ℝ} (ht : |t| ≤ 1)
    (hc : c ∈ Icc a b) (hne : F x₀ - c + t * e ≠ 0) {x : X}
    (hx : F x - c + t * dent φ e R x = 0) : (𝓡∂ (4 + 1)).IsInteriorPoint x ∧
      mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) (fun y => F y - c + t * dent φ e R y) x ≠ 0 := by
  have hgs : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ fun y => F y - c + t * dent φ e R y :=
    (hF.sub contMDiff_const).add (contMDiff_const.mul h.contMDiff_dent)
  by_cases hxs : x ∈ φ.source
  · refine ⟨hint x (hsub hxs), h.mfderiv_ne_zero (a := F x₀ - c) he heR
      (hgs.mdifferentiableAt (by simp)) hxs (fun h1 => hne ?_) ht fun y _ => by ring⟩
    have h2 : x = x₀ := φ.injOn hxs hs (h1.trans h0.symm)
    have h3 : dent φ e R x₀ = e := by
      rw [dent, indicator_of_mem hs, h0, profile_eq h.pos]
      simp [sizeSq, h.pos.le]
    rw [← hx, h2, h3]
  · have h1 : ∀ᶠ y in 𝓝 x, dent φ e R y = 0 := by
      filter_upwards [h.isClosed_region.isOpen_compl.mem_nhds fun h1 => hxs h1.1] with y hy
      exact dent_eq_zero h.pos hy
    have h2 : F x ∈ Icc a b := by
      rw [h1.self_of_nhds, mul_zero, add_zero] at hx
      rwa [show F x = c by linarith]
    refine ⟨hint x h2, ?_⟩
    rw [mfderiv_eq_of_eventually (c := -c) (hF.mdifferentiableAt (by simp)) (by
      filter_upwards [h1] with y hy
      rw [hy]
      ring)]
    exact hreg x h2 fun h3 => hxs (h3 ▸ hs)

/-- The levels of a function with two bumps at a saddle are equivalent if the saddle point lies on
the same side of both. -/
theorem IsSaddle.equiv_of_side (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hreg : ∀ x, F x ∈ Icc a b → x ≠ x₀ → mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x ≠ 0)
    (h : IsSaddle 4 (fun y => F y - F x₀) φ R) (hs : x₀ ∈ φ.source) (h0 : φ x₀ = 0)
    (hsub : φ.source ⊆ F ⁻¹' Icc a b) (he : 0 < e) (heR : 6 * e < R) {t t' c c' : ℝ} (ht : |t| ≤ 1)
    (ht' : |t'| ≤ 1) (hc : c ∈ Icc a b) (hc' : c' ∈ Icc a b)
    (hpos : 0 < (F x₀ - c + t * e) * (F x₀ - c' + t' * e))
    (hA : IsLevel o (fun x => F x - c + t * dent φ e R x) A α ηa)
    (hB : IsLevel o (fun x => F x - c' + t' * dent φ e R x) B β ηb) (G : C(X, K)) :
    (FourOver.ofClosed A (G.comp hA.incl)).Equiv (FourOver.ofClosed B (G.comp hB.incl)) := by
  have hds := h.contMDiff_dent (e := e)
  let H : ℝ → X → ℝ := fun s x =>
    F x - (c + s * (c' - c)) + (t + s * (t' - t)) * dent φ e R x
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (4 + 1))) 𝓘(ℝ, ℝ) ∞ (uncurry H) :=
    ((hF.comp contMDiff_snd).sub (contMDiff_const.add (contMDiff_fst.mul contMDiff_const))).add
      ((contMDiff_const.add (contMDiff_fst.mul contMDiff_const)).mul (hds.comp contMDiff_snd))
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, H s x = 0 → (𝓡∂ (4 + 1)).IsInteriorPoint x ∧
      mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) (H s) x ≠ 0 := fun s ⟨hs0, hs1⟩ x hx => by
    rw [abs_le] at ht ht'
    refine h.regular hF hint hreg hs h0 hsub he heR (abs_le.2 ⟨?_, ?_⟩) ⟨?_, ?_⟩ (fun h1 => ?_) hx
    · nlinarith
    · nlinarith
    · nlinarith [hc.1, hc'.1]
    · nlinarith [hc.2, hc'.2]
    · have h2 : (1 - s) * (F x₀ - c + t * e) + s * (F x₀ - c' + t' * e) = 0 := by
        rw [← h1]
        ring
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hpos with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rcases hs0.lt_or_eq with h5 | h5
        · nlinarith [mul_pos h5 h4]
        · rw [← h5] at h2
          linarith
      · rcases hs0.lt_or_eq with h5 | h5
        · nlinarith [mul_neg_of_pos_of_neg h5 h4]
        · rw [← h5] at h2
          linarith
  have h1 : H 0 = fun x => F x - c + t * dent φ e R x := funext fun x => by simp [H]
  have h2 : H 1 = fun x => F x - c' + t' * dent φ e R x := funext fun x => by simp [H]
  obtain ⟨u, hu, hG⟩ := IsLevel.exists_diffeomorph_of_family hH (fun s hs x hx => (hm s hs x hx).1)
    (fun s hs x hx => (hm s hs x hx).2) (h1 ▸ hA) (h2 ▸ hB) G
  exact equiv_ofClosed u hu hG

/-- **Levels with one critical point between them.** -/
theorem IsSaddle.exists_passage (hF : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ F)
    (hint : ∀ x, F x ∈ Icc a b → (𝓡∂ (4 + 1)).IsInteriorPoint x)
    (hreg : ∀ x, F x ∈ Icc a b → x ≠ x₀ → mfderiv (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) F x ≠ 0)
    (hx₀ : F x₀ ∈ Ioo a b) (h : IsSaddle 4 (fun y => F y - F x₀) φ R) (hs : x₀ ∈ φ.source)
    (h0 : φ x₀ = 0) (hsub : φ.source ⊆ F ⁻¹' Icc a b) (hA : IsLevel o (fun x => F x - a) A α ηa)
    (hB : IsLevel o (fun x => F x - b) B β ηb) (G : C(X, K)) :
    ∃ A' B' : FourOver K, (FourOver.ofClosed A (G.comp hA.incl)).Equiv A' ∧
      IsTubeStep p q A' B' ∧ B'.Equiv (FourOver.ofClosed B (G.comp hB.incl)) := by
  have hR := h.pos
  set e := R / 12 with he
  have he0 : 0 < e := by positivity
  have heR : 6 * e < R := by linarith
  have hr : 0 < √R / 4 := by positivity
  have hrR : 3 * (e + 2 * (√R / 4) ^ 2) ≤ R := by
    rw [div_pow, Real.sq_sqrt hR.le]
    linarith
  have hab : F x₀ ∈ Icc a b := ⟨hx₀.1.le, hx₀.2.le⟩
  have hlevel : ∀ t : ℝ, |t| = 1 → ∃ (L : ClosedOrientedManifold 4) (γ : ℝ × L.carrier → X) (η : ℝ),
      IsLevel o (fun x => F x - F x₀ + t * dent φ e R x) L γ η := fun t ht => by
    have hsm : ContMDiff (𝓡∂ (4 + 1)) 𝓘(ℝ, ℝ) ∞ fun x => F x - F x₀ + t * dent φ e R x :=
      (hF.sub contMDiff_const).add (contMDiff_const.mul h.contMDiff_dent)
    have hδ : 0 < min (F x₀ - a) (b - F x₀) := lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2])
    refine exists_isLevel o hsm hδ (isClosed_le hsm.continuous.abs continuous_const).isCompact
      (fun x hx => ?_) fun x hx =>
        (h.regular hF hint hreg hs h0 hsub he0 heR ht.le hab ?_ hx).2
    · by_cases hxs : x ∈ φ.source
      · exact hint x (hsub hxs)
      · rw [dent, indicator_of_notMem hxs, mul_zero, add_zero, abs_le] at hx
        have h1 := min_le_left (F x₀ - a) (b - F x₀)
        have h2 := min_le_right (F x₀ - a) (b - F x₀)
        exact hint x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [sub_self, zero_add]
      exact mul_ne_zero (fun h1 => by rw [h1, abs_zero] at ht; exact zero_ne_one ht) he0.ne'
  obtain ⟨L, γ, η, hL⟩ := hlevel 1 abs_one
  obtain ⟨L', γ', η', hL'⟩ := hlevel (-1) (by rw [abs_neg, abs_one])
  have h1 : ∀ c, (fun x => F x - c) = fun x => F x - c + 0 * dent φ e R x := fun c =>
    funext fun x => by ring
  have h2 : (fun x => F x - F x₀ + 1 * dent φ e R x) = fun x => F x - F x₀ + dent φ e R x :=
    funext fun x => by ring
  have h3 : (fun x => F x - F x₀ + -1 * dent φ e R x) = fun x => F x - F x₀ - dent φ e R x :=
    funext fun x => by ring
  refine ⟨FourOver.ofClosed L (G.comp hL.incl), FourOver.ofClosed L' (G.comp hL'.incl),
    h.equiv_of_side hF hint hreg hs h0 hsub he0 heR (by simp) (by simp)
      (left_mem_Icc.2 (hab.1.trans hab.2)) hab ?_ (h1 a ▸ hA) hL G,
    h.isTubeStep (h2 ▸ hL) (h3 ▸ hL') he0 hr hrR G,
    h.equiv_of_side hF hint hreg hs h0 hsub he0 heR (by simp) (by simp) hab
      (right_mem_Icc.2 (hab.1.trans hab.2)) ?_ hL' (h1 b ▸ hB) G⟩
  · nlinarith [hx₀.1, mul_pos (sub_pos.2 hx₀.1) he0]
  · nlinarith [hx₀.2, mul_pos (sub_pos.2 hx₀.2) he0]

end FurtherTheorems.StableTheory
