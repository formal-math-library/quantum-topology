/-
The framed Kontsevich integral of a string link as the limit of the integrals of the string link and
its push-offs.
-/
import Canon.Lemmas.FurtherTheory.StringLinkIntegral.Convergence
import Canon.Lemmas.Kontsevich.Milnor.StringPictureExists
import Canon.Lemmas.Kontsevich.PushOff.FramedProduct
import Canon.Lemmas.Kontsevich.PushOff.FramingNumber
import Canon.Lemmas.Kontsevich.PushOff.WordLimit

/-!
# The limit of the integrals of a string link and its push-offs

Le and Murakami construct the framed Kontsevich integral from the chords that join a link to its
push-off along the framing, as the limit for small push-offs. For a string link with a horizontal
framing this limit exists, and it is the integral without framing times the exponentials of half of
the framing numbers times the isolated chords.

## Main results

* `Kontsevich.PushOff.tendsto_pushedTerm`: the limit.
* `Kontsevich.PushOff.tendsto_normalize_pushedTerm`: the limit with the correction at the maxima.
* `Kontsevich.PushOff.tendsto_stringLinkIntegral`: this limit is `Kontsevich.stringLinkIntegral`.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture Set Filter Topology MeasureTheory stringLinkIntegral Jacobi

variable {m : ℕ} {F : FramedTangleB m 0} {p : Fin m → ℝ}

/-- The combination of isolated chords, strand by strand. -/
theorem framingChord_eq_sum (M : StringPicture m) (φ : Fin M.c × Fin M.c → ℝ → ℂ) :
    framingChord M φ = ∑ i, (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, φ q t) •
      TangleSpace.chordCenter ℂ i := by
  have h : ∀ i, (∑ q with M.strand q.1 = i ∧ M.strand q.2 = i, ∫ t, φ q t) •
      TangleSpace.chordCenter ℂ i = ∑ q, if M.strand q.1 = i ∧ M.strand q.2 = i then
        (∫ t, φ q t) • TangleSpace.chordCenter ℂ i else 0 := fun i => by
    rw [Finset.sum_smul, Finset.sum_filter]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm, framingChord, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [letterValue]
  by_cases hq : M.strand q.1 = M.strand q.2
  · rw [if_pos hq, smul_neg, Finset.sum_eq_single (M.strand q.1)
      (fun i _ hi => if_neg fun h => hi h.1.symm) fun h => absurd (Finset.mem_univ _) h,
      if_pos ⟨rfl, hq.symm⟩]
    exact neg_neg _
  · rw [if_neg hq, smul_zero, neg_zero]
    exact (Finset.sum_eq_zero fun i _ => if_neg fun h => hq (h.1.trans h.2.symm)).symm

/-- **The framed Kontsevich integral is the limit of the integrals of a string link and its
push-offs** along a horizontal framing, as the push-offs shrink. -/
theorem tendsto_pushedTerm (hT : F.toTangleB.IsStringLink p) (hM : F.toTangleB.IsMorse)
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) {w : Fin m → ℤ}
    (hw : ∀ i, F.framingNumber i = w i) (d : ℕ)
    (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => f (pushedTerm F ε d)) (𝓝[>] 0) (𝓝 (f (framedTerm F.toTangleB w d))) := by
  obtain ⟨M, hMT, hML⟩ := exists_stringPicture hT hM
  obtain ⟨a, b, hP⟩ := StringPicture.presents_iff.1 hMT
  obtain ⟨C, hC, hform⟩ := hML.exists_hasFormBound
    (FurtherTheory.StringLinkIntegral.injective_ofReal_points hT)
  set X : Centre m := ∑ i, ((w i : ℂ) / 2) • TangleSpace.chordCenter ℂ i with hX
  have hframed := congrArg (PowerSeries.coeff d) (mk_framedTerm F.toTangleB w)
  have hpushed : ∀ᶠ ε in 𝓝[>] 0, pushedTerm F ε d = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal d,
      ((expTerm X q.1 : Centre m) : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) *
        TangleSpace.deframe ℂ univ (wordsTerm M (letterForm F M a b ε) q.2) := by
    filter_upwards [eventually_integrable_letterForm hF hP hM,
      eventually_all.2 fun i => eventually_sum_integral_letterForm hF hP hML hT i] with ε h1 h2
    have h3 := congrArg (PowerSeries.coeff d) (mk_wordsTerm h1)
    have h4 : framingChord M (letterForm F M a b ε) = X := by
      rw [framingChord_eq_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [h2 i, hw i, Complex.ofReal_intCast]
    rw [pushedTerm_eq_wordsTerm hF hP hML.strand_mono hML.strand_surj h1]
    simpa only [h4, expSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk] using h3
  simp only [expSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mk] at hframed
  rw [hframed, map_sum]
  refine (tendsto_finsetSum _ fun q _ => tendsto_deframe_wordsTerm hF hP hM hML hC.le hform q.2
    (f ∘ₗ LinearMap.mulLeft ℂ _)).congr' (hpushed.mono fun ε h => ?_)
  exact ((congrArg f h).trans (map_sum f _ _)).symm

/-- **The final integral of a string link is the limit of the integrals of the string link and its
push-offs**, corrected at the maxima. -/
theorem tendsto_normalize_pushedTerm (hT : F.toTangleB.IsStringLink p) (hM : F.toTangleB.IsMorse)
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) {w : Fin m → ℤ}
    (hw : ∀ i, F.framingNumber i = w i) (d : ℕ)
    (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => f ((List.finRange m).foldr
      (fun i y => stringLinkIntegral.normalize i (numMaxima F.toTangleB i) y) (pushedTerm F ε) d))
      (𝓝[>] 0) (𝓝 (f (stringLinkIntegral.term F.toTangleB w d))) := by
  unfold stringLinkIntegral.term
  induction List.finRange m generalizing d f with
  | nil => exact tendsto_pushedTerm hT hM hF hw d f
  | cons i l ih =>
    simp only [List.foldr_cons, stringLinkIntegral.normalize, map_sum]
    exact tendsto_finsetSum _ fun q _ => ih q.2 (f ∘ₗ TangleSpace.connSum ℂ _ i (Or.inl rfl)
      (humpPower (numMaxima F.toTangleB i) q.1))

/-- **The final framed Kontsevich integral** of a string link with a horizontal framing is the limit
of the integrals of the string link and its push-offs, corrected at the maxima of each strand. -/
theorem tendsto_stringLinkIntegral (hT : F.toTangleB.IsStringLink p) (hM : F.toTangleB.IsMorse)
    (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0) {w : Fin m → ℤ}
    (hw : ∀ i, F.framingNumber i = w i) (d : ℕ)
    (f : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => f ((List.finRange m).foldr
      (fun i y => joinAt i (Ring.inverse (framedIntegral.toFramed (integral hump)) ^
        numMaxima F.toTangleB i) y) (pushedTerm F ε) d))
      (𝓝[>] 0) (𝓝 (f (PowerSeries.coeff d (stringLinkIntegral F.toTangleB w :
        PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))))) := by
  rw [stringLinkIntegral, PowerSeries.coeff_mk]
  exact tendsto_normalize_pushedTerm hT hM hF hw d f

end Kontsevich.PushOff

end
