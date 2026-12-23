/-
The integral of a framed string link and its push-off along a horizontal framing as a sum over the
words of a string picture.
-/
import Canon.Lemmas.Kontsevich.Milnor.Bridge
import Canon.Lemmas.Kontsevich.PushOff.Exponential
import Canon.Lemmas.Kontsevich.PushOff.Points

/-!
# The integral of a string link and its push-off as a sum over words

Let the string picture `M` present a framed string link with a horizontal framing. At decreasing
regular levels, a pairing of the string link with its push-off chooses a pair of edges at each
level, in any order and possibly an edge with itself. So the integral of the pair is the series of
the words of pairs of edges, whose letters are the forms of the chords between the edges.

## Main definitions

* `Kontsevich.PushOff.letterForm`: the function of the height of a pair of edges.

## Main results

* `Kontsevich.PushOff.finsum_pairings_eq_sum`: the sum over the pairings is a sum over words.
* `Kontsevich.PushOff.pushedTerm_eq_wordsTerm`: the integral of the pair is the series of the words.
-/

noncomputable section

namespace Kontsevich.PushOff

open Milnor Milnor.StringPicture MeasureTheory Set stringLinkIntegral Invariance

variable {m d : ℕ} {F : FramedTangleB m 0} {M : StringPicture m} {a b : Fin M.c → ℝ} {ε : ℝ}

/-- The function of the height of a pair of edges: at their common heights, the signed form of the
chord from the first edge to the push-off of the second one, divided by `4πi`. -/
def letterForm (F : FramedTangleB m 0) (M : StringPicture m) (a b : Fin M.c → ℝ) (ε : ℝ)
    (q : Fin M.c × Fin M.c) : ℝ → ℂ :=
  {t | M.Alive q.1 t ∧ M.Alive q.2 t}.indicator fun t =>
    (4 * (Real.pi : ℂ) * Complex.I)⁻¹ * (M.dir q.1 * M.dir q.2 * pushForm F M a b ε q t)

/-- At decreasing regular levels, the sum over the pairings with a given diagram is the sum over the
words with this diagram. -/
theorem finsum_pairings_eq_sum (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) {τ : Fin d → ℝ} (hτ : StrictAnti τ)
    (hreg : ∀ j, IsRegularLevel F.toTangleB (τ j)) (W : Fin m → List (Fin d × Bool)) :
    ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ d *
      ∑ᶠ P ∈ {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
          (∀ j, IsPairChord F.arc (pushed F ε) (τ j) (P j)) ∧ IsPairFeetOf P W},
        ∏ j, (sign F.arc (P j).1 * sign (pushed F ε) (P j).2 *
          pairForm F.arc (pushed F ε) (P j)) =
      ∑ w : Fin d → Fin M.c × Fin M.c with pairFeet M w = W,
        ∏ j, letterForm F M a b ε (w j) (τ j) := by
  classical
  set S : Finset (Fin d → Fin M.c × Fin M.c) := Finset.univ.filter fun w =>
    pairFeet M w = W ∧ ∀ j, M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j) with hS
  set Φ : (Fin d → Fin M.c × Fin M.c) → Fin d → (Fin m × ℝ) × (Fin m × ℝ) := fun w j =>
    (edgePoint M F.toTangleB a b (w j).1 (τ j), edgePoint M F.toTangleB a b (w j).2 (τ j)) with hΦ
  have himg : {P : Fin d → (Fin m × ℝ) × (Fin m × ℝ) |
      (∀ j, IsPairChord F.arc (pushed F ε) (τ j) (P j)) ∧ IsPairFeetOf P W} = Φ '' (S : Set _) := by
    ext P
    constructor
    · rintro ⟨hc, hD⟩
      have hex : ∀ j, ∃ e f : Fin M.c, M.Alive e (τ j) ∧ M.Alive f (τ j) ∧
          P j = (edgePoint M F.toTangleB a b e (τ j), edgePoint M F.toTangleB a b f (τ j)) := by
        intro j
        obtain ⟨h1, h2, h3, h4⟩ := hc j
        rw [height_pushed hF ε _ h2] at h4
        obtain ⟨e, he, hpe⟩ := hP.exists_edgePoint_eq hsurj (hreg j) h1 h3
        obtain ⟨f, hf, hpf⟩ := hP.exists_edgePoint_eq hsurj (hreg j) h2 h4
        exact ⟨e, f, he, hf, Prod.ext hpe.symm hpf.symm⟩
      choose e f he hf hq using hex
      have hPΦ : P = Φ fun j => (e j, f j) := funext hq
      refine ⟨fun j => (e j, f j), ?_, hPΦ.symm⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      rw [hPΦ] at hD
      exact ⟨Finset.mem_univ _, (isPairFeetOf_iff hP hmono hτ (fun j => ⟨he j, hf j⟩) W).1 hD,
        fun j => ⟨he j, hf j⟩⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨-, hD, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
      refine ⟨fun j => ⟨hP.edgePoint_mem (ha j).1, hP.edgePoint_mem (ha j).2,
        hP.arcHeight_edgePoint (ha j).1, ?_⟩, (isPairFeetOf_iff hP hmono hτ ha W).2 hD⟩
      rw [height_pushed hF ε _ (hP.edgePoint_mem (ha j).2)]
      exact hP.arcHeight_edgePoint (ha j).2
  have hinj : Set.InjOn Φ (S : Set _) := by
    intro w hw w' hw' h
    obtain ⟨-, -, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw)
    obtain ⟨-, -, ha'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hw')
    funext j
    have hj : Φ w j = Φ w' j := congrFun h j
    exact Prod.ext (hP.edgePoint_injective hmono (ha j).1 (ha' j).1 (congrArg Prod.fst hj))
      (hP.edgePoint_injective hmono (ha j).2 (ha' j).2 (congrArg Prod.snd hj))
  rw [himg, finsum_mem_image hinj, finsum_mem_coe_finset, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun w hw => ?_).trans (Finset.sum_subset (fun w hw => ?_)
    fun w hw hwS => ?_)
  · have h := (Finset.mem_filter.1 hw).2.2
    have h1 : ∀ j, letterForm F M a b ε (w j) (τ j) = (4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (sign F.arc (Φ w j).1 * sign (pushed F ε) (Φ w j).2 *
          pairForm F.arc (pushed F ε) (Φ w j)) := fun j => by
      rw [sign_mul_sign_mul_pairForm hF hP ε (h j).1 (h j).2]
      exact indicator_of_mem (s := {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}) (h j) _
    refine Eq.symm ((Finset.prod_congr rfl fun j _ => h1 j).trans ?_)
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2.1⟩
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (M.Alive (w j).1 (τ j) ∧ M.Alive (w j).2 (τ j)) := by
      by_contra h
      rw [not_exists_not] at h
      exact hwS (Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hw).2, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (indicator_of_notMem (s := {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}) hj _)

/-- The integral of a word over the decreasing sequences of regular levels is its integral over all
decreasing sequences. -/
theorem setIntegral_regular_letterForm (hP : M.PresentsBy F.toTangleB a b)
    (hsurj : Function.Surjective M.strand) (w : Fin d → Fin M.c × Fin M.c) :
    ∫ τ in {τ : Fin d → ℝ | StrictAnti τ ∧ ∀ j, IsRegularLevel F.toTangleB (τ j)},
        ∏ j, letterForm F M a b ε (w j) (τ j) = letterIntegral (letterForm F M a b ε) w := by
  refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_strictAnti d).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
  filter_upwards [measure_eq_zero_iff_ae_notMem.1
    (PresentsBy.volume_critical_eq_zero M F.toTangleB b d)] with τ hτ hmem
  obtain ⟨j, hj⟩ : ∃ j, ¬ IsRegularLevel F.toTangleB (τ j) := by
    by_contra hcon
    exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
  have hdead : ¬ M.Alive (w j).1 (τ j) := fun ha =>
    hj ((hP.isRegularLevel_iff hsurj (τ j)).2
      ⟨hP.mem_Ioo_of_alive ha, fun e _ he => hτ ⟨j, e, he.symm⟩⟩)
  exact Finset.prod_eq_zero (Finset.mem_univ j)
    (indicator_of_notMem (s := {t | M.Alive (w j).1 t ∧ M.Alive (w j).2 t}) (fun h => hdead h.1) _)

/-- The coefficient of a diagram in the integral of the pair is the sum of the integrals of the
words with this diagram. -/
theorem pairCoefficient_eq_sum (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (hint : ∀ q, Integrable (letterForm F M a b ε q))
    (W : Fin m → List (Fin d × Bool)) :
    pairCoefficient F.height F.arc (pushed F ε) d W =
      ∑ w : Fin d → Fin M.c × Fin M.c with pairFeet M w = W,
        letterIntegral (letterForm F M a b ε) w := by
  unfold pairCoefficient
  simp only [isPairLevel_iff hF]
  rw [← integral_const_mul, setIntegral_congr_fun (hP.measurableSet_regular hsurj d)
    fun τ hτ => finsum_pairings_eq_sum hF hP hmono hsurj hτ.1 hτ.2 W,
    integral_finsetSum _ fun w _ => (integrable_prod_letters hint w).integrableOn]
  exact Finset.sum_congr rfl fun w _ => setIntegral_regular_letterForm hP hsurj w

/-- **The integral of the pair as a series of words.** -/
theorem pushedTerm_eq_wordsTerm (hF : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, (F.arcFrame i s).2.2 = 0)
    (hP : M.PresentsBy F.toTangleB a b) (hmono : Monotone M.strand)
    (hsurj : Function.Surjective M.strand) (hint : ∀ q, Integrable (letterForm F M a b ε q))
    (d : ℕ) : pushedTerm F ε d = wordsTerm M (letterForm F M a b ε) d := by
  classical
  unfold pushedTerm pairTerm wordsTerm
  simp only [pairCoefficient_eq_sum hF hP hmono hsurj hint]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image (pairFeet M)) fun W hW => ?_]
  · rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image (pairFeet M))
      (g := pairFeet M) fun w _ => Finset.mem_image_of_mem _ (Finset.mem_univ w)]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← (Finset.mem_filter.1 hw).2, ofFeet_pairFeet]
  · by_contra h
    refine hW ?_
    dsimp only
    rw [Finset.sum_eq_zero fun w hw => absurd (Finset.mem_image.2 ⟨w, Finset.mem_univ w,
      (Finset.mem_filter.1 hw).2⟩) fun h' => h (Finset.mem_coe.2 h'), zero_smul]

end Kontsevich.PushOff

end
