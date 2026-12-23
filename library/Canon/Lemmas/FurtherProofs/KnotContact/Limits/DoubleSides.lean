/-
The ends of a disc determine the sides of its boundary.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Sides

/-!
# The sides of the boundary of a disc

A disc whose ends are those of a disc with a second positive puncture has its boundary on the
conormal of the knot left of this puncture, and on the fibre right of it: it is such a disc, too.

## Main results

* `KnotContact.Compactness.IsFramedSetting.fst_curve_ne`: pure chords are on the torus.
* `KnotContact.Compactness.IsDoubleDisc.fst_curve`: the chord at the second positive puncture.
* `KnotContact.Compactness.IsEndDisc.isDoubleDisc`: discs with these ends.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact.Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T T₁ : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {k l : ℕ}
  {b : Fin k → ℝ} {b₁ : Fin l → ℝ} {b' b₁' : ℝ} {c c₁ f : ι} {e : Fin k → ι} {e₁ : Fin l → ι}
  {w w₁ : ℂ → Phase}

/-- Pure chords begin and end on the torus. -/
theorem IsFramedSetting.fst_curve_ne (h : IsFramedSetting 𝒯 L R V F) {i : ι} (hi : IsPure K V i) :
    ((F i).curve 0).1 ≠ p ∧ ((F i).curve Real.pi).1 ≠ p := by
  have h1 (t : ℝ) (ht : t ≠ 0) : ((F i).curve (t : ℂ).arg).1 ≠ p := by
    obtain ⟨-, s, hs, -⟩ := hi t ht
    rw [← (h.curve_eq i t (by simp [upperHalf]) (Complex.ofReal_ne_zero.2 ht)).2]
    exact hs ▸ S.ne s
  exact ⟨by simpa using h1 1 one_ne_zero, by simpa using h1 (-1) (neg_ne_zero.2 one_ne_zero)⟩

/-- The chord at the second positive puncture ends on the torus, and begins on the fibre. -/
theorem IsDoubleDisc.fst_curve (h : IsFramedSetting 𝒯 L R V F)
    (hw : IsDoubleDisc K p T L R V b b' c e f w) :
    ((F f).curve 0).1 = p ∧ ((F f).curve Real.pi).1 ≠ p := by
  have h1 := (h.isFramedDisc hw.2.1).tendsto_left_right (Fin.last k)
  rw [Fin.snoc_last, Fin.snoc_last] at h1
  constructor
  · refine isClosed_singleton.mem_of_tendsto ((continuous_fst.tendsto _).comp h1.2) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : b' < t)
    exact (hw.2.2.right t (by simpa using ht) fun i =>
      ((hw.1.monotone (Fin.le_last i)).trans_lt (by simpa using ht)).ne').1
  · have h2 : ∀ᶠ t in 𝓝[<] b', ∀ i, t ≠ (Fin.snoc b b' : Fin (k + 1) → ℝ) i :=
      eventually_all.2 fun i => by
        obtain rfl | hi := eq_or_ne i (Fin.last k)
        · filter_upwards [self_mem_nhdsWithin] with t (ht : t < b')
          simpa using ht.ne
        · have h3 := hw.1.injective.ne hi
          rw [Fin.snoc_last] at h3
          exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h3.symm)
    refine S.fst_ne_of_tendsto ?_ h1.1
    filter_upwards [h2, self_mem_nhdsWithin] with t ht (ht' : t < b')
    exact hw.2.2.left t (by simpa using ht') ht

/-- So does the chord at infinity. -/
theorem IsDoubleDisc.fst_curve_top (h : IsFramedSetting 𝒯 L R V F)
    (hw : IsDoubleDisc K p T L R V b b' c e f w) :
    ((F c).curve 0).1 = p ∧ ((F c).curve Real.pi).1 ≠ p := by
  have h1 := (h.isFramedDisc hw.2.1).tendsto_atBot_atTop
  constructor
  · refine isClosed_singleton.mem_of_tendsto ((continuous_fst.tendsto _).comp h1.2) ?_
    filter_upwards [eventually_gt_atTop b'] with t ht
    exact (hw.2.2.right t (by simpa using ht) fun i =>
      ((hw.1.monotone (Fin.le_last i)).trans_lt (by simpa using ht)).ne').1
  · refine S.fst_ne_of_tendsto ?_ h1.1
    filter_upwards [eventually_all.2 fun i => eventually_lt_atBot
      ((Fin.snoc b b' : Fin (k + 1) → ℝ) i)] with t ht
    exact hw.2.2.left t (ht _) fun i => (ht i).ne

/-- **The ends determine the sides.**  A disc with pure chords at all punctures but the last one is
a disc with a second positive puncture if the chord there ends on the torus and begins on the
fibre. -/
theorem IsEndDisc.isDoubleDisc (h : IsFramedSetting 𝒯 L R V F)
    (hb : StrictMono (Fin.snoc b b' : Fin (k + 1) → ℝ))
    (hw : IsEndDisc T L R V (Fin.snoc b b' : Fin (k + 1) → ℝ) c (Fin.snoc e f : Fin (k + 1) → ι) w)
    (he : ∀ i, 0 < V.action (e i) ∧ IsPure K V (e i)) (hf : V.action f < 0)
    (hf' : ((F f).curve 0).1 = p ∧ ((F f).curve Real.pi).1 ≠ p) :
    IsDoubleDisc K p T L R V b b' c e f w := by
  have h1 := h.isFramedDisc hw
  refine ⟨hb, hw, by simpa using hf, fun i hi => ?_, fun t ht _ =>
    h1.mem_fibreCone (fun i => hb.monotone (Fin.le_last i)) (by simpa using hf'.1) ht,
    fun t ht ht' => h1.mem_conormalCone (fun i => ?_) ht' ht⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    simpa using (he i).1
  · obtain rfl | hi := eq_or_ne i (Fin.last k)
    · simpa using hf'.2
    · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
      simpa using (h.fst_curve_ne (he i).2).2

/-- It is enough that some disc with a second positive puncture has the same chord there. -/
theorem IsDoubleDisc.of_isEndDisc (h : IsFramedSetting 𝒯 L R V F)
    (hw₁ : IsDoubleDisc K p T₁ L R V b₁ b₁' c₁ e₁ f w₁)
    (hb : StrictMono (Fin.snoc b b' : Fin (k + 1) → ℝ))
    (hw : IsEndDisc T L R V (Fin.snoc b b' : Fin (k + 1) → ℝ) c (Fin.snoc e f : Fin (k + 1) → ι) w)
    (he : ∀ i, 0 < V.action (e i) ∧ IsPure K V (e i)) :
    IsDoubleDisc K p T L R V b b' c e f w :=
  hw.isDoubleDisc h hb he (by simpa using hw₁.2.2.action_neg) (hw₁.fst_curve h)

end KnotContact.Compactness
