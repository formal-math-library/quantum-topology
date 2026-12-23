/-
The parts of one level on which late twisted curves near a broken curve are its sections.
-/
import Canon.Lemmas.BorderedFloer.Strips.Gluing.BrokenSectionsLevel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.BrokenInterior

/-!
# Lifts of a level to late twisted curves

As for curves, an injective lift of the level to a late twisted curve on the closed part below a
height maps open sets below it to open sets and reaches every point of the curve below it, and
likewise above.

## Main results

* `BorderedFloer.Isotopy.eventually_lowerLift`, `eventually_upperLift`: lifts on the open parts.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric StripCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {v : X → ℂ} {Pm Pp : Set X} {ι κ : Type*} [Fintype ι] [Fintype κ]

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedSequence Z}
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y x' y' : H.Generator}
  {ρs ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))} {E : Set X} {u : X → H.Surface}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {D : DeformationData v ι κ} {b : ℕ → D.Parameter} {h : ℕ → ℝ} {Φ : ∀ n, X → Xn n}

/-- **The lift below a height.**  On the open part it maps open sets to open sets, meets the
punctures as the level does and reaches every point of the curve below the height. -/
theorem eventually_lowerLift [Nonempty X] (hs : IsSimpleCurve H.1 J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve (H.late n) (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let L := D.lowerPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) L ∧ InjOn (Φ n) L) ∧ Φ n '' Pm = Pmn n ∧
      (∀ r ∈ L, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ L, r ∉ Pm → Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r) :
    ∀ᶠ n in atTop, let O := (D.upperPart (b n) Pm Pp (h n))ᶜ
      (ContinuousOn (Φ n) O ∧ InjOn (Φ n) O ∧ (∀ A ⊆ O, IsOpen A → IsOpen (Φ n '' A)) ∧
        ∀ r ∈ O, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧
          (Φ n r ∈ En n ↔ r ∈ E) ∧
          (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
          (r ∉ Pm ∪ Pp → vn n (Φ n r) = D.deform (b n) r)) ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ (vn n q).im < h n} ⊆ Φ n '' O := by
  have hlift := eventually_exists_lowerHomeomorph (c := fun _ => 0) hs hn hb (Φ := Φ) (h := h)
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, fun r hr hm => by simpa using hn'.2.2.2 r hr hm⟩)
  filter_upwards [hΦ, hlift] with n ⟨⟨hc, hi⟩, hm, hiff, hval⟩ ⟨φ, hsrc, htgt, heq⟩
  have hd := hs.isStripMap.disjoint
  set O := (D.upperPart (b n) Pm Pp (h n))ᶜ
  have hOL : O ⊆ D.lowerPart (b n) Pm Pp (h n) := fun r hr => by
    simp only [O, DeformationData.upperPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pm)).imp id fun hm' => ⟨hr.1, (hr.2 hm').le⟩
  have hPp : ∀ r ∈ O, r ∉ Pp := fun r hr hrP => hr (.inl hrP)
  refine ⟨⟨hc.mono hOL, hi.mono hOL, fun A hA hAo => ?_, fun r hr => ?_⟩, ?_⟩
  · rw [← (heq.mono hA).image_eq]
    exact φ.isOpen_image_of_subset_source hAo (hsrc ▸ hA)
  · have hrL := hOL hr
    refine ⟨?_, ?_, (hiff r hrL).1, (hiff r hrL).2, fun hP => (hval r hrL fun h' => hP (.inl h')).2⟩
    · exact ⟨fun h' => by_contra fun hrm => (hval r hrL hrm).1 (.inl h'),
        fun h' => hm ▸ mem_image_of_mem _ h'⟩
    · refine ⟨fun h' => absurd h' ?_, fun h' => absurd h' (hPp r hr)⟩
      by_cases hrm : r ∈ Pm
      · exact disjoint_left.1 (hn n).isStripMap.disjoint (hm ▸ mem_image_of_mem _ hrm)
      · exact fun h'' => (hval r hrL hrm).1 (.inr h'')
  · intro q hq
    have hqt : q ∈ φ.target := htgt ▸ Or.inr ⟨hq.1, by simpa using hq.2⟩
    exact ⟨φ.symm q, hsrc ▸ φ.map_target hqt,
      by rw [← heq (hsrc ▸ φ.map_target hqt), φ.right_inv hqt]⟩

/-- **The lift above a height.** -/
theorem eventually_upperLift [Nonempty X] (hs : IsSimpleCurve H.1 J x y ρs Pm Pp E u v)
    (hn : ∀ n, IsSimpleCurve (H.late n) (Jn n) x' y' ρs' (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hb : Tendsto b atTop (𝓝 0))
    (hΦ : ∀ᶠ n in atTop, let U := D.upperPart (b n) Pm Pp (h n)
      (ContinuousOn (Φ n) U ∧ InjOn (Φ n) U) ∧ Φ n '' Pp = Ppn n ∧
      (∀ r ∈ U, (Φ n r ∈ En n ↔ r ∈ E) ∧
        (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X)) ∧
      ∀ r ∈ U, r ∉ Pp → Φ n r ∉ Pmn n ∪ Ppn n ∧ vn n (Φ n r) = D.deform (b n) r) :
    ∀ᶠ n in atTop, let O := (D.lowerPart (b n) Pm Pp (h n))ᶜ
      (ContinuousOn (Φ n) O ∧ InjOn (Φ n) O ∧ (∀ A ⊆ O, IsOpen A → IsOpen (Φ n '' A)) ∧
        ∀ r ∈ O, (Φ n r ∈ Pmn n ↔ r ∈ Pm) ∧ (Φ n r ∈ Ppn n ↔ r ∈ Pp) ∧
          (Φ n r ∈ En n ↔ r ∈ E) ∧
          (Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
          (r ∉ Pm ∪ Pp → vn n (Φ n r) = D.deform (b n) r)) ∧
      {q | q ∉ Pmn n ∪ Ppn n ∧ h n < (vn n q).im} ⊆ Φ n '' O := by
  have hlift := eventually_exists_upperHomeomorph (c := fun _ => 0) hs hn hb (Φ := Φ) (h := h)
    (hΦ.mono fun n hn' => ⟨hn'.1, hn'.2.1, fun r hr hp => by simpa using hn'.2.2.2 r hr hp⟩)
  filter_upwards [hΦ, hlift] with n ⟨⟨hc, hi⟩, hp, hiff, hval⟩ ⟨φ, hsrc, htgt, heq⟩
  set O := (D.lowerPart (b n) Pm Pp (h n))ᶜ
  have hOL : O ⊆ D.upperPart (b n) Pm Pp (h n) := fun r hr => by
    simp only [O, DeformationData.lowerPart, mem_compl_iff, mem_ofPred_eq, not_or, not_and,
      not_le] at hr
    exact (em (r ∈ Pp)).imp id fun hp' => ⟨hr.1, (hr.2 hp').le⟩
  have hPm : ∀ r ∈ O, r ∉ Pm := fun r hr hrP => hr (.inl hrP)
  refine ⟨⟨hc.mono hOL, hi.mono hOL, fun A hA hAo => ?_, fun r hr => ?_⟩, ?_⟩
  · rw [← (heq.mono hA).image_eq]
    exact φ.isOpen_image_of_subset_source hAo (hsrc ▸ hA)
  · have hrL := hOL hr
    refine ⟨?_, ?_, (hiff r hrL).1, (hiff r hrL).2, fun hP => (hval r hrL fun h' => hP (.inr h')).2⟩
    · refine ⟨fun h' => absurd h' ?_, fun h' => absurd h' (hPm r hr)⟩
      by_cases hrp : r ∈ Pp
      · exact disjoint_right.1 (hn n).isStripMap.disjoint (hp ▸ mem_image_of_mem _ hrp)
      · exact fun h'' => (hval r hrL hrp).1 (.inl h'')
    · exact ⟨fun h' => by_contra fun hrp => (hval r hrL hrp).1 (.inr h'),
        fun h' => hp ▸ mem_image_of_mem _ h'⟩
  · intro q hq
    have hqt : q ∈ φ.target := htgt ▸ Or.inr ⟨hq.1, by simpa using hq.2⟩
    exact ⟨φ.symm q, hsrc ▸ φ.map_target hqt,
      by rw [← heq (hsrc ▸ φ.map_target hqt), φ.right_inv hqt]⟩

end BorderedFloer.Isotopy
