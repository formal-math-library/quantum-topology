/-
The strands of banded points and further strands beside them.
-/
import Canon.Lemmas.FurtherNotions.PointAction.WideIntervals
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Relative.BandSystem
import Canon.Lemmas.Skein.Relative.Directed
import Canon.Lemmas.Skein.TangleStack

/-!
# The strands of wide intervals

Banded points whose intervals are widened hold the old strands and further strands beside them.
Two disjoint relative framed links, one at the old strands and one at the further ones, are together
a relative framed link at all of them.

## Main definitions

* `FurtherNotions.PointAction.IsJoin P Q W`: the strands of `W` are those of `P` and those of `Q`.

## Main results

* `FurtherNotions.PointAction.isRelLink_union`: two disjoint relative framed links are one.
* `FurtherNotions.PointAction.isJoin_segmentPoints`: the strands in wide intervals.
-/

open Set Function Manifold Skein BordismB
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PointAction

section Union

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [T2Space W]
  [IsManifold I ∞ W] {k₁ k₂ k : ℕ} {ξ₁ : Fin k₁ → ℝ → W} {ξ₂ : Fin k₂ → ℝ → W}
  {ξ : Fin k → ℝ → W} {L₁ L₂ : Set W}

/-- **Two disjoint relative framed links are one**, and its framed points are those of the two. -/
theorem isRelLink_union (h₁ : ∀ i, ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ j t = ξ₁ i t)
    (h₂ : ∀ i, ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, ξ j t = ξ₂ i t)
    (h : ∀ j, (∃ i, ξ j 0 = ξ₁ i 0) ∨ ∃ i, ξ j 0 = ξ₂ i 0)
    (hL₁ : Directed.IsRelLink I univ ξ₁ L₁) (hL₂ : Directed.IsRelLink I univ ξ₂ L₂)
    (hd : Disjoint L₁ L₂) : Directed.IsRelLink I univ ξ (L₁ ∪ L₂) := by
  obtain ⟨n₁, m₁, b₁, a₁, hb₁, rfl⟩ := hL₁
  obtain ⟨n₂, m₂, b₂, a₂, hb₂, rfl⟩ := hL₂
  rw [← bandSystemSet_eq_bandSet_union_arcSet, ← bandSystemSet_eq_bandSet_union_arcSet] at hd ⊢
  refine ⟨_, _, Fin.append b₁ b₂, Fin.append a₁ a₂, (TangleStack.isBandSystem_append
    hb₁.isBandSystem hb₂.isBandSystem hd).isRelLinkParam_univ (fun j => ?_) fun j => ?_, ?_⟩
  · induction j using Fin.addCases with
    | left j =>
      obtain ⟨i, i', hi⟩ := hb₁.2.2.2.2.2.2.2.1 j
      obtain ⟨l, hl⟩ := h₁ i
      obtain ⟨l', hl'⟩ := h₁ i'
      refine ⟨l, l', fun t ht => ?_⟩
      rw [Fin.append_left, hl _ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩, hl' t ht]
      exact hi t ht
    | right j =>
      obtain ⟨i, i', hi⟩ := hb₂.2.2.2.2.2.2.2.1 j
      obtain ⟨l, hl⟩ := h₂ i
      obtain ⟨l', hl'⟩ := h₂ i'
      refine ⟨l, l', fun t ht => ?_⟩
      rw [Fin.append_right, hl _ ⟨neg_le_neg ht.2, by linarith [ht.1]⟩, hl' t ht]
      exact hi t ht
  · rcases h j with ⟨i, hi⟩ | ⟨i, hi⟩
    · obtain ⟨l, hl⟩ := hb₁.2.2.2.2.2.2.2.2 i
      exact ⟨Fin.castAdd _ l, by rwa [Fin.append_left, hi]⟩
    · obtain ⟨l, hl⟩ := hb₂.2.2.2.2.2.2.2.2 i
      exact ⟨Fin.natAdd _ l, by rwa [Fin.append_right, hi]⟩
  · rw [← bandSystemSet_eq_bandSet_union_arcSet, TangleStack.bandSystemSet_append]

end Union

variable {S : ExtendedSurface} {P Q W : WRT.BandedPoints S}

/-- The strands of the banded points `W` are those of `P` and those of `Q`. -/
structure IsJoin (P Q W : WRT.BandedPoints S) : Prop where
  /-- Every strand of `P` is one of `W`. -/
  left : ∀ k, ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, W.cable j t = P.cable k t
  /-- Every strand of `Q` is one of `W`. -/
  right : ∀ k, ∃ j, ∀ t ∈ Icc (-1 : ℝ) 1, W.cable j t = Q.cable k t
  /-- Every strand of `W` is one of `P` or of `Q`. -/
  cases : ∀ j, (∃ k, ∀ t ∈ Icc (-1 : ℝ) 1, W.cable j t = P.cable k t) ∨
    ∃ k, ∀ t ∈ Icc (-1 : ℝ) 1, W.cable j t = Q.cable k t

/-- The two families of strands may be exchanged. -/
theorem IsJoin.symm (h : IsJoin P Q W) : IsJoin Q P W :=
  ⟨h.right, h.left, fun j => (h.cases j).symm⟩

/-- The points of the strands of `W` are those of the strands of `P` and of `Q`. -/
theorem IsJoin.cableSet_eq (h : IsJoin P Q W) : W.cableSet = P.cableSet ∪ Q.cableSet := by
  ext x
  constructor
  · rintro ⟨j, t, ht, rfl⟩
    exact (h.cases j).imp (fun ⟨k, hk⟩ => ⟨k, t, ht, (hk t ht).symm⟩)
      fun ⟨k, hk⟩ => ⟨k, t, ht, (hk t ht).symm⟩
  · rintro (⟨k, t, ht, rfl⟩ | ⟨k, t, ht, rfl⟩)
    · exact (h.left k).imp fun j hj => ⟨t, ht, hj t ht⟩
    · exact (h.right k).imp fun j hj => ⟨t, ht, hj t ht⟩

/-- The first strands of a cable are a cable on a part of its interval. -/
theorem cableStrand_castAdd {n : ℕ} (m : ℕ) (k : Fin n) (t : ℝ) :
    cableStrand (n + m) (k.castAdd m) t = (1 + cableStrand n k t) * (n / (n + m : ℕ)) - 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have hnm : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.pos; omega)
  simp only [cableStrand, cableCentre, Fin.val_castAdd]
  field_simp
  ring

/-- The last strands of a cable are a cable on a part of its interval. -/
theorem cableStrand_natAdd (n : ℕ) {m : ℕ} (k : Fin m) (t : ℝ) :
    cableStrand (n + m) (k.natAdd n) t = 1 - (1 - cableStrand m k t) * (m / (n + m : ℕ)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.pos.ne'
  have hnm : ((n + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := k.pos; omega)
  simp only [cableStrand, cableCentre, Fin.val_natAdd]
  field_simp
  push_cast
  ring

/-- **The strands in wide intervals.**  For the planes `E i` and `F i` of `exists_wideCharts`, the
strands on the first axes of the `F i` are those of `P` with the colours `n i` and those on the
segments `[1/2, 3/4]` of the real axes of the `E i`. -/
theorem isJoin_segmentPoints (P : WRT.BandedPoints S) {E : Fin P.count → ℂ → S.surface.carrier}
    (hE : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (E i)) (hEi : ∀ i, Injective (E i))
    (hEd : Pairwise fun i j => Disjoint (range (E i)) (range (E j))) {n m : Fin P.count → ℕ}
    {F : Fin P.count → EuclideanSpace ℝ (Fin 2) → S.surface.carrier}
    (hF : ∀ i, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (F i)) (hFi : ∀ i, Injective (F i))
    (hFd : Pairwise fun i j => Disjoint (range (F i)) (range (F j)))
    (hFP : ∀ i (k k' : Fin (n i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      F i !₂[(1 + u) * (n i / (n i + m i : ℕ)) - 1, 0] = P.interval i u)
    (hFE : ∀ i (k k' : Fin (m i)), ∀ u ∈ Icc (cableStrand _ k (-1)) (cableStrand _ k' 1),
      F i !₂[1 - (1 - u) * (m i / (n i + m i : ℕ)), 0] = E i (5 / 8 + 1 / 8 * u : ℝ))
    {v : ℂ} (hv : v = (1 / 8 : ℝ)) (hv0 : v ≠ 0) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w = !₂[1, 0]) (hw0 : w ≠ 0) :
    IsJoin { P with colour := n } (segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 m)
      (segmentPoints hF hFi hFd 0 hw0 fun i => n i + m i) := by
  subst hv hw
  let P' : WRT.BandedPoints S := { P with colour := n }
  let Q := segmentPoints hE hEi hEd (5 / 8 : ℝ) hv0 m
  let W := segmentPoints hF hFi hFd 0 hw0 fun i => n i + m i
  have hWi : ∀ i t, W.interval i t = F i !₂[t, 0] := fun i t => congrArg (F i) (by
    ext k
    fin_cases k <;> simp)
  have hQi : ∀ i t, Q.interval i t = E i (5 / 8 + 1 / 8 * t : ℝ) := fun i t => congrArg (E i) (by
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 2
    ring)
  have hmem : ∀ {N : ℕ} (k : Fin N), ∀ t ∈ Icc (-1 : ℝ) 1,
      cableStrand N k t ∈ Icc (cableStrand N k (-1)) (cableStrand N k 1) := fun {N} k t ht => by
    simp only [cableStrand]
    constructor <;> gcongr
    exacts [ht.1, ht.2]
  have hP : ∀ i (k : Fin (n i)), ∀ t ∈ Icc (-1 : ℝ) 1,
      W.interval i (cableStrand _ (k.castAdd (m i)) t) = P'.interval i (cableStrand _ k t) :=
    fun i k t ht => (hWi i _).trans (by
      rw [cableStrand_castAdd]
      exact hFP i k k _ (hmem k t ht))
  have hQ : ∀ i (k : Fin (m i)), ∀ t ∈ Icc (-1 : ℝ) 1,
      W.interval i (cableStrand _ (k.natAdd (n i)) t) = Q.interval i (cableStrand _ k t) :=
    fun i k t ht => (hWi i _).trans (Eq.trans (by
      rw [cableStrand_natAdd]
      exact hFE i k k _ (hmem k t ht)) (hQi i _).symm)
  refine ⟨fun k => ?_, fun k => ?_, fun j => ?_⟩
  · obtain ⟨j, hj⟩ := exists_cable_eq W (finSigmaFinEquiv.symm k).1
      ((finSigmaFinEquiv.symm k).2.castAdd _)
    exact ⟨j, fun t ht => (hj t).trans (hP _ _ t ht)⟩
  · obtain ⟨j, hj⟩ := exists_cable_eq W (finSigmaFinEquiv.symm k).1
      ((finSigmaFinEquiv.symm k).2.natAdd _)
    exact ⟨j, fun t ht => (hj t).trans (hQ _ _ t ht)⟩
  · obtain ⟨⟨i, k⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    have hW : ∀ t, W.cable (finSigmaFinEquiv ⟨i, k⟩) t = W.interval i (cableStrand _ k t) :=
      fun t => by
        unfold WRT.BandedPoints.cable
        rw [Equiv.symm_apply_apply]
    induction k using Fin.addCases with
    | left k =>
      obtain ⟨l, hl⟩ := exists_cable_eq P' i k
      exact .inl ⟨l, fun t ht => (hW t).trans ((hP i k t ht).trans (hl t).symm)⟩
    | right k =>
      obtain ⟨l, hl⟩ := exists_cable_eq Q i k
      exact .inr ⟨l, fun t ht => (hW t).trans ((hQ i k t ht).trans (hl t).symm)⟩

end FurtherNotions.PointAction
