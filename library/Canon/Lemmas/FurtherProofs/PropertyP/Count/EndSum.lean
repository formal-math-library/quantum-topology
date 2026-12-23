/-
Perturbations with further terms on a torus end of a twisted space.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreeTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.EndTerms

/-!
# Further terms on a torus end

## Main definition

* `FurtherProofs.PropertyP.Perturbation.IsExtended P k T P'`: the perturbation `P'` is the sum of
  `P` and of terms on the end `k` after the time `T`.

## Main results

* `FurtherProofs.PropertyP.Perturbation.IsExtended.exists_isSlicedBy`: it depends on the
  connection along slices if `P` does.
* `FurtherProofs.PropertyP.IsFreePart.exists_of_isExtended`: free parts outside the terms.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Later

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ} {r r' : ℝ}

/-- The same necks, which also end before a later time. -/
def Slicing.later (S : Slicing G he τ r) (h : r ≤ r') : Slicing G he τ r' :=
  { S with
    mem_free := fun x hx => S.mem_free x (h.trans_lt hx)
    notMem_neck := fun l x hx => S.notMem_neck l x (h.trans_lt hx) }

theorem Perturbation.IsSlicedBy.later [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
    {S : Slicing G he τ r} (hP : P.IsSlicedBy S) (h : r ≤ r') : P.IsSlicedBy (S.later h) :=
  ⟨hP.1, fun x hx => (hP.2 x hx).trans h⟩

end Later

variable {X : TwistedSpace}

/-- The perturbation `P'` arises from `P` by adding multiples of terms on the end `k` after the time
`T`, one after the other. -/
inductive Perturbation.IsExtended (P : Perturbation (I := 𝓡 4) X.frame pairTwist) (k : Fin X.card)
    (T : ℝ) : Perturbation (I := 𝓡 4) X.frame pairTwist → Prop
  | refl : IsExtended P k T P
  | add {P' : Perturbation (I := 𝓡 4) X.frame pairTwist}
      {R : FiniteTerm (𝓡 4) X.frame pairTwist} (c : ℝ) :
      R ∈ (X.ends k).terms pairTwist T → IsExtended P k T P' → IsExtended P k T (c • R.1 + P')

namespace Perturbation.IsExtended

variable {P P' : Perturbation (I := 𝓡 4) X.frame pairTwist} {k : Fin X.card} {T : ℝ}
  (h : P.IsExtended k T P')
include h

theorem mono {T' : ℝ} (hT : T' ≤ T) : P.IsExtended k T' P' := by
  induction h with
  | refl => exact .refl
  | add c hR _ ih =>
    obtain ⟨a, b, ha, hR⟩ := hR
    exact .add c ⟨a, b, hT.trans ha, hR⟩ ih

theorem hasCompactDomain (hP : P.HasCompactDomain) : P'.HasCompactDomain := by
  induction h with
  | refl => exact hP
  | add c hR _ ih =>
    obtain ⟨a, b, -, hR⟩ := hR
    exact (hR.hasCompactDomain.smul c).add ih

/-- The supports of the terms lie near the axis of the end, after the given time. -/
theorem exists_support_subset (hT : 0 < T) : ∃ b, P'.support ⊆ P.support ∪ (X.ends k).beam T b := by
  induction h with
  | refl => exact ⟨T, subset_union_left⟩
  | add c hR _ ih =>
    obtain ⟨a, b, ha, hR⟩ := hR
    obtain ⟨b', hb'⟩ := ih
    have h1 : ∀ {a c : ℝ}, T ≤ a → c ≤ max b b' →
        (X.ends k).beam a c ⊆ (X.ends k).beam T (max b b') := fun ha hc =>
      image_mono fun p hp => ⟨⟨ha.trans hp.1.1, hp.1.2.trans hc⟩, hp.2⟩
    exact ⟨max b b', union_subset (((hR.support_subset_beam _ (hT.trans_le ha)).trans
      (h1 ha (le_max_left b b'))).trans subset_union_right)
        (hb'.trans (union_subset_union_right _ (h1 le_rfl (le_max_right b b'))))⟩

theorem mem_or_le_time (hT : 0 < T) {x : X} (hx : x ∈ P'.support) :
    x ∈ P.support ∨ T ≤ X.time x := by
  obtain ⟨b, hb⟩ := h.exists_support_subset hT
  refine (hb hx).imp id ?_
  rintro ⟨p, hp, rfl⟩
  rw [X.isEndSystem.height k p.1 p.2 (hT.trans_le hp.1.1)]
  exact hp.1.1

/-- Before the given time the perturbations agree. -/
theorem toFun_eq (hT : 0 < T) {A : Fin 4 → X → ℍ[ℝ]} {i : Fin 3} {x : X} (hx : X.time x < T) :
    P'.toFun A i x = P.toFun A i x := by
  induction h with
  | refl => rfl
  | @add P' R c hR h ih =>
    have h1 : R.1.toFun A i x = 0 := R.1.eq_zero i fun hx' => hx.not_ge (by
      have h2 := (IsExtended.add (P := 0) c hR .refl).mem_or_le_time hT (.inl hx')
      exact h2.resolve_left id)
    rw [← ih, add_toFun, smul_toFun]
    simp [h1]

/-- Perturbations with further terms depend on the connection along the slices of the end up to any
late time. -/
theorem exists_forall_isSlicedBy {r : ℝ} {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r}
    (hr : 0 ≤ r) (hT : r < T) (hP : P.IsSlicedBy S) :
    ∃ b, ∀ B ≥ b, P'.IsSlicedBy (S.withEnds X.isEndSystem.toIsTorusTime hr hT B) := by
  have hτ := X.isEndSystem.toIsTorusTime
  induction h with
  | refl => exact ⟨T, fun B _ => hP.withEnds hτ hr hT⟩
  | add c hR _ ih =>
    obtain ⟨a, b, ha, hR⟩ := hR
    obtain ⟨b', hb'⟩ := ih
    exact ⟨max b b', fun B hB => ((hR.isSlicedBy hτ hr hT (Icc_subset_Icc ha
      ((le_max_left b b').trans hB))).smul c).add (hb' B ((le_max_right b b').trans hB))⟩

/-- **Perturbations with further terms** depend on the connection along slices. -/
theorem exists_isSlicedBy {r : ℝ} {S : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r} (hr : 0 ≤ r)
    (hT : r < T) (hP : P.IsSlicedBy S) :
    ∃ (r' : ℝ) (S' : Slicing (Fin 2 → ℤˣ) X.isLocalFrameOn X.time r'), P'.IsSlicedBy S' ∧
      ∀ Q : Perturbation (I := 𝓡 4) X.frame pairTwist, Q.IsSlicedBy S → Q.IsSlicedBy S' := by
  obtain ⟨b, hb⟩ := h.exists_forall_isSlicedBy hr hT hP
  exact ⟨_, _, hb b le_rfl, fun Q hQ => hQ.withEnds X.isEndSystem.toIsTorusTime hr hT⟩

end Perturbation.IsExtended

/-- **Free parts outside further terms** on an end. -/
theorem IsFreePart.exists_of_isExtended {P P' Q : Perturbation (I := 𝓡 4) X.frame pairTwist}
    {W : Set X} (hW : IsFreePart X Q W) {k : Fin X.card} {T T' : ℝ} (h : P.IsExtended k T' P')
    (hT : 0 ≤ T) (hTW : {x | T < X.time x} ⊆ W) (hT' : T < T') : ∃ W' ⊆ W,
      (∀ x ∈ W, X.time x < T' → x ∈ W') ∧ ∀ Q' : Perturbation (I := 𝓡 4) X.frame pairTwist,
        Q'.support ⊆ Q.support ∪ (P'.support \ P.support) → IsFreePart X Q' W' := by
  obtain ⟨b, hb⟩ := h.exists_support_subset (hT.trans_lt hT')
  refine ⟨_, sdiff_subset, fun x hx hxT => ⟨hx, ?_⟩, fun Q' hQ' => hW.diff_beam hT hTW hT' k
    (hQ'.trans (union_subset_union_right _ (sdiff_subset_iff.2 hb)))⟩
  rintro ⟨p, hp, rfl⟩
  rw [X.isEndSystem.height k p.1 p.2 ((hT.trans_lt hT').trans_le hp.1.1)] at hxT
  exact hp.1.1.not_gt hxT

end FurtherProofs.PropertyP
