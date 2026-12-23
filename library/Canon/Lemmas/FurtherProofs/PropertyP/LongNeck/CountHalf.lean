/-
Halves of twisted spaces with data for the number of solutions have quiet ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis

/-!
# Halves with data for the number of solutions

Let the perturbation on a half of a twisted space be a term of the slices on the neck.  If this term
has a quiet system, then all that is needed for the compactness of the solutions on the half is at
hand.  So if there are insertions, too, and the data are in general position, then for each limit on
the neck there are finitely many solutions of the smallest index.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.isQuietHalf`,
  `FurtherProofs.PropertyP.TwistedHalf.IsCountData.isQuietHalf`: the ends are quiet.
* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.exists_finset_insertionsToward`: finitely
  many solutions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*} [Finite κ] {ϑ : Type} [Fintype ϑ]
  (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {S : SliceTerm hf pairTwist} {V : Set N} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {a : ℝ}
  {l : List (Place L.toPiece)} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ}

/-- **Halves have quiet ends** if the perturbation is, on the neck, a term of the slices with a
quiet system, and all components meet an end. -/
theorem isQuietHalf (ht : IsTwist f pairTwist) (hP : P.IsEndTerm S L.neckTime A L.neck fun _ => 1)
    (hx : S.IsQuietSystem x) {r : ℝ} (hPr : P.HasDomain {y | L.time y ≤ r})
    (hPs : P.support ⊆ {y | L.time y ≤ r})
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y) :
    IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck where
  isTwist := L.toPiece.isTwist
  isTwist_slice := ht
  isProductEnd := L.isProductEnd
  isNeckTimeFunction := L.isNeckTimeFunction
  isTimeUnion := L.isTimeUnion
  isExhaustion := L.isExhaustion
  time_smul := L.endTime_smul
  continuous_left := L.contMDiff_time.continuous
  left_smul := L.time_smul
  isEndTerm := hP
  isQuietSystem := hx
  exists_hasQuietEnds := by
    obtain ⟨𝓑, X, h1, -, -, h2, h3⟩ :=
      L.exists_hasQuietEnds_of_isQuietSystem ht hx hPr hPs hP (fun _ _ => rfl) hL
    exact ⟨𝓑, _, h1, h2, h3⟩
  exists_toFun_eq_zero := ⟨r, fun B _ i y hy => P.eq_zero i fun hyP => (hPs hyP).not_gt hy⟩
  exists_isSlowCutoff := L.exists_isSlowCutoff
  exists_structureFunction_le := L.exists_structureFunction_le
  exists_isSobolevPiece := L.exists_isSobolevPiece_univ
  hasOuterExtension := L.hasOuterExtension hL

variable {L}

omit [Fintype ϑ] in
/-- **Halves with data for the number of solutions have quiet ends** if the term of the slices has a
quiet system and all components meet an end. -/
theorem IsCountData.isQuietHalf (h : L.IsCountData S V l P C) (ht : IsTwist f pairTwist)
    (hx : S.IsQuietSystem x)
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y) :
    IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck := by
  obtain ⟨r₁, h1⟩ := h.exists_hasDomain
  obtain ⟨r₂, T, n, -, h2⟩ := h.exists_isSlicedBy
  exact L.isQuietHalf ht h.isEndTerm hx (r := max r₁ r₂)
    (fun u v huv => h1 u v fun y hy => huv (le_trans (α := ℝ) hy (le_max_left _ _)))
    (fun y hy => (h2.le_of_mem y hy).trans (le_max_right _ _)) hL

/-- **Finitely many solutions** of the smallest index at which all conditions hold, for each limit
on the neck. -/
theorem IsRegularData.exists_finset_insertionsToward (h : L.IsRegularData S V x m a l P C)
    (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y) :
    ∃ F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)),
      ∀ k b, 2 * b + m k - a = 2 * (l.length : ℝ) →
        (∀ w ∈ F k, w ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b) ∧
        ∀ z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b,
          ∃! w, w ∈ F k ∧ IsGaugeEquivalent L.toPiece.frame pairTwist z.1 w.1 ∧ z.2 = w.2 := by
  obtain ⟨β, hβ⟩ := hS.exists_abs_function_le
  have hb : ∀ {k b}, 2 * b + m k - a = 2 * (l.length : ℝ) → b = (2 * l.length + a - m k) / 2 :=
    fun h => by linarith
  choose F hF using fun k =>
    (h.isCountData.isQuietHalf ht hS.isQuietSystem hL).exists_finset_insertionsToward hS.isSteep hβ
      h.isGenericHalf (k := k) (a := (2 * l.length + a - m k) / 2)
      (by rw [Fintype.card_fin]; ring) h.isCountData.runsIn
      fun z hz => h.isRegularInsertion (by ring) hz
  exact ⟨F, fun k b hkb => hb hkb ▸ hF k⟩

end FurtherProofs.PropertyP.TwistedHalf
