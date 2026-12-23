/-
Maps between unions which change both halves.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionMap
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionPart

/-!
# Unions of changed halves

Two twisted spaces are unions of two halves, and the halves of the first one are parts of those of
the second one.  If the necks correspond to each other in the same way in both halves, then the
first space is a part of the second one.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.IsIsometricFar p`: maps of halves which keep the metric far
  out on the torus ends.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_isPart_both`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]
  {f g : Fin 3 → (y : N) → TangentSpace J y} {A B : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N'] [MulAction (Fin 2 → ℤˣ) N']
  {f' g' : Fin 3 → (y : N') → TangentSpace J' y} {A' B' : N' → Matrix (Fin 4) (Fin 4) ℝ}
  {c' : N' → ℍ[ℝ]}
  {L : TwistedHalf f A c} {R : TwistedHalf g B c} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X}
  {L' : TwistedHalf f' A' c'} {R' : TwistedHalf g' B' c'} {X' : TwistedSpace}
  {i' : OpenPartialHomeomorph L'.toPiece X'} {k' : OpenPartialHomeomorph R'.toPiece X'} {T : ℝ}
  {p : L.toPiece → L'.toPiece} {q : R.toPiece → R'.toPiece} {σ : N → N'}

/-- A map which is given by a map of identified manifolds has the same matrix in the frames. -/
theorem mfderiv_frame_of_identification {P P' : Piece (Fin 2 → ℤˣ) pairTwist} {X X' : TwistedSpace}
    {i : OpenPartialHomeomorph P X} {i' : OpenPartialHomeomorph P' X'}
    (hi : IsFrameIdentification P.frame X.frame i)
    (hi' : IsFrameIdentification P'.frame X'.frame i')
    {F : X.toPiece → X'.toPiece} (hF : Piece.IsPart F) {p : P → P'} (hp : Piece.IsPart p) {x : P}
    (hx : x ∈ i.source) (hx' : p x ∈ i'.source) (h : F ∘ i =ᶠ[𝓝 x] i' ∘ p)
    {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ m, mfderiv (𝓡 4) (𝓡 4) p x (P.frame m x) = ∑ j, M m j • P'.frame j (p x)) (m : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) F (i x) (X.toPiece.frame m (i x)) =
      ∑ j, M m j • X'.toPiece.frame j (F (i x)) := by
  have h1 : (mfderiv (𝓡 4) (𝓡 4) F (i x) (X.frame m (i x)) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 4) (𝓡 4) (i' ∘ p) x (P.frame m x) :=
    (congrArg (mfderiv (𝓡 4) (𝓡 4) F (i x)) (hi.mfderiv_eq x hx m)).symm.trans
      ((mfderiv_comp_apply x ((hF.contMDiff (i x)).mdifferentiableAt (by simp))
        (hi.mdifferentiableAt hx) _).symm.trans (DFunLike.congr_fun h.mfderiv_eq (P.frame m x)))
  refine h1.trans ((mfderiv_comp_apply x (hi'.mdifferentiableAt hx')
    ((hp.contMDiff x).mdifferentiableAt (by simp)) _).trans ?_)
  rw [hM, map_sum, show F (i x) = i' (p x) from h.self_of_nhds]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans
    (congrArg _ (hi'.mfderiv_eq _ hx' l))

namespace TwistedHalf

/-- A part which contains the neck keeps the time of the neck. -/
theorem neckTime_lt_iff_of_neck (hp : Injective p) (hσ : Surjective σ)
    (hpn : ∀ t y, 0 < t → p (L.neck (t, y)) = L'.neck (t, σ y)) {x : L.toPiece} {r : ℝ}
    (hr : 0 < r) : L'.neckTime (p x) < r ↔ L.neckTime x < r := by
  rcases lt_or_ge 0 (L.neckTime x) with hx | hx
  · obtain ⟨y, hy⟩ := L.isProductEnd.isNeckEnd.exists_eq x hx
    have h1 := L'.isProductEnd.height (L.neckTime x, σ y) hx
    rw [← hpn _ _ hx, hy] at h1
    rw [h1]
  · refine iff_of_true ?_ (hx.trans_lt hr)
    by_contra h
    have h1 : 0 < L'.neckTime (p x) := hr.trans_le (not_lt.1 h)
    obtain ⟨y, hy⟩ := L'.isProductEnd.isNeckEnd.exists_eq _ h1
    obtain ⟨y, rfl⟩ := hσ y
    rw [← hpn _ _ h1] at hy
    have h2 := L.isProductEnd.height (L'.neckTime (p x), y) h1
    rw [hp hy] at h2
    exact (h1.trans_eq h2.symm).not_ge hx

/-- **Parts of both halves** whose necks correspond to each other in the same way give a part of the
union. -/
theorem IsUnion.exists_isPart_both [Nonempty N] (h : L.IsUnion R X i k T)
    (h' : L'.IsUnion R' X' i' k' T) (hp : Piece.IsPart p) (hq : Piece.IsPart q)
    (hσ : Surjective σ) (hpn : ∀ t y, 0 < t → p (L.neck (t, y)) = L'.neck (t, σ y))
    (hqn : ∀ t y, 0 < t → q (R.neck (t, y)) = R'.neck (t, σ y)) :
    ∃ F : X.toPiece → X'.toPiece, Piece.IsPart F ∧
      (∀ x, L.neckTime x < 2 * T → F (i x) = i' (p x)) ∧
      ∀ x, R.neckTime x < 2 * T → F (k x) = k' (q x) := by
  obtain ⟨τ, hτ⟩ := h'.exists_isLongNeck
  have hT := h.one_le
  have : Nonempty N' := ⟨σ (Classical.arbitrary N)⟩
  have hpt {x : L.toPiece} {r : ℝ} (hr : 0 < r) : L'.neckTime (p x) < r ↔ L.neckTime x < r :=
    neckTime_lt_iff_of_neck hp.injective hσ hpn hr
  have hqt {x : R.toPiece} {r : ℝ} (hr : 0 < r) : R'.neckTime (q x) < r ↔ R.neckTime x < r :=
    neckTime_lt_iff_of_neck hq.injective hσ hqn hr
  have hi : Piece.IsPartOn (X := L'.toPiece) (Y := X'.toPiece) i' {x | L'.neckTime x < 2 * T - 0} :=
    IsLongNeck.isPartOn (L := L'.toPiece) (R := R'.toPiece) (X := X'.toPiece) hτ le_rfl
  have hk : Piece.IsPartOn (X := R'.toPiece) (Y := X'.toPiece) k' {x | R'.neckTime x < 2 * T - T} :=
    IsLongNeck.isPartOn (L := R'.toPiece) (R := L'.toPiece) (X := X'.toPiece) hτ.symm (by linarith)
  have hi' := hi.comp ((Piece.isPartOn_univ.2 hp).mono
    (isOpen_lt L.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun a x hx => (L.isNeckTimeFunction.smul a x).trans_lt hx) (subset_univ _)) fun x hx =>
      (hpt (by linarith)).2 hx
  have hk' := hk.comp ((Piece.isPartOn_univ.2 hq).mono
    (isOpen_lt R.isNeckTimeFunction.contMDiff.continuous continuous_const)
    (fun a x hx => (R.isNeckTimeFunction.smul a x).trans_lt hx) (subset_univ _)) fun x hx =>
      (hqt (by linarith)).2 hx
  have hneck (t : ℝ) (y : N) (ht : 0 < t) (ht' : t < 2 * T) :
      i' (p (L.neck (t, y))) = k' (q (R.neck (2 * T - t, y))) := by
    rw [hpn t y ht, hqn _ y (by linarith), h'.apply_neck t _ ht ht']
  have hpq (x : L.toPiece) (z : R.toPiece) (hx : L.neckTime x < 2 * T - 0)
      (hz : R.neckTime z < 2 * T - T) : i x = k z ↔ i' (p x) = k' (q z) := by
    rw [sub_zero] at hx
    have hz' : R.neckTime z < 2 * T := by linarith
    refine ⟨fun hxz => ?_, fun hxz => ?_⟩
    · obtain ⟨t, ht, y, rfl, rfl⟩ := h.exists_neck_eq hx hz' hxz
      exact hneck t y ht.1 ht.2
    · obtain ⟨t, ht, y, hy, hy'⟩ := h'.exists_neck_eq ((hpt (by linarith)).2 hx)
        ((hqt (by linarith)).2 hz') hxz
      obtain ⟨y, rfl⟩ := hσ y
      rw [← hpn t y ht.1] at hy
      rw [← hqn _ y (by linarith [ht.2])] at hy'
      rw [← hp.injective hy, ← hq.injective hy', h.apply_neck t y ht.1 ht.2]
  obtain ⟨F, hF, h1, h2⟩ := h.exists_isPart_glue (Y := X'.toPiece) le_rfl (by linarith)
    (by linarith) hi' hk' hpq
  rw [sub_zero] at h1
  refine ⟨F, hF, h1, fun w hw => ?_⟩
  rcases lt_or_ge (R.neckTime w) (2 * T - T) with hwT | hwT
  · exact h2 w hwT
  · have h3 : 0 < R.neckTime w := by linarith
    obtain ⟨y, hy⟩ := R.isProductEnd.isNeckEnd.exists_eq w h3
    have h4 := h.apply_neck (2 * T - R.neckTime w) y (by linarith) (by linarith)
    have h5 := hneck (2 * T - R.neckTime w) y (by linarith) (by linarith)
    rw [sub_sub_cancel, hy] at h4 h5
    rw [← h4, ← h5]
    refine h1 _ ?_
    rw [L.isProductEnd.height (_, y) (by linarith)]
    linarith

variable (p) in
/-- The map `p` of halves keeps the metric far out on the torus ends. -/
def IsIsometricFar : Prop := ∃ r, ∀ x, r < L.time x →
  ∃ M ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ m,
    mfderiv (𝓡 4) (𝓡 4) p x (L.toPiece.frame m x) = ∑ j, M m j • L'.toPiece.frame j (p x)

end TwistedHalf

end FurtherProofs.PropertyP
