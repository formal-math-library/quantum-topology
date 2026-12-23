/-
Pieces and twisted spaces with another frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LaterEnd
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.EqualFrames
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Half
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateTime

/-!
# Other frames

If the frame of a twisted space is changed in a compact part only, the ends and the complex
structure stay.  The complex structure may be changed in a compact part, too.

## Main definitions

* `FurtherProofs.PropertyP.Piece.reframe`: a piece with another frame.
* `FurtherProofs.PropertyP.TwistedSpace.reframe`: a twisted space with another frame.
* `FurtherProofs.PropertyP.TwistedSpace.refield`: a twisted space with another complex structure.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

namespace Piece

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} (X : Piece G q)
  {e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
  (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e q)

/-- The piece `X` with the frame `e`. -/
def reframe : Piece G q where
  carrier := X
  frame := e
  isLocalFrameOn := he
  isTwist := ht

/-- Frames of the same orientation give the same places for insertions. -/
theorem isPart_reframe (h : ∀ x, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
    ∀ i, e i x = ∑ j, A i j • X.frame j x) :
    IsPart (X := X.reframe he ht) (Y := X) (id : X → X) where
  injective := Function.injective_id
  contMDiff := contMDiff_id
  map_smul _ _ := rfl
  exists_matrix x := by
    obtain ⟨A, hA, hA'⟩ := h x
    exact ⟨A, hA, fun i => (congrArg (fun B => B (e i x)) (mfderiv_id (M := X))).trans (hA' i)⟩

/-- The same in the other direction. -/
theorem isPart_reframe_symm (h : ∀ x, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧
    ∀ i, e i x = ∑ j, A i j • X.frame j x) :
    IsPart (X := X) (Y := X.reframe he ht) (id : X → X) where
  injective := Function.injective_id
  contMDiff := contMDiff_id
  map_smul _ _ := rfl
  exists_matrix x := by
    obtain ⟨A, hA, hA'⟩ := h x
    refine ⟨A⁻¹, by rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.2 hA,
      fun i => (congrArg (fun B => B (X.frame i x)) (mfderiv_id (M := X))).trans ?_⟩
    have h1 : ∑ j, A⁻¹ i j • e j x = ∑ k, (A⁻¹ * A) i k • X.frame k x := by
      simp only [hA', Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
      exact Finset.sum_comm
    refine Eq.trans ?_ h1.symm
    rw [Matrix.nonsing_inv_mul A hA.ne'.isUnit]
    simp [Matrix.one_apply]

end Piece

/-- A complex structure may be changed in a compact part. -/
theorem IsComplexField.congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
    {he : IsLocalFrameOn I E ∞ e univ} {s s' : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hs' : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s') (h1 : ∀ x, s' x * s' x = -1)
    (h2 : ∀ (g : G) x, s' (g • x) = s' x) {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, s' x = s x) : IsComplexField he G s' := by
  have h3 : ∀ x ∉ K, ∀ i, frameDeriv e i s' x = frameDeriv e i s x := fun x hx i => by
    have h4 : s' =ᶠ[𝓝 x] s := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy using h y hy
    exact congrArg (fun B : TangentSpace I x →L[ℝ] ℍ[ℝ] => B (e i x)) h4.mfderiv_eq
  refine ⟨hs', h1, h2, ?_, HasCompactSupport.intro (hK.union hs.hasCompactSupport.isCompact)
    fun x hx => ?_⟩
  · obtain ⟨C, hC⟩ := hs.exists_bound
    have h4 : ∀ i, ∃ C, ∀ x ∈ K, ‖frameDeriv e i s' x‖ ≤ C := fun i =>
      hK.exists_bound_of_continuousOn (contMDiff_frameDeriv (contMDiffOn_univ.1
        (he.contMDiffOn i)) hs').continuous.continuousOn
    choose D hD using h4
    refine ⟨max C (∑ i, |D i|), fun i x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hD i x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)))
    · rw [h3 x hx]
      exact (hC i x).trans (le_max_left _ _)
  · rw [mem_union, not_or] at hx
    refine Eq.trans ?_ (image_eq_zero_of_notMem_tsupport hx.2)
    simp only [leftCommutator, h3 x hx.1, h x hx.1]

namespace TwistedSpace

variable (X : TwistedSpace) {e : Fin 4 → (x : X) → TangentSpace (𝓡 4) x}
  (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e pairTwist)
  {r : ℝ} (hr : 0 ≤ r) (h : ∀ x, r < X.time x → ∀ i, X.frame i x = e i x)

include h in
theorem isComplexField_reframe : IsComplexField he (Fin 2 → ℤˣ) X.complexField := by
  have hτ := X.isEndSystem
  have hs := X.isComplexField
  have hτc : Continuous X.time := hτ.contMDiff.continuous
  have hj := isFrameIdentification_ofSet (isOpen_lt continuous_const hτc) h
  refine ⟨hs.contMDiff, hs.mul_self, hs.smul, ?_, HasCompactSupport.intro
    ((hτ.isCompact_le r).union hs.hasCompactSupport.isCompact) fun x hx => ?_⟩
  · obtain ⟨C, hC⟩ := hs.exists_bound
    have h1 : ∀ i, ∃ C, ∀ x, X.time x ≤ r → ‖frameDeriv e i X.complexField x‖ ≤ C := fun i =>
      (hτ.isCompact_le r).exists_bound_of_continuousOn (contMDiff_frameDeriv (contMDiffOn_univ.1
        (he.contMDiffOn i)) hs.contMDiff).continuous.continuousOn
    choose D hD using h1
    refine ⟨max C (∑ i, |D i|), fun i x => ?_⟩
    rcases le_or_gt (X.time x) r with h2 | h2
    · exact (hD i x h2).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |D i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _)))
    · have h3 : frameDeriv e i X.complexField x = frameDeriv X.frame i X.complexField x :=
        congrArg (mfderiv (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) X.complexField x) (h x h2 i).symm
      rw [h3]
      exact (hC i x).trans (le_max_left _ _)
  · rw [mem_union, not_or] at hx
    have h1 : r < X.time x := not_le.1 hx.1
    refine (leftCommutator_comp (he := he) (he' := X.isLocalFrameOn) hj hs.contMDiff
      (s' := X.complexField) (fun _ _ => rfl) h1).trans (image_eq_zero_of_notMem_tsupport hx.2)

/-- The twisted space `X` with the frame `e`, which is the frame of `X` after the time `r`. -/
def reframe : TwistedSpace where
  carrier := X
  frame := e
  isLocalFrameOn := he
  isTwist := ht
  time x := lateTime (X.time x - r)
  card := X.card
  ends k := ((X.ends k).after (c := r + 2) (by linarith)).map
    (isFrameIdentification_ofSet (isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous) h)
    (fun g x _ => rfl) fun t x ht => by
      show r < X.time ((X.ends k).toFun (t + (r + 2), x))
      rw [X.isEndSystem.height k _ x (by linarith)]
      linarith
  isEndSystem :=
    { contMDiff := contDiff_lateTime.comp_contMDiff (X.isEndSystem.contMDiff.sub contMDiff_const)
      isCompact_le := fun R => by
        refine (X.isEndSystem.isCompact_le (|R| + 1 + 2 + r)).of_isClosed_subset
          (isClosed_le (contDiff_lateTime.continuous.comp
            (X.isEndSystem.contMDiff.continuous.sub continuous_const)) continuous_const)
              fun x hx => ?_
        have h1 := (lateTime_lt_iff (c := |R| + 1) (by positivity)).1
          (hx.trans_lt ((le_abs_self R).trans_lt (lt_add_one _)))
        show X.time x ≤ _
        linarith
      smul := fun g x => by rw [X.isEndSystem.smul]
      height := fun k t x ht => by
        show lateTime (X.time ((X.ends k).toFun (t + (r + 2), x)) - r) = t
        rw [X.isEndSystem.height k _ x (by linarith), lateTime_of_ge (by linarith)]
        ring
      exists_eq := fun x hx => by
        have h1 := lateTime_pos_iff.1 hx
        obtain ⟨k, y, hy⟩ := X.isEndSystem.exists_eq x (by linarith)
        refine ⟨k, y, ?_⟩
        show (X.ends k).toFun (lateTime (X.time x - r) + (r + 2), y) = x
        rw [lateTime_of_ge h1.le, show X.time x - r - 2 + (r + 2) = X.time x by ring, hy]
      disjoint := fun k l t x y ht h1 => X.isEndSystem.disjoint k l _ x y (by linarith) h1 }
  complexField := X.complexField
  isComplexField := X.isComplexField_reframe he h

/-- The twisted space `X` with the complex structure `s`. -/
def refield {s : X → ℍ[ℝ]} (hs : IsComplexField X.isLocalFrameOn (Fin 2 → ℤˣ) s) : TwistedSpace :=
  { X with
    complexField := s
    isComplexField := hs }

end TwistedSpace

end FurtherProofs.PropertyP
