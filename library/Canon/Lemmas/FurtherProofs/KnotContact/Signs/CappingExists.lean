/-
Capping and cocapping operators of chords exist.
-/
import Canon.Lemmas.KnotContact.LagrangianForms
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalChain
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Bridge
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CappingModel
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StaticEnds
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Surjective

/-!
# Capping operators exist

The linear problem of a chord has an index that is not negative.  So it is onto after a change in a
compact part of the open half plane, and then values at inner points frame it.

## Main results

* `KnotContact.LinkChord.exists_isCapping`, `KnotContact.LinkChord.exists_isCocapping`
* `KnotContact.nonempty_framedCapping`: capping operators of the chords of the torus.
-/

open Set
open scoped ContDiff
open KnotContact.Gluing (endWeight isWeight_endWeight)

noncomputable section

namespace KnotContact

/-- The marked point of a problem without punctures. -/
def noMarking : Finset ℂ := {-Complex.I}

theorem isMarking_noMarking : ScaledHalfPlane.IsMarking noMarking :=
  ⟨Finset.singleton_nonempty _, by simp [noMarking]⟩

theorem sdiff_noMarking : upperHalf \ (noMarking : Set ℂ) = upperHalf := by
  refine sdiff_eq_left.2 (disjoint_left.2 fun z hz h => ?_)
  have h1 := congrArg Complex.im (Finset.mem_singleton.1 h)
  have h2 : 0 ≤ z.im := hz
  rw [h1] at h2
  norm_num at h2

theorem isMarkedBy_noMarking (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec) (r : Vec) :
    (⟨0, Fin.elim0, F, B, r, 0, Fin.elim0⟩ : DiscProblem).IsMarkedBy noMarking := by
  refine ⟨isMarking_noMarking, fun a => ⟨fun ha => ?_, fun ⟨i, _⟩ => i.elim0⟩⟩
  have h1 := congrArg Complex.im (Finset.mem_singleton.1 ha)
  norm_num at h1

/-- **From Banach spaces to smooth sections.**  For small weights, all changes in a compact part of
a problem without punctures are Fredholm, with the same index, and those that are onto are framed by
values at points of the open half plane. -/
theorem exists_weight_of_hasIndex {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {r : Vec} {n : ℕ} (hB : ContDiffOn ℝ ∞ B upperHalf)
    (h : ∀ (B' : ℂ → Vec →L[ℝ] Vec) (R : ℝ), ContDiffOn ℝ ∞ B' upperHalf →
      (∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = B z) →
        (⟨0, Fin.elim0, F, B', r, 0, Fin.elim0⟩ : DiscProblem).HasIndex n) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (B' : ℂ → Vec →L[ℝ] Vec) (R : ℝ),
      ContDiffOn ℝ ∞ B' upperHalf → (∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = B z) →
        let A := ScaledHalfPlane.operator noMarking (endWeight noMarking δ 0)
          (fun s => (F s).range) B'
        (∃ M, ∀ z ∈ upperHalf \ (noMarking : Set ℂ),
          ScaledHalfPlane.scale noMarking z * ‖B' z‖ ≤ M) ∧
        A.IsFredholm ∧ A.toLinearMap.index = n ∧ (Function.Surjective A →
          ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i, ∀ z ∈ (f i).support, 0 < z.im) ∧
            (⟨0, Fin.elim0, F, B', r, 0, Fin.elim0⟩ : DiscProblem).IsFramedBy
              fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) := by
  let P (B' : ℂ → Vec →L[ℝ] Vec) : DiscProblem := ⟨0, Fin.elim0, F, B', r, 0, Fin.elim0⟩
  set X : Finset ℂ := noMarking with hXdef
  have hX : ScaledHalfPlane.IsMarking X := isMarking_noMarking
  have hm (B' : ℂ → Vec →L[ℝ] Vec) : (P B').IsMarkedBy X := isMarkedBy_noMarking F B' r
  have hXu : upperHalf \ (X : Set ℂ) = upperHalf := sdiff_noMarking
  have hind {B' : ℂ → Vec →L[ℝ] Vec} (h' : (P B').HasIndex n) : ∃ δ₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ₀,
      let A := ScaledHalfPlane.operator X (endWeight X ε 0) (fun s => (F s).range) B'
      A.IsFredholm ∧ A.toLinearMap.index = n := by
    obtain ⟨-, -, Φ, T, k, hΦ, hT, hk⟩ := h'
    obtain ⟨δ₀, hδ₀, h₁⟩ := hΦ.exists_index (hm B') hT
    refine ⟨δ₀, hδ₀, fun ε hε => ?_⟩
    obtain ⟨hA, hi⟩ := h₁ ε hε 0 (by
      rw [mul_zero, zero_sub, abs_neg, abs_of_pos hε.1]
      exact hε.2) (by simpa using hε.1.ne)
    rw [mul_zero, if_pos hε.1] at hi
    exact ⟨hA, hi.trans ((add_zero _).symm.trans hk)⟩
  -- the operator for one weight
  have h₀ := h B 0 hB fun _ _ _ => rfl
  obtain ⟨δ₁, hδ₁, h₁⟩ := hind h₀
  refine ⟨δ₁, hδ₁, fun δ hδ' => ?_⟩
  have hδ := hδ'.1
  obtain ⟨hA, hi⟩ := h₁ δ hδ'
  obtain ⟨C, hw⟩ := isWeight_endWeight hX δ 0
  obtain ⟨-, -, Φ, T, m, hΦ, -, -⟩ := h₀
  obtain ⟨M, hM⟩ : ∃ M, ∀ z ∈ upperHalf \ (X : Set ℂ), ScaledHalfPlane.scale X z * ‖B z‖ ≤ M :=
    hΦ.exists_norm_potential_le (hm B)
  intro B' R hB' hBR
  have h' := h B' R hB' hBR
  have h'' := h'
  obtain ⟨hr, -, Φ', T', m', hΦ', hT', -⟩ := h''
  obtain ⟨M', hM'⟩ : ∃ M, ∀ z ∈ upperHalf \ (X : Set ℂ), ScaledHalfPlane.scale X z * ‖B' z‖ ≤ M :=
    hΦ'.exists_norm_potential_le (hm B')
  have hb (w : ℂ → ℝ) := ScaledHalfPlane.isBoundedField_symbol (w := w) hX
    (hXu.symm ▸ hB.continuousOn) hM
  have hb' (w : ℂ → ℝ) := ScaledHalfPlane.isBoundedField_symbol (w := w) hX
    (hXu.symm ▸ hB'.continuousOn) hM'
  have hcpl (w : ℂ → ℝ) (F : ℝ → Submodule ℝ Vec) :
      CompleteSpace (ScaledHalfPlane.sections X w F) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  set F' : ℝ → Submodule ℝ Vec := fun s => (F s).range
  -- the changed operator has the same index, and it is onto for all smaller weights
  obtain ⟨hA', hi'⟩ := FloerAnalysis.isFredholm_add_compact hA
    (ScaledHalfPlane.isCompactOperator_sub hX hw F' (hb' _) (hb _)
      (fun ε hε => ⟨upperHalf ∩ Metric.closedBall 0 R, hXu.symm ▸ inter_subset_left,
        (isCompact_closedBall 0 R).inter_left (isClosed_le continuous_const Complex.continuous_im),
        fun z hz hzR => by
          rw [hXu] at hz
          rw [hBR z hz (le_of_lt (by simpa [hz] using hzR)), sub_self, norm_zero, mul_zero]
          exact hε.le⟩)
      ⟨M' + M, fun z hz => (mul_le_mul_of_nonneg_left (norm_sub_le _ _)
        (ScaledHalfPlane.scale_pos hX.1 hz.2).le).trans (by
          rw [mul_add]
          exact add_le_add (hM' z hz) (hM z hz))⟩)
  rw [add_sub_cancel] at hA' hi'
  refine ⟨⟨M', hM'⟩, hA', hi'.trans hi, fun hs => ?_⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := hind h'
  have hon (ε : ℝ) (hε : ε ∈ Ioo 0 (min δ δ₂)) :
      Function.Surjective (ScaledHalfPlane.operator X (endWeight X ε 0) F' B') := fun y => by
    obtain ⟨C', hw'⟩ := isWeight_endWeight hX ε 0
    obtain ⟨hε₁, hε₂⟩ := lt_min_iff.1 hε.2
    obtain ⟨h3, h4⟩ := h₂ ε ⟨hε.1, hε₂⟩
    have hle (z : ℂ) (hz : z ∈ upperHalf) : endWeight X δ 0 z ≤ 1 * endWeight X ε 0 z := by
      have h1 : 1 ≤ ScaledHalfPlane.scale X z := by
        have h2 : ScaledHalfPlane.scale X z = ‖z + Complex.I‖ := by
          simp [ScaledHalfPlane.scale, ScaledHalfPlane.density, hXdef, noMarking]
        rw [h2]
        refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        simpa using show 0 ≤ z.im from hz
      rw [one_mul, endWeight, endWeight]
      gcongr
    obtain ⟨i, j, hi1, hj1, -, -, hij⟩ := ScaledHalfPlane.exists_inclusion hX hX hw' hw le_rfl
      (fun z hz => ⟨hle z hz.1, (one_mul _).ge, (one_mul _).ge⟩) F'
    obtain ⟨x', hx'⟩ := hs (j y)
    obtain ⟨x, -, hx⟩ := ScaledHalfPlane.exists_eq_of_nested h3 hA' (h4.trans (hi'.trans hi).symm)
      hi1 hj1 (hij B' (hb' _) (hb' _)) hx'
    exact ⟨x, hx⟩
  have hreg : (P B').IsRegular := fun f hf => by
    obtain ⟨δ₃, hδ₃, h₃⟩ := hΦ'.exists_mem_sections hr (hm B') hT'
    obtain ⟨δ₄, hδ₄, h₄⟩ := exists_memLp_scale_smul (hm B') hf
    obtain ⟨ε, hε, hε'⟩ := exists_between (lt_min (lt_min hδ hδ₂) (lt_min hδ₃ hδ₄))
    simp only [lt_min_iff] at hε'
    have hL := h₄ ε ⟨hε, hε'.2.2⟩ 0 (by rwa [abs_zero])
    obtain ⟨ξ, hξ⟩ := hon ε ⟨hε, lt_min hε'.1.1 hε'.1.2⟩ hL.toLp
    obtain ⟨v, hv, hvf, -⟩ := (h₃ ε ⟨hε, hε'.2.1⟩).2 f hf ξ (hξ ▸ hL.coeFn_toLp)
    exact ⟨v, hv, 0, (add_eq_left.2 (Finset.sum_of_isEmpty _)).trans hvf⟩
  have hsub : {z : ℂ | 0 < z.im} ⊆ upperHalf := fun z hz => show 0 ≤ z.im from le_of_lt hz
  have hzero (ξ : ℂ → Vec) (hξ : ξ ∈ (P B').sections) (h0 : ∀ z ∈ {z : ℂ | 0 < z.im}, ξ z = 0) :
      ξ = 0 := by
    have h1 : EqOn ξ 0 upperHalf := EqOn.of_subset_closure h0
      (puncturedHalf_elim0 ▸ hξ.2.1.continuousOn) continuousOn_const hsub
      (by rw [Complex.closure_setOfPred_lt_im]; exact subset_rfl)
    funext z
    by_cases hz : z ∈ upperHalf
    exacts [h1 hz, hξ.1 z (puncturedHalf_elim0 ▸ hz)]
  obtain ⟨m, f, hf, hfr⟩ := h'.exists_isFramedBy hreg (puncturedHalf_elim0.symm ▸ hsub)
    fun ξ hξ v _ h0 => ⟨hzero ξ hξ h0, Subsingleton.elim _ _⟩
  obtain rfl : m = n := by exact_mod_cast h'.eq_of_isFramedBy hfr
  exact ⟨f, hf, hfr⟩

/-- **Onto after a change.**  If the index of a problem without punctures is not negative, its term
of order zero can be changed in a compact part of the open half plane so that values at points
frame it. -/
theorem exists_isFramedBy_of_hasIndex {F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec} {B : ℂ → Vec →L[ℝ] Vec}
    {r : Vec} {n : ℕ} (hB : ContDiffOn ℝ ∞ B upperHalf)
    (h : ∀ (B' : ℂ → Vec →L[ℝ] Vec) (R : ℝ), ContDiffOn ℝ ∞ B' upperHalf →
      (∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = B z) →
        (⟨0, Fin.elim0, F, B', r, 0, Fin.elim0⟩ : DiscProblem).HasIndex n) :
    ∃ (B' : ℂ → Vec →L[ℝ] Vec) (R : ℝ), ContDiffOn ℝ ∞ B' upperHalf ∧
      (∀ z ∈ upperHalf, R ≤ ‖z‖ → B' z = B z) ∧
      ∃ f : Fin n → ℂ →₀ (Vec →L[ℝ] ℝ), (∀ i, ∀ z ∈ (f i).support, 0 < z.im) ∧
        (⟨0, Fin.elim0, F, B', r, 0, Fin.elim0⟩ : DiscProblem).IsFramedBy
          fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z) := by
  obtain ⟨δ₀, hδ₀, h1⟩ := exists_weight_of_hasIndex hB h
  set δ := δ₀ / 2
  replace h1 := h1 δ ⟨half_pos hδ₀, half_lt_self hδ₀⟩
  obtain ⟨⟨M, hM⟩, hA, hi, -⟩ := h1 B 0 hB fun _ _ _ => rfl
  obtain ⟨C, hw⟩ := isWeight_endWeight isMarking_noMarking δ 0
  obtain ⟨B', K, hK, hKi, hBK, hB', hs⟩ := ScaledHalfPlane.exists_surjective_operator
    isMarking_noMarking hw (sdiff_noMarking.symm ▸ hB) hM hA (hi.symm ▸ Nat.cast_nonneg n)
  rw [sdiff_noMarking] at hB'
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  have hBR (z : ℂ) (_ : z ∈ upperHalf) (hz : R ≤ ‖z‖) : B' z = B z :=
    hBK z fun h => (mem_ball_zero_iff.1 (hR h)).not_ge hz
  exact ⟨B', R, hB', hBR, (h1 B' R hB' hBR).2.2.2 hs⟩

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase}

namespace LinkChord

/-- Chords have degree at most two. -/
theorem degree_le_two (c : LinkChord K p) : c.degree ≤ 2 := by
  unfold degree ReebChord.degree
  split_ifs <;> decide

/-- There is an operator with one end at a chord, of the index of the chord, framed by values at
inner points. -/
theorem exists_endOperator (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) (b : Bool) {n : ℕ}
    (hn : (n : ℤ) = bif b then 2 - (c.degree : ℤ) else c.degree + 2) :
    ∃ C : EndOperator, C.index = n ∧
      (∃ R, C.IsStaticBeyond J (c.cylinder b)
        (linkCondition K p J (bif b then c.finish else c.start))
        (linkCondition K p J (bif b then c.start else c.finish)) R) ∧
      C.IsCap (c.radial J) ∧ ∀ i, C.forms i ∈ discForms (fun _ : Fin 1 => (0 : ℝ)) := by
  obtain ⟨F, B, hF, hFi, hB, hF₀, hF₁, hB₂, hi⟩ := c.exists_model hJ h b
  rw [← hn] at hi
  obtain ⟨B', R, hB', hBR, f, hf, hfr⟩ := exists_isFramedBy_of_hasIndex hB hi
  have hR : EndOperator.IsStaticBeyond ⟨F, B', n, fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)⟩ J
      (c.cylinder b) (linkCondition K p J (bif b then c.finish else c.start))
      (linkCondition K p J (bif b then c.start else c.finish)) (max R 3) := by
    refine ⟨by positivity, fun s hs => hF₀ s ?_, fun s hs => hF₁ s ?_, fun z hz hR v => ?_⟩
    · linarith [le_max_right R 3]
    · linarith [le_max_right R 3]
    · exact DFunLike.congr_fun ((hBR z hz ((le_max_left _ _).trans hR)).trans
        (hB₂ z hz (by linarith [le_max_right R 3]))) v
  refine ⟨_, rfl, ⟨_, hR⟩, ⟨⟨hF, hFi, hB', hfr⟩, ⟨_, hR.isStatic⟩, hi B' R hB' hBR⟩, fun i => ?_⟩
  have h1 : (fun ξ : ℂ → Vec => (f i).sum fun z ℓ => ℓ (ξ z)) =
      ∑ z ∈ (f i).support, fun ξ => f i z (ξ z) := by
    ext ξ
    simp [Finsupp.sum]
  refine mem_of_eq_of_mem h1 (Submodule.sum_mem _ fun z hz => Submodule.subset_span
    ⟨z, ⟨(hf i z hz).le, fun _ h0 => ?_⟩, f i z, rfl⟩)
  simpa [h0] using hf i z hz

/-- There is a capping operator that is a cap. -/
theorem exists_isCapping_isCap (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) : ∃ C, IsCapping J c C ∧ C.IsCap (c.radial J) := by
  obtain ⟨C, hn, hR, hC, -⟩ :=
    c.exists_endOperator hJ h false (n := c.capIndex) (by simp [capIndex])
  exact ⟨C, ⟨hn, ⟨hJ, hR⟩, hC.isFramed⟩, hC⟩

/-- **Capping operators exist.** -/
theorem exists_isCapping (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) : ∃ C, IsCapping J c C :=
  (c.exists_isCapping_isCap hJ h).imp fun _ => And.left

/-- There is a cocapping operator that is a cap. -/
theorem exists_isCocapping_isCap (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) : ∃ C, IsCocapping J c C ∧ C.IsCap (c.radial J) := by
  obtain ⟨C, hn, hR, hC, hf⟩ := c.exists_endOperator hJ h true (n := c.cocapIndex)
    (by simp [cocapIndex, Nat.cast_sub c.degree_le_two])
  exact ⟨C, ⟨c.degree_le_two, hn, ⟨hJ, hR⟩, hC.isFramed, hf⟩, hC⟩

/-- **Cocapping operators exist.** -/
theorem exists_isCocapping (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : LinkChord K p) : ∃ C, IsCocapping J c C :=
  (c.exists_isCocapping_isCap hJ h).imp fun _ => And.left

end LinkChord

/-- Capping operators of the chords of the torus exist. -/
theorem nonempty_framedCapping (hJ : IsCylindrical J) (h : HasMorseLinkChords K p)
    (c : ReebChord K) : Nonempty (FramedCapping J c) := by
  obtain ⟨⟨F, B, n, f⟩, hn, ⟨R, -, h₁, h₂, h₃⟩, ⟨⟨h₄, h₅, h₆, h₇⟩, -, -⟩, -⟩ :=
    (c.toLinkChord p).exists_endOperator hJ h false (n := c.degree + 2)
      (by simp [c.degree_toLinkChord])
  obtain rfl : n = c.degree + 2 := hn
  have hK (x : Phase) (hx : x ∈ unitConormal K) : linkCondition K p J x = coneCondition K J x := by
    obtain ⟨s, hs, -⟩ := hx
    exact congrArg _ (if_neg fun hp => h.notMem s (hs.trans hp))
  exact ⟨FurtherNotions.ConormalCaps.framedCapping F B f h₄ h₅ h₆ hJ
    ⟨R, fun s hs => (h₁ s hs).trans (hK _ c.start_mem),
      fun s hs => (h₂ s hs).trans (hK _ c.finish_mem), h₃⟩ h₇⟩

end KnotContact

end
