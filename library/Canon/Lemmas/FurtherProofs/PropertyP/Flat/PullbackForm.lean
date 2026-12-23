/-
The pull-back of a closed two-form in the components of frames.
-/
import Canon.Lemmas.Manifold.DifferentialForm.ApplyFields
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ClosedForm
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange

/-!
# Pull-backs of closed two-forms

A smooth map between manifolds with frames carries the fields of the first frame to combinations of
the fields of the second, and the components of the pull-back of a closed two-form are the
combinations of its components.  The pull-back is closed.

## Main results

* `FurtherProofs.PropertyP.IsClosedTwoForm.comp_map`: pull-backs are closed.
-/

open Set Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {F : ι → ι → M → ℍ[ℝ]}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H' P] [IsManifold J ∞ P] [BoundarylessManifold J P]
  {κ : Type*} [Fintype κ] {g : κ → (p : P) → TangentSpace J p}

/-- **The pull-back of a closed two-form** along a smooth map is closed. -/
theorem IsClosedTwoForm.comp_map (hF : IsClosedTwoForm he F) (hg : IsLocalFrameOn J E' ∞ g univ)
    {Φ : P → M} (hΦ : ContMDiff J I ∞ Φ) {A : P → κ → ι → ℝ}
    (hA : ∀ p i, mfderiv J I Φ p (g i p) = ∑ k, A p i k • e k (Φ p)) :
    IsClosedTwoForm hg fun i j p => ∑ k, ∑ l, (A p i k * A p j l) • F k l (Φ p) := by
  classical
  set G : κ → κ → P → ℍ[ℝ] := fun i j p => ∑ k, ∑ l, (A p i k * A p j l) • F k l (Φ p) with hGdef
  have hneg : ∀ i j p, G j i p = -G i j p := fun i j p => by
    simp only [G, ← Finset.sum_neg_distrib, ← smul_neg]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [← hF.neg, mul_comm]
  -- the components in the quaternions are pull-backs of closed real forms
  have key : ∀ v : ℍ[ℝ], ∃ η, IsSmoothForm J η ∧ Manifold.extDeriv J η = 0 ∧
      (∀ i j p, η p ![g i p, g j p] = innerSL ℝ v (G i j p)) ∧
      η = ofComponents hg fun i j p => innerSL ℝ v (G i j p) := fun v => by
    set L := innerSL ℝ v
    have hs : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => L (F i j x) := fun i j =>
      L.contMDiff.comp (hF.contMDiff i j)
    have hn : ∀ i j x, L (F j i x) = -L (F i j x) := fun i j x => by rw [hF.neg, map_neg]
    have hL : ∀ i j k x, frameDeriv e k (fun y => L (F i j y)) x = L (frameDeriv e k (F i j) x) :=
      fun i j k x => frameDeriv_clm_apply e k _ ((hF.contMDiff i j).mdifferentiableAt (by simp))
    set α := ofComponents he fun i j x => L (F i j x)
    have hα : IsSmoothForm I α := isSmoothForm_ofComponents he hs
    have hdα : Manifold.extDeriv I α = 0 := funext fun x => eq_of_apply_frame he fun w => by
      have hw : (fun k => e (w k) x) = ![e (w 0) x, e (w 1) x, e (w 2) x] := by
        funext k
        fin_cases k <;> rfl
      rw [hw, extDeriv_ofComponents_apply he hs hn, hL, hL, hL, ← map_add, ← map_add, hF.closed,
        map_sum]
      simp [smul_eq_mul]
    have hval : ∀ i j p, pullback J I Φ α p ![g i p, g j p] = L (G i j p) := fun i j p => by
      have h1 : (fun m => mfderiv J I Φ p (![g i p, g j p] m)) =
          ![∑ k, A p i k • e k (Φ p), ∑ k, A p j k • e k (Φ p)] := by
        funext m
        fin_cases m
        · exact hA p i
        · exact hA p j
      rw [pullback_apply, h1, SeibergWitten.apply_sum_smul_sum_smul, hGdef]
      simp only [map_sum, map_smul, α, ofComponents_apply he hn, smul_eq_mul]
    refine ⟨pullback J I Φ α, hα.pullback hΦ, ?_, hval, funext fun p =>
      eq_of_apply_frame hg fun w => ?_⟩
    · rw [extDeriv_pullback hα hΦ, hdα, pullback_zero]
    · have hw : (fun k => g (w k) p) = ![g (w 0) p, g (w 1) p] := by
        funext k
        fin_cases k <;> rfl
      rw [hw, hval, ofComponents_apply hg fun i j x => by rw [hneg, map_neg]]
  have hGL : ∀ v i j, ContMDiff J 𝓘(ℝ) ∞ fun p => innerSL ℝ v (G i j p) := fun v i j => by
    obtain ⟨η, h1, -, h2, -⟩ := key v
    exact (h1.contMDiff_apply_vectorFields (contMDiffOn_univ.1 (hg.contMDiffOn i))
      (contMDiffOn_univ.1 (hg.contMDiffOn j))).congr fun p => (h2 i j p).symm
  have hGs : ∀ i j, ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ (G i j) := fun i j => by
    set b := stdOrthonormalBasis ℝ ℍ[ℝ]
    exact (ContMDiff.sum (t := Finset.univ) fun m _ => (hGL (b m) i j).smul
      (contMDiff_const (c := b m))).congr fun p => (b.sum_repr' (G i j p)).symm
  refine ⟨hGs, hneg, fun i j k p => ext_inner_left ℝ fun v => ?_⟩
  obtain ⟨η, h1, h2, -, h3⟩ := key v
  set L := innerSL ℝ v
  have hL : ∀ i j k, frameDeriv g k (fun y => L (G i j y)) p = L (frameDeriv g k (G i j) p) :=
    fun i j k => frameDeriv_clm_apply g k L ((hGs i j).mdifferentiableAt (by simp))
  have h4 := extDeriv_ofComponents_apply hg (hGL v) (fun i j x => by rw [hneg, map_neg]) i j k p
  rw [← h3, h2, hL, hL, hL, ← map_add, ← map_add] at h4
  refine (sub_eq_zero.1 h4.symm).trans ?_
  change _ = L _
  simp only [map_sum, map_add, map_smul, smul_eq_mul]
  rfl

end FurtherProofs.PropertyP
