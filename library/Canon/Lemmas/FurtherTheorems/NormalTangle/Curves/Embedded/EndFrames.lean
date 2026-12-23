/-
The framings at the ends of framed curves.
-/
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Embedded.Basic
import Canon.Lemmas.FieldTheoryResults.FramedCurves.Positions

/-!
# The framings at the ends of framed curves

## Main results

* `FurtherTheorems.FramedCurves.IsCubeTangle.exists_endFrames`: where the curves leave the cube
  vertically, the bases can be turned into the standard ones.
-/

open Set Function FieldTheoryResults.FramedCurves
open scoped Manifold RealInnerProductSpace

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 1) W]
  {f : W → EuclideanSpace ℝ (Fin (k + 2))}
  {e : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))}

/-- The basis at one point can be turned into the standard one, without a change at finitely many
other points. -/
private theorem exists_endFrame [CompactSpace W] (h : IsCubeTangle f e) {p : W} {c : ℝ}
    (hp : cross (e p) = c • up k) {S : Finset W} (hS : p ∉ S) :
    ∃ (e' : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (s : Bool),
      AreCubeIsotopic f e f e' ∧ e' p = signFrame s ∧ ∀ q ∈ S, e' q = e q := by
  have : T2Space W := .of_injective_continuous h.injective h.contMDiff.continuous
  have hu : ⟪up k, up k⟫ = 1 := by simp [up]
  obtain ⟨s, hs⟩ : ∃ s, 0 < ⟪cross (signFrame s), cross (e p)⟫ := by
    obtain ⟨a, ha⟩ : ∃ a, (cross (signFrame true) : EuclideanSpace ℝ (Fin (k + 2))) = a • up k :=
      ⟨_, cross_signFrame_eq true⟩
    have hac : a * c ≠ 0 := mul_ne_zero
      (fun h0 => cross_ne_zero (linearIndependent_signFrame (k := k) true) (by simp [ha, h0]))
      fun h0 => cross_ne_zero (h.linearIndependent p) (by simp [hp, h0])
    rcases lt_or_gt_of_ne hac with h0 | h0
    · refine ⟨false, ?_⟩
      rw [cross_signFrame_false, ha, hp, inner_neg_left, real_inner_smul_left,
        real_inner_smul_right, hu]
      linarith
    · refine ⟨true, ?_⟩
      rw [ha, hp, real_inner_smul_left, real_inner_smul_right, hu]
      linarith
  obtain ⟨hK, hK'⟩ := recombine_transition (V := signFrame s) (W := e p) (u := cross (e p))
    (h.linearIndependent p) (fun j => by
      rw [hp, real_inner_smul_left, up, EuclideanSpace.inner_single_left, signFrame_height,
        mul_zero, mul_zero]) inner_cross_apply hs
    (real_inner_self_pos.2 (cross_ne_zero (h.linearIndependent p)))
  have h1 : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) ∈ Matrix.DetPos (Fin (k + 1)) := by
    simp [Matrix.DetPos]
  obtain ⟨γ, hγ⟩ := Matrix.isPathConnected_detPos.joinedIn _ h1 _ hK
  obtain ⟨μ, hμS, hμp, hμ⟩ := exists_continuous_zero_one_of_isClosed S.finite_toSet.isClosed
    (isClosed_singleton (x := p)) (by simpa using hS)
  have hG : Continuous fun q : ℝ × W =>
      recombine (e q.2) (γ.extend (Real.smoothTransition q.1 * μ q.2)) :=
    continuous_recombine (h.continuous.comp continuous_snd) (γ.continuous_extend.comp
      ((Real.smoothTransition.continuous.comp continuous_fst).mul
        (μ.continuous.comp continuous_snd)))
  refine ⟨fun w => recombine (e w) (γ.extend (μ w)), s, ⟨fun q => f q.2, _,
    ⟨h.contMDiff.comp contMDiff_snd, hG, fun t => ?_⟩, fun w => ⟨⟨rfl, ?_⟩, rfl, ?_⟩⟩, ?_,
      fun q hq => ?_⟩
  · exact ⟨h.contMDiff, h.injective, h.injective_mfderiv, h.mem_Icc, h.height_eq,
      hG.comp (continuous_const.prodMk continuous_id), fun w =>
        linearIndependent_recombine (h.linearIndependent w) (hγ _).ne', fun w v j =>
          (real_inner_comm _ _).trans (inner_recombine (fun i =>
            (real_inner_comm _ _).trans (h.inner_eq_zero w v i)) j)⟩
  · simp [recombine_one]
  · simp
  · simp only [hμp (mem_singleton p), Pi.one_apply, Path.extend_one]
    exact hK'
  · simp [hμS hq, recombine_one]

/-- If the curves leave the cube vertically, their framing is homotopic to one that consists at each
end of the standard basis or of its reflection along the row. -/
theorem IsCubeTangle.exists_endFrames [CompactSpace W] (h : IsCubeTangle f e)
    (hv : ∀ p, (𝓡∂ 1).IsBoundaryPoint p → ∃ c : ℝ, cross (e p) = c • up k) :
    ∃ (e' : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2))) (s : W → Bool),
      AreCubeIsotopic f e f e' ∧ ∀ p, (𝓡∂ 1).IsBoundaryPoint p → e' p = signFrame (s p) := by
  classical
  have hP := FloerAnalysis.OneManifold.finite_boundary W
  have key : ∀ T ⊆ hP.toFinset, ∃ (e' : W → Fin (k + 1) → EuclideanSpace ℝ (Fin (k + 2)))
      (s : W → Bool), AreCubeIsotopic f e f e' ∧ (∀ p ∈ T, e' p = signFrame (s p)) ∧
        ∀ p ∈ hP.toFinset, p ∉ T → e' p = e p := fun T => by
    induction T using Finset.induction_on with
    | empty => exact fun _ => ⟨e, fun _ => true, h.areCubeIsotopic, by simp, fun _ _ _ => rfl⟩
    | insert p T hpT ih =>
      intro hT
      obtain ⟨hp, hT⟩ := Finset.insert_subset_iff.1 hT
      obtain ⟨e', s, h', h1, h2⟩ := ih hT
      obtain ⟨c, hc⟩ := hv p (hP.mem_toFinset.1 hp)
      obtain ⟨e'', s', h'', h3, h4⟩ := exists_endFrame h'.isCubeTangle
        ((congrArg cross (h2 p hp hpT)).trans hc) (Finset.notMem_erase p hP.toFinset)
      refine ⟨e'', update s p s', h'.trans h'', fun q hq => ?_, fun q hq hqT => ?_⟩
      · rcases eq_or_ne q p with rfl | hqp
        · rw [update_self, h3]
        · have hqT := Finset.mem_of_mem_insert_of_ne hq hqp
          rw [update_of_ne hqp, h4 q (Finset.mem_erase.2 ⟨hqp, hT hqT⟩), h1 q hqT]
      · obtain ⟨hqp, hqT⟩ := not_or.1 (Finset.mem_insert.not.1 hqT)
        rw [h4 q (Finset.mem_erase.2 ⟨hqp, hq⟩), h2 q hq hqT]
  obtain ⟨e', s, h', h1, -⟩ := key _ subset_rfl
  exact ⟨e', s, h', fun p hp => h1 p (hP.mem_toFinset.2 hp)⟩

end FurtherTheorems.FramedCurves
