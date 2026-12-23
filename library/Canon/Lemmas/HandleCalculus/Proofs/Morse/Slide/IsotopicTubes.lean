/-
Isotopies of systems of tubes in a set.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Slide.Crossing

/-!
# Isotopies of systems of tubes

Being isotopic as systems of tubes in a set is an equivalence on the systems in the set, and
grows with the set.

## Main results

* `HandleCalculus.Cerf.exists_concat_tubes`: one moving system after another.
* `HandleCalculus.Cerf.AreIsotopicTubes.symm`, `trans`, `mono`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ} {S S' : Set M} {T T' T'' : Fin m → ℝ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- Tubes in a set are tubes in a larger one. -/
theorem IsTubeSystem.mono (hT : IsTubeSystem S T) (h : S ⊆ S') : IsTubeSystem S' T :=
  { hT with mem := fun i p => h (hT.mem i p) }

omit [IsManifold (𝓡 4) ∞ M] in
/-- Two moving systems of tubes which fit together are run one after the other. -/
theorem exists_concat_tubes {H H' : ℝ → Fin m → ℝ × ℂ → M}
    (hs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H q.1 i q.2)
    (hH : ∀ u, IsTubeSystem S (H u))
    (hs' : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H' q.1 i q.2)
    (hH' : ∀ u, IsTubeSystem S (H' u)) (h : H 1 = H' 0) :
    ∃ J : ℝ → Fin m → ℝ × ℂ → M,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
        fun q : ℝ × ℝ × ℂ => J q.1 i q.2) ∧
      (∀ u, IsTubeSystem S (J u)) ∧ J 0 = H 0 ∧ J 1 = H' 1 ∧
      ∀ u, (∃ v, J u = H v) ∨ ∃ v, J u = H' v := by
  set σ := Real.smoothTransition
  set J : ℝ → Fin m → ℝ × ℂ → M :=
    fun u => if u < 1 / 2 then H (σ (3 * u)) else H' (σ (3 * u - 2))
  have hJ : ∀ u, (∃ v, J u = H v) ∨ ∃ v, J u = H' v := fun u => by
    simp only [J]; split_ifs
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  have hfst : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H (σ (3 * q.1)) i q.2 := fun i =>
    (hs i).comp (((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul contDiff_id)).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hsnd : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓡 4) ∞
      fun q : ℝ × ℝ × ℂ => H' (σ (3 * q.1 - 2)) i q.2 := fun i =>
    (hs' i).comp (((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd)
  refine ⟨J, fun i q => ?_, fun u => ?_, ?_, ?_, hJ⟩
  · rcases lt_or_ge q.1 (1 / 2) with hq | hq
    · refine (hfst i q).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto q).eventually (eventually_lt_nhds hq)] with r hr
      simp only [J, if_pos hr]
    · refine (hsnd i q).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.tendsto q).eventually
        (eventually_gt_nhds (show 1 / 3 < q.1 by linarith))] with r hr
      simp only [J]
      split_ifs with h2
      · simp only [σ, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 3 * r.1 by linarith),
          Real.smoothTransition.zero_of_nonpos (show 3 * r.1 - 2 ≤ 0 by linarith), h]
      · rfl
  · rcases hJ u with ⟨v, e⟩ | ⟨v, e⟩ <;> rw [e]
    exacts [hH v, hH' v]
  · simp [J, σ]
  · have : ¬(1 : ℝ) < 1 / 2 := by norm_num
    simp only [J, if_neg this, σ]
    rw [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 3 * 1 - 2)]

namespace AreIsotopicTubes

omit [IsManifold (𝓡 4) ∞ M] in
/-- An isotopy in a set is one in a larger set. -/
theorem mono (h : AreIsotopicTubes S T T') (hS : S ⊆ S') : AreIsotopicTubes S' T T' :=
  let ⟨H, hs, hH, h0, h1⟩ := h
  ⟨H, hs, fun u => (hH u).mono hS, h0, h1⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- A system is isotopic to itself. -/
theorem refl (hT : IsTubeSystem S T) : AreIsotopicTubes S T T :=
  ⟨fun _ => T, fun i => (hT.contMDiff i).comp contMDiff_snd, fun _ => hT, rfl, rfl⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Being isotopic is symmetric. -/
theorem symm (h : AreIsotopicTubes S T T') : AreIsotopicTubes S T' T := by
  obtain ⟨H, hs, hH, h0, h1⟩ := h
  refine ⟨fun u => H (1 - u), fun i => ?_, fun u => hH _, by simp [h1], by simp [h0]⟩
  exact (hs i).comp
    ((((contDiff_const (c := (1 : ℝ))).sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)

omit [IsManifold (𝓡 4) ∞ M] in
/-- Being isotopic is transitive. -/
theorem trans (h : AreIsotopicTubes S T T') (h' : AreIsotopicTubes S T' T'') :
    AreIsotopicTubes S T T'' := by
  obtain ⟨H, hs, hH, h0, h1⟩ := h
  obtain ⟨H', hs', hH', h0', h1'⟩ := h'
  obtain ⟨J, hJs, hJ, hJ0, hJ1, -⟩ := exists_concat_tubes hs hH hs' hH' (h1.trans h0'.symm)
  exact ⟨J, hJs, hJ, hJ0.trans h0, hJ1.trans h1'⟩

end AreIsotopicTubes

end HandleCalculus.Cerf

end
