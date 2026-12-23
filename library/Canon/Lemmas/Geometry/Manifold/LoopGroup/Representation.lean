/-
Sobolev loops in a compact Lie group as loops of unitary elements.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Valued
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Slices
import Canon.Lemmas.Manifold.EmbeddedFactor

/-!
# Sobolev loops through a representation

Let `ι` be a smooth injective immersion of a compact Lie group `G` in a finite dimensional algebra
`A`.  Composition with `ι` identifies the Sobolev loops in `G` with the functions of class `H^s`
with values in the image, by smooth maps of the ambient spaces in both directions.

## Main results

* `LieGroup.AmbientCoordinates.exists_toVec`: the identification.
-/

open Set Filter Function Topology SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.AmbientCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [IsManifold I ∞ G] [Group G]
  [CompactSpace G]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  (c : AmbientCoordinates I G) (T : ℝ) [hT : Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s)

/-- **The identification.** -/
theorem exists_toVec {ι : G → A} (hι : ContMDiff I 𝓘(ℝ, A) ∞ ι) (hinj : Injective ι)
    (himm : ∀ g, Injective (mfderiv I 𝓘(ℝ, A) ι g)) :
    ∃ (Φ : (Fin c.n → Space s) → Vec A s) (Ψ : Vec A s → Fin c.n → Space s),
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Ψ ∧
      (∀ u : c.sobolevLoops T hs, Ψ (Φ u.1) = u.1 ∧
        ∀ x : AddCircle T, Vec.vals hs (Φ u.1) x = ι (c.toLoop T hs u x)) ∧
      ∀ w : Vec A s, (∀ x : AddCircle T, Vec.vals hs w x ∈ range ι) →
        Ψ w ∈ c.sobolevLoops T hs ∧ Φ (Ψ w) = w := by
  obtain ⟨F, hF, hFe⟩ := Manifold.exists_contDiff_factor c.contMDiff_e c.isClosedEmbedding_e
    c.injective_mfderiv_e hι
  obtain ⟨P, hP, hPι⟩ := Manifold.exists_contDiff_factor hι (hι.continuous.isClosedEmbedding hinj)
    himm c.contMDiff_e
  have hF' : ContDiff ℝ ∞ (Vec.coordEquiv A ∘ F) := (Vec.coordEquiv A).contDiff.comp hF
  have hP' : ContDiff ℝ ∞ (P ∘ (Vec.coordEquiv A).symm) :=
    hP.comp (Vec.coordEquiv A).symm.contDiff
  have hcoord : ∀ (w : Vec A s) (x : AddCircle T),
      Space.tupleFun hs w x = Vec.coordEquiv A (Vec.vals hs w x) := fun w x =>
    funext fun i => (Vec.coord_vals hs w x i).symm
  have hΦ : ∀ (u : Fin c.n → Space s) (x : AddCircle T),
      Vec.vals hs (Space.compVec T hs hF' u) x = F (Space.tupleFun hs u x) := fun u x =>
    (Vec.coordEquiv A).injective (by
      rw [← hcoord, Space.tupleFun_compVec]
      rfl)
  have hΨ : ∀ (w : Vec A s) (x : AddCircle T),
      Space.tupleFun hs (Space.compVec T hs hP' w) x = P (Vec.vals hs w x) := fun w x => by
    rw [Space.tupleFun_compVec, hcoord, comp_apply, ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨Space.compVec T hs hF', Space.compVec T hs hP', Space.contDiff_compVec hs hF',
    Space.contDiff_compVec hs hP', fun u => ?_, fun w hw => ?_⟩
  · have hu : ∀ x : AddCircle T,
        Vec.vals hs (Space.compVec T hs hF' u.1) x = ι (c.toLoop T hs u x) := fun x => by
      rw [hΦ, ← c.e_toLoop T hs, hFe]
    refine ⟨Space.tupleFun_injective (T := T) hs (ContinuousMap.ext fun x => ?_), hu⟩
    rw [hΨ, hu, hPι, c.e_toLoop T hs]
  · refine ⟨fun x => ?_, Vec.ext_vals (T := T) hs fun x => ?_⟩
    · obtain ⟨g, hg⟩ := hw x
      exact ⟨g, by rw [hΨ, ← hg, hPι]⟩
    · obtain ⟨g, hg⟩ := hw x
      rw [hΦ, hΨ, ← hg, hPι, hFe]

end LieGroup.AmbientCoordinates
