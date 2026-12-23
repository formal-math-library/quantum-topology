/-
Sums with spheres in a crossed section.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FieldOperator
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CrossedRep

/-!
# Sums with spheres in a crossed section

A sum with spheres of a representative in a crossed section is one in the manifold.

## Main results

* `SeidelSmith.IsCrossedSection.isSphereSum_crossedRep`: sums with spheres.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.IsCrossedSection

variable {d n m : ℕ} {e : FibreSplitting d n m} {Z X : Type*} [TopologicalSpace Z]
  [ChartedSpace (Fin d → ℂ) Z] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Z] [TopologicalSpace X]
  [ChartedSpace (Fin m → ℂ) X] [IsManifold 𝓘(ℝ, Fin m → ℂ) ∞ X] {c : Fin n → ℝ} {j : C(Z, X)}
  {N : Z → (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) Z}
  {J : EndomorphismPath 𝓘(ℝ, Fin m → ℂ) X} {Aα Aβ : Set Z} {Tα Tβ : Set X}
  (h : IsCrossedSection e c j N J' J Aα Aβ Tα Tβ) {r r' : StripRep d Z}
include h

/-- **Sums with spheres in a crossed section are sums with spheres in the manifold.** -/
theorem isSphereSum_crossedRep (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin m → ℂ) J) {k : ℕ}
    {M : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {p : Fin k → ℝ × ℝ}
    {v : Fin k → (Fin d → ℂ) →L[ℝ] ℂ} (hS : r.IsSphereSum J' r' M p v) :
    (crossedRep e c j N r).IsSphereSum J (crossedRep e c j N r') (fun q => blockMap e (M q) 1) p
      fun i => (v i).comp e.fst := by
  have hlead : ∀ q ∈ strip, M q * lead r J' q = lead r' J' q * M q := fun q hq =>
    ContinuousLinearMap.ext fun w => hS.map_complexStructure q hq w
  have hps : ∀ i, p i ∈ strip := fun i => by
    obtain ⟨S, a, ρ, hsp, hp, -⟩ := hS.exists_sphere
    have h1 := hsp.2.1 (p i) (hp i).le
    exact ⟨Ioo_subset_Icc_self h1.1, mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ (fun q => blockMap e (M q) 1) strip :=
    (contDiff_blockMap e 1).comp_contDiffOn hS.contDiffOn
  refine
    { almostComplex := fun s hs x w => hJ.1 s hs x w
      isFramed := ⟨h.isFramed_crossedRep hS.isFramed.1, h.isFramed_crossedRep hS.isFramed.2⟩
      exists_sphere := ?_
      injective := hS.injective
      contDiffOn := hM
      map_complexStructure := fun q hq w => ?_
      bijective := fun q hq hqp => ?_
      surjective := fun i z => ?_
      eq_zero_iff := fun i w => ?_
      simpleZero := fun i => ?_
      apply_complexStructure := fun i w => ?_
      operator_comp := fun ξ hξ => ?_ }
  · obtain ⟨S, a, ρ, ⟨hρ, hin, hinf, H, hH, hH'⟩, hp, hout⟩ := hS.exists_sphere
    refine ⟨j.comp S, a, ρ, ⟨hρ, hin, congrArg j hinf, fun τ q => j (H τ q),
      j.continuous.comp_continuousOn hH, fun q hq => ?_⟩, hp, fun q hq hd => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := hH' q hq
      refine ⟨(congrArg j h0).trans ?_, congrArg j h1, fun hd τ hτ => congrArg j (h2 hd τ hτ)⟩
      simp only [StripRep.attachSphere, apply_ite j]
      rfl
    · obtain ⟨h1, h2⟩ := hout q hq hd
      refine ⟨congrArg j h1, ?_⟩
      rw [h2]
      exact (h.coframe_mul_frame_crossedRep rfl h1).symm
  · have h1 := h.lead_crossedRep r hq
    have h2 := h.lead_crossedRep r' hq
    have h3 : blockMap e (M q) 1 * lead (crossedRep e c j N r) J q =
        lead (crossedRep e c j N r') J q * blockMap e (M q) 1 := by
      rw [h1, h2, blockMap_mul, blockMap_mul, hlead q hq, one_mul, mul_one]
    exact DFunLike.congr_fun h3 w
  · exact ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_blockMap e
      (ContinuousLinearMap.isUnit_iff_bijective.2 (hS.bijective q hq hqp)) isUnit_one)
  · obtain ⟨w, hw⟩ := hS.surjective i z
    exact ⟨e.inl w, by simpa using hw⟩
  · constructor
    · intro hw
      obtain ⟨z, hz⟩ := (hS.eq_zero_iff i _).1 (show v i (e.fst w) = 0 from hw)
      exact ⟨e.inl z + e.inr (e.snd w), by simp [hz]⟩
    · rintro ⟨z, rfl⟩
      exact (hS.eq_zero_iff i _).2 ⟨e.fst z, by simp⟩
  · obtain ⟨w, hw0, hw1, hw2⟩ := hS.simpleZero i
    have hd : ∀ a, (v i).comp e.fst (fderivWithin ℝ (fun q => blockMap e (M q) 1) strip (p i) a
        (e.inl w)) = v i (fderivWithin ℝ M strip (p i) a w) := fun a => by
      have h1 := (hS.contDiffOn _ (hps i)).differentiableWithinAt (by simp)
      have h2 := (((hasFDerivWithinAt_const e.inl (p i) strip).clm_comp
        (h1.hasFDerivWithinAt.clm_comp (hasFDerivWithinAt_const e.fst (p i) strip))).add_const
          (e.inr.comp ((1 : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)).comp e.snd))).fderivWithin
        (uniqueDiffOn_strip _ (hps i))
      rw [show fderivWithin ℝ (fun q => blockMap e (M q) 1) strip (p i) = _ from h2]
      simp
    exact ⟨e.inl w, by simp [hw0], by rwa [hd], by rw [hd, hd, hw2]⟩
  · have h1 := DFunLike.congr_fun (h.lead_crossedRep r' (hps i)) w
    show v i (e.fst (lead (crossedRep e c j N r') J (p i) w)) = _
    rw [h1, fst_blockMap]
    exact hS.apply_complexStructure i (e.fst w)
  · have hη : ContDiffOn ℝ ∞ (fun q => blockMap e (M q) 1 (ξ q)) strip := hM.clm_apply hξ.1.2.1
    have h1 : (fun q => e.fst ((crossedRep e c j N r').operator J
        (fun q => blockMap e (M q) 1 (ξ q)) q)) =
          fun q => M q (e.fst ((crossedRep e c j N r).operator J ξ q)) := by
      rw [h.fst_operator_crossedRep r' hη, show (fun q => e.fst (blockMap e (M q) 1 (ξ q))) =
        fun q => M q (e.fst (ξ q)) from funext fun q => fst_blockMap _ _ _ _]
      refine (hS.operator_comp _ (comp_mem_stripSections e.fst
        (fun _ hv => (e.fst_snd_mem_realVectors hv).1) hξ)).trans ?_
      exact funext fun q => congrArg (M q) (congrFun (h.fst_operator_crossedRep r hξ.1.2.1) q).symm
    have h2 : (fun q => e.snd ((crossedRep e c j N r').operator J
        (fun q => blockMap e (M q) 1 (ξ q)) q)) =
          fun q => e.snd ((crossedRep e c j N r).operator J ξ q) := by
      rw [h.snd_operator_crossedRep r' hη, h.snd_operator_crossedRep r hξ.1.2.1]
      congr 1
      exact funext fun q => by simp
    funext q
    rw [← e.inl_add_inr ((crossedRep e c j N r').operator J (fun q => blockMap e (M q) 1 (ξ q)) q),
      show e.fst _ = _ from congrFun h1 q, show e.snd _ = _ from congrFun h2 q]
    simp [blockMap]

end SeidelSmith.IsCrossedSection
