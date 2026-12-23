/-
The linearised equation of a disc of a product covers that of its part in the base.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.FrameFields
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ProductDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.SecondFactor
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.ShearValues
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Fibred

/-!
# Discs of a product over a disc that is cut out

Take a disc of a product between products of subsets, for a structure that covers the complex
structure of the base.  When the part of the disc in the base is cut out, the linearised equation of
the disc covers an equation that is onto.

## Main results

* `SymplecticKhovanov.exists_isFibred_of_isCutOut`: the equation that is onto.
-/

open Set Metric HeegaardFloer EmbeddedKahler FloerAnalysis FloerAnalysis.Orientation SeidelSmith
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

variable {d n : ℕ} {M B : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [TopologicalSpace B] [ChartedSpace (Fin n → ℂ) B] {L V : Set M} {L' V' : Set B}

/-- A product of subsets is tangent to the tangent vectors of the second one. -/
theorem join_zero_mem_tangentVectors_prod {q : M × B} (hq : q.1 ∈ L) {t : Fin n → ℂ}
    (ht : t ∈ tangentVectors L' q.2) :
    joinEquiv d n (0, t) ∈ tangentVectors (L ×ˢ L') q := by
  have h : (0 : Fin d → ℂ) ∈ tangentVectors L q.1 :=
    ⟨fun _ => q.1, contMDiff_const, by rintro _ ⟨_, rfl⟩; exact hq, rfl,
      congrArg (fun L : ℝ →L[ℝ] Fin d → ℂ => L 1) (hasMFDerivAt_const q.1 (0 : ℝ)).mfderiv⟩
  exact (tangentVectors_prod (d := d) (n := n) L L' q).symm ▸ mem_image_of_mem _ ⟨h, ht⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ B]
  {J : B → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × B)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + n) → ℂ) (M × B)} {x y : M × B}

/-- **Over a disc that is cut out the linearised equation covers one that is onto.** -/
theorem exists_isFibred_of_isCutOut {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (hA : IsSheared J O A)
    (hI : IsAlmostComplexPath 𝓘(ℝ, Fin n → ℂ) (complexStructurePath (d := n) B))
    {φ' : WhitneyClass L' V' x.2 y.2} {v : C(closedBall (0 : ℂ) 1, B)} {k : ℕ}
    (hv : IsCutOutWithIndex (d := n) (complexStructurePath B) φ' v k)
    {φ : WhitneyClass (L ×ˢ L') (V ×ˢ V') x y} {r : StripRep (d + n) (M × B)} (hr : r.IsOver φ)
    (hm : ∀ q ∈ HeegaardFloer.strip, (r.map q).2 = diskExtension v (HeegaardFloer.stripPoint q))
    (hl : r.IsLinearization A) :
    ∃ (Q : ℝ × ℝ → (Fin (d + n) → ℂ) →L[ℝ] (Fin n → ℂ))
      (E : ℝ × ℝ → (Fin n → ℂ) →L[ℝ] (Fin (d + n) → ℂ)),
      IsFibred p (r.operator A) Q E ∧ ∀ q ∈ HeegaardFloer.strip, ∀ v,
        Q q v = 0 ↔ ((joinEquiv d n).symm (r.frame q v)).2 = 0 := by
  obtain ⟨r', ⟨m, k', ψ, Q, C⟩, hr', hm', hl', hm₀, -, hb⟩ := hv
  obtain rfl : m = 0 := hm₀
  have hs : SurjOn (r'.operator (complexStructurePath B)) (stripSections n) (stripTargets n) :=
    fun g hg => by
      obtain ⟨ξ, ⟨hξ, hξg, -⟩, -⟩ := (isFraming_zero_iff.1 hb).2.2.2 g hg 0
      exact ⟨ξ, hξ, hξg⟩
  have hm'' : ∀ q ∈ HeegaardFloer.strip, r'.map q = (r.map q).2 := fun q hq => by
    rw [hm' q hq, hm q hq]
  have hAJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M × B) (v : Fin (d + n) → ℂ),
      ((joinEquiv d n).symm (A s p v)).2 =
        complexStructurePath (d := n) B s p.2 ((joinEquiv d n).symm v).2 := by
    intro s hs p v
    obtain ⟨b, hb⟩ := hA.exists_shear s hs p
    obtain ⟨⟨a, t⟩, rfl⟩ := (joinEquiv d n).surjective v
    rw [hb]
    refine (congrArg (fun w => ((joinEquiv d n).symm w).2) (shearedMap_joinEquiv _ b a t)).trans ?_
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨hQd, hE⟩ := hasBoundedDeriv_frameProj hr hr' hm'' rfl rfl
  have hc : ∀ q ∈ HeegaardFloer.strip, ∀ v, r'.coframe q (r'.frame q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).2 v
  have hc' : ∀ q ∈ HeegaardFloer.strip, ∀ v, r'.frame q (r'.coframe q v) = v := fun q hq v =>
    DFunLike.congr_fun (hr'.2.1 q hq).1 v
  have hQ : ∀ q ∈ HeegaardFloer.strip, ∀ v, frameProj r r' q v = 0 ↔
      ((joinEquiv d n).symm (r.frame q v)).2 = 0 := fun q hq v =>
    ⟨fun h => (hc' q hq _).symm.trans ((congrArg (r'.frame q) h).trans (map_zero _)),
      fun h => (congrArg (r'.coframe q) h).trans (map_zero _)⟩
  -- the lift of a section of the base
  have hlift : ∀ q ∈ HeegaardFloer.strip, ∀ v,
      ((joinEquiv d n).symm (r.frame q (frameIncl r r' q v))).2 = r'.frame q v := fun q hq v =>
    (congrArg (fun w => ((joinEquiv d n).symm w).2) (DFunLike.congr_fun (hr.2.1 q hq).1 _)).trans
      (congrArg Prod.snd ((joinEquiv d n).symm_apply_apply _))
  have hmem : ∀ η ∈ stripSections n, (fun q => frameIncl r r' q (η q)) ∈ stripSections (d + n) := by
    refine fun η hη => ⟨field_apply_mem_stripTargets hE hη.1, fun t => ⟨?_, ?_⟩⟩
    · have hq : ((0 : ℝ), t) ∈ HeegaardFloer.strip := ⟨⟨le_rfl, zero_le_one⟩, mem_univ _⟩
      have h1 := mem_image_of_mem (r'.frame (0, t)) (hη.2 t).1
      rw [(hr'.2.2.2.2.1 t).2, hm'' _ hq] at h1
      exact coframe_mem_realVectors (hr.2.1 _ hq).2 (hr.2.2.2.2.1 t).2
        (join_zero_mem_tangentVectors_prod
          (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).2).1 h1)
    · have hq : ((1 : ℝ), t) ∈ HeegaardFloer.strip := ⟨⟨zero_le_one, le_rfl⟩, mem_univ _⟩
      have h1 := mem_image_of_mem (r'.frame (1, t)) (hη.2 t).2
      rw [(hr'.2.2.2.2.1 t).1, hm'' _ hq] at h1
      exact coframe_mem_realVectors (hr.2.1 _ hq).2 (hr.2.2.2.2.1 t).1
        (join_zero_mem_tangentVectors_prod
          (map_mem_of_image_realVectors (hr.2.2.2.2.1 t).1).1 h1)
  refine ⟨frameProj r r', frameIncl r r', isFibred_of_exists_section hp' hQd hE
    (fun q hq v => (congrArg (r'.coframe q) (hlift q hq v)).trans (hc q hq v))
    (fun ξ hξ h q hq => ?_) fun g hg => ?_, hQ⟩
  · have h1 := snd_operator hA.isAlmostComplexPath hI hAJ hr hm'' hl hl' hξ
      (sectionSubmodule n).zero_mem (fun q hq =>
        (map_zero _).trans ((hQ q hq _).1 (h q hq)).symm) hq
    have h2 : r'.operator (complexStructurePath B) 0 = 0 :=
      (isLinearMap_operator r' (complexStructurePath B)).map_zero
    exact (hQ q (TR.openStrip_subset_strip hq) _).2
      (h1.trans ((congrArg (r'.frame q) (congrFun h2 q)).trans (map_zero _)))
  · obtain ⟨η, hη, rfl⟩ := hs hg
    refine ⟨_, hmem η hη, fun q hq => ?_⟩
    have h1 := snd_operator hA.isAlmostComplexPath hI hAJ hr hm'' hl hl' (hmem η hη) hη
      (fun q hq => (hlift q hq _).symm) hq
    exact (congrArg (r'.coframe q) h1).trans (hc q (TR.openStrip_subset_strip hq) _)

end SymplecticKhovanov
