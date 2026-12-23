/-
Transversality over the strip does not depend on the representative.
-/
import Canon.FloerAnalysis.Naturality.StripTransversality
import Canon.Lemmas.Analysis.EndomorphismInverse
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# Transversality over the strip in every frame

Two representatives along one strip whose operators linearise the equation of a family `K` over
the strip differ by the change of frame, which carries sections to sections and targets to
targets and conjugates the one operator to the other.  So surjectivity of the linearised equation
is a property of the strip alone.

## Main results

* `FloerTheory.StripFrames.familyOperator_reframe`: the change of frame conjugates the operators.
* `FloerTheory.StripFrames.surjOn_familyOperator_iff`: one operator is onto when the other is.
* `FloerTheory.StripFrames.isTransverseStripFamily_iff_forall`: in a transverse family the operator
  of every representative of every strip is onto.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation

noncomputable section

namespace FloerTheory.StripFrames

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r r' : StripRep d X}
  {K : ℝ → ℝ → ∀ z : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) z →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) z}

/-- Along a smooth representative and for a smooth family the operator of a section is continuous
up to the edges. -/
theorem continuousOn_familyOperator (hr : r.IsOver φ)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) {ξ : ℝ × ℝ → Fin d → ℂ}
    (hξ : ContDiffOn ℝ ∞ ξ HeegaardFloer.strip) :
    ContinuousOn (familyOperator r K ξ) HeegaardFloer.strip := by
  have hD := hξ.continuousOn_fderivWithin uniqueDiffOn_strip (by simp)
  refine ContinuousOn.congr (f := fun p => fderivWithin ℝ ξ HeegaardFloer.strip p (1, 0) +
    r.coframe p (K p.1 p.2 (r.map p)
      (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))) + r.potential p (ξ p))
    ?_ (fun p hp => by simp only [familyOperator, StripRep.operator, if_pos hp])
  refine ((hD.clm_apply continuousOn_const).add ?_).add
    (hr.2.2.2.1.continuousOn.clm_apply hξ.continuousOn)
  intro p hp
  set z := r.map p
  have hzs : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := mem_extChartAt_source z
  obtain ⟨hfic, hev⟩ := contDiffWithinAt_frameInChart hr hp hzs
  obtain ⟨u, hu⟩ := frameInChart_inverse (hr.2.1 p hp) hzs
  have hT : ContinuousOn (fun q => (⟨r.map q, K q.1 q.2 (r.map q)
      (r.frame q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) HeegaardFloer.strip :=
    hK.2.continuousOn.comp (continuousOn_id.prodMk (hr.2.2.1.continuousOn.comp
      (continuousOn_id.prodMk (hD.clm_apply continuousOn_const)) fun q hq => ⟨hq, mem_univ _⟩))
      fun q hq => ⟨hq, mem_univ _⟩
  have hsrc : (⟨r.map p, K p.1 p.2 (r.map p)
      (r.frame p (fderivWithin ℝ ξ HeegaardFloer.strip p (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X) ∈
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).source := by
    rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
    rwa [extChartAt_source] at hzs
  have he := (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z).continuousAt hsrc
  have h1 := (continuous_snd.continuousAt.comp he).comp_continuousWithinAt
    (f := fun q => (⟨r.map q, K q.1 q.2 (r.map q)
      (r.frame q (fderivWithin ℝ ξ HeegaardFloer.strip q (0, 1)))⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (hT p hp)
  have hi : ContinuousWithinAt (fun q => Ring.inverse (r.frameInChart z q))
      HeegaardFloer.strip p :=
    ((hu ▸ (u.contDiffAt_ringInverse (n := ∞)).continuousAt :
      ContinuousAt Ring.inverse (r.frameInChart z p)).comp_continuousWithinAt
        hfic.continuousWithinAt)
  have hval : ∀ q ∈ HeegaardFloer.strip, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source →
      ∀ w : Fin d → ℂ, r.coframe q w = Ring.inverse (r.frameInChart z q)
        ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
          (⟨r.map q, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2) := by
    intro q hq hqs w
    have hU := frameInChart_inverse (hr.2.1 q hq) hqs
    have h2 : r.frameInChart z q (r.coframe q w) =
        (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) z
          (⟨r.map q, w⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)).2 := by
      rw [trivializationAt_snd_eq hqs]
      have := DFunLike.congr_fun (hr.2.1 q hq).1 w
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
      show (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (extChartAt 𝓘(ℝ, Fin d → ℂ) z) (r.map q) :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) (r.frame q (r.coframe q w)) = _
      rw [this]
    rw [← h2]
    exact (DFunLike.congr_fun (Ring.inverse_mul_cancel _ hU) (r.coframe q w)).symm
  refine (hi.clm_apply h1).congr_of_eventuallyEq ?_ (hval p hp hzs _)
  filter_upwards [hev, self_mem_nhdsWithin] with q hq hqs
  exact hval q hqs hq _

/-- For two linearisations along one strip the change of frame carries the one operator to the
other. -/
theorem familyOperator_reframe (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (hl : IsFamilyLinearization r K)
    (hl' : IsFamilyLinearization r' K) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    familyOperator r' K (r.reframe r' 0 ξ) = r.reframe r' 0 (familyOperator r K ξ) := by
  have hs : r.IsSmoothlyOver φ := ⟨hr, fun _ _ ⟨l, _, _, hl, _, _, hf, _⟩ => ⟨l, hl, hf⟩⟩
  have hs' : r'.IsSmoothlyOver φ := ⟨hr', fun _ _ ⟨l, _, _, hl, _, _, hf, _⟩ => ⟨l, hl, hf⟩⟩
  have hm0 : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map (p.1, p.2 - 0) := fun p hp => by
    rw [sub_zero]; exact hm p hp
  have hg := reframe_mem_stripSections hs hs' hm0 hξ
  have hcont : ContinuousOn (r.reframe r' 0 (familyOperator r K ξ)) HeegaardFloer.strip :=
    (contDiffOn_frameChange hr hr' hm0).continuousOn.clm_apply
      ((continuousOn_familyOperator hr hK hξ.1.2.1).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun q hq => shift_mem_strip hq 0)
  have he : EqOn (familyOperator r' K (r.reframe r' 0 ξ))
      (r.reframe r' 0 (familyOperator r K ξ)) HeegaardFloer.strip := by
    refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (fun p hp => ?_)
      (continuousOn_familyOperator hr' hK hg.1.2.1) hcont
      (prod_mono Ioo_subset_Icc_self Subset.rfl) strip_subset_closure_interior
    have h := operator_reframe_apply (J := fun s => K s p.2) hs hs' hm0 hp
      (by rw [sub_zero]; exact hl ξ hξ p hp) (hl' _ hg p hp)
    simpa [familyOperator, StripRep.reframe] using h
  funext p
  by_cases hp : p ∈ HeegaardFloer.strip
  · exact he hp
  · simp [familyOperator, StripRep.operator, StripRep.reframe, hp]

/-- If the operator of one linearisation along a strip is onto, so is that of every other. -/
theorem surjOn_familyOperator_of_surjOn (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (hl : IsFamilyLinearization r K)
    (hl' : IsFamilyLinearization r' K)
    (h : SurjOn (familyOperator r K) (stripSections d) (stripTargets d)) :
    SurjOn (familyOperator r' K) (stripSections d) (stripTargets d) := by
  have hs : r.IsSmoothlyOver φ := ⟨hr, fun _ _ ⟨l, _, _, hl, _, _, hf, _⟩ => ⟨l, hl, hf⟩⟩
  have hs' : r'.IsSmoothlyOver φ := ⟨hr', fun _ _ ⟨l, _, _, hl, _, _, hf, _⟩ => ⟨l, hl, hf⟩⟩
  intro g hg
  have hg' : r'.reframe r 0 g ∈ stripTargets d :=
    reframe_mem_stripTargets hs' hs (fun p hp => by rw [sub_zero]; exact (hm p hp).symm) hg
  obtain ⟨ξ, hξ, hξe⟩ := h hg'
  refine ⟨r.reframe r' 0 ξ, reframe_mem_stripSections hs hs'
    (fun p hp => by rw [sub_zero]; exact hm p hp) hξ, ?_⟩
  rw [familyOperator_reframe hr hr' hm hK hl hl' hξ, hξe]
  have := reframe_reframe (r := r') (r' := r) (c := 0) hr' hr hg.1
  rwa [neg_zero] at this

/-- Surjectivity does not depend on the representative and its frame. -/
theorem surjOn_familyOperator_iff (hr : r.IsOver φ) (hr' : r'.IsOver φ)
    (hm : ∀ p ∈ HeegaardFloer.strip, r'.map p = r.map p)
    (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (hl : IsFamilyLinearization r K)
    (hl' : IsFamilyLinearization r' K) :
    SurjOn (familyOperator r K) (stripSections d) (stripTargets d) ↔
      SurjOn (familyOperator r' K) (stripSections d) (stripTargets d) :=
  ⟨surjOn_familyOperator_of_surjOn hr hr' hm hK hl hl',
    surjOn_familyOperator_of_surjOn hr' hr (fun p hp => (hm p hp).symm) hK hl' hl⟩

/-- A family is transverse exactly when every strip has a linearisation and the operator of each
of its linearisations is onto, whatever the frame. -/
theorem isTransverseStripFamily_iff_forall :
    IsTransverseStripFamily K Tα Tβ ↔
      ∀ x ∈ Tα ∩ Tβ, ∀ y ∈ Tα ∩ Tβ, ∀ (φ : WhitneyClass Tα Tβ x y),
        ∀ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ x y φ,
          (∃ r : StripRep d X, r.IsOver φ ∧
            (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) ∧
            IsFamilyLinearization r K) ∧
          ∀ r : StripRep d X, r.IsOver φ →
            (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) →
            IsFamilyLinearization r K →
              SurjOn (familyOperator r K) (stripSections d) (stripTargets d) := by
  constructor
  · intro h x hx y hy φ u hu
    obtain ⟨r₀, hr₀, hm₀, hl₀, hs₀⟩ := h x hx y hy φ u hu
    refine ⟨⟨r₀, hr₀, hm₀, hl₀⟩, fun r hr hm hl => ?_⟩
    exact surjOn_familyOperator_of_surjOn hr₀ hr (fun p hp => (hm p hp).trans (hm₀ p hp).symm)
      hu.1 hl₀ hl hs₀
  · intro h x hx y hy φ u hu
    obtain ⟨⟨r, hr, hm, hl⟩, hall⟩ := h x hx y hy φ u hu
    exact ⟨r, hr, hm, hl, hall r hr hm hl⟩

end FloerTheory.StripFrames

end
