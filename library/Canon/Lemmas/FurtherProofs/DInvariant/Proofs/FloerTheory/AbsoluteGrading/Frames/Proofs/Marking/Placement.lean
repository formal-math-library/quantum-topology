import Canon.Bridge.Proofs.Surface.CurveSmoothing
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.NodeCurves
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Frames.Proofs.Transport
import Canon.Lemmas.Surface.Curve

/-!
# Placing curves on a pointed system

Disjoint simple closed curves of the standard surface that do not separate it, with a point off
them, are carried onto the circles and the marked point of any pointed system: the curves are
smoothed one at a time and the smooth systems are transported.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.IsPointedSystem.exists_homeomorph`: the
  homeomorphism. -/

open Set Function Topology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- **Placement**: disjoint non-separating simple closed curves and a point off them go onto a
pointed system by a homeomorphism of the standard surface with the surface of the system. -/
theorem IsPointedSystem.exists_homeomorph {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {z : S} {g : ℕ} {a : Fin g → Circle → S} (ha : IsPointedSystem z a)
    {B : Fin g → Set (Surface.standard g)} (hB : ∀ i, Surface.IsSimpleClosedCurve (B i))
    (hd : Pairwise (Disjoint on B)) {q : Surface.standard g} (hq : ∀ i, q ∉ B i)
    (hconn : IsConnected (⋃ i, B i)ᶜ) :
    ∃ e : Surface.standard g ≃ₜ S, e q = z ∧ ∀ i, e '' B i = range (a i) := by
  classical
  obtain ⟨T, -, -, d, -, -, -, _, hT⟩ := exists_planeModel S ha.isOfType
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have := ha.isOfType.compactSpace
  have hTc : CompactSpace T.carrier := d.toHomeomorph.compactSpace
  obtain ⟨D, P, -, -, -, hP, ⟨e₁⟩⟩ := ha.isOfType
  obtain rfl := Finset.card_eq_zero.1 hP
  let e₀ : Surface.standard g ≃ₜ T.carrier :=
    (e₁.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).symm.trans
      d.toHomeomorph
  have h : ∀ A : Finset (Fin g), ∃ h : Surface.standard g ≃ₜ T.carrier, h q = e₀ q ∧
      ∀ i ∈ A, ∃ x : Canon.SimpleClosedCurve (𝓡 2) T.carrier, h '' B i = x.range := by
    intro A
    induction A using Finset.induction_on with
    | empty => exact ⟨e₀, rfl, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | @insert k A hk ih =>
      obtain ⟨h, hhq, hA⟩ := ih
      set P : Set T.carrier := insert (h q) (⋃ i ∈ {i | i ≠ k}, h '' B i) with hP'
      have hclosed : IsClosed P := by
        rw [hP', insert_eq]
        refine isClosed_singleton.union ((Set.toFinite _).isClosed_biUnion fun i _ => ?_)
        obtain ⟨η, hη, hr⟩ := hB i
        exact ((hr ▸ isCompact_range hη.continuous).image h.continuous).isClosed
      have hdisj : Disjoint (h '' B k) P := by
        rw [hP', disjoint_left]
        rintro _ ⟨y, hy, rfl⟩ (e | hyP)
        · exact hq k (h.injective e ▸ hy)
        · obtain ⟨i, hi, w, hw, e⟩ := mem_iUnion₂.1 hyP
          exact disjoint_left.1 (hd hi) hw (h.injective e ▸ hy)
      obtain ⟨x, F, -, -, hfix, h1⟩ := Surface.exists_isotopy_image_eq_smooth hclosed
        ((hB k).image h.isEmbedding) hdisj
      refine ⟨h.trans (F 1), ?_, fun i hi => ?_⟩
      · exact (hfix 1 _ (mem_insert _ _)).trans hhq
      rw [show ⇑(h.trans (F 1)) = F 1 ∘ h from rfl, image_comp]
      rcases eq_or_ne i k with rfl | hne
      · exact ⟨x, h1⟩
      · obtain ⟨y, hy⟩ := hA i ((Finset.mem_insert.1 hi).resolve_left hne)
        exact ⟨y, ((EqOn.image_eq fun w hw => hfix 1 w (mem_insert_of_mem _
          (mem_biUnion (s := {i | i ≠ k}) hne hw))).trans (image_id _)).trans hy⟩
  obtain ⟨h, -, hA⟩ := h Finset.univ
  choose x hx using fun i => hA i (Finset.mem_univ i)
  choose c hc hcr using fun i => FloerAnalysis.MOV.exists_circle (x i)
  let ψ : Surface.standard g ≃ₜ S := h.trans d.symm.toHomeomorph
  have hψ : ∀ i, range (d.symm ∘ c i) = ψ '' B i := fun i => by
    rw [range_comp, hcr, ← hx, ← image_comp]
    rfl
  have hsys : IsPointedSystem (ψ q) fun i => d.symm ∘ c i := by
    refine ⟨ha.isOfType, fun i => ?_, fun i j hij => ?_, fun i hi => ?_, ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 (hc i)
      refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
        ⟨d.symm.contMDiff.comp h₁, d.symm.injective.comp h₂, fun w => ?_⟩
      rw [mfderiv_comp w (d.symm.contMDiff.mdifferentiable (by simp) _)
        (h₁.mdifferentiable (by simp) _), ← d.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
      exact (d.symm.mfderivToContinuousLinearEquiv (by simp) (c i w)).injective.comp (h₃ w)
    · show Disjoint (range (d.symm ∘ c i)) (range (d.symm ∘ c j))
      rw [hψ, hψ, disjoint_image_iff ψ.injective]
      exact hd hij
    · rw [hψ] at hi
      obtain ⟨y, hy, e⟩ := hi
      exact hq i (ψ.injective e ▸ hy)
    · simp only [hψ]
      rw [← image_iUnion, ← ψ.image_compl]
      exact hconn.image _ ψ.continuous.continuousOn
  obtain ⟨Φ, -, hΦz, hΦ⟩ := hsys.exists_transport ha
  refine ⟨ψ.trans Φ.toHomeomorph, hΦz, fun i => ?_⟩
  rw [show ⇑(ψ.trans Φ.toHomeomorph) = Φ ∘ ψ from rfl, image_comp, ← hψ]
  exact hΦ i

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
