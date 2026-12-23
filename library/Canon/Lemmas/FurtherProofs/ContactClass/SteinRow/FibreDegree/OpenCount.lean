/-
The non-degenerate preimages of a map defined on an open set, counted by an integral.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.RegularPreimages

/-!
# Preimages of a map defined on an open set

`FurtherProofs.PropertyP.exists_integral_comp_mul_det_eq` counts the non-degenerate preimages of
zero of a map from a framed manifold to its model space.  Here the map is defined on an open set
only, over a neighbourhood of zero in which it is proper.

## Main results

* `FurtherProofs.ContactClass.exists_setIntegral_comp_mul_det_eq_sum`: the preimages are finitely
  many and the integral of a function with small support counts them with signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Module Set Filter Manifold

noncomputable section

namespace FurtherProofs.ContactClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- **The non-degenerate preimages of zero in an open set**, over a neighbourhood of zero in which
the map is proper, are finitely many; with signs they give the integral of a function with support
near zero against the Jacobian. -/
theorem exists_setIntegral_comp_mul_det_eq_sum (b : Basis ι ℝ E)
    (he : IsLocalFrameOn I E ∞ e univ) {W : Set M} (hW : IsOpen W) {F : M → E}
    (hF : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, E) ∞ F x) {C : Set E} (hC : C ∈ 𝓝 0) {K : Set M}
    (hK : IsCompact K) (hKW : K ⊆ W) (hKC : ∀ x ∈ W, F x ∈ C → x ∈ K)
    (hr : ∀ x ∈ W, F x = 0 → b.det (fun i => frameDeriv e i F x) ≠ 0) :
    ∃ hZ : {x | x ∈ W ∧ F x = 0}.Finite, ∃ V ∈ 𝓝 (0 : E), ∀ g : E → ℝ, Continuous g →
      (∀ w ∉ V, g w = 0) →
      ∫ x in W, g (F x) * b.det (fun i => frameDeriv e i F x) ∂frameVolume e =
        (∑ x ∈ hZ.toFinset, (SignType.sign (b.det fun i => frameDeriv e i F x) : ℝ)) *
          ∫ w, g w ∂b.addHaar := by
  classical
  have hFc : ContinuousOn F K := fun x hx => (hF x (hKW hx)).continuousAt.continuousWithinAt
  set P : Set M := {x | x ∈ W ∧ F x = 0} with hP
  have hPK : P = K ∩ F ⁻¹' {0} := by
    ext x
    exact ⟨fun h => ⟨hKC x h.1 (h.2 ▸ mem_of_mem_nhds hC), h.2⟩, fun h => ⟨hKW h.1, h.2⟩⟩
  have hPf : P.Finite := by
    have hPc : IsCompact P := by
      rw [hPK]
      exact hK.of_isClosed_subset (hFc.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton)
        inter_subset_left
    refine hPc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
    obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1
      (eventually_eq_of_det_frameDeriv_ne_zero b (eventually_of_mem (hW.mem_nhds hx.1) hF)
        (hr x hx.1 hx.2))
    exact ⟨N, hNo, Subset.antisymm (fun z hz => hN z hz.1 (hz.2.2.trans hx.2.symm))
      (singleton_subset_iff.2 ⟨hxN, hx⟩)⟩
  refine ⟨hPf, ?_⟩
  obtain ⟨O, hO, hOd⟩ := hPf.t2_separation
  -- near each preimage the map agrees with one defined everywhere
  have hloc : ∀ x ∈ P, ∃ S, IsOpen S ∧ x ∈ S ∧ S ⊆ O x ∩ W ∧ ∃ V ∈ 𝓝 (0 : E), ∀ g : E → ℝ,
      Continuous g → (∀ w ∉ V, g w = 0) →
      ∫ z in S, g (F z) * b.det (fun i => frameDeriv e i F z) ∂frameVolume e =
        SignType.sign (b.det fun i => frameDeriv e i F x) * ∫ w, g w ∂b.addHaar := by
    intro x hx
    obtain ⟨G, hG, hGF⟩ := exists_contMDiff_eventuallyEq (eventually_of_mem (hW.mem_nhds hx.1) hF)
    obtain ⟨N, hN, hNo, hxN⟩ := _root_.eventually_nhds_iff.1 hGF
    have hd : ∀ z ∈ N, (fun i => frameDeriv e i G z) = fun i => frameDeriv e i F z := fun z hz =>
      funext fun i => congrArg (fun L : TangentSpace I z →L[ℝ] E => L (e i z))
        (Filter.EventuallyEq.mfderiv_eq (eventually_of_mem (hNo.mem_nhds hz) hN))
    obtain ⟨S, hS, hxS, hSO, V, hV, h⟩ := PropertyP.exists_setIntegral_comp_mul_det_eq b he hG
      (x := x) (by rw [hd x hxN]; exact hr x hx.1 hx.2)
      (inter_mem (((hO x).2.inter hW).mem_nhds ⟨(hO x).1, hx.1⟩) (hNo.mem_nhds hxN))
    rw [hN x hxN, hx.2] at hV
    refine ⟨S, hS, hxS, fun z hz => (hSO hz).1, V, hV, fun g hg hgV => ?_⟩
    rw [← hd x hxN, ← h g hg hgV]
    exact setIntegral_congr_fun hS.measurableSet fun z hz => by
      rw [hd z (hSO hz).2, hN z (hSO hz).2]
  choose! S hSo hxS hSO V hV hg using hloc
  have hrest : IsCompact (F '' (K \ ⋃ x ∈ P, S x)) :=
    (hK.diff (isOpen_biUnion hSo)).image_of_continuousOn (hFc.mono sdiff_subset)
  have hgood : ∀ᶠ w in 𝓝 (0 : E), w ∉ F '' (K \ ⋃ x ∈ P, S x) ∧ (∀ x ∈ P, w ∈ V x) ∧ w ∈ C := by
    refine (hrest.isClosed.isOpen_compl.eventually_mem ?_).and
      (((eventually_all_finite hPf).2 hV).and hC)
    rintro ⟨x, ⟨hxK, hxS'⟩, hx0⟩
    exact hxS' (mem_biUnion (show x ∈ P from ⟨hKW hxK, hx0⟩) (hxS x ⟨hKW hxK, hx0⟩))
  refine ⟨_, hgood, fun g hgc hgV => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  set G : M → ℝ := fun x => g (F x) * b.det fun i => frameDeriv e i F x with hG
  have hG0 : ∀ x ∈ W, G x ≠ 0 → x ∈ K ∧ x ∈ ⋃ z ∈ hPf.toFinset, S z := fun x hxW hx => by
    have h1 := not_imp_comm.1 (hgV (F x)) (left_ne_zero_of_mul hx)
    have h2 := hKC x hxW h1.2.2
    refine ⟨h2, by_contra fun h3 => h1.1 ⟨x, ⟨h2, ?_⟩, rfl⟩⟩
    simpa using h3
  have hGc : ContinuousOn G W :=
    (hgc.comp_continuousOn fun x hx => (hF x hx).continuousAt.continuousWithinAt).mul
      (continuousOn_det_frameDeriv b he hW hF)
  have hind := Degree.continuous_indicator_of_eq_zero hW hK.isClosed hKW hGc fun x hx hxK =>
    not_not.1 fun h => hxK (hG0 x hx h).1
  have hsupp : ∀ x, W.indicator G x ≠ 0 → x ∈ K ∧ x ∈ ⋃ z ∈ hPf.toFinset, S z := fun x hx => by
    have hxW := mem_of_indicator_ne_zero hx
    exact hG0 x hxW (by rwa [indicator_of_mem hxW] at hx)
  have hint : Integrable (W.indicator G) (frameVolume e) :=
    hind.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx =>
      not_not.1 fun h => hx (hsupp x h).1)
  rw [← integral_indicator hW.measurableSet,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ z ∈ hPf.toFinset, S z)
      (fun x hx => not_not.1 fun h => hx (hsupp x h).2),
    integral_biUnion_finset _ (fun x hx => (hSo x (hPf.mem_toFinset.1 hx)).measurableSet)
      (fun x hx z hz hxz => (hOd (hPf.mem_toFinset.1 hx) (hPf.mem_toFinset.1 hz) hxz).mono
        (fun w hw => (hSO x (hPf.mem_toFinset.1 hx) hw).1)
        (fun w hw => (hSO z (hPf.mem_toFinset.1 hz) hw).1))
      (fun x _ => hint.integrableOn), Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := hPf.mem_toFinset.1 hx
  rw [setIntegral_congr_fun (hSo x hx').measurableSet
    (fun z hz => indicator_of_mem (hSO x hx' hz).2 G)]
  exact hg x hx' g hgc fun w hw => hgV w fun h => hw (h.2.1 x hx')

end FurtherProofs.ContactClass
