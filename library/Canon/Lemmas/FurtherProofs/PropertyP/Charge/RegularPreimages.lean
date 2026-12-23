/-
The non-degenerate preimages of a map from a framed manifold, counted by an integral.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.Manifold.FrameJacobianIntegral
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Non-degenerate preimages and their signs

Near a non-degenerate preimage a map from a framed manifold to its model space is a diffeomorphism,
so a function with small support integrates against the Jacobian to the sign of the Jacobian times
its integral.

## Main results

* `FurtherProofs.PropertyP.exists_setIntegral_comp_mul_det_eq`: one preimage.
* `FurtherProofs.PropertyP.exists_integral_comp_mul_det_eq`: all preimages of zero.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Module Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}

/-- **A non-degenerate preimage counts with its sign** in the integral of a function against the
Jacobian. -/
theorem exists_setIntegral_comp_mul_det_eq (b : Basis ι ℝ E) (he : IsLocalFrameOn I E ∞ e univ)
    {F : M → E} (hF : ContMDiff I 𝓘(ℝ, E) ∞ F) {x : M}
    (hx : b.det (fun i => frameDeriv e i F x) ≠ 0) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ S, IsOpen S ∧ x ∈ S ∧ S ⊆ O ∧ ∃ V ∈ 𝓝 (F x), ∀ g : E → ℝ, Continuous g →
      (∀ w ∉ V, g w = 0) →
      ∫ z in S, g (F z) * b.det (fun i => frameDeriv e i F z) ∂frameVolume e =
        SignType.sign (b.det fun i => frameDeriv e i F x) * ∫ w, g w ∂b.addHaar := by
  set D : M → ℝ := fun z => b.det fun i => frameDeriv e i F z with hD
  have hDc : Continuous D := continuousOn_univ.1
    (continuousOn_det_frameDeriv b he isOpen_univ fun z _ => hF z)
  -- the inverse function theorem
  let L : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) F x
  have hsurj : Function.Surjective L.toLinearMap := by
    have h1 := (Basis.is_basis_iff_det b).2 (isUnit_iff_ne_zero.2 hx)
    rw [← LinearMap.range_eq_top, eq_top_iff, ← h1.2, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨e i x, rfl⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hF)
    (⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩ : Function.Bijective L)
  -- the domain
  have hW : IsOpen (interior O ∩ {z | 0 < D x * D z}) :=
    isOpen_interior.inter (isOpen_lt continuous_const (continuous_const.mul hDc))
  let j : OpenPartialHomeomorph M E := Φ.toOpenPartialHomeomorph.restrOpen _ hW
  have hj : ∀ z ∈ j.source, F z = j z := fun z hz => hΦ hz.1
  have hjF : ∀ z ∈ j.source, j =ᶠ[𝓝 z] F := fun z hz => by
    filter_upwards [j.open_source.mem_nhds hz] with y hy using (hj y hy).symm
  have hxj : x ∈ j.source := ⟨hxΦ, mem_interior_iff_mem_nhds.2 hO, mul_self_pos.2 hx⟩
  -- the frame on the image
  let f : ι → (w : E) → TangentSpace 𝓘(ℝ, E) w := fun i w =>
    frameDeriv (V := E) e i F (j.symm w)
  have hfj : IsFrameIdentification e f j :=
    { contMDiffOn := hF.contMDiffOn.congr fun z hz => (hj z hz).symm
      contMDiffOn_symm := Φ.contMDiffOn_invFun.mono fun w hw => hw.1
      mfderiv_eq := fun z hz i => by
        rw [(hjF z hz).mfderiv_eq]
        show _ = frameDeriv e i F (j.symm (j z))
        rw [j.left_inv hz]
        rfl }
  have hT := j.open_target.measurableSet
  have hDT : ContinuousOn (fun w => D (j.symm w)) j.target :=
    hDc.comp_continuousOn j.continuousOn_symm
  refine ⟨j.source, j.open_source, hxj, fun z hz => interior_subset hz.2.1, j.target,
    j.open_target.mem_nhds (hj x hxj ▸ j.map_source hxj), fun g hg hgV => ?_⟩
  have hm : ∀ {ν : Measure E}, AEStronglyMeasurable (fun w => g w * D (j.symm w))
    (ν.restrict j.target) := (hg.continuousOn.mul hDT).aestronglyMeasurable hT
  calc ∫ z in j.source, g (F z) * D z ∂frameVolume e
      = ∫ z in j.source, g (j z) * D (j.symm (j z)) ∂frameVolume e :=
        setIntegral_congr_fun j.open_source.measurableSet fun z hz => by
          simp only [j.left_inv hz, hj z hz]
    _ = ∫ w in j.target, g w * D (j.symm w) ∂frameVolume f := by
        rw [← hfj.map_restrict, integral_map (hfj.aemeasurable _) (hfj.map_restrict ▸ hm)]
    _ = ∫ w in j.target, SignType.sign (D x) * g w ∂b.addHaar := by
        have hpos : ∀ w ∈ j.target, 0 < D x * D (j.symm w) := fun w hw => (j.map_target hw).2.2
        have hd : ∀ w, b.addHaar (parallelepiped fun i => f i w) =
            ENNReal.ofReal |D (j.symm w)| := fun w => Measure.addHaar_parallelepiped b _
        rw [frameVolume_vectorSpace b.addHaar, restrict_withDensity hT]
        simp only [hd]
        rw [integral_withDensity_eq_integral_toReal_smul₀
          (f := fun w => (ENNReal.ofReal |D (j.symm w)|)⁻¹)
          (hDT.abs.aemeasurable hT).ennreal_ofReal.inv
          (ae_restrict_of_forall_mem hT fun w hw => by
            rw [ENNReal.inv_lt_top, ENNReal.ofReal_pos, abs_pos]
            exact right_ne_zero_of_mul (hpos w hw).ne')]
        refine setIntegral_congr_fun hT fun w hw => ?_
        have h1 := hpos w hw
        simp only [ENNReal.toReal_inv, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
        rcases pos_and_pos_or_neg_and_neg_of_mul_pos h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · have := h3.ne'
          rw [sign_pos h2, abs_of_pos h3, SignType.coe_one]
          field_simp
        · have := h3.ne
          rw [sign_neg h2, abs_of_neg h3, SignType.coe_neg_one]
          field_simp
    _ = _ := by
        rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hgV]

/-- **The non-degenerate preimages of zero**, counted with signs, give the integral of a function
with support near zero against the Jacobian. -/
theorem exists_integral_comp_mul_det_eq [T2Space M] (b : Basis ι ℝ E)
    (he : IsLocalFrameOn I E ∞ e univ) {F : M → E} (hF : ContMDiff I 𝓘(ℝ, E) ∞ F) {L : Set M}
    (hL : IsCompact L) {C : Set E} (hC : C ∈ 𝓝 0) (hFL : ∀ x, F x ∈ C → x ∈ L)
    (hr : ∀ x, F x = 0 → b.det (fun i => frameDeriv e i F x) ≠ 0) (hZ : {x | F x = 0}.Finite) :
    ∃ V ∈ 𝓝 (0 : E), ∀ g : E → ℝ, Continuous g → (∀ w ∉ V, g w = 0) →
      ∫ x, g (F x) * b.det (fun i => frameDeriv e i F x) ∂frameVolume e =
        (∑ x ∈ hZ.toFinset, (SignType.sign (b.det fun i => frameDeriv e i F x) : ℝ)) *
          ∫ w, g w ∂b.addHaar := by
  classical
  obtain ⟨O, hO, hOd⟩ := hZ.t2_separation
  choose! S hSo hxS hSO V hV hg using fun x (hx : F x = 0) =>
    exists_setIntegral_comp_mul_det_eq b he hF (hr x hx) ((hO x).2.mem_nhds (hO x).1)
  have hrest : IsCompact (F '' (L \ ⋃ x ∈ {x | F x = 0}, S x)) :=
    (hL.diff (isOpen_biUnion hSo)).image hF.continuous
  have hgood : ∀ᶠ w in 𝓝 (0 : E), w ∉ F '' (L \ ⋃ x ∈ {x | F x = 0}, S x) ∧
      (∀ x ∈ {x | F x = 0}, w ∈ V x) ∧ w ∈ C := by
    refine (hrest.isClosed.isOpen_compl.eventually_mem ?_).and
      (((eventually_all_finite hZ).2 fun x hx => ?_).and hC)
    · rintro ⟨x, ⟨hxK, hxS'⟩, hx0⟩
      exact hxS' (mem_biUnion (show x ∈ {x | F x = 0} from hx0) (hxS x hx0))
    · have := hV x hx
      rwa [show F x = 0 from hx] at this
  refine ⟨_, hgood, fun g hgc hgV => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  set G : M → ℝ := fun x => g (F x) * b.det fun i => frameDeriv e i F x with hG
  have hG0 : ∀ x, G x ≠ 0 → x ∈ L ∧ x ∈ ⋃ z ∈ hZ.toFinset, S z := fun x hx => by
    have h1 := not_imp_comm.1 (hgV (F x)) (left_ne_zero_of_mul hx)
    have h2 := hFL x h1.2.2
    refine ⟨h2, by_contra fun h3 => h1.1 ⟨x, ⟨h2, ?_⟩, rfl⟩⟩
    simpa using h3
  have hGi : Integrable G (frameVolume e) :=
    ((hgc.comp hF.continuous).mul (continuousOn_univ.1 (continuousOn_det_frameDeriv b he isOpen_univ
      fun z _ => hF z))).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hL fun x hx => not_not.1 fun h => hx (hG0 x h).1)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ z ∈ hZ.toFinset, S z)
      (fun x hx => not_not.1 fun h => hx (hG0 x h).2),
    integral_biUnion_finset _ (fun x hx => (hSo x (hZ.mem_toFinset.1 hx)).measurableSet)
      (fun x hx z hz hxz => (hOd (hZ.mem_toFinset.1 hx) (hZ.mem_toFinset.1 hz) hxz).mono
        (hSO x (hZ.mem_toFinset.1 hx)) (hSO z (hZ.mem_toFinset.1 hz)))
      (fun x _ => hGi.integrableOn), Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => hg x (hZ.mem_toFinset.1 hx) g hgc fun w hw =>
    hgV w fun h => hw (h.2.1 x (hZ.mem_toFinset.1 hx))

end FurtherProofs.PropertyP
