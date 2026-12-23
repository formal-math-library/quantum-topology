/-
Tests along a holomorphic map from variations after a motion of the domain.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FillCokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.MovedEquation
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.MovedFields

/-!
# Tests from fields

Near a zero of the universal equation that is a disc after a motion, the variations of the map and
of the motion are fields along the disc and on its domain.  Less the motions of the disc itself,
these have compact support off the punctures and keep the boundary condition, so that they give
tests for the linearised equation of the disc.

## Main results

* `KnotContact.isTest_inverse_complexFrame`: fields along a map as tests.
* `KnotContact.exists_isTest_of_field`: tests from a field along a disc and one on its domain.
* `KnotContact.hasDerivAt_slope`: the slopes of the motions of a disc.
-/

open Set Filter Topology Metric
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness (IsFamily)
open Gluing (MarkedDisc)
open ScaledHalfPlane (IsTest)

variable {𝒯 : Set Compactness.Target} {L : Set Phase} {N : Phase → Phase}
  {J : Phase → Phase →L[ℝ] Phase} {X : Finset ℂ} {u ζ : ℂ → Phase} {C : ℝ} {k : ℕ}
  {D : MarkedDisc k 0}

/-- Fields along a map that vanish at its ends and keep its boundary condition are tests. -/
theorem isTest_inverse_complexFrame (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hu : IsBoundedMap L X C u) (hi : ∀ z ∈ upperHalf \ X, (complexFrame J (u z)).IsInvertible)
    (hζ : ContDiffOn ℝ ∞ ζ (upperHalf \ X)) {K : Set ℂ} (hK : IsCompact K) (hKX : K ⊆ upperHalf \ X)
    (hζ0 : ∀ z ∈ upperHalf, z ∉ K → ζ z = 0)
    (hb : ∀ s : ℝ, (s : ℂ) ∉ X → fderiv ℝ N (u s) (ζ s) = 0) :
    IsTest X (fun s => boundarySpace N J (u s)) fun z => (complexFrame J (u z)).inverse (ζ z) where
  contDiffOn z hz := by
    by_cases h : z ∈ K
    · have hzX := hKX h
      have h1 := ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hzX
      have h2 : ContDiffWithinAt ℝ ∞ (fun z => complexFrame J (u z)) upperHalf z :=
        (contDiffAt_complexFrame hJ (hu.fibre_ne_zero z hzX)).comp_contDiffWithinAt z h1
      have h3 := (hi z hzX).contDiffAt_map_inverse (n := ∞)
      exact (h3.comp_contDiffWithinAt z h2).clm_apply
        (ScaledHalfPlane.contDiffWithinAt_of_sdiff hζ hzX)
    · refine (contDiffWithinAt_const (c := (0 : Vec))).congr_of_eventuallyEq ?_ (by
        simp only [hζ0 z hz h, map_zero])
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds h)] with w hw hwK
      rw [hζ0 w hw hwK, map_zero]
  boundary s := by
    have hs : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
    by_cases h : (s : ℂ) ∈ K
    · exact LinearMap.mem_ker.2 (by
        simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
          (hi _ (hKX h)).self_apply_inverse, hb s (hKX h).2])
    · simp only [hζ0 s hs h, map_zero, zero_mem]
  support := ⟨K, hK, hKX, fun z hz h => by rw [hζ0 z hz h, map_zero]⟩

/-- Derivatives along the boundary keep the boundary condition. -/
theorem IsBoundedMap.fderiv_fderivWithin_eq_zero (hN : IsRetraction L N) (hu : IsBoundedMap L X C u)
    {s : ℝ} (hs : (s : ℂ) ∉ X) {a : ℂ} (ha : a.im = 0) :
    fderiv ℝ N (u s) (fderivWithin ℝ u upperHalf s a) = 0 := by
  have hsH : (s : ℂ) ∈ upperHalf := (Complex.ofReal_im s).ge
  have h1 := ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn
    ⟨hsH, hs⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h2 : HasDerivAt (fun t : ℝ => ((s + t * a.re : ℝ) : ℂ)) (a.re : ℂ) 0 := by
    have h3 : HasDerivAt (fun t : ℝ => s + t * a.re) a.re 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a.re).const_add s
    exact h3.ofReal_comp
  have h3 : ((s + 0 * a.re : ℝ) : ℂ) = s := by simp
  have h4 := h1.comp_hasDerivAt_of_eq 0 h2 (.of_forall fun t => (Complex.ofReal_im _).ge) h3.symm
  have h5 := ((hN.contDiffOn.contDiffAt (isOpen_fibre_ne_zero.mem_nhds
    (hu.fibre_ne_zero _ ⟨hsH, hs⟩))).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) h4 (congrArg u h3).symm
  have h6 : (fun t : ℝ => N (u ((s + t * a.re : ℝ) : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [h2.continuousAt.eventually (X.finite_toSet.isClosed.isOpen_compl.mem_nhds
      (show ((s + 0 * a.re : ℝ) : ℂ) ∉ X by rwa [h3]))] with t ht
    exact hN.eq_zero _ (hu.boundary _ ht)
  have h7 := h5.unique ((hasDerivAt_const (0 : ℝ) (0 : Phase)).congr_of_eventuallyEq h6)
  rwa [show (a.re : ℂ) = a from Complex.ext (by simp) (by simp [ha])] at h7

/-- **Tests from fields.**  A field along a holomorphic disc and a field on its domain that is one
of the motions of the disc near its ends give a test, up to that motion. -/
theorem exists_isTest_of_field (h𝒯 : IsFamily 𝒯) (hT : D.target ∈ 𝒯) (hN : IsRetraction L N)
    (hD : D.IsSpread) (hu : IsBoundedMap L D.marks C D.map)
    (hol : ∀ z ∈ upperHalf \ D.marks, fderivWithin ℝ D.map upperHalf z 1 +
      D.target.acs (D.map z) (fderivWithin ℝ D.map upperHalf z Complex.I) = 0)
    (hζ : ContDiffOn ℝ ∞ ζ (upperHalf \ D.marks)) {K : Set ℂ} (hK : IsCompact K)
    (hKX : K ⊆ upperHalf \ D.marks) (hζ0 : ∀ z ∈ upperHalf, z ∉ K → ζ z = 0)
    (hb : ∀ s : ℝ, (s : ℂ) ∉ D.marks → fderiv ℝ N (D.map s) (ζ s) = 0) {Y : ℂ → ℂ}
    (hY : ContDiffOn ℝ ∞ Y upperHalf) (hYr : ∀ s : ℝ, (Y s).im = 0)
    {y : Fin k × Fin 2 ⊕ Unit → ℝ} {K' : Set ℂ} (hK' : IsCompact K')
    (hKX' : K' ⊆ upperHalf \ D.marks)
    (hYy : ∀ z ∈ upperHalf, z ∉ K' → Y z = D.closedPiece.motion.map y z - z) (w : ℂ → ℝ) :
    ∃ g, IsTest D.marks (fun s => boundarySpace N D.target.acs (D.map s)) g ∧ ∀ z : ℂ, 0 < z.im →
      complexFrame D.target.acs (D.map z) (fderiv ℝ g z 1 + Complex.I • fderiv ℝ g z Complex.I +
          linearTerm N D.target.acs D.map z (g z) +
          ∑ j, y j • (D.closedPiece.operator N w).vector j z) =
        fderiv ℝ ζ z 1 + D.target.acs (D.map z) (fderiv ℝ ζ z Complex.I) +
          fderiv ℝ D.target.acs (D.map z) (ζ z) (fderiv ℝ D.map z Complex.I) -
          fderiv ℝ D.map z (fderiv ℝ Y z 1 + Complex.I * fderiv ℝ Y z Complex.I) := by
  have hJ := h𝒯.contDiffOn_acs _ hT
  have hi : ∀ z ∈ upperHalf \ D.marks, (complexFrame D.target.acs (D.map z)).IsInvertible :=
    fun z hz => isInvertible_complexFrame h𝒯 hT (hu.fibre_ne_zero z hz)
  set u := D.map
  set J := D.target.acs
  set m := D.closedPiece.motion
  -- the field on the domain, less that of the motion
  set V : ℂ → ℂ := fun z => m.map y z - z with hVdef
  have hV : ContDiff ℝ ∞ V := (Gluing.MarkedDisc.contDiff_closedPiece_map hD y).sub contDiff_id
  have hY0 : ContDiffOn ℝ ∞ (fun z => Y z - V z) upperHalf := hY.sub hV.contDiffOn
  have hY0r (s : ℝ) : (Y s - V s).im = 0 := by
    rw [Complex.sub_im, hYr, hVdef, Complex.sub_im, Gluing.MarkedDisc.im_closedPiece_map]
    simp
  have hdu : ContDiffOn ℝ ∞ (fderivWithin ℝ u upperHalf) (upperHalf \ D.marks) := fun z hz =>
    ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hu.contDiffOn hz).fderivWithin_right
      ScaledHalfPlane.uniqueDiffOn_upperHalf (by simp) hz.1).mono sdiff_subset
  set ξ : ℂ → Phase := fun z => ζ z - fderivWithin ℝ u upperHalf z (Y z - V z) with hξdef
  have hξ : ContDiffOn ℝ ∞ ξ (upperHalf \ D.marks) :=
    hζ.sub (hdu.clm_apply (hY0.mono sdiff_subset))
  refine ⟨fun z => (complexFrame J (u z)).inverse (ξ z), isTest_inverse_complexFrame hJ hu hi hξ
    (hK.union hK') (union_subset hKX hKX') (fun z hz h => ?_) (fun s hs => ?_), fun z hz => ?_⟩
  · rw [hξdef]
    simp only [hζ0 z hz fun h1 => h (.inl h1), hYy z hz fun h1 => h (.inr h1), hVdef, sub_self,
      map_zero]
  · rw [hξdef, map_sub, hb s hs, hu.fderiv_fderivWithin_eq_zero hN hs (hY0r s), sub_zero]
  · have hHo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hHX : {z : ℂ | 0 < z.im} ⊆ upperHalf \ D.marks :=
      ScaledHalfPlane.subset_diff_of_pos D.isMarking subset_rfl
    have hHn {z : ℂ} (hz : 0 < z.im) : upperHalf ∈ 𝓝 z :=
      mem_of_superset (hHo.mem_nhds hz) fun w hw => (hHX hw).1
    have hzX := hHX hz
    have h0 := hu.fibre_ne_zero z hzX
    have hJJ := h𝒯.apply_apply _ hT _ h0
    have hus : ContDiffAt ℝ ∞ u z := (hu.contDiffOn.mono hHX).contDiffAt (hHo.mem_nhds hz)
    have hhol : ∀ᶠ w in 𝓝 z, fderiv ℝ u w 1 + J (u w) (fderiv ℝ u w Complex.I) = 0 := by
      filter_upwards [hHo.mem_nhds hz] with w hw
      rw [← fderivWithin_of_mem_nhds (hHn hw)]
      exact hol w (hHX hw)
    have hξd : DifferentiableAt ℝ ξ z :=
      ((hξ.mono hHX).contDiffAt (hHo.mem_nhds hz)).differentiableAt (by simp)
    have hζd : DifferentiableAt ℝ ζ z :=
      ((hζ.mono hHX).contDiffAt (hHo.mem_nhds hz)).differentiableAt (by simp)
    have hYd : DifferentiableAt ℝ Y z := (hY.contDiffAt (hHn hz)).differentiableAt (by simp)
    have hVd : DifferentiableAt ℝ V z := hV.differentiable (by simp) z
    have hgd : DifferentiableAt ℝ (fun z => (complexFrame J (u z)).inverse (ξ z)) z :=
      (((hi z hzX).contDiffAt_map_inverse (n := 1)).differentiableAt (by simp)).comp z
        (((contDiffAt_complexFrame hJ h0).differentiableAt (by simp)).comp z
          (hus.differentiableAt (by simp))) |>.clm_apply hξd
    have h1 := complexFrame_linearised hN.contDiffOn hJ hz (hus.differentiableAt (by simp)) h0 hJJ
      (hi z hzX) hhol.self_of_nhds hgd (ξ := ξ) (by
        filter_upwards [hHo.mem_nhds hz] with w hw
        exact ((hi w (hHX hw)).self_apply_inverse _).symm)
    have h2 := linearised_fderiv hus
      ((hJ.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h0)).differentiableAt (by simp)) hJJ hhol
      (hYd.sub hVd)
    have h3 : ξ =ᶠ[𝓝 z] fun w => ζ w - fderiv ℝ u w (Y w - V w) := by
      filter_upwards [hHo.mem_nhds hz] with w hw
      simp only [hξdef, fderivWithin_of_mem_nhds (hHn hw)]
    have h4 : DifferentiableAt ℝ (fun w => fderiv ℝ u w (Y w - V w)) z :=
      ((hus.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).clm_apply (hYd.sub hVd)
    have h5 : fderiv ℝ (Y - V) z = fderiv ℝ Y z - fderiv ℝ V z := fderiv_sub hYd hVd
    have h6 : fderiv ℝ ξ z = fderiv ℝ ζ z - fderiv ℝ (fun w => fderiv ℝ u w (Y w - V w)) z :=
      h3.fderiv_eq.trans (fderiv_fun_sub hζd h4)
    rw [map_add, h1, Gluing.MarkedDisc.sum_vector hD N w y hzX.1, complexFrame_smul hJJ,
      (hi z hzX).self_apply_inverse, fderivWithin_of_mem_nhds (hHn hz),
      turn_apply_of_holomorphic hJJ hhol.self_of_nhds, h6, h3.eq_of_nhds]
    have h7 : Complex.I * (fderiv ℝ V z 1 + Complex.I * fderiv ℝ V z Complex.I) * Complex.I =
        -(fderiv ℝ V z 1 + Complex.I * fderiv ℝ V z Complex.I) := by
      linear_combination (fderiv ℝ V z 1 + Complex.I * fderiv ℝ V z Complex.I) * Complex.I_sq
    simp only [Pi.sub_apply, h5] at h2
    rw [h7]
    set A := fderiv ℝ (fun w => fderiv ℝ u w (Y w - V w)) z
    simp only [sub_apply, mul_sub, map_add, map_sub] at h2
    simp only [sub_apply, map_sub, map_add, map_neg]
    linear_combination (norm := module) -h2


/-- The slopes of the motions of a disc are differentiable in their parameters. -/
theorem hasDerivAt_slope (hD : D.IsSpread) {q : Fin k × Fin 2 ⊕ Unit → ℝ}
    (hq : D.closedPiece.motion.IsSmall q) (s : Fin k × Fin 2 ⊕ Unit → ℝ) {z : ℂ}
    (hz : z ∈ upperHalf) :
    HasDerivAt (fun ε : ℝ => Gluing.slope (D.closedPiece.motion.map (q + ε • s)) z)
      (-(fderiv ℝ (fun w => D.closedPiece.motion.map s w - w) z 1 +
        Gluing.slope (D.closedPiece.motion.map q) z *
          fderiv ℝ (fun w => D.closedPiece.motion.map s w - w) z Complex.I) /
            fderiv ℝ (D.closedPiece.motion.map q) z Complex.I) 0 ∧
      fderiv ℝ (D.closedPiece.motion.map q) z Complex.I ≠ 0 := by
  have hU := ScaledHalfPlane.uniqueDiffOn_upperHalf z hz
  have hm := hD.isMotion
  have hφ := (Gluing.MarkedDisc.contDiff_closedPiece_map hD q).differentiable (by simp) z
  have hs := ((Gluing.MarkedDisc.contDiff_closedPiece_map hD s).sub contDiff_id).differentiable
    (by simp) z
  set m := D.closedPiece.motion
  have h0 : fderiv ℝ (m.map q) z Complex.I ≠ 0 := fun h => Complex.I_ne_zero
    (hm.injective_fderivWithin q hq z hz (by rw [hφ.fderivWithin hU, h, map_zero]))
  have h1 (ε : ℝ) : fderivWithin ℝ (m.map (q + ε • s)) upperHalf z =
      fderiv ℝ (m.map q) z + ε • fderiv ℝ (fun w => m.map s w - w) z := by
    have h2 : m.map (q + ε • s) = fun w => m.map q w + ε • (m.map s w - w) :=
      funext fun w => Gluing.MarkedDisc.closedPiece_map_add q s ε w
    rw [h2]
    exact (hφ.hasFDerivAt.add (hs.hasFDerivAt.const_smul ε)).hasFDerivWithinAt.fderivWithin hU
  refine ⟨?_, h0⟩
  simp only [Gluing.slope, h1, add_apply, smul_apply, hφ.fderivWithin hU]
  set L := fderiv ℝ (m.map q) z
  set Y := fderiv ℝ (fun w => m.map s w - w) z
  have h2 (a : ℂ) : HasDerivAt (fun ε : ℝ => L a + ε • Y a) (Y a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Y a)).const_add (L a)
  have h3 := ((h2 1).div (h2 Complex.I) (by simpa using h0)).neg
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero]
  field_simp
  ring


/-- The variations of the maps near a given one are smooth. -/
theorem contDiffOn_fderiv_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {S : Set ℂ} {v η : ℂ → Vec} (hu : ContDiffOn ℝ ∞ u S)
    (hv : ContDiffOn ℝ ∞ v S) (hη : ContDiffOn ℝ ∞ η S) (h0 : ∀ z ∈ S, (u z).2 ≠ 0)
    (h1 : ∀ z ∈ S, (u z + complexFrame J (u z) (v z)).2 ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => fderiv ℝ (nearby N J (u z)) (v z) (η z)) S := by
  have h2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2)
      (u z, v z) (0, η z)) S := fun z hz =>
    (((contDiffAt_nearby hN hJ (h0 z hz) (h1 z hz)).fderiv_right (m := ∞)
      (by simp)).comp_contDiffWithinAt z ((hu z hz).prodMk (hv z hz))).clm_apply
        (contDiffWithinAt_const.prodMk (hη z hz))
  refine h2.congr fun z hz => ?_
  rw [fderiv_nearby_apply hN hJ (h0 z hz) (h1 z hz), map_zero, zero_add]

/-- The variations of the maps near a given one keep the boundary condition. -/
theorem IsRetraction.fderiv_fderiv_nearby (hN : IsRetraction L N)
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {x : Phase} {v η : Vec} (h0 : x.2 ≠ 0)
    (h1 : (x + complexFrame J x v).2 ≠ 0) (h2 : (nearby N J x v).2 ≠ 0)
    (h : ∀ᶠ ε in 𝓝 (0 : ℝ), nearby N J x (v + ε • η) ∈ L) :
    fderiv ℝ N (nearby N J x v) (fderiv ℝ (nearby N J x) v η) = 0 := by
  have hn : DifferentiableAt ℝ (nearby N J x) v :=
    ((contDiffAt_nearby hN.contDiffOn hJ h0 h1).differentiableAt (by simp)).comp v
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have h3 : HasDerivAt (fun ε : ℝ => v + ε • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const η).const_add v
  have h4 := hn.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h3 (by simp)
  have h5 := ((hN.contDiffOn.contDiffAt (isOpen_fibre_ne_zero.mem_nhds h2)).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h4 (by simp)
  exact h5.unique ((hasDerivAt_const (0 : ℝ) (0 : Phase)).congr_of_eventuallyEq
    (h.mono fun ε hε => hN.eq_zero _ hε))

end KnotContact

end
