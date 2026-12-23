/-
Small solutions of the equation near a map are holomorphic curves.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.WeakComposition
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.EdgeRegularity
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Identities
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.UniformChart
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.WeakCurves
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Representative

/-!
# Small solutions are curves

A small section that solves the equation near a map `u` is smooth, and a motion of the domain that
carries its complex structures to the standard one makes the section a holomorphic curve.

## Main results

* `KnotContact.IsRetraction.exists_isCurve`: small solutions are curves.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff RealInnerProductSpace ENNReal

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone IsCurve relDist)
open ScaledHalfPlane (IsMarking IsWeight area scale sections jet halfCoord halfCoord_re halfCoord_im
  halfCoord_fst halfCoord_snd)
open FloerAnalysis (HasWeakPartial)

/-- A smooth motion of the half plane with a smooth inverse keeps the inner points inside. -/
theorem im_pos_of_leftInverse {φ ψ : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hφ : ContDiffOn ℝ ∞ φ upperHalf) (hψ : ContDiffOn ℝ ∞ ψ upperHalf)
    (hm : MapsTo ψ (upperHalf ∩ D) upperHalf) (h : ∀ z ∈ upperHalf ∩ D, φ (ψ z) = z) {z : ℂ}
    (hz : 0 < z.im) (hzD : z ∈ D) : 0 < (ψ z).im := by
  have hH : {y : ℂ | 0 < y.im} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz
  have hn : ∀ᶠ y in 𝓝 z, y ∈ upperHalf ∩ D := by
    filter_upwards [hH, hD.mem_nhds hzD] with y hy hyD
    exact ⟨le_of_lt hy, hyD⟩
  have hzm := hn.self_of_nhds
  refine (show 0 ≤ (ψ z).im from hm hzm).lt_of_ne' fun h0 => ?_
  have hdψ := ((hψ.contDiffAt (mem_of_superset hH fun y (hy : 0 < y.im) =>
    show 0 ≤ y.im from hy.le)).differentiableAt (by simp)).hasFDerivAt
  have h1 : Complex.imCLM.comp (fderiv ℝ ψ z) = 0 := by
    refine IsLocalMin.hasFDerivAt_eq_zero (f := fun y => (ψ y).im) ?_
      (Complex.imCLM.hasFDerivAt.comp z hdψ)
    filter_upwards [hn] with y hy
    rw [h0]
    exact hm hy
  have h2 : HasFDerivAt (φ ∘ ψ) ((fderivWithin ℝ φ upperHalf (ψ z)).comp (fderiv ℝ ψ z)) z :=
    HasFDerivWithinAt.comp_hasFDerivAt z
      (((hφ _ (hm hzm)).differentiableWithinAt (by simp)).hasFDerivWithinAt) hdψ
      (hn.mono fun y hy => hm hy)
  have h3 := h2.unique ((hasFDerivAt_id z).congr_of_eventuallyEq (hn.mono fun y hy => h y hy))
  have h4 : Function.Injective (fderiv ℝ ψ z).toLinearMap :=
    Function.LeftInverse.injective (g := fderivWithin ℝ φ upperHalf (ψ z)) fun e =>
      congrArg (fun A : ℂ →L[ℝ] ℂ => A e) h3
  obtain ⟨e, he⟩ := LinearMap.surjective_of_injective h4 Complex.I
  have h5 := congrArg (fun A : ℂ →L[ℝ] ℝ => A e) h1
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at h5
  rw [show fderiv ℝ ψ z e = Complex.I from he] at h5
  simp at h5

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase}
  {X X' : Finset ℂ} {C : ℝ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ Vec} {u : ℂ → Phase} {v : ℂ → Vec}

/-- The equation of a scaled jet is that of the map. -/
theorem turn_of_equation {x X Y : Phase} {v a b : Vec} {τ : ℂ}
    (hi : (fderiv ℝ (nearby N J x) v).IsInvertible) {r : ℝ} (hr : r ≠ 0)
    (h : a + leadTerm N J x τ v b + lowTerm N J x (r • X) (r • Y) τ v = 0) :
    fderiv ℝ (fun y => nearby N J y v) x X + fderiv ℝ (nearby N J x) v (r⁻¹ • a) +
      turn J (nearby N J x v) τ (fderiv ℝ (fun y => nearby N J y v) x Y +
        fderiv ℝ (nearby N J x) v (r⁻¹ • b)) = 0 := by
  have h1 := congrArg (fun e => r⁻¹ • fderiv ℝ (nearby N J x) v e) h
  simp only [leadTerm, lowTerm, map_add, ContinuousLinearMap.comp_apply, hi.self_apply_inverse,
    map_smul, smul_add, inv_smul_smul₀ hr, map_zero, smul_zero] at h1 ⊢
  rw [← h1]
  abel

/-- A continuous section is smooth where its map is. -/
theorem contDiffOn_of_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) {S : Set ℂ} (hu : ContDiffOn ℝ ∞ u S)
    (h0 : ∀ z ∈ S, (u z).2 ≠ 0) (hv : ContinuousOn v S)
    (h1 : ∀ z ∈ S, (u z + complexFrame J (u z) (v z)).2 ≠ 0)
    (hi : ∀ z ∈ S, (fderiv ℝ (nearby N J (u z)) (v z)).IsInvertible)
    (h : ContDiffOn ℝ ∞ (fun z => nearby N J (u z) (v z)) S) : ContDiffOn ℝ ∞ v S := by
  intro z hz
  obtain ⟨e, he⟩ := hi z hz
  set G : Phase × Vec → Phase := fun a => nearby N J a.1 a.2 with hG
  have hGs : ContDiffAt ℝ ∞ G (u z, v z) := contDiffAt_nearby hN hJ (h0 z hz) (h1 z hz)
  have hF : ContDiffAt ℝ ∞ (fun a : Phase × Vec => (a.1, G a)) (u z, v z) :=
    contDiffAt_fst.prodMk hGs
  have hF' : HasFDerivAt (fun a : Phase × Vec => (a.1, G a))
      (((ContinuousLinearEquiv.refl ℝ Phase).skewProd e
        (fderiv ℝ (fun y => nearby N J y (v z)) (u z)) : (Phase × Vec) ≃L[ℝ] Phase × Phase) :
          Phase × Vec →L[ℝ] Phase × Phase) (u z, v z) := by
    refine (hasFDerivAt_fst.prodMk (hGs.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun a => Prod.ext rfl ?_
    change fderiv ℝ G (u z, v z) (a.1, a.2) =
      e a.2 + fderiv ℝ (fun y => nearby N J y (v z)) (u z) a.1
    rw [fderiv_nearby_apply hN hJ (h0 z hz) (h1 z hz), ← he, add_comm]
    rfl
  have hc : ContinuousWithinAt (fun y => (u y, v y)) S z :=
    (hu.continuousOn z hz).prodMk (hv z hz)
  have hs := (hF.to_localInverse hF' (by simp)).comp_contDiffWithinAt z ((hu z hz).prodMk (h z hz))
  refine (contDiffAt_snd.comp_contDiffWithinAt z hs).congr_of_eventuallyEq_of_mem ?_ hz
  filter_upwards [hc.eventually (hF.hasStrictFDerivAt' hF' (by simp)).eventually_left_inverse]
    with y hy
  exact (congrArg Prod.snd hy).symm

/-- The weak derivatives of the map of a section, inside the half plane. -/
theorem hasWeakPartial_nearby (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hX : IsMarking X) (hw : IsWeight X C w)
    (ξ : sections X w F) (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0) (hv : ContinuousOn v (upperHalf \ X))
    (h1 : ∀ z ∈ upperHalf \ X, (u z + complexFrame J (u z) (v z)).2 ≠ 0)
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v) {e : ℝ × ℝ} {A : Vec × Vec →L[ℝ] Vec}
    (hA : ∀ K ⊆ {z : ℂ | 0 < z.im}, IsCompact K →
      HasWeakPartial (halfCoord ⁻¹' K) e (fun p => (ξ.1 (halfCoord p)).1)
        fun p => (scale X (halfCoord p))⁻¹ • A (ξ.1 (halfCoord p)).2) :
    HasWeakPartial {p : ℝ × ℝ | 0 < p.1} e
        (fun p => nearby N J (u (halfCoord p)) (v (halfCoord p)))
        (fun p => fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2)
          (u (halfCoord p), v (halfCoord p)) (fderiv ℝ u (halfCoord p) (halfCoord e),
            (scale X (halfCoord p))⁻¹ • A (ξ.1 (halfCoord p)).2)) ∧
      ∀ K ⊆ {p : ℝ × ℝ | 0 < p.1}, IsCompact K →
        MemLp (fun p => fderiv ℝ (fun a : Phase × Vec => nearby N J a.1 a.2)
          (u (halfCoord p), v (halfCoord p)) (fderiv ℝ u (halfCoord p) (halfCoord e),
            (scale X (halfCoord p))⁻¹ • A (ξ.1 (halfCoord p)).2)) 4 (volume.restrict K) := by
  set G : Phase × Vec → Phase := fun a => nearby N J a.1 a.2 with hG
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hin : ∀ {p : ℝ × ℝ}, 0 < p.1 → halfCoord p ∈ upperHalf \ X := fun {p} hp =>
    ScaledHalfPlane.subset_diff_of_pos hX (K := {z | 0 < z.im}) subset_rfl
      (show 0 < (halfCoord p).im from hp)
  have hXo : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hus : ∀ {p : ℝ × ℝ}, 0 < p.1 → ContDiffAt ℝ ∞ u (halfCoord p) := fun {p} hp =>
    hu.contDiffAt (mem_of_superset (hXo.mem_nhds (show 0 < (halfCoord p).im from hp))
      (ScaledHalfPlane.subset_diff_of_pos hX subset_rfl))
  have hGs : ∀ z ∈ upperHalf \ X, ContDiffAt ℝ ∞ G (u z, v z) := fun z hz =>
    contDiffAt_nearby hN hJ (h0 z hz) (h1 z hz)
  have himage : ∀ K ⊆ {p : ℝ × ℝ | 0 < p.1}, IsCompact K → ∃ K' ⊆ {z : ℂ | 0 < z.im},
      IsCompact K' ∧ halfCoord ⁻¹' K' = K := fun K hKU hK =>
    ⟨halfCoord '' K, by rintro _ ⟨p, hp, rfl⟩; exact hKU hp, hK.image halfCoord.continuous,
      halfCoord.injective.preimage_image K⟩
  have hmem : ∀ K ⊆ {p : ℝ × ℝ | 0 < p.1}, IsCompact K → MemLp (fun p =>
      (scale X (halfCoord p))⁻¹ • A (ξ.1 (halfCoord p)).2) 4 (volume.restrict K) := by
    intro K hKU hK
    obtain ⟨K', hK'i, hK', rfl⟩ := himage K hKU hK
    have hKX := ScaledHalfPlane.subset_diff_of_pos hX hK'i
    exact ScaledHalfPlane.memLp_field hX hw hK' hKX
      (P := fun z => (scale X z)⁻¹ • A.comp (ContinuousLinearMap.snd ℝ Vec (Vec × Vec)))
      ((ScaledHalfPlane.continuousOn_inv_scale hX hKX).smul continuousOn_const) ξ.1
  have hweak : HasWeakPartial {p : ℝ × ℝ | 0 < p.1} e (fun p => v (halfCoord p))
      fun p => (scale X (halfCoord p))⁻¹ • A (ξ.1 (halfCoord p)).2 :=
    hasWeakPartial_of_isCompact hU fun K hKU hK => by
      obtain ⟨K', hK'i, hK', rfl⟩ := himage K hKU hK
      exact (hA K' hK'i hK').congr
        (ScaledHalfPlane.ae_halfCoord hX hw hK'.measurableSet hK'i hξ) .rfl
  -- the map, as a function of the point and the value
  have hf : ∀ a : (ℝ × ℝ) × Vec, 0 < a.1.1 →
      ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Vec => u (halfCoord a.1)) a := fun a ha =>
    ContDiffAt.comp (g := u) a (hus ha) (halfCoord.contDiff.contDiffAt.comp a contDiffAt_fst)
  have hU' : IsOpen {a : (ℝ × ℝ) × Vec | 0 < a.1.1} :=
    isOpen_lt continuous_const (continuous_fst.comp continuous_fst)
  have hP : ContinuousOn (fun a : (ℝ × ℝ) × Vec => u (halfCoord a.1) +
      complexFrame J (u (halfCoord a.1)) a.2) {a | 0 < a.1.1} := fun a ha => by
    have h := ContDiffAt.comp (g := complexFrame J) a (contDiffAt_complexFrame hJ (h0 _ (hin ha)))
      (hf a ha)
    exact ((hf a ha).add (h.clm_apply contDiffAt_snd)).continuousAt.continuousWithinAt
  have hD := hP.isOpen_inter_preimage hU' isOpen_fibre_ne_zero
  have hΦ : ∀ a : (ℝ × ℝ) × Vec, 0 < a.1.1 →
      (u (halfCoord a.1) + complexFrame J (u (halfCoord a.1)) a.2).2 ≠ 0 →
      ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × Vec => G (u (halfCoord a.1), a.2)) a := fun a ha ha' =>
    ContDiffAt.comp (g := G) a (contDiffAt_nearby hN hJ (h0 _ (hin ha)) ha')
      ((hf a ha).prodMk contDiffAt_snd)
  have hvU : ContinuousOn (fun p => v (halfCoord p)) {p | 0 < p.1} :=
    hv.comp halfCoord.continuous.continuousOn fun p hp => hin hp
  have key := BorderedFloer.Strips.hasWeakPartial_comp_smooth hU hD
    (Φ := fun a => G (u (halfCoord a.1), a.2))
    (fun a ha => ((hΦ a ha.1 ha.2).of_le (by simp)).contDiffWithinAt) hvU
    (fun p hp => ⟨hp, h1 _ (hin hp)⟩) (fun K hKU hK => by
      have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
      exact (hmem K hKU hK).integrable (by norm_num)) hweak
  refine ⟨key.congr .rfl (ae_restrict_of_forall_mem hU.measurableSet fun p hp => ?_),
    fun K hKU hK => ?_⟩
  · have h2 : HasFDerivAt (fun a : (ℝ × ℝ) × Vec => u (halfCoord a.1)) _ (p, v (halfCoord p)) :=
      HasFDerivAt.comp (g := u) (f := fun a : (ℝ × ℝ) × Vec => halfCoord a.1) (p, v (halfCoord p))
        ((hus hp).differentiableAt (by simp)).hasFDerivAt
        (halfCoord.hasFDerivAt.comp (p, v (halfCoord p)) hasFDerivAt_fst)
    have h3 : HasFDerivAt (fun a : (ℝ × ℝ) × Vec => G (u (halfCoord a.1), a.2)) _
        (p, v (halfCoord p)) := HasFDerivAt.comp (g := G)
      (f := fun a : (ℝ × ℝ) × Vec => (u (halfCoord a.1), a.2)) (p, v (halfCoord p))
      ((hGs _ (hin hp)).differentiableAt (by simp)).hasFDerivAt (h2.prodMk hasFDerivAt_snd)
    simp only [h3.fderiv]
    rfl
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have h2 : ContinuousOn (fun p => fderiv ℝ u (halfCoord p)) K := fun p hp =>
      (ContinuousAt.comp (g := fderiv ℝ u)
        ((hus (hKU hp)).fderiv_right (m := 0) (by simp)).continuousAt
        halfCoord.continuous.continuousAt).continuousWithinAt
    have h3 : ContinuousOn (fun p => fderiv ℝ G (u (halfCoord p), v (halfCoord p))) K := fun p hp =>
      ContinuousAt.comp_continuousWithinAt (g := fderiv ℝ G)
        ((hGs _ (hin (hKU hp))).fderiv_right (m := 0) (by simp)).continuousAt
        ((ContinuousAt.comp (g := u) (hus (hKU hp)).continuousAt
          halfCoord.continuous.continuousAt).continuousWithinAt.prodMk ((hvU.mono hKU) p hp))
    exact memLp_clm_apply hK h3 (FloerAnalysis.GLUA.memLp_prodMk
      (memLp_clm_apply hK h2 (memLp_const (halfCoord e))) (hmem K hKU hK))

/-- Inside the half plane the map of a solution is holomorphic after the motion of the domain. -/
theorem contDiffAt_nearby_comp (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hJJ : ∀ x : Phase, x.2 ≠ 0 → ∀ v, J x (J x v) = -v)
    (hX : IsMarking X) (hw : IsWeight X C w) (ξ : sections X w F)
    (hu : ContDiffOn ℝ ∞ u (upperHalf \ X)) (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hv : ContinuousOn v (upperHalf \ X))
    (h1 : ∀ z ∈ upperHalf \ X, (u z + complexFrame J (u z) (v z)).2 ≠ 0 ∧
      (nearby N J (u z) (v z)).2 ≠ 0 ∧ (fderiv ℝ (nearby N J (u z)) (v z)).IsInvertible)
    (hξ : (fun z => (ξ.1 z).1) =ᵐ[area X w] v) {φ ψ τ : ℂ → ℂ} (hφ : ContDiffOn ℝ ∞ φ upperHalf)
    (hψ : ContDiffOn ℝ ∞ ψ upperHalf) (hφm : MapsTo φ (upperHalf \ X) (upperHalf \ X'))
    (hψm : MapsTo ψ (upperHalf \ X') (upperHalf \ X)) (hψφ : ∀ z ∈ upperHalf \ X, ψ (φ z) = z)
    (hφψ : ∀ z ∈ upperHalf \ X', φ (ψ z) = z)
    (hτ : ∀ z ∈ upperHalf \ X,
      fderivWithin ℝ φ upperHalf z 1 + τ z * fderivWithin ℝ φ upperHalf z Complex.I = 0)
    (heq : ∀ᵐ z ∂area X w, (ξ.1 z).2.1 + leadTerm N J (u z) (τ z) (ξ.1 z).1 (ξ.1 z).2.2 +
      lowTerm N J (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
        (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (τ z) (ξ.1 z).1 = 0) {z : ℂ}
    (hz : 0 < z.im) (hzX : z ∉ X') :
    ContDiffAt ℝ ∞ (fun z => nearby N J (u (ψ z)) (v (ψ z))) z ∧
      fderiv ℝ (fun z => nearby N J (u (ψ z)) (v (ψ z))) z 1 +
        J (nearby N J (u (ψ z)) (v (ψ z)))
          (fderiv ℝ (fun z => nearby N J (u (ψ z)) (v (ψ z))) z Complex.I) = 0 := by
  have hin : {z : ℂ | 0 < z.im} ⊆ upperHalf \ X := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
  have hp : ∀ {p : ℝ × ℝ}, 0 < p.1 → halfCoord p ∈ upperHalf \ X := fun {p} h =>
    hin (show 0 < (halfCoord p).im from h)
  have hsym : ∀ z : ℂ, (halfCoord.symm z).1 = z.im := fun z => by
    rw [← halfCoord_im, halfCoord.apply_symm_apply]
  have hU' : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hX' : IsOpen ((X' : Set ℂ)ᶜ) := X'.finite_toSet.isClosed.isOpen_compl
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ halfCoord p ∉ X'} :=
    hU'.inter (hX'.preimage halfCoord.continuous)
  have hXo : IsOpen ((X : Set ℂ)ᶜ) := X.finite_toSet.isClosed.isOpen_compl
  have hφi : ∀ {p : ℝ × ℝ}, 0 < p.1 → 0 < (φ (halfCoord p)).im := fun {p} h =>
    im_pos_of_leftInverse hXo hψ hφ (fun y hy => (hφm hy).1) hψφ h (hp h).2
  have hψi : ∀ {p : ℝ × ℝ}, 0 < p.1 → halfCoord p ∉ X' → 0 < (ψ (halfCoord p)).im := fun {p} h h' =>
    im_pos_of_leftInverse hX' hφ hψ (fun y hy => (hψm hy).1) hφψ h h'
  have hH : ∀ {z : ℂ}, 0 < z.im → upperHalf ∈ 𝓝 z := fun {z} hz =>
    mem_of_superset ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz)
      fun y hy => (hin hy).1
  have hcomp : ∀ {θ : ℂ → ℂ}, ContDiffOn ℝ ∞ θ upperHalf → ∀ {p : ℝ × ℝ}, 0 < p.1 →
      ContDiffAt ℝ ∞ (fun p => halfCoord.symm (θ (halfCoord p))) p := fun {θ} hθ {p} hp =>
    halfCoord.symm.contDiff.contDiffAt.comp p (ContDiffAt.comp (g := θ) p
      (hθ.contDiffAt (hH (show 0 < (halfCoord p).im from hp))) halfCoord.contDiff.contDiffAt)
  obtain ⟨a1, a2⟩ := hasWeakPartial_nearby hN hJ hX hw ξ hu h0 hv (fun z hz => (h1 z hz).1) hξ
    (A := .snd ℝ Vec Vec) fun K hKi hK => (ScaledHalfPlane.hasWeakPartial_section hX hw ξ hK hKi).1
  obtain ⟨b1, b2⟩ := hasWeakPartial_nearby hN hJ hX hw ξ hu h0 hv (fun z hz => (h1 z hz).1) hξ
    (A := .fst ℝ Vec Vec) fun K hKi hK => (ScaledHalfPlane.hasWeakPartial_section hX hw ξ hK hKi).2
  have hW : ContinuousOn (fun z => nearby N J (u z) (v z)) (upperHalf \ X) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := fun a : Phase × Vec => nearby N J a.1 a.2)
      (f := fun z => (u z, v z)) (contDiffAt_nearby hN hJ (h0 z hz) (h1 z hz).1).continuousAt
      ((hu.continuousOn z hz).prodMk (hv z hz))
  obtain ⟨c1, c2⟩ := contDiffOn_comp_of_weak isOpen_fibre_ne_zero hJ hJJ hU hU'
    (convex_halfSpace_gt (f := Prod.fst) (LinearMap.fst ℝ ℝ ℝ).isLinear 0).isPreconnected
    (F := fun p => halfCoord.symm (ψ (halfCoord p)))
    (G := fun p => halfCoord.symm (φ (halfCoord p)))
    (fun p hp => (hcomp hψ hp.1).contDiffWithinAt) (fun p hp => (hcomp hφ hp).contDiffWithinAt)
    (fun p h => by simpa [hsym] using hψi h.1 h.2)
    (fun p h => ⟨by simpa [hsym] using hφi h, by simpa using (hφm (hp h)).2⟩)
    (fun p h => by simp [hφψ _ ⟨(hp h.1).1, h.2⟩]) (fun p h => by simp [hψφ _ (hp h)])
    (τ := fun p => τ (halfCoord p))
    (fun p h => by
      have hd : HasFDerivAt (fun p => halfCoord.symm (φ (halfCoord p))) _ p :=
        halfCoord.symm.hasFDerivAt.comp p (HasFDerivAt.comp (g := φ) p
          ((hφ.contDiffAt (hH (show 0 < (halfCoord p).im from h))).differentiableAt
            (by simp)).hasFDerivAt halfCoord.hasFDerivAt)
      have h2 := hτ _ (hp h)
      rw [fderivWithin_of_mem_nhds (hH (show 0 < (halfCoord p).im from h))] at h2
      simpa [hd.fderiv, halfCoord_fst, halfCoord_snd] using h2)
    (W := fun p => nearby N J (u (halfCoord p)) (v (halfCoord p)))
    (hW.comp halfCoord.continuous.continuousOn fun p h => hp h) (fun p h => (h1 _ (hp h)).2.1)
    a2 b2 a1 b1 (by
      have hm : MeasurableSet {z : ℂ | 0 < z.im} :=
        (isOpen_lt continuous_const Complex.continuous_im).measurableSet
      filter_upwards [ScaledHalfPlane.ae_halfCoord hX hw hm subset_rfl heq,
        ScaledHalfPlane.ae_halfCoord hX hw hm subset_rfl hξ, ae_restrict_mem hU'.measurableSet]
        with p h2 h3 h
      rw [h3, fderivWithin_of_mem_nhds (hH (show 0 < (halfCoord p).im from h))] at h2
      have h4 := turn_of_equation (h1 _ (hp h)).2.2
        (ScaledHalfPlane.scale_pos hX.1 (hp h).2).ne' h2
      simp only [halfCoord_fst, halfCoord_snd,
        fderiv_nearby_apply hN hJ (h0 _ (hp h)) (h1 _ (hp h)).1]
      exact h4)
  have hzU : halfCoord.symm z ∈ {p : ℝ × ℝ | 0 < p.1 ∧ halfCoord p ∉ X'} :=
    ⟨by rwa [hsym], by rwa [halfCoord.apply_symm_apply]⟩
  have hE : (fun z => nearby N J (u (ψ z)) (v (ψ z))) =
      ((fun p => nearby N J (u (halfCoord p)) (v (halfCoord p))) ∘
        fun p => halfCoord.symm (ψ (halfCoord p))) ∘ halfCoord.symm := funext fun z => by simp
  have c3 := c1.contDiffAt (hU.mem_nhds hzU)
  have hd := (c3.differentiableAt (by simp)).hasFDerivAt.comp z halfCoord.symm.hasFDerivAt
  have c4 := c2 _ hzU
  refine ⟨hE ▸ c3.comp z halfCoord.symm.contDiff.contDiffAt, ?_⟩
  have e1 : halfCoord.symm 1 = ((0, 1) : ℝ × ℝ) := by
    rw [← halfCoord_snd, halfCoord.symm_apply_apply]
  have e2 : halfCoord.symm Complex.I = ((1, 0) : ℝ × ℝ) := by
    rw [← halfCoord_fst, halfCoord.symm_apply_apply]
  rw [hE, hd.fderiv]
  simpa [e1, e2] using c4

/-- **Small solutions are curves.**  A small section that solves the equation near `u` is smooth,
and a motion `φ` of the domain that carries the complex structures `τ` to the standard one makes its
map a holomorphic curve. -/
theorem IsRetraction.exists_isCurve (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hN : IsRetraction L N) (C : ℝ) :
    ∃ ρ > 0, ∀ T ∈ 𝒯, ∀ (X X' : Finset ℂ) (w : ℂ → ℝ) (u : ℂ → Phase) (φ ψ τ : ℂ → ℂ),
      IsMarking X → IsWeight X C w → IsBoundedMap L X C u →
      ContDiffOn ℝ ∞ φ upperHalf → ContDiffOn ℝ ∞ ψ upperHalf → ContDiffOn ℝ ∞ τ (upperHalf \ X) →
      MapsTo φ (upperHalf \ X) (upperHalf \ X') → MapsTo ψ (upperHalf \ X') (upperHalf \ X) →
      (∀ s : ℝ, (ψ s).im = 0) →
      (∀ z ∈ upperHalf \ X, ψ (φ z) = z) → (∀ z ∈ upperHalf \ X', φ (ψ z) = z) →
      (∀ z ∈ upperHalf \ X,
        fderivWithin ℝ φ upperHalf z 1 + τ z * fderivWithin ℝ φ upperHalf z Complex.I = 0) →
      ∀ ξ : sections X w fun s => boundarySpace N T.acs (u s),
        (∀ᵐ z ∂area X w, ‖(ξ.1 z).1‖ ≤ ρ) →
        (∀ᵐ z ∂area X w, (ξ.1 z).2.1 + leadTerm N T.acs (u z) (τ z) (ξ.1 z).1 (ξ.1 z).2.2 +
          lowTerm N T.acs (u z) (scale X z • fderivWithin ℝ u upperHalf z 1)
            (scale X z • fderivWithin ℝ u upperHalf z Complex.I) (τ z) (ξ.1 z).1 = 0) →
        ∃ v : ℂ → Vec, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧ (∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ) ∧
          (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ boundarySpace N T.acs (u s)) ∧ ξ.1 =ᵐ[area X w] jet X v ∧
          IsCurve T.acs L upperHalf (X' : Set ℂ)ᶜ
            fun z => nearby N T.acs (u (ψ z)) (v (ψ z)) := by
  obtain ⟨ρ, hρ, _, -, hchart⟩ := hN.exists_chart h𝒯 hL C
  refine ⟨ρ, hρ, fun T hT X X' w u φ ψ τ hX hw hu hφ hψ _ hφm hψm hψr hψφ hφψ hτ ξ hξρ heq => ?_⟩
  have hJ : ContDiffOn ℝ ∞ T.acs {x | x.2 ≠ 0} := h𝒯.contDiffOn_acs T hT
  obtain ⟨_, -, hrep⟩ := ScaledHalfPlane.exists_representative 3 X.card C
  obtain ⟨v, hv, hvb, hξv, -⟩ := hrep X w hX le_rfl hw _ ξ
  have hin : {z : ℂ | 0 < z.im} ⊆ upperHalf \ X := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
  have hvρ : ∀ z ∈ upperHalf \ X, ‖v z‖ ≤ ρ := by
    have hn : ContinuousOn (fun z => max (‖v z‖ - ρ) 0) (upperHalf \ X) :=
      (hv.norm.sub continuousOn_const).sup continuousOn_const
    have h2 : (fun z => max (‖v z‖ - ρ) 0) =ᵐ[volume.restrict {z : ℂ | 0 < z.im}] fun _ => 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (fun z hz => (hin hz).1)
        ((ScaledHalfPlane.ae_area_iff hX hw).1 (hξv.and hξρ))] with z hz
      rw [hz.1] at hz
      exact max_eq_right (sub_nonpos.2 hz.2)
    have h3 := (Measure.eqOn_open_of_ae_eq h2 (isOpen_lt continuous_const Complex.continuous_im)
      (hn.mono hin) continuousOn_const).of_subset_closure hn continuousOn_const hin fun z hz => by
        rw [Complex.closure_setOfPred_lt_im]
        exact hz.1
    exact fun z hz => sub_nonpos.1 (max_eq_right_iff.1 (h3 hz))
  have h1 := fun z (hz : z ∈ upperHalf \ (X : Set ℂ)) =>
    (hchart T hT (u z) (hu.fibre_ne_zero z hz) (hu.norm_le z hz)).1 (v z) (hvρ z hz)
  have hc : ContinuousOn (fun z => nearby N T.acs (u z) (v z)) (upperHalf \ X) := fun z hz =>
    ContinuousAt.comp_continuousWithinAt (g := fun a : Phase × Vec => nearby N T.acs a.1 a.2)
      (f := fun z => (u z, v z))
      (contDiffAt_nearby hN.contDiffOn hJ (hu.fibre_ne_zero z hz) (h1 z hz).1).continuousAt
      ((hu.contDiffOn.continuousOn z hz).prodMk (hv z hz))
  have hW : IsCurve T.acs L upperHalf (X' : Set ℂ)ᶜ
      fun z => nearby N T.acs (u (ψ z)) (v (ψ z)) := by
    have hm : MapsTo ψ ((X' : Set ℂ)ᶜ ∩ upperHalf) (upperHalf \ X) := fun z hz => hψm ⟨hz.2, hz.1⟩
    refine h𝒯.isCurve_of_continuousOn hT hL X'.finite_toSet.isClosed.isOpen_compl
      (hc.comp (hψ.continuousOn.mono inter_subset_right) hm) (fun z hz => (h1 _ (hm hz)).2.1)
      (fun s hs => ?_) fun z hzX hz => contDiffAt_nearby_comp hN.contDiffOn hJ (h𝒯.apply_apply T hT)
        hX hw ξ hu.contDiffOn hu.fibre_ne_zero hv h1 hξv hφ hψ hφm hψm hψφ hφψ hτ heq hz hzX
    have hs' : ψ s ∈ upperHalf \ X := hm ⟨hs, by simp [upperHalf]⟩
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : ℂ) = ψ s := ⟨(ψ s).re, Complex.ext rfl (by simp [hψr])⟩
    simp only [← ht] at hs' ⊢
    exact ((hchart T hT (u t) (hu.fibre_ne_zero _ hs') (hu.norm_le _ hs')).2.2.2
      (hu.boundary t hs'.2) (v t) (hvρ _ hs')).2 (hvb t hs'.2)
  have hvs : ContDiffOn ℝ ∞ v (upperHalf \ X) := by
    refine contDiffOn_of_nearby hN.contDiffOn hJ hu.contDiffOn hu.fibre_ne_zero hv
      (fun z hz => (h1 z hz).1) (fun z hz => (h1 z hz).2.2) ?_
    exact (hW.contDiffOn.comp (hφ.mono sdiff_subset) fun z hz => (hφm hz).symm).congr fun z hz => by
      simp [hψφ z hz]
  refine ⟨v, hvs, hvρ, hvb, ScaledHalfPlane.ae_eq_jet hX hw hξv fun z hz => ?_, hW⟩
  exact hvs.contDiffAt (mem_of_superset
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz) hin)

end KnotContact

end
