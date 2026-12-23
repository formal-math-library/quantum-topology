/-
Seifert matrices under a diffeomorphism of an open set of Euclidean 3-space.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.LinkingNumber
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.SeifertCap
import Canon.Lemmas.Knot.SeifertMatrixIsotopy
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Seifert surfaces in an open set

Let `h` be an orientation-preserving diffeomorphism of an open subset `U` of `ℝ³` onto itself.  It
carries a Seifert surface inside `U` of a link to a Seifert surface of the image link.  If `h`
changes the linking number of two closed curves of `U` by `ε` times the product of their linking
numbers with a curve `c` outside `U`, the Seifert matrix changes by `ε u uᵀ`, where `u` lists the
linking numbers of `c` with the curves of the basis.

## Main results

* `Knot.exists_contDiff_eventuallyEq`: a smooth extension from a neighbourhood of a closed set.
* `Knot.IsSeifertMatrix.IsOrientedSurface.exists_image`: the image surface.
* `Knot.IsSeifertMatrix.OfCurves.image`: the linking numbers of the image curves.
* `Knot.IsSeifertMatrix.exists_of_openDiffeo`: the image Seifert matrix.

This file contains lemmas and one auxiliary definition.
-/

open Set Filter Function
open scoped ContDiff Topology Manifold unitInterval

noncomputable section

namespace Knot

/-- A map that is smooth on an open set agrees near a closed subset with a smooth map of the whole
space. -/
theorem exists_contDiff_eventuallyEq {U K : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ ∞ f U) :
    ∃ Φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ Φ ∧ ∀ᶠ x in 𝓝ˢ K, Φ x = f x := by
  obtain ⟨χ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  refine ⟨fun x => χ x • f x, contDiff_iff_contDiffAt.2 fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 3)))).congr_of_eventuallyEq ?_
      filter_upwards [nhds_le_nhdsSet (show x ∈ Uᶜ from hx) h0] with y hy
      simp [show χ y = 0 from hy]
  · filter_upwards [h1] with x hx
    rw [hx, one_smul]

variable {U : Set (EuclideanSpace ℝ (Fin 3))}
  {h g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- The derivatives of inverse maps of an open set are inverse. -/
theorem fderiv_apply_fderiv_of_leftInvOn (hU : IsOpen U) (hgh : LeftInvOn g h U)
    (hhU : MapsTo h U U) (hh : ContDiffOn ℝ ∞ h U) (hg : ContDiffOn ℝ ∞ g U)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ U) (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g (h p) (fderiv ℝ h p x) = x := by
  have h1 := ((hg.contDiffAt (hU.mem_nhds (hhU hp))).differentiableAt (by simp)).hasFDerivAt.comp p
    ((hh.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (g ∘ h) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
    refine (hasFDerivAt_id p).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hp] with y hy
    exact hgh hy
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => T x)
    (h1.unique h2)

/-- The unit normal field of the image of a surface inside an open set. -/
theorem exists_normal_image (hU : IsOpen U) (hhU : MapsTo h U U)
    (hgh : LeftInvOn g h U) (hh : ContDiffOn ℝ ∞ h U) (hg : ContDiffOn ℝ ∞ g U)
    {F : Set (EuclideanSpace ℝ (Fin 3))} (hF : IsCompact F) (hFU : F ⊆ U)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    (h1 : ∀ p ∈ F, ‖ν p‖ = 1) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ ν' ∧
      ∀ p ∈ F, ‖ν' (h p)‖ = 1 ∧ 0 < inner ℝ (ν' (h p)) (fderiv ℝ h p (ν p)) ∧
        ∃ (c : ℝ) (N : EuclideanSpace ℝ (Fin 3)), 0 < c ∧ ν' (h p) = c • N ∧
          ∀ x, inner ℝ N x = inner ℝ (ν p) (fderiv ℝ g (h p) x) := by
  let N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    WithLp.toLp 2 fun k => inner ℝ (ν (g q)) (fderiv ℝ g q (EuclideanSpace.single k (1 : ℝ)))
  have hNx : ∀ q x, inner ℝ (N q) x = inner ℝ (ν (g q)) (fderiv ℝ g q x) := fun q x => by
    conv_rhs => rw [eq_sum_single_three x]
    simp only [map_add, map_smul, inner_add_right, inner_smul_right]
    simp [N, PiLp.inner_apply, Fin.sum_univ_three]
  have hNs : ContDiffOn ℝ ∞ N U := by
    rw [contDiffOn_euclidean]
    intro k
    exact (hν.comp_contDiffOn hg).inner ℝ
      (((hg.fderiv_of_isOpen hU (m := ∞) (by simp))).clm_apply contDiffOn_const)
  have hkey : ∀ p ∈ F, inner ℝ (N (h p)) (fderiv ℝ h p (ν p)) = 1 := fun p hp => by
    rw [hNx, hgh (hFU hp), fderiv_apply_fderiv_of_leftInvOn hU hgh hhU hh hg (hFU hp),
      real_inner_self_eq_norm_sq, h1 p hp, one_pow]
  have hN0 : ∀ p ∈ F, N (h p) ≠ 0 := fun p hp h0 => by
    have h2 := hkey p hp
    rw [h0, inner_zero_left] at h2
    exact zero_ne_one h2
  let V : Set (EuclideanSpace ℝ (Fin 3)) := U ∩ N ⁻¹' {0}ᶜ
  have hV : IsOpen V := hNs.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
  have hFV : h '' F ⊆ V := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨hhU (hFU hp), hN0 p hp⟩
  have hsV : ContDiffOn ℝ ∞ (fun q => ‖N q‖⁻¹ • N q) V :=
    (((hNs.mono inter_subset_left).norm ℝ fun q hq => hq.2).inv fun q hq =>
      norm_ne_zero_iff.2 hq.2).smul (hNs.mono inter_subset_left)
  obtain ⟨ν', hν', he⟩ := exists_contDiff_eventuallyEq hV
    (hF.image_of_continuousOn (hh.continuousOn.mono hFU)).isClosed hFV hsV
  refine ⟨ν', hν', fun p hp => ?_⟩
  have hp' : ν' (h p) = ‖N (h p)‖⁻¹ • N (h p) := he.self_of_nhdsSet _ (mem_image_of_mem h hp)
  refine ⟨?_, ?_, _, _, inv_pos.2 (norm_pos_iff.2 (hN0 p hp)), hp', fun x => ?_⟩
  · rw [hp', norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hN0 p hp))]
  · rw [hp', inner_smul_left, hkey p hp, mul_one]
    simpa using hN0 p hp
  · rw [hNx, hgh (hFU hp)]

namespace IsSeifertMatrix

/-- **The image of a surface inside an open set** is a surface of the image link. -/
theorem IsOrientedSurface.exists_image (hU : IsOpen U) (hhU : MapsTo h U U) (hgU : MapsTo g U U)
    (hgh : LeftInvOn g h U) (hhg : LeftInvOn h g U) (hh : ContDiffOn ℝ ∞ h U)
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ p ∈ U, 0 < (fderiv ℝ h p).det) {n : ℕ}
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, L' i t = h (L i t))
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsOrientedSurface L F ν) (hFU : F ⊆ U) :
    ∃ ν', IsOrientedSurface L' (h '' F) ν' ∧
      ∀ p ∈ F, 0 < inner ℝ (ν' (h p)) (fderiv ℝ h p (ν p)) := by
  obtain ⟨⟨γ0, hγ0⟩, hint, hedge, hν, h1, ho⟩ := hS
  have hF : IsCompact F := isCompact_iff_compactSpace.2 hγ0.compactSpace
  obtain ⟨ν', hν', hprop⟩ := exists_normal_image hU hhU hgh hh hg hF hFU hν h1
  let e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := h
      invFun := g
      source := U
      target := U
      map_source' := hhU
      map_target' := hgU
      left_inv' := hgh
      right_inv' := hhg
      open_source := hU
      open_target := hU
      continuousOn_toFun := hh.continuousOn
      continuousOn_invFun := hg.continuousOn }
  have he : e ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨by simpa [contDiffPregroupoid, e] using hh, ?_⟩
    simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
    exact hg
  have hLF : L.carrier ⊆ F := fun p hp => mem_of_isSurfaceWithEdgeAt (hedge p hp) hp
  have hcar : L'.carrier = h '' L.carrier := by
    simp only [Link.carrier, image_iUnion, ← range_comp]
    exact iUnion_congr fun i => congrArg range (funext (hL i))
  have hUF : U ∩ F = F := inter_eq_right.2 hFU
  have hUL : U ∩ L.carrier = L.carrier := inter_eq_right.2 (hLF.trans hFU)
  refine ⟨ν', ⟨⟨γ0, hγ0.of_homeomorph (e.homeomorphOfImageSubsetSource hFU rfl)⟩, ?_, ?_, hν',
    forall_mem_image.2 fun p hp => (hprop p hp).1, ?_⟩, fun p hp => (hprop p hp).2.1⟩
  · rintro q ⟨⟨p, hp, rfl⟩, hq⟩
    have h' := (hint p ⟨hp, fun hL' => hq (hcar ▸ mem_image_of_mem h hL')⟩).image_of_mem_groupoid
      he (hFU hp)
    rwa [show e.source ∩ F = F from hUF] at h'
  · intro q hq
    rw [hcar] at hq ⊢
    obtain ⟨p, hp, rfl⟩ := hq
    have h' := (hedge p hp).image_of_mem_groupoid he (hFU (hLF hp))
    rwa [show e.source ∩ F = F from hUF, show e.source ∩ L.carrier = L.carrier from hUL] at h'
  intro γ w hγ hd
  obtain ⟨p, hp, hpq⟩ := hγ 0 le_rfl
  obtain ⟨-, -, c, N, hc, hcN, hN⟩ := hprop p hp
  have hγF : ∀ s, 0 ≤ s → g (γ s) ∈ F := fun s hs => by
    obtain ⟨x, hx, hxs⟩ := hγ s hs
    rw [← hxs, hgh (hFU hx)]
    exact hx
  have hdg : HasFDerivAt g (fderiv ℝ g (h p)) (γ 0) := by
    rw [← hpq]
    exact ((hg.contDiffAt (hU.mem_nhds (hhU (hFU hp)))).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨horth, hdetc⟩ := ho (fun s => g (γ s)) _ hγF (hdg.comp_hasDerivWithinAt 0 hd)
  have hg0 : g (γ 0) = p := by rw [← hpq, hgh (hFU hp)]
  simp only [hg0] at horth hdetc
  rw [← hpq, hcN]
  refine ⟨by rw [inner_smul_left, hN, horth, mul_zero], fun i t hit => ?_⟩
  have hLi : L i t ∈ F := hLF (Link.mem_carrier.2 ⟨i, t, rfl⟩)
  have hpt : p = L i t := hgh.injOn (hFU hp) (hFU hLi) (hit.trans (hL i t))
  have hℓ : inner ℝ (ν p) (deriv (L i) t) = 0 := by
    have hcd : HasDerivWithinAt (fun s : ℝ => L i (t + s)) (deriv (L i) t) (Ici 0) 0 := by
      have h3 : HasDerivAt (L i) (deriv (L i) t) (t + 0) := by
        rw [add_zero]
        exact ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt
      exact (HasDerivAt.comp_const_add t 0 h3).hasDerivWithinAt
    have h4 := (ho _ _ (fun s _ => hLF (Link.mem_carrier.2 ⟨i, t + s, rfl⟩)) hcd).1
    simpa [← hpt] using h4
  have hderiv : deriv (L' i) t = fderiv ℝ h p (deriv (L i) t) := by
    rw [show (L' i : ℝ → EuclideanSpace ℝ (Fin 3)) = h ∘ L i from funext (hL i)]
    have hD : HasFDerivAt h (fderiv ℝ h p) (L i t) := by
      rw [hpt]
      exact ((hh.contDiffAt (hU.mem_nhds (hFU hLi))).differentiableAt (by simp)).hasFDerivAt
    exact (hD.comp_hasDerivAt t
      ((L.contDiff i).differentiable (by simp)).differentiableAt.hasDerivAt).deriv
  have hDD' : ∀ x, fderiv ℝ h p (fderiv ℝ g (h p) x) = x := fun x => by
    have h' := fderiv_apply_fderiv_of_leftInvOn hU hhg hgU hg hh (hhU (hFU hp)) x
    rwa [hgh (hFU hp)] at h'
  have key := det_transport_nonneg (fderiv ℝ h p) (fderiv ℝ g (h p)) hDD' (hdet p (hFU hp)) hN
    (h1 p hp) horth hℓ (hdetc i t hpt)
  rw [hDD'] at key
  rw [hderiv, det_rows_smul_middle]
  exact mul_nonneg hc.le key

/-- **Linking numbers of the image curves.**  If `h` changes the linking number of two closed curves
of `U` by `ε` times the product of their linking numbers with the curve `c` outside `U`, then the
matrix of linking numbers of closed curves in a surface changes by `ε u uᵀ`, where `u` lists their
linking numbers with `c`. -/
theorem OfCurves.image (hU : IsOpen U) (hh : ContDiffOn ℝ ∞ h U)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hpc : Function.Periodic c (2 * Real.pi)) (hcU : Disjoint (range c) U) (ε : ℤ)
    (hlk : ∀ α β : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      Function.Periodic α (2 * Real.pi) → Function.Periodic β (2 * Real.pi) →
      (∀ t, α t ∈ U) → (∀ t, β t ∈ U) → (∀ s t, α s ≠ β t) →
      curveLinkingNumber (fun t => h (α t)) (fun t => h (β t)) =
        curveLinkingNumber α β + ε * (curveLinkingNumber c α * curveLinkingNumber c β))
    {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsOrientedSurface L F ν) (hFU : F ⊆ U) (hF' : IsOrientedSurface L' (h '' F) ν')
    (hpos : ∀ p ∈ F, 0 < inner ℝ (ν' (h p)) (fderiv ℝ h p (ν p))) {r : ℕ}
    {α : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)} (ha : ∀ i, ContDiff ℝ ∞ (α i))
    (hαp : ∀ i, Function.Periodic (α i) (2 * Real.pi)) (hαF : ∀ i t, α i t ∈ F)
    {S : Matrix (Fin r) (Fin r) ℤ} (hSε : OfCurves ν α S) :
    OfCurves ν' (fun i t => h (α i t)) (S + ε • Matrix.vecMulVec
      (fun i => curveLinkingNumber c (α i)) fun i => curveLinkingNumber c (α i)) := by
  obtain ⟨⟨γ0, hγ0⟩, hint, hedge, hν, h1, ho⟩ := hF
  have hFc : IsCompact F := isCompact_iff_compactSpace.2 hγ0.compactSpace
  -- a smooth map of the whole space that agrees with `h` near the surface
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_contDiff_eventuallyEq hU hFc.isClosed hFU hh
  obtain ⟨W, hW, hFW, hΦW⟩ : ∃ W, IsOpen W ∧ F ⊆ W ∧ ∀ x ∈ W, Φ x = h x := by
    obtain ⟨W, hW, hFW, hW'⟩ := mem_nhdsSet_iff_exists.1 hΦe
    exact ⟨W, hW, hFW, hW'⟩
  obtain ⟨δ, hδ, hthick⟩ := hFc.exists_thickening_subset_open (hW.inter hU) (subset_inter hFW hFU)
  have himage : h '' F = Φ '' F := image_congr fun x hx => (hΦW x (hFW hx)).symm
  have hK : ∀ i j, ∀ᶠ ε' in 𝓝[>] (0 : ℝ), ∀ᶠ δ' in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => Φ (α i s)) (fun t => Φ (α j t) + ε' • ν' (Φ (α j t))) =
        linkingIntegral (fun s => Φ (α i s)) (fun t => Φ (α j t + δ' • ν (α j t))) := fun i j =>
    eventually_linkingIntegral_image_pushOff_eq hΦ hFc himage hF'.2.1 hF'.2.2.1 hν hF'.2.2.2.1
      h1 hF'.2.2.2.2.1 (fun γ w hγ hd => (hF'.2.2.2.2.2 γ w hγ hd).1)
      (fun p hp => by
        rw [hΦW p (hFW hp), Filter.EventuallyEq.fderiv_eq
          (f₁ := Φ) (f := h) (by filter_upwards [hW.mem_nhds (hFW hp)] with y hy using hΦW y hy)]
        exact hpos p hp)
      (ha i) (ha j) (hαp i) (hαp j) (hαF i) (hαF j)
  have hall := Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hK i j
  filter_upwards [hall] with ε' hε' i j
  obtain ⟨δ', ⟨⟨hΦδ, hSδ⟩, hoff⟩, hδ'⟩ := (((hε' i j).and hSε).and
    (eventually_forall_add_smul_notMem hFc hint hedge hν.continuous.continuousOn h1
      fun γ w hγ hd => (ho γ w hγ hd).1) |>.and (Ioo_mem_nhdsGT hδ)).exists
  set β : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => α j t + δ' • ν (α j t) with hβ
  have hseg : ∀ (τ : I) (t : ℝ), α j t + ((τ : ℝ) * δ') • ν (α j t) ∈ W ∩ U := fun τ t => by
    refine hthick (Metric.mem_thickening_iff.2 ⟨α j t, hαF j t, ?_⟩)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, h1 _ (hαF j t), mul_one, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg τ.2.1 hδ'.1.le)]
    nlinarith [τ.2.2, hδ'.1, hδ'.2]
  have hβW : ∀ t, β t ∈ W ∩ U := fun t => by simpa [hβ] using hseg 1 t
  have hβs : ContDiff ℝ ∞ β := (ha j).add ((hν.comp (ha j)).const_smul δ')
  have hβp : Function.Periodic β (2 * Real.pi) := fun t => by simp only [hβ, hαp j t]
  have hwβ : curveLinkingNumber c β = curveLinkingNumber c (α j) := by
    have hℓ : ∀ z, curveLoop β hβs.continuous hβp z ∉ range c := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [curveLoop_exp]
      exact disjoint_right.1 hcU (hβW t).2
    have hℓ' : ∀ z, curveLoop (α j) (ha j).continuous (hαp j) z ∉ range c := fun z => by
      obtain ⟨t, rfl⟩ := exists_exp_eq z
      rw [curveLoop_exp]
      exact disjoint_right.1 hcU (hFU (hαF j t))
    rw [curveLinkingNumber_eq_linkingWith hc hpc (hβs.of_le (by simp)) _ hℓ
        fun t => curveLoop_exp _ _ _ t,
      curveLinkingNumber_eq_linkingWith hc hpc ((ha j).of_le (by simp)) _ hℓ'
        fun t => curveLoop_exp _ _ _ t]
    refine linkingWith_eq_of_homotopy hc hpc hℓ hℓ'
      ⟨fun x => curveLoop (α j) (ha j).continuous (hαp j) x.2 +
        (((1 - (x.1 : ℝ))) * δ') • ν (curveLoop (α j) (ha j).continuous (hαp j) x.2), by
          have := hν.continuous
          fun_prop⟩ (fun x => ?_) (fun z => ?_) fun z => ?_
    · obtain ⟨t, ht⟩ := exists_exp_eq x.2
      have hτ := hseg ⟨1 - (x.1 : ℝ), sub_nonneg.2 x.1.2.2, by linarith [x.1.2.1]⟩ t
      refine disjoint_right.1 hcU ?_
      rw [ContinuousMap.coe_mk, ← ht, curveLoop_exp]
      exact hτ.2
    · obtain ⟨t, rfl⟩ := exists_exp_eq z
      simp [curveLoop_exp, hβ]
    · obtain ⟨t, rfl⟩ := exists_exp_eq z
      simp [curveLoop_exp]
  have hne : ∀ s t, α i s ≠ β t := fun s t he => hoff _ (hαF j t) (show β t ∈ F from he ▸ hαF i s)
  have hmain := hlk (α i) β (ha i) hβs (hαp i) hβp (fun t => hFU (hαF i t))
    (fun t => (hβW t).2) hne
  have hb1 : ∀ k t, Φ (α k t) = h (α k t) := fun k t => hΦW _ (hFW (hαF k t))
  have hb2 : ∀ t, Φ (β t) = h (β t) := fun t => hΦW _ (hβW t).1
  simp only [hb1, show ∀ t, Φ (α j t + δ' • ν (α j t)) = h (α j t + δ' • ν (α j t)) from hb2]
    at hΦδ
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hSδ i j, smul_eq_mul, ← hwβ]
  exact hmain.symm.trans (by simp only [curveLinkingNumber, hβ]; rw [← hΦδ]; rfl)

/-- A diffeomorphism of an open set restricts to a homeomorphism of a surface with its image. -/
def imageHomeomorph (hhU : MapsTo h U U) (hgh : LeftInvOn g h U) (hh : ContDiffOn ℝ ∞ h U)
    (hg : ContDiffOn ℝ ∞ g U) {F : Set (EuclideanSpace ℝ (Fin 3))} (hFU : F ⊆ U) : F ≃ₜ h '' F :=
  have hgF : ∀ y : h '' F, g y ∈ F := fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hgh (hFU hx)]
    exact hx
  { toFun := fun x => ⟨h x, mem_image_of_mem h x.2⟩
    invFun := fun y => ⟨g y, hgF y⟩
    left_inv := fun x => Subtype.ext (hgh (hFU x.2))
    right_inv := fun y => by
      obtain ⟨x, hx, hxy⟩ := y.2
      exact Subtype.ext (by show h (g y) = y; rw [← hxy, hgh (hFU hx)])
    continuous_toFun :=
      (hh.continuousOn.comp_continuous continuous_subtype_val fun x => hFU x.2).subtype_mk _
    continuous_invFun :=
      (hg.continuousOn.comp_continuous continuous_subtype_val fun y => by
        obtain ⟨x, hx, hxy⟩ := y.2
        rw [← hxy]
        exact hhU (hFU hx)).subtype_mk hgF }

/-- **The Seifert matrix of the image link.**  If `h` changes the linking number of two closed
curves of `U` by `ε` times the product of their linking numbers with the curve `c` outside `U`,
then the image of a surface inside `U` with matrix `S` has the matrix `S + ε u uᵀ`. -/
theorem exists_of_openDiffeo (hU : IsOpen U) (hhU : MapsTo h U U) (hgU : MapsTo g U U)
    (hgh : LeftInvOn g h U) (hhg : LeftInvOn h g U) (hh : ContDiffOn ℝ ∞ h U)
    (hg : ContDiffOn ℝ ∞ g U) (hdet : ∀ p ∈ U, 0 < (fderiv ℝ h p).det)
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hpc : Function.Periodic c (2 * Real.pi)) (hcU : Disjoint (range c) U) (ε : ℤ)
    (hlk : ∀ α β : ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      Function.Periodic α (2 * Real.pi) → Function.Periodic β (2 * Real.pi) →
      (∀ t, α t ∈ U) → (∀ t, β t ∈ U) → (∀ s t, α s ≠ β t) →
      curveLinkingNumber (fun t => h (α t)) (fun t => h (β t)) =
        curveLinkingNumber α β + ε * (curveLinkingNumber c α * curveLinkingNumber c β))
    {n : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hL : ∀ i t, L' i t = h (L i t))
    {F : Set (EuclideanSpace ℝ (Fin 3))} {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : IsOrientedSurface L F ν) (hFU : F ⊆ U) {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : OnSurface F ν S) :
    ∃ u : Fin r → ℤ, IsSeifertMatrix L' (S + ε • Matrix.vecMulVec u u) := by
  obtain ⟨ν', hF', hpos⟩ := hF.exists_image hU hhU hgU hgh hhg hh hg hdet hL hFU
  obtain ⟨x₀, a, b, ha, hb, hSε⟩ := hS
  let e := imageHomeomorph hhU hgh hh hg hFU
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  have hha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => h (a i (Circle.exp t)) := fun i =>
    contDiff_iff_contDiffAt.2 fun t => (hh.contDiffAt (hU.mem_nhds
      (hFU (a i (Circle.exp t)).2))).comp t (ha i).contDiffAt
  exact ⟨_, h '' F, ν', hF', e x₀, fun i => (e : C(F, h '' F)).comp (a i), b', hha, hb',
    hSε.image hU hh hc hpc hcU ε hlk hF hFU hF' hpos ha
      (fun i t => by simp only [Circle.periodic_exp t]) fun i t => (a i (Circle.exp t)).2⟩

end IsSeifertMatrix

end Knot
