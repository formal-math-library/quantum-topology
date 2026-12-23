/-
From a field and a function on a surface to a section of the pushed surface.
-/
import Canon.Lemmas.Knot.GordonLitherland.LocalIndex
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sections of a pushed surface

A field `U` normal to a surface `F` and a function `b`, defined near `F`, are the two components
of a smooth field on `ℝ⁴` along the pushed surface.  If they restrict to a framing on the link and
their common zeros are finite in number and transverse, the pushed surface has an Euler number.

## Main results

* `Knot.exists_lift_section`: the field on `ℝ⁴`.
* `Knot.exists_normalSection_of_section`: the section with its zeros.
* `Knot.exists_isIndexSum_of_section`: the index sum.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter

noncomputable section

namespace Knot

/-- The left inverse of the push is smooth off the ray through the pole. -/
theorem contDiffAt_pullPoint_of_ne {y : EuclideanSpace ℝ (Fin 4)} (h0 : y ≠ 0)
    (h3 : (‖y‖⁻¹ • y) 3 ≠ 1) : ContDiffAt ℝ ∞ pullPoint y := by
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hunit : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  have hy : pushPoint (fun _ => 1 - ‖y‖) (pullPoint y) = y := by
    rw [pushPoint, sub_sub_cancel, pullPoint, stereoInv_stereoProj hunit h3, smul_smul,
      mul_inv_cancel₀ hn, one_smul]
  have hlt : (fun _ : EuclideanSpace ℝ (Fin 3) => 1 - ‖y‖) (pullPoint y) < 1 :=
    sub_lt_self _ (norm_pos_iff.2 h0)
  have h := contDiffAt_pullPoint (f := fun _ => 1 - ‖y‖) (x := pullPoint y) hlt
  rwa [hy] at h

/-- A field and a function near a surface are the components of a field on `ℝ⁴` near the pushed
surface. -/
theorem exists_lift_section {F W : Set (EuclideanSpace ℝ (Fin 3))}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : IsCompact F) (hf : ContDiff ℝ ∞ f)
    (hlt : ∀ y ∈ F, f y < 1) (hW : IsOpen W) (hFW : F ⊆ W)
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hU : ContDiffOn ℝ ∞ U W)
    {b : EuclideanSpace ℝ (Fin 3) → ℝ} (hb : ContDiffOn ℝ ∞ b W) :
    ∃ s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ s ∧
      ∀ x ∈ F, pushHeight f s =ᶠ[𝓝 x] b ∧ pushField f s =ᶠ[𝓝 x] U ∧
        s (pushPoint f x) = b x • (stereoInv x : EuclideanSpace ℝ (Fin 4)) +
          fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
            (((1 - f x) * stereoLam x ^ 2)⁻¹ • (U x + b x • gradient f x)) := by
  set W' := W ∩ {x | f x < 1} with hW'
  have hW'o : IsOpen W' := hW.inter (isOpen_lt hf.continuous continuous_const)
  set O₀ : Set (EuclideanSpace ℝ (Fin 4)) := {y | y ≠ 0 ∧ (‖y‖⁻¹ • y) 3 ≠ 1} with hO₀
  have hn0 : ContinuousOn (fun y : EuclideanSpace ℝ (Fin 4) => (‖y‖⁻¹ • y) 3) {y | y ≠ 0} :=
    ((EuclideanSpace.proj (3 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ)).continuous.comp_continuousOn
      ((continuous_norm.continuousOn.inv₀ fun y hy => norm_ne_zero_iff.2 hy).smul continuousOn_id)
  have hO₀o : IsOpen O₀ := hn0.isOpen_inter_preimage isOpen_ne isOpen_ne
  have hpull : ContDiffOn ℝ ∞ pullPoint O₀ := fun y hy =>
    (contDiffAt_pullPoint_of_ne hy.1 hy.2).contDiffWithinAt
  set O := O₀ ∩ pullPoint ⁻¹' W' with hO
  have hOo : IsOpen O := hpull.continuousOn.isOpen_inter_preimage hO₀o hW'o
  have hmemO : ∀ x ∈ W', pushPoint f x ∈ O := by
    intro x hx
    have h : (0 : ℝ) < 1 - f x := sub_pos.2 hx.2
    have hn : ‖pushPoint f x‖ = 1 - f x := by
      rw [pushPoint, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_pos h]
    refine ⟨⟨fun h0 => ?_, ?_⟩, ?_⟩
    · rw [h0, norm_zero] at hn
      linarith
    · rw [hn, pushPoint, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
      exact stereoInv_apply_three_ne_one x
    · show pullPoint (pushPoint f x) ∈ W'
      rwa [pullPoint_pushPoint hx.2]
  set g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) := fun x =>
    b x • (stereoInv x : EuclideanSpace ℝ (Fin 4)) +
      fderiv ℝ (fun y => (stereoInv y : EuclideanSpace ℝ (Fin 4))) x
        (((1 - f x) * stereoLam x ^ 2)⁻¹ • (U x + b x • gradient f x)) with hg
  have hgrad : ContDiff ℝ ∞ (gradient f) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
      (hf.fderiv_right (m := ∞) (by simp))
  have hgs : ContDiffOn ℝ ∞ g W' := by
    refine ((hb.mono inter_subset_left).smul contDiff_coe_stereoInv.contDiffOn).add ?_
    refine (contDiff_coe_stereoInv.fderiv_right (m := ∞) (by simp)).contDiffOn.clm_apply ?_
    exact (((contDiff_const.sub hf).mul (contDiff_stereoLam.pow 2)).contDiffOn.inv fun x hx =>
      mul_ne_zero (sub_pos.2 hx.2).ne' (pow_ne_zero _ (stereoLam_pos x).ne')).smul
      ((hU.mono inter_subset_left).add ((hb.mono inter_subset_left).smul hgrad.contDiffOn))
  have hcpt : IsCompact (pushPoint f '' F) := hF.image (contDiff_pushPoint hf).continuous
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (n := ⊤) hOo.isClosed_compl hcpt.isClosed
    (disjoint_left.2 fun y hy hyF => by
      obtain ⟨x, hx, rfl⟩ := hyF
      exact hy (hmemO x ⟨hFW hx, hlt x hx⟩))
  refine ⟨fun y => χ y • g (pullPoint y), ?_, fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ O
    · exact (contMDiff_iff_contDiff.1 χ.contMDiff).contDiffAt.smul
        ((hgs.contDiffAt (hW'o.mem_nhds hy.2)).comp y (hpull.contDiffAt (hO₀o.mem_nhds hy.1)))
    · refine contDiffAt_const.congr_of_eventuallyEq
        (f := fun _ => (0 : EuclideanSpace ℝ (Fin 4))) ?_
      filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet (mem_compl hy))] with z hz
      rw [hz, zero_smul]
  set s := fun y => χ y • g (pullPoint y) with hs
  have hχx : ∀ᶠ y in 𝓝 x, χ (pushPoint f y) = 1 :=
    ((contDiff_pushPoint hf).continuous.tendsto x).eventually
      (hχ1.filter_mono (nhds_le_nhdsSet (mem_image_of_mem _ hx)))
  have hev : ∀ᶠ y in 𝓝 x, f y < 1 ∧ s (pushPoint f y) = g y := by
    filter_upwards [hχx, (isOpen_lt hf.continuous continuous_const).eventually_mem (hlt x hx)]
      with y h1 h2
    exact ⟨h2, by simp only [hs, h1, one_smul, pullPoint_pushPoint h2]⟩
  have hJσ : ∀ y w, ⟪fderiv ℝ (fun z => (stereoInv z : EuclideanSpace ℝ (Fin 4))) y w,
      (stereoInv y : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0 := fun y w =>
    (real_inner_comm _ _).trans (inner_stereoInv_fderiv y w)
  have hheight : pushHeight f s =ᶠ[𝓝 x] b := by
    filter_upwards [hev] with y hy
    rw [pushHeight, hy.2, hg]
    simp only [inner_add_left, inner_smul_left, conj_trivial, inner_stereoInv_self, hJσ, mul_one,
      add_zero]
  refine ⟨hheight, ?_, hev.self_of_nhds.2⟩
  filter_upwards [hev, hheight] with y hy hby
  refine ext_inner_right ℝ fun u => ?_
  rw [inner_pushField_eq hf, hby, hy.2, hg]
  simp only [inner_add_left, inner_smul_left, conj_trivial, inner_stereoInv_fderiv, mul_zero,
    zero_add, inner_fderiv_stereoInv_eq_stereoLam]
  have hgu : ⟪gradient f y, u⟫_ℝ = fderiv ℝ f y u := InnerProductSpace.toDual_symm_apply
  have h1 : 1 - f y ≠ 0 := (sub_pos.2 hy.1).ne'
  have h2 := (stereoLam_pos y).ne'
  rw [hgu]
  field_simp
  ring

variable {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **A section of the normal bundle from a field and a function on the surface**: it restricts to
the framing `ν` on the link and has finitely many zeros, each with a local index. -/
theorem exists_normalSection_of_section {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hFW : F ⊆ W)
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hU : ContDiffOn ℝ ∞ U W)
    {b : EuclideanSpace ℝ (Fin 3) → ℝ} (hb : ContDiffOn ℝ ∞ b W)
    (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    (hbd : ∀ i t, (stereoLam (L i t) ^ 2)⁻¹ • (U (L i t) + b (L i t) • gradient f (L i t)) -
        ν (L i t) ∈ tangentConeAt ℝ F (L i t) ∧
      fderiv ℝ f (L i t) ((stereoLam (L i t) ^ 2)⁻¹ •
        (U (L i t) + b (L i t) • gradient f (L i t)) - ν (L i t)) = -b (L i t))
    (hfin : {x ∈ F | b x = 0 ∧ U x = 0}.Finite)
    (hreg : ∀ x ∈ F, b x = 0 → U x = 0 → x ∉ L.carrier ∧
      ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source ∧ c.jac U b (c.coord x) ≠ 0) :
    ∃ (s : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (Z : Finset (EuclideanSpace ℝ (Fin 4))) (index : EuclideanSpace ℝ (Fin 4) → ℤ),
      ContDiff ℝ ∞ s ∧
      (∀ p ∈ pushPoint f '' F, ∀ w ∈ tangentConeAt ℝ (pushPoint f '' F) p, ⟪s p, w⟫_ℝ = 0) ∧
      (∀ i t, s (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)) -
          fderiv ℝ (fun x => (stereoInv x : EuclideanSpace ℝ (Fin 4))) (L i t) (ν (L i t)) ∈
        Submodule.span ℝ (tangentConeAt ℝ (pushPoint f '' F)
          (stereoInv (L i t) : EuclideanSpace ℝ (Fin 4)))) ∧
      ↑Z = {p ∈ pushPoint f '' F | s p = 0} ∧
      ∀ p ∈ Z, Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s p (index p) := by
  classical
  obtain ⟨s, hs, hlift⟩ := exists_lift_section hF.1 hf hlt hW hFW hU hb
  have hnorm : ∀ x ∈ F, ∀ u ∈ tangentConeAt ℝ F x, ⟪pushField f s x, u⟫_ℝ = 0 := fun x hx => by
    rw [(hlift x hx).2.1.eq_of_nhds]
    exact hUn x hx
  have hzero : ∀ x ∈ F, s (pushPoint f x) = 0 ↔ b x = 0 ∧ U x = 0 := fun x hx => by
    rw [eq_zero_iff_pushHeight_pushField hf (hlt x hx), (hlift x hx).1.eq_of_nhds,
      (hlift x hx).2.1.eq_of_nhds]
  set Z := hfin.toFinset.image (pushPoint f) with hZ
  have hex : ∀ p ∈ Z, ∃ k, Link.IsEulerNumber.IsLocalIndex (pushPoint f '' F) s p k := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hxF, hb0, hU0⟩ : x ∈ F ∧ b x = 0 ∧ U x = 0 := hfin.mem_toFinset.1 hx
    obtain ⟨hxL, c, hc, hne⟩ := hreg x hxF hb0 hU0
    have hjac : c.jac (pushField f s) (pushHeight f s) (c.coord x) = c.jac U b (c.coord x) := by
      simp only [EdgeParam.jac, (c.coord_mem_dom hc hxF).2.2, (hlift x hxF).1.fderiv_eq,
        (hlift x hxF).2.1.fderiv_eq]
    have hiff := isLocalIndex_pushPoint_iff hf hs hlt hnorm c hc hxF hxL
      ((hzero x hxF).2 ⟨hb0, hU0⟩)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨1, (hiff 1).2 (Or.inl ⟨hjac ▸ h, rfl⟩)⟩
    · exact ⟨-1, (hiff (-1)).2 (Or.inr ⟨hjac ▸ h, rfl⟩)⟩
  choose! index hindex using hex
  refine ⟨s, Z, index, hs, (forall_inner_image_pushPoint_iff hf hlt).2 hnorm, fun i t => ?_, ?_,
    hindex⟩
  · set x := L i t with hx
    have hxF : x ∈ F := hF.apply_mem i t
    have hfx : f x = 0 := hf0 _ (mem_iUnion.2 ⟨i, t, rfl⟩)
    have hpx : pushPoint f x = (stereoInv x : EuclideanSpace ℝ (Fin 4)) := by
      rw [pushPoint, hfx, sub_zero, one_smul]
    obtain ⟨hw, hdw⟩ := hbd i t
    refine Submodule.subset_span ?_
    rw [← hpx, (hlift x hxF).2.2]
    refine (mem_tangentConeAt_image_pushPoint_iff hf hlt hxF).2 ⟨_, hw, ?_⟩
    rw [fderiv_pushPoint hf, hdw, ← hx, hfx, sub_zero, one_smul, one_mul, map_sub, neg_smul,
      sub_neg_eq_add]
    abel
  · ext p
    simp only [hZ, Finset.coe_image, Set.Finite.coe_toFinset, mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, (hzero x hx).2 h⟩
    · rintro ⟨⟨x, hx, rfl⟩, h⟩
      exact ⟨x, ⟨hx, (hzero x hx).1 h⟩, rfl⟩

/-- **The Euler number from a section on the surface.** -/
theorem exists_isIndexSum_of_section {F S : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hS : IsSphereSeifertMatrix.IsOrientedSurface L S ν)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hF : L.IsSpanningSurface F) (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ p ∈ L.carrier, f p = 0) (hlt : ∀ y ∈ F, f y < 1)
    {W : Set (EuclideanSpace ℝ (Fin 3))} (hW : IsOpen W) (hFW : F ⊆ W)
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hU : ContDiffOn ℝ ∞ U W)
    {b : EuclideanSpace ℝ (Fin 3) → ℝ} (hb : ContDiffOn ℝ ∞ b W)
    (hUn : ∀ x ∈ F, ∀ w ∈ tangentConeAt ℝ F x, ⟪U x, w⟫_ℝ = 0)
    (hbd : ∀ i t, (stereoLam (L i t) ^ 2)⁻¹ • (U (L i t) + b (L i t) • gradient f (L i t)) -
        ν (L i t) ∈ tangentConeAt ℝ F (L i t) ∧
      fderiv ℝ f (L i t) ((stereoLam (L i t) ^ 2)⁻¹ •
        (U (L i t) + b (L i t) • gradient f (L i t)) - ν (L i t)) = -b (L i t))
    (hfin : {x ∈ F | b x = 0 ∧ U x = 0}.Finite)
    (hreg : ∀ x ∈ F, b x = 0 → U x = 0 → x ∉ L.carrier ∧
      ∃ c : EdgeParam F L.carrier, x ∈ c.chart.source ∧ c.jac U b (c.coord x) ≠ 0) :
    ∃ e, Link.IsEulerNumber.IsIndexSum L (pushPoint f '' F) e := by
  obtain ⟨s, Z, index, hs, hperp, hν, hZ, hindex⟩ :=
    exists_normalSection_of_section hF hf hf0 hlt hW hFW hU hb hUn hbd hfin hreg
  exact ⟨_, S, ν, s, hS, hs, hperp, hν, Z, index, hZ, hindex, rfl⟩

end Knot
