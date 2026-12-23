/-
The chords of a limit of tautological maps at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LimitChord
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitSource

/-!
# The chords of the limit

The source of a limit meets the puncture only over exceptional points of the edge at one.  Near
such a point it is a sheet over a half disc, holomorphic in the chart at the puncture where the
structure is split, on the rays of the arcs along the edge and off the ray of the basepoint.  So
its angle there has a continuous choice in one turn, constant on each side, and lies between the
two values: it tends to a chord, which begins where the heights are lower.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.eq_puncture`: where the puncture is met.
* `BorderedFloer.Isotopy.IsLimitMap.exists_chord`: the chord there.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter HeegaardFloer Metric FloerAnalysis DiscBranchedCover CauchyTransform
open BorderedFloer.Strips.East (eastPoint eastPoint_re eastPoint_im eastPoint_mem_strip)

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ} {x y : H.Generator}
  {Pm Pp : Set X} {f : X → ℂ} {u : X → H.Surface} {v : X → ℂ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}

/-- **The puncture is met only over exceptional points of the edge at one.** -/
theorem eq_puncture (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {q : X} (hq : u q = H.puncture) :
    q ∉ Pm ∪ Pp ∧ (v q).re = 1 ∧ v q ∈ B := by
  have hq' : q ∉ Pm ∪ Pp := by
    have key : ∀ g : H.Generator, H.puncture ∉ g.1 := fun g hg =>
      puncture_notMem_betaSet H.1 (g.2.1 hg).2
    rintro (hP | hP)
    · exact key x (hS.asymptotic.1.2 ▸ ⟨q, hP, hq⟩)
    · exact key y (hS.asymptotic.2.2 ▸ ⟨q, hP, hq⟩)
  obtain ⟨hre, -⟩ := hS.toDisc_eq hq'
  have hp := hq ▸ hS.apply_mem hq'
  have h1 : (v q).re = 1 := by
    by_contra hne
    exact h.puncture_notMem hJ hV hpV ⟨hre.1, hre.2.lt_of_ne hne⟩ hp
  refine ⟨hq', h1, by_contra fun hB => ?_⟩
  refine (h.nodup_edge hJ hV hpV (τ := (v q).im) ?_).1 (h1 ▸ hp)
  rwa [show (1 : ℂ) + (v q).im * Complex.I = v q from Complex.ext (by simp [h1]) (by simp)]

/-- The source meets the puncture at finitely many points. -/
theorem finite_preimage_puncture (h : IsLimitMap H J M w W B)
    (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) : (u ⁻¹' {H.puncture}).Finite :=
  (h.finite.biUnion fun z _ => hS.finite_fibre z).subset fun _ hq =>
    mem_biUnion (h.eq_puncture hS hJ hV hpV hq).2.2 ⟨(h.eq_puncture hS hJ hV hpV hq).1, rfl⟩

/-- **The chord.**  At a point over the puncture the surface projection tends to a chord, and just
below its height on the boundary it is on the arc where the chord begins. -/
theorem exists_chord (h : IsLimitMap H J M w W B) (hS : IsLimitSource H.1 W B x y Pm Pp f u v)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) {q : X} (hq : u q = H.puncture) :
    ∃ c, H.HasChord u q c ∧ ∀ U' ∈ 𝓝 q, ∀ᶠ s : ℝ in 𝓝[<] 0, ∃ r ∈ U',
      r ∉ Pm ∪ Pp ∧ v r = eastPoint (v q).im s ∧ u r ≠ H.puncture ∧
        u r ∈ range (H.arc (Z.matching c.1)) := by
  obtain ⟨hsrc₀, hctr, htgt, -, -⟩ := H.endChart_spec
  have := hS.source.2
  obtain ⟨hq', h1, -⟩ := h.eq_puncture hS hJ hV hpV hq
  set τ := (v q).im
  have hvq : eastPoint τ 0 = v q := by
    apply Complex.ext <;> simp [eastPoint, h1, τ]
  obtain ⟨-, hfq⟩ := hS.toDisc_eq hq'
  obtain ⟨r, σ, hr, hσc, hσq, hσo, hσ⟩ := hS.parameters.circle q
    ((hS.boundary_iff q).1 ((hS.mem_boundary_iff hq').2 (.inr h1)))
  set D₀ : Set ℂ := ball (f q) r ∩ closedBall 0 1
  set g : ℂ → ℂ := fun ζ => StripCover.toDisc (eastPoint τ ζ) with hg
  set s : ℂ → X := fun ζ => σ (g ζ) with hs
  set H₀ : Set ℂ := {ζ | 0 ≤ ζ.im}
  have hgq : g 0 = f q := by rw [hg]; simp only [hvq, hfq]
  have hgc : ContinuousAt g 0 := by
    refine ContinuousAt.comp (g := StripCover.toDisc) ?_ (East.continuous_eastPoint τ).continuousAt
    refine ContinuousAt.div (by fun_prop) (by fun_prop) (StripCover.exp_add_I_ne_zero ?_)
    simp [eastPoint]
  -- a neighbourhood on which everything is as at the point
  have hmaps : ∀ᶠ ζ in 𝓝[H₀] (0 : ℂ), g ζ ∈ D₀ ∧ ‖ζ‖ < 1 := by
    filter_upwards [hgc.continuousWithinAt.eventually_mem (show ball (g 0) r ∈
      𝓝 (g 0) from ball_mem_nhds _ hr),
      nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with ζ hζ hn hi
    rw [mem_ball_zero_iff] at hn
    exact ⟨⟨hgq ▸ hζ, mem_closedBall_zero_iff.2
      (StripCover.norm_toDisc_le (eastPoint_mem_strip τ hn.le hi))⟩, hn⟩
  have hgcont : ∀ ζ : ℂ, ‖ζ‖ < 1 → 0 ≤ ζ.im → ContinuousAt g ζ := fun ζ hn hi => by
    refine ContinuousAt.comp (g := StripCover.toDisc) ?_ (East.continuous_eastPoint τ).continuousAt
    exact ContinuousAt.div (by fun_prop) (by fun_prop)
      (StripCover.exp_add_I_ne_zero (eastPoint_mem_strip τ hn.le hi))
  have hs0 : s 0 = q := by rw [hs]; simp only [hgq, hσq]
  have hsc : ContinuousWithinAt s H₀ 0 := by
    have h2 := hσc (f q) ⟨mem_ball_self hr, mem_closedBall_zero_iff.2 (hS.parameters.norm_le q)⟩
    have h3 : Tendsto g (𝓝[H₀] 0) (𝓝[D₀] (f q)) := tendsto_nhdsWithin_iff.2
      ⟨hgq ▸ hgc.continuousWithinAt.tendsto, hmaps.mono fun ζ hζ => hζ.1⟩
    have h4 := h2.tendsto.comp h3
    rw [hσq] at h4
    rw [ContinuousWithinAt, hs0]
    exact h4
  have hE := h.finite_preimage_puncture hS hJ hV hpV
  have hNq : (Pm ∪ Pp)ᶜ ∩ (u ⁻¹' (V ∩ H.endChart.source) ∩
      ((u ⁻¹' {H.puncture}) \ {q})ᶜ) ∈ 𝓝 q :=
    inter_mem (hS.isOpen_compl.mem_nhds hq')
      (inter_mem (hS.continuous.continuousAt.preimage_mem_nhds
      ((hV.inter H.endChart.open_source).mem_nhds (hq.symm ▸ ⟨hpV, hsrc₀⟩)))
      ((hE.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl))
  have hB : ∀ᶠ ζ in 𝓝 (0 : ℂ), ζ ≠ 0 → eastPoint τ ζ ∉ B := by
    have h2 : ∀ᶠ z in 𝓝 (v q), z ∉ B \ {v q} :=
      (h.finite.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun e => e.2 rfl
    filter_upwards [((East.continuous_eastPoint τ).tendsto' 0 (v q) hvq).eventually h2]
      with ζ hζ hne hmem
    exact hζ ⟨hmem, fun e => hne (East.eastPoint_injective τ (e.trans hvq.symm))⟩
  obtain ⟨R, hR, hRs⟩ := Metric.mem_nhdsWithin_iff.1 (hmaps.and
    ((hsc.eventually_mem (show _ ∈ 𝓝 (s 0) by rw [hs0]; exact hNq)).and (nhdsWithin_le_nhds hB)))
  set D : Set ℂ := ball 0 R ∩ H₀
  have hlift : ∀ ζ ∈ D, s ζ ∉ Pm ∪ Pp ∧ v (s ζ) = eastPoint τ ζ := fun ζ hζ => by
    obtain ⟨⟨hD₀, hn⟩, ⟨hP, -⟩, -⟩ := hRs hζ
    refine ⟨hP, StripCover.toDisc_inj (hS.toDisc_eq hP).1 (eastPoint_mem_strip τ hn.le hζ.2) ?_⟩
    rw [(hS.toDisc_eq hP).2, hσ _ hD₀]
  have hsD : ContinuousOn s D :=
    hσc.comp (fun ζ hζ => (hgcont ζ (hRs hζ).1.2 hζ.2).continuousWithinAt)
    fun ζ hζ => (hRs hζ).1.1
  have hsV : ∀ ζ ∈ D, u (s ζ) ∈ V ∧ u (s ζ) ∈ H.endChart.source := fun ζ hζ => (hRs hζ).2.1.2.1
  have hs0ne : ∀ ζ ∈ D, ζ ≠ 0 → s ζ ≠ q := fun ζ hζ hne e => hne (East.eastPoint_injective τ
    (by rw [← (hlift ζ hζ).2, e, hvq]))
  have hsne : ∀ ζ ∈ D, ζ ≠ 0 → u (s ζ) ≠ H.puncture := fun ζ hζ hne e =>
    (hRs hζ).2.1.2.2 ⟨e, hs0ne ζ hζ hne⟩
  -- the image is a neighbourhood
  have himage : ∀ r' ≤ R, 0 < r' → s '' (ball 0 r' ∩ H₀) ∈ 𝓝 q := fun r' hr' h0 => by
    have hcoord : ContinuousAt (fun p => -Complex.I * (v p - 1 - τ * Complex.I)) q := by
      have := hS.continuousOn_proj.continuousAt (hS.isOpen_compl.mem_nhds hq')
      fun_prop
    have hval : -Complex.I * (v q - 1 - τ * Complex.I) = 0 := by rw [← hvq, eastPoint]; ring
    filter_upwards [hσo.mem_nhds ⟨f q, ⟨mem_ball_self hr,
        mem_closedBall_zero_iff.2 (hS.parameters.norm_le q)⟩, hσq⟩,
      hS.isOpen_compl.mem_nhds hq',
      hcoord.eventually_mem (show ball (0 : ℂ) r' ∈ 𝓝 _ by rw [hval]; exact ball_mem_nhds _ h0)]
      with p hp hpP hpb
    obtain ⟨z, hz, rfl⟩ := hp
    set ζ := -Complex.I * (v (σ z) - 1 - τ * Complex.I) with hζ
    have hvp : eastPoint τ ζ = v (σ z) := by
      rw [eastPoint, hζ]
      linear_combination -(v (σ z) - 1 - τ * Complex.I) * Complex.I_mul_I
    refine ⟨ζ, ⟨hpb, ?_⟩, ?_⟩
    · show 0 ≤ ζ.im
      have := (hS.toDisc_eq hpP).1.2
      rw [← hvp, eastPoint_re] at this
      linarith
    · simp only [hs, hg, hvp]
      rw [(hS.toDisc_eq hpP).2, hσ z hz]
  -- the surface projection in the chart at the puncture
  set φ : ℂ → ℂ := fun ζ => H.endChart (u (s ζ)) with hφ
  have hφ0 : φ 0 = 0 := by simp only [hφ, hs0, hq, hctr]
  have hφc : ContinuousOn φ D := H.endChart.continuousOn.comp
    (hS.continuous.comp_continuousOn hsD) fun ζ hζ => (hsV ζ hζ).2
  have hφne : ∀ ζ ∈ D, ζ ≠ 0 → φ ζ ≠ 0 := fun ζ hζ hne e => hsne ζ hζ hne
    (H.endChart.injOn (hsV ζ hζ).2 hsrc₀ (e.trans hctr.symm))
  have hφd : DifferentiableOn ℂ φ (ball 0 R ∩ {ζ | 0 < ζ.im}) := by
    set D' : Set ℂ := ball 0 R ∩ {ζ | 0 < ζ.im}
    have hD' : IsOpen D' := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hsub : D' ⊆ D := fun ζ hζ => ⟨hζ.1, show 0 ≤ ζ.im from hζ.2.le⟩
    have hm : ∀ ζ ∈ D', H.twist (eastPoint τ ζ) (u (s ζ)) = u (s ζ) := fun ζ hζ =>
      H.twist.toFun_of_notMem _ _ fun hs =>
        disjoint_left.1 H.twist.disjoint_support hs (hsV ζ (hsub hζ)).2
    have hc : IsSurfaceCurveOn J (fun ζ => H.twist (eastPoint τ ζ) (u (s ζ))) (eastPoint τ) D' := by
      refine h.isSurfaceCurveOn_of_mem hJ hD' (γ := eastPoint τ) (DifferentiableOn.const_add _
        (differentiableOn_id.const_mul _)) (fun ζ hζ => ?_)
        (hS.continuous.comp_continuousOn (hsD.mono hsub)) fun ζ hζ => ?_
      · have hζ0 : ζ ≠ 0 := fun e => by simpa [e] using hζ.2
        refine ⟨?_, (hRs (hsub hζ)).2.2 hζ0⟩
        rw [eastPoint_re]
        have := (le_abs_self _).trans_lt ((Complex.abs_im_le_norm ζ).trans_lt (hRs (hsub hζ)).1.2)
        exact ⟨by linarith, by linarith [hζ.2.out]⟩
      · obtain ⟨hP, hv⟩ := hlift ζ (hsub hζ)
        rw [← hv]
        exact hS.apply_mem hP
    intro ζ hζ
    refine ((EastInfinity.differentiableAt_endChart_comp_of_eq (J := J) (r := (eastPoint τ ζ).re)
      ((hc.smooth ζ hζ).contMDiffAt (hD'.mem_nhds hζ))
      (fun a => (hJ.2 _ (Ioo_subset_Icc_self (hc.strip ζ hζ))).2 _
        ((hm ζ hζ).symm ▸ (hsV ζ (hsub hζ)).1) a)
      (hc.equation ζ hζ) ((hm ζ hζ).symm ▸ (hsV ζ (hsub hζ)).2)).congr_of_eventuallyEq ?_)
        |>.differentiableWithinAt
    filter_upwards [hD'.mem_nhds hζ] with ζ' hζ'
    simp only [hφ, Function.comp_apply, hm ζ' hζ']
  -- the angle
  set θ : ℂ → ℝ := fun ζ => (-φ ζ).arg - π with hθ
  have hslit : ∀ ζ ∈ D, ζ ≠ 0 → -φ ζ ∈ Complex.slitPlane := fun ζ hζ hne => by
    by_contra hns
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not, Complex.neg_re, Complex.neg_im,
      neg_nonpos, neg_eq_zero] at hns
    have hpos : 0 < (φ ζ).re := hns.1.lt_of_ne fun e =>
      hφne ζ hζ hne (Complex.ext e.symm hns.2)
    have hb : φ ζ ∈ ball (0 : ℂ) 1 := htgt ▸ H.endChart.map_source (hsV ζ hζ).2
    have heq : ((φ ζ).re : ℂ) = φ ζ := Complex.ext rfl (by simp [hns.2])
    exact h.notMem_baseRay hJ (p := ((v (s ζ)).re, (v (s ζ)).im))
      ⟨(hS.toDisc_eq (hlift ζ hζ).1).1, mem_univ _⟩ (hS.apply_mem (hlift ζ hζ).1)
      ⟨(φ ζ).re, ⟨hpos, (le_abs_self _).trans_lt
        ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hb))⟩,
        by simp only [heq]; exact H.endChart.left_inv (hsV ζ hζ).2⟩
  have hθc : ContinuousOn θ (D \ {0}) := fun ζ hζ =>
    ((Complex.continuousAt_arg (hslit ζ hζ.1 hζ.2)).comp_continuousWithinAt
      (f := fun z => -φ z) ((hφc ζ hζ.1).neg.mono sdiff_subset)).sub continuousWithinAt_const
  have hθI : ∀ ζ ∈ D, ζ ≠ 0 → φ ζ = (‖φ ζ‖ : ℂ) * Complex.exp ((θ ζ : ℂ) * Complex.I) ∧
      θ ζ ∈ Icc (-(2 * π)) 0 ∧ θ ζ ∈ Ioo (-(2 * π)) 0 := fun ζ hζ hne => by
    have h3 := Complex.neg_pi_lt_arg (-φ ζ)
    have h4 : (-φ ζ).arg < π :=
      (Complex.arg_le_pi _).lt_of_ne (Complex.slitPlane_arg_ne_pi (hslit ζ hζ hne))
    have h5 : θ ζ ∈ Ioo (-(2 * π)) 0 := ⟨by simp [hθ]; linarith, by simp [hθ]; linarith⟩
    refine ⟨?_, Ioo_subset_Icc_self h5, h5⟩
    conv_lhs => rw [← neg_neg (φ ζ), ← Complex.norm_mul_exp_arg_mul_I (-φ ζ)]
    rw [hθ, norm_neg]
    push_cast
    rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, mul_neg]
  have hangle : ∀ ζ ∈ ball (0 : ℂ) R, ζ.im = 0 → ζ ≠ 0 → θ ζ ∈ range H.angle :=
    fun ζ hζ him hne => by
    have hζD : ζ ∈ D := ⟨hζ, him.ge⟩
    have hα : u (s ζ) ∈ H.alphaSet := by
      have := hS.apply_mem (hlift ζ hζD).1
      rw [(hlift ζ hζD).2, eastPoint_re, him, sub_zero] at this
      exact h.mem_alphaSet _ this
    obtain ⟨p, hp⟩ :=
      EastInfinity.exists_angle_of_mem_curves (hsV ζ hζD).2 (hsne ζ hζD hne) (.inl hα)
    obtain ⟨hpol, -, hI⟩ := hθI ζ hζD hne
    exact ⟨p, (EastInfinity.eq_angle_of_exp_eq ⟨hI.1, hI.2.le⟩ (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hφne ζ hζD hne))) (hpol.symm.trans hp))).symm⟩
  obtain ⟨ρ, θR, θL, hρ, hρR, hlt, hright, hleft, hmem⟩ :=
    SectorPuncture.exists_argument_mem (f := φ) (θ := θ) hR hφc hφd hφ0
      (fun ζ hζ hne => hφne ζ hζ hne) hθc
      (fun ζ hζ hne => ⟨(hθI ζ hζ hne).1, (hθI ζ hζ hne).2.1⟩) (finite_range H.angle) hangle
  have hmk : ∀ a : ℝ, |a| < R → a ≠ 0 →
      ((a : ℂ) ∈ ball (0 : ℂ) R ∧ (a : ℂ).im = 0 ∧ (a : ℂ) ≠ 0) :=
    fun a ha h0 => ⟨by simpa using ha, by simp, by simpa using h0⟩
  obtain ⟨hL₁, hL₂, hL₃⟩ := hmk (-(R / 2)) (by rw [abs_neg, abs_of_pos] <;> linarith) (by linarith)
  obtain ⟨hR₁, hR₂, hR₃⟩ := hmk (R / 2) (by rw [abs_of_pos] <;> linarith) (by linarith)
  obtain ⟨c₁, hc₁⟩ := hangle _ hL₁ hL₂ hL₃
  obtain ⟨c₂, hc₂⟩ := hangle _ hR₁ hR₂ hR₃
  rw [hleft _ hL₁ hL₂ (by simp; linarith)] at hc₁
  rw [hright _ hR₁ hR₂ (by simp; linarith)] at hc₂
  have hcoordc : ContinuousOn (fun p => -Complex.I * (v p - 1 - τ * Complex.I))
      (Pm ∪ Pp)ᶜ := by
    have := hS.continuousOn_proj
    fun_prop
  have hcoords : ∀ ζ ∈ D, -Complex.I * (v (s ζ) - 1 - τ * Complex.I) = ζ := fun ζ hζ => by
    rw [(hlift ζ hζ).2, eastPoint]
    linear_combination -ζ * Complex.I_mul_I
  have hbd : ∀ ζ ∈ D, ζ.im = 0 → s ζ ∈ (𝓡∂ 2).boundary X := fun ζ hζ him =>
    (hS.mem_boundary_iff (hlift ζ hζ).1).2 (.inr (by rw [(hlift ζ hζ).2, eastPoint_re, him]; simp))
  have hsubρ : ball (0 : ℂ) ρ ∩ H₀ ⊆ D := inter_subset_inter_left _ (ball_subset_ball hρR)
  refine ⟨(c₁, c₂), ⟨(StrictAnti.lt_iff_gt H.angle_spec.1).1 (by rw [hc₁, hc₂]; exact hlt),
    s '' (ball 0 ρ ∩ H₀), himage ρ hρR hρ,
    fun p => θ (-Complex.I * (v p - 1 - τ * Complex.I)), ?_, ?_, fun U' hU' a ha => ?_⟩,
    fun U' hU' => ?_⟩
  · refine hθc.comp (hcoordc.mono ?_) ?_
    · rintro _ ⟨⟨ζ, hζ, rfl⟩, -⟩
      exact (hlift ζ (hsubρ hζ)).1
    · rintro _ ⟨⟨ζ, hζ, rfl⟩, hne⟩
      show -Complex.I * (v (s ζ) - 1 - τ * Complex.I) ∈ D \ {0}
      rw [hcoords ζ (hsubρ hζ)]
      exact ⟨hsubρ hζ, fun e => hne (by rw [show ζ = 0 from e, hs0]; rfl)⟩
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, hne⟩
    have hζ0 : ζ ≠ 0 := fun e => hne (by rw [e, hs0]; rfl)
    simp only [hcoords ζ (hsubρ hζ), hc₁, hc₂]
    exact ⟨(hsV ζ (hsubρ hζ)).2, (hθI ζ (hsubρ hζ) hζ0).1, hmem ζ hζ.1 hζ.2 hζ0⟩
  · have hev : ∀ᶠ ζ in 𝓝[H₀] (0 : ℂ), s ζ ∈ U' ∧ ‖ζ‖ < ρ :=
      (hsc.eventually_mem (hs0.symm ▸ hU')).and
        (nhdsWithin_le_nhds (Filter.mem_of_superset (ball_mem_nhds (0 : ℂ) hρ)
          fun _ hz => mem_ball_zero_iff.1 hz))
    obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hev
    obtain ⟨b, hbε, hb0, hθb⟩ : ∃ b : ℝ, |b| < min ε ρ ∧ b ≠ 0 ∧ θ b = H.angle a := by
      have hm := lt_min hε hρ
      have hlt' : ∀ b : ℝ, |b| < min ε ρ → (b : ℂ) ∈ ball (0 : ℂ) R := fun b hb => by
        simpa using hb.trans_le ((min_le_right _ _).trans hρR)
      rcases ha with rfl | rfl
      · refine ⟨-(min ε ρ / 2), by rw [abs_neg, abs_of_pos] <;> linarith, by linarith, ?_⟩
        rw [hleft _ (hlt' _ (by rw [abs_neg, abs_of_pos] <;> linarith)) (by simp)
          (by rw [Complex.ofReal_re]; linarith),
          hc₁]
      · refine ⟨min ε ρ / 2, by rw [abs_of_pos] <;> linarith, by linarith, ?_⟩
        rw [hright _ (hlt' _ (by rw [abs_of_pos] <;> linarith)) (by simp)
          (by rw [Complex.ofReal_re]; linarith), hc₂]
    have hbH : (b : ℂ) ∈ ball (0 : ℂ) ρ ∩ H₀ :=
      ⟨by simpa using hbε.trans_le (min_le_right _ _), show (0 : ℝ) ≤ (b : ℂ).im by simp⟩
    refine ⟨s b, ⟨⟨⟨(hεs ⟨by simpa using hbε.trans_le (min_le_left _ _), hbH.2⟩).1,
      mem_image_of_mem _ hbH⟩, hbd _ (hsubρ hbH) (by simp)⟩,
      hs0ne _ (hsubρ hbH) (by simpa using hb0)⟩, ?_⟩
    simp only [hcoords _ (hsubρ hbH), hθb]
  · obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1
      (hsc.eventually_mem (hs0.symm ▸ hU'))
    filter_upwards [Ioo_mem_nhdsLT (show -(min ε R) < 0 by linarith [lt_min hε hR])] with b hb
    have hbabs : |b| < min ε R := by rw [abs_of_neg hb.2]; linarith [hb.1]
    have hbD : (b : ℂ) ∈ D :=
      ⟨by simpa using hbabs.trans_le (min_le_right _ _), show (0 : ℝ) ≤ (b : ℂ).im by simp⟩
    have hb0 : (b : ℂ) ≠ 0 := by simpa using hb.2.ne
    refine ⟨s b, hεs ⟨by simpa using hbabs.trans_le (min_le_left _ _), hbD.2⟩, (hlift _ hbD).1,
      (hlift _ hbD).2, hsne _ hbD hb0, ?_⟩
    have hb1 : φ b ∈ ball (0 : ℂ) 1 := htgt ▸ H.endChart.map_source (hsV _ hbD).2
    have harc := (H.arc_rays (Z.matching c₁) _ hb1).2 (.inr ⟨c₁, rfl, by
      conv_lhs => rw [(hθI _ hbD hb0).1]
      rw [hleft _ hbD.1 (by simp) (by simpa using hb.2), hc₁]⟩)
    rwa [show H.endChart.symm (φ b) = u (s b) from H.endChart.left_inv (hsV _ hbD).2] at harc

end BorderedFloer.Isotopy.IsLimitMap

end
