/-
Automorphic functions with simple poles on a closed quotient of the half-plane.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Average
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Singular

/-!
# Automorphic functions with simple poles

An automorphic function with simple poles is determined by its residues when there is no
holomorphic automorphic function but zero.

## Main definitions

* `FurtherTheory.Faithful.HasResidue`

## Main results

* `FurtherTheory.Faithful.IsAutomorphic.eq_zero_of_hasResidue`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W]
  [NormedSpace ℂ W] {f g : ℂ → V} {w : ℂ} {c d : V}

/-- At `w` the function has at most a simple pole, and its residue is `c`. -/
def HasResidue (f : ℂ → V) (w : ℂ) (c : V) : Prop :=
  ∃ B : ℂ → V, AnalyticAt ℂ B w ∧ ∀ᶠ z in 𝓝[≠] w, f z = (z - w)⁻¹ • c + B z

/-- The residue of a difference. -/
theorem HasResidue.sub (hf : HasResidue f w c) (hg : HasResidue g w d) :
    HasResidue (fun z => f z - g z) w (c - d) := by
  obtain ⟨B, hB, hfB⟩ := hf
  obtain ⟨C, hC, hgC⟩ := hg
  refine ⟨fun z => B z - C z, hB.sub hC, ?_⟩
  filter_upwards [hfB, hgC] with z h1 h2
  rw [h1, h2, smul_sub]
  abel

/-- The residue of the image under a linear map. -/
theorem HasResidue.clm (L : V →L[ℂ] W) (hf : HasResidue f w c) :
    HasResidue (fun z => L (f z)) w (L c) := by
  obtain ⟨B, hB, hfB⟩ := hf
  refine ⟨fun z => L (B z), (L.analyticAt _).comp hB, hfB.mono fun z hz => ?_⟩
  beta_reduce
  rw [hz, map_add, map_smul]

/-- The residue depends only on the function near the point. -/
theorem HasResidue.congr (hf : HasResidue f w c) (h : f =ᶠ[𝓝[≠] w] g) : HasResidue g w c := by
  obtain ⟨B, hB, hfB⟩ := hf
  exact ⟨B, hB, by filter_upwards [hfB, h] with z h1 h2; rw [← h2, h1]⟩

/-- The residue of a function that vanishes near the point. -/
theorem HasResidue.eq_zero (hf : HasResidue f w c) (h0 : ∀ᶠ z in 𝓝[≠] w, f z = 0) : c = 0 := by
  obtain ⟨B, hB, hfB⟩ := hf
  have h1 : ContinuousAt (fun z => (w - z) • B z) w :=
    (continuousAt_const.sub continuousAt_id).smul hB.continuousAt
  have h2 : ∀ᶠ z in 𝓝[≠] w, c = (w - z) • B z := by
    filter_upwards [hfB, h0, self_mem_nhdsWithin] with z hz hz0 hzw
    have h3 : B z = -((z - w)⁻¹ • c) := eq_neg_of_add_eq_zero_right (hz.symm.trans hz0)
    rw [h3, smul_neg, smul_smul, ← neg_sub z w, neg_mul, mul_inv_cancel₀ (sub_ne_zero.2 hzw),
      neg_smul, one_smul, neg_neg]
  have h4 := tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds (x := c))
    (h1.tendsto.mono_left nhdsWithin_le_nhds) h2
  rwa [sub_self, zero_smul] at h4

/-- A holomorphic function has residue zero. -/
theorem hasResidue_zero [CompleteSpace V] (hf : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ f z) :
    HasResidue f w 0 :=
  ⟨f, analyticAt_iff_eventually_differentiableAt.2 hf, by simp⟩

/-- A function that is holomorphic near a point and continuous there after a pole is removed has a
residue. -/
theorem hasResidue_of_continuousAt [CompleteSpace V]
    (hf : ContinuousAt (fun z => f z - (z - w)⁻¹ • c) w)
    (hd : ∀ᶠ z in 𝓝[≠] w, DifferentiableAt ℂ f z) : HasResidue f w c := by
  refine ⟨fun z => f z - (z - w)⁻¹ • c, ?_, by simp⟩
  refine analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hf
  filter_upwards [hd, self_mem_nhdsWithin] with z hz hzw
  exact hz.sub ((((differentiableAt_id).sub_const w).inv (sub_ne_zero.2 hzw)).smul_const c)

/-- A pole with a holomorphic numerator. -/
theorem hasResidue_inv_smul [CompleteSpace V] {k : ℂ → V}
    (hk : ∀ᶠ z in 𝓝 w, DifferentiableAt ℂ k z) : HasResidue (fun z => (z - w)⁻¹ • k z) w (k w) := by
  obtain ⟨s, hs, hso, hws⟩ := eventually_nhds_iff.1 hk
  have h1 : DifferentiableOn ℂ (dslope k w) s :=
    (differentiableOn_dslope (hso.mem_nhds hws)).2 fun z hz => (hs z hz).differentiableWithinAt
  refine ⟨dslope k w, h1.analyticAt (hso.mem_nhds hws), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [dslope_of_ne _ hz, slope_def_module, smul_sub]
  abel

/-- The residue of the product with a holomorphic function. -/
theorem HasResidue.clm₂ {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (L : V →L[ℂ] W →L[ℂ] U) (hf : HasResidue f w c) {g : ℂ → W} (hg : AnalyticAt ℂ g w) :
    HasResidue (fun z => L (f z) (g z)) w (L c (g w)) := by
  obtain ⟨B, hB, hfB⟩ := hf
  obtain ⟨C, hC, hgC⟩ := hasResidue_inv_smul (k := fun z => L c (g z))
    (analyticAt_iff_eventually_differentiableAt.1 (((L c).analyticAt _).comp hg))
  refine ⟨fun z => C z + L (B z) (g z), hC.add ((L.analyticAt_bilinear _).comp₂ hB hg), ?_⟩
  filter_upwards [hfB, hgC] with z h1 h2
  rw [h1, map_add, add_apply, map_smul, smul_apply, h2, add_assoc]

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  {j : Γ → ℂ → A} {u : ℂ → A} {z : ℂ}

/-- An automorphic function that is regular at a point is so at its translates. -/
theorem IsAutomorphic.hasResidue_moebius [CompleteSpace A] (hu : IsAutomorphic ι j u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet)
    (h : HasResidue u z 0) (γ : Γ) : HasResidue u (moebius (ι γ) z) 0 := by
  obtain ⟨B, hB, huB⟩ := h
  have hz' := moebius_mem (ι γ) hz
  have hn := isOpen_upperHalfPlaneSet.mem_nhds hz'
  have e1 : moebius (ι γ⁻¹) (moebius (ι γ) z) = z := by rw [map_inv, moebius_inv_moebius _ hz]
  refine ⟨fun y => j γ⁻¹ y * B (moebius (ι γ⁻¹) y), ?_, ?_⟩
  · refine ((hj _).analyticAt hn).mul (AnalyticAt.comp (by rwa [e1]) ?_)
    exact (differentiableOn_halfPlane_moebius _).analyticAt hn
  · have h1 := tendsto_moebius_nhdsNE (ι γ⁻¹) hz'
    rw [e1] at h1
    filter_upwards [h1.eventually huB, mem_nhdsWithin_of_mem_nhds hn] with y hy hyU
    rw [smul_zero, zero_add] at hy ⊢
    rw [← hu γ⁻¹ y hyU, hy]

/-- **Removable singularities.**  An automorphic function agrees where it is continuous with one
that is holomorphic at all regular points. -/
theorem IsAutomorphic.exists_differentiableAt [CompleteSpace A] (hu : IsAutomorphic ι j u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) :
    ∃ v, IsAutomorphic ι j v ∧ (∀ z, ContinuousAt u z → v z = u z) ∧
      ∀ z, HasResidue u z 0 → DifferentiableAt ℂ v z := by
  classical
  set v : ℂ → A := fun y => if HasResidue u y 0 then limUnder (𝓝[≠] y) u else u y with hv
  have h1 : ∀ {B y}, ContinuousAt B y → (∀ᶠ x in 𝓝[≠] y, u x = B x) →
      limUnder (𝓝[≠] y) u = B y := fun {B y} hB h =>
    ((hB.tendsto.mono_left nhdsWithin_le_nhds).congr' (h.mono fun x hx => hx.symm)).limUnder_eq
  have h2 : ∀ y, HasResidue u y 0 → ∃ B : ℂ → A, AnalyticAt ℂ B y ∧ v =ᶠ[𝓝 y] B ∧
      v =ᶠ[𝓝[≠] y] u := fun y hy => by
    obtain ⟨B, hB, huB⟩ := id hy
    simp only [smul_zero, zero_add] at huB
    have h3 : ∀ᶠ x in 𝓝[≠] y, v x = B x := by
      filter_upwards [eventually_eventually_nhdsWithin.2 huB, self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds hB.eventually_analyticAt] with x hx hxy hxB
      rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hxy)] at hx
      have h4 : ∀ᶠ z in 𝓝[≠] x, u z = B z := hx.filter_mono nhdsWithin_le_nhds
      exact (if_pos ⟨B, hxB, h4.mono fun z hz => by rw [hz, smul_zero, zero_add]⟩).trans
        (h1 hxB.continuousAt h4)
    refine ⟨B, hB, ?_, by filter_upwards [h3, huB] with x hx hx'; rw [hx, hx']⟩
    refine (eventually_nhdsWithin_iff.1 h3).mono fun x hx => ?_
    rcases eq_or_ne x y with rfl | hxy
    · exact (if_pos hy).trans (h1 hB.continuousAt huB)
    · exact hx hxy
  have h3 : ∀ y, HasResidue u y 0 → DifferentiableAt ℂ v y := fun y hy => by
    obtain ⟨B, hB, hvB, -⟩ := h2 y hy
    exact hB.differentiableAt.congr_of_eventuallyEq hvB
  refine ⟨v, fun γ y hy => ?_, fun z hz => ?_, h3⟩
  · have hn := isOpen_upperHalfPlaneSet.mem_nhds hy
    by_cases h0 : HasResidue u y 0
    · have h0' := hu.hasResidue_moebius hj hy h0 γ
      have h4 : ContinuousAt (fun x => j γ x * v (moebius (ι γ) x)) y :=
        ((hj γ).continuousOn.continuousAt hn).mul (ContinuousAt.comp (g := v)
          (h3 _ h0').continuousAt (differentiableAt_moebius _ hy).continuousAt)
      refine tendsto_nhds_unique_of_eventuallyEq (h4.tendsto.mono_left nhdsWithin_le_nhds)
        ((h3 y h0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ))) ?_
      obtain ⟨-, -, -, h5⟩ := h2 _ h0'
      obtain ⟨-, -, -, h6⟩ := h2 y h0
      filter_upwards [(tendsto_moebius_nhdsNE (ι γ) hy).eventually h5, h6,
        mem_nhdsWithin_of_mem_nhds hn] with x hx hx' hxU
      rw [hx, hx', hu γ x hxU]
    · have h4 : ¬ HasResidue u (moebius (ι γ) y) 0 := fun h => h0 (by
        have h5 := hu.hasResidue_moebius hj (moebius_mem (ι γ) hy) h γ⁻¹
        rwa [map_inv, moebius_inv_moebius _ hy] at h5)
      simp only [hv, if_neg h0, if_neg h4, hu γ y hy]
  · by_cases h0 : HasResidue u z 0
    · exact (if_pos h0).trans (h1 hz (Eventually.of_forall fun _ => rfl))
    · exact if_neg h0

/-- **Uniqueness.**  If there is no holomorphic automorphic function but zero, then an automorphic
function that is regular at all points vanishes where it is continuous. -/
theorem IsAutomorphic.eq_zero_of_hasResidue [CompleteSpace A] (hu : IsAutomorphic ι j u)
    (hj : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet)
    (h0 : ∀ v, DifferentiableOn ℂ v upperHalfPlaneSet → IsAutomorphic ι j v →
      ∀ y ∈ upperHalfPlaneSet, v y = 0)
    (hr : ∀ y ∈ upperHalfPlaneSet, HasResidue u y 0) (hz : z ∈ upperHalfPlaneSet)
    (hc : ContinuousAt u z) : u z = 0 := by
  obtain ⟨v, hv, hvu, hvd⟩ := hu.exists_differentiableAt hj
  rw [← hvu z hc]
  exact h0 v (fun y hy => (hvd y (hr y hy)).differentiableWithinAt) hv z hz

end FurtherTheory.Faithful

end
