/-
Variations of an almost complex structure in an open set fill the cokernel of the linearised
equation.
-/
import Canon.Lemmas.FloerAnalysis.TR.CokernelVanishing
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.FillCokernel
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.LocalFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.VariationAlong

/-!
# Variations between the ends of a cobordism fill the cokernel

Where a holomorphic map is an immersion, its equation changes with every free variation of the
structure.  So the linearised equation is onto together with the variations in an open set, if the
map sends an open set of points there that no other point comes near.

## Main result

* `KnotContact.IsLocalFamily.exists_eq_operator_add`
-/

open MeasureTheory Set Topology

noncomputable section

namespace KnotContact

open Compactness (Target IsFamily punctured)
open ScaledHalfPlane (IsMarking IsWeight area operator scale sections)

variable {𝒯 : Set Target} {L O : Set Phase} {N : Phase → Phase} {J W : Phase → Phase →L[ℝ] Phase}
  {μ : ℕ → Phase → Phase →L[ℝ] Phase} {T : Target} {X : Finset ℂ} {w : ℂ → ℝ} {C : ℝ}
  {u : ℂ → Phase} {t₀ : Parameters}

/-- Where a holomorphic map for a varied structure is an immersion, its equation changes with the
variation. -/
theorem IsContraction.sub_ne_zero {J₀ W : Phase →L[ℝ] Phase} (h₀ : IsCompatible J₀)
    (hW : IsContraction J₀ W) {v w : Phase} (h : v + uncayley J₀ W w = 0) (hw : w ≠ 0) :
    v - J₀ w ≠ 0 := fun h1 => hw <| by
  have h2 := h₀.isInvertible_add (h₀.isTamed_uncayley hW)
  refine h2.bijective.1 ?_
  rw [map_zero, add_apply, eq_neg_of_add_eq_zero_right h, ← sub_eq_zero.1 h1, neg_add_cancel]

/-- **The variations fill the cokernel.**  A map that is holomorphic for one of the structures, with
an open set of points sent into `O` that no other point comes near, has a linearised equation that
is onto together with the variations. -/
theorem IsLocalFamily.exists_eq_operator_add (h : IsLocalFamily J W O μ) (h𝒯 : IsFamily 𝒯)
    (hT : T ∈ 𝒯) (ht₀ : ‖t₀‖ < 1) (hTt : EqOn T.acs (vary J (W + combine μ t₀)) punctured)
    (hN : IsRetraction L N) (hX : IsMarking X) (hw : IsWeight X C w) (hu : IsBoundedMap L X C u)
    (hol : ∀ z ∈ upperHalf \ X, fderivWithin ℝ u upperHalf z 1 +
      T.acs (u z) (fderivWithin ℝ u upperHalf z Complex.I) = 0) {F : ℝ → Submodule ℝ Vec}
    (hfred : (operator X w F (linearTerm N T.acs u)).IsFredholm) {S : Set ℂ} (hS : IsOpen S)
    (hne : S.Nonempty) (hSu : ∀ z ∈ S, 0 < z.im ∧ u z ∈ O ∧ fderiv ℝ u z Complex.I ≠ 0 ∧
      ∀ A ∈ 𝓝 z, ∃ V ∈ 𝓝 (u z), ∀ z' ∈ upperHalf \ X, u z' ∈ V → z' ∈ A)
    (g : Lp Vec 4 (area X w)) : ∃ (ξ : sections X w F) (s : Parameters),
      g =ᵐ[area X w] fun z => operator X w F (linearTerm N T.acs u) ξ z +
        scale X z • variationVector T.acs J (W + combine μ t₀) (combine μ s) u z := by
  obtain ⟨z₀, hz₀⟩ := hne
  refine h.toIsVariedFamily.exists_eq_operator_add h𝒯 hT hN hX hw hu hol hfred (hSu z₀ hz₀).1
    (fun Ω hΩ hΩc hz₀Ω hΩH l hl => ?_) g
  obtain ⟨c, hc0, hlc⟩ := hl.bound
  -- the map and the structure on the open half plane
  set H : Set ℂ := {z | 0 < z.im}
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hHX : H ⊆ upperHalf \ X := ScaledHalfPlane.subset_diff_of_pos hX subset_rfl
  have h0 : ∀ z ∈ H, (u z).2 ≠ 0 := fun z hz => hu.fibre_ne_zero z (hHX hz)
  have hus := hu.contDiffOn.mono hHX
  have huc := hus.continuousOn_fderiv_of_isOpen hHo (by simp)
  have hJ := h𝒯.contDiffOn_acs T hT
  have hW {z : ℂ} (hz : z ∈ H) := h.isContraction t₀ ht₀ (u z) (h0 z hz)
  -- the change of the equation
  set a : ℂ → Phase := fun y => fderiv ℝ u y 1 - J (u y) (fderiv ℝ u y Complex.I)
  have ha : ContinuousOn a H :=
    (huc.clm_apply continuousOn_const).sub ((h.isCylindrical.contDiffOn.continuousOn.comp
      hus.continuousOn h0).clm_apply (huc.clm_apply continuousOn_const))
  set Q : ℂ → Phase →L[ℝ] Phase := fun y =>
    (ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u y)).inverse
  have hQ : ContinuousOn Q H := fun y hy => by
    have h1 : ContinuousAt (fun y => ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u y)) y :=
      continuousAt_const.sub (((h.contDiffOn_base.add
        (h.contDiffOn_combine t₀)).continuousOn.comp hus.continuousOn h0).continuousAt
          (hHo.mem_nhds hy))
    exact (ContinuousAt.comp
      (f := fun y => ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u y))
      ((hW hy).isInvertible_sub.contDiffAt_map_inverse (n := 0)).continuousAt h1).continuousWithinAt
  refine FloerAnalysis.eq_zero_on_continuousTests (a := fun z => T.acs (u z))
    (B := fun z => (fderiv ℝ T.acs (u z)).flip (fderiv ℝ u z Complex.I)) (p := 4) hΩ hΩc
    (((hJ.comp hus h0).mono hΩH).of_le (by simp))
    (fun z hz => h𝒯.apply_apply T hT _ (h0 z (hΩH hz))) ?_ (by norm_num) hc0 hlc hl.linearised
    ⟨S ∩ Ω, hS.inter hΩ, ⟨z₀, hz₀, hz₀Ω⟩, inter_subset_right, fun z hz v => ?_⟩
  · exact (((ContinuousLinearMap.flipₗᵢ ℝ Phase Phase Phase).continuous.comp_continuousOn
      ((hJ.continuousOn_fderiv_of_isOpen isOpen_fibre_ne_zero (by simp)).comp hus.continuousOn
        h0)).clm_apply (huc.clm_apply continuousOn_const)).mono hΩH
  obtain ⟨hzH, hzO, hz0, hzA⟩ := hSu z hz.1
  have hHz := hHo.mem_nhds hzH
  have hhol : fderiv ℝ u z 1 + vary J (W + combine μ t₀) (u z) (fderiv ℝ u z Complex.I) = 0 := by
    have h1 := hol z (hHX hzH)
    rwa [fderivWithin_of_mem_nhds (Filter.mem_of_superset hHz fun y hy => (hHX hy).1),
      hTt (h0 z hzH)] at h1
  obtain ⟨ν, hνc, hνv, hν⟩ := h.rich _ hzO (a z)
    ((hW hzH).sub_ne_zero (h.isCylindrical.isCompatible (h0 z hzH)) hhol hz0)
    ((ContinuousLinearMap.id ℝ Phase - (W + combine μ t₀) (u z)) v)
  refine ⟨fun y => Q y (ν (u y) (a y)), ?_, ?_, fun A hA => ?_⟩
  · exact (hQ.continuousAt hHz).clm_apply ((ContinuousAt.comp (f := u) hνc
      (hus.continuousOn.continuousAt hHz)).clm_apply (ha.continuousAt hHz))
  · exact (congrArg (Q z) hνv).trans ((hW hzH).isInvertible_sub.inverse_apply_self v)
  obtain ⟨β, hβ, hβz, hc1, hc2, hs, t, ht⟩ := exists_cutoff hHo hzH
    (f := fun y => Q y (ν (u y) (a y))) (G := fun t y => Q y (combine μ t (u y) (a y)))
    (fun t => hQ.clm_apply (((h.contDiffOn_combine t).continuousOn.comp hus.continuousOn
      h0).clm_apply ha)) (fun B hB => by
        obtain ⟨V, hV, hVB⟩ := hzA B hB
        obtain ⟨β, t, -, hβ0, hβz, hβV, hβν⟩ := hν V hV
        refine ⟨β ∘ u, t, fun y => hβ0 _, hβz, fun y hy =>
          ⟨fun h1 => hVB y (hHX hy) (hβV _ h1), ?_⟩⟩
        rw [Function.comp_apply, hβν _ (h0 y hy), smul_apply, map_smul]) hA
  exact ⟨β, hβ, hβz, hc1, hc2, hs, fun f hf => hl.change t f fun y hy =>
    (congrFun hf y).trans (ht y hy)⟩

end KnotContact

end
