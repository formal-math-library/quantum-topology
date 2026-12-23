/-
Sections that solve the linearised equation along a map are smooth up to the edge.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.LinearBounds
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.Retraction
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.EdgeField
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Regularity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Solutions of the linearised equation are smooth

The equation linearised along a bounded map has smooth coefficients off the marked points, and its
boundary condition, the tangent spaces of the cone in the complex frame, is totally real and depends
smoothly on the point.  So weak solutions are smooth up to the edge.

## Main results

* `KnotContact.contDiffOn_linearTerm`: the term of order zero is smooth.
* `KnotContact.IsRetraction.eq_zero_of_mem_boundarySpace`: the boundary spaces are totally real.
* `KnotContact.IsRetraction.exists_smooth_solution`: regularity of weak solutions.
-/

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace KnotContact

open Compactness (Target IsFamily IsLagrangianCone)
open ScaledHalfPlane (IsMarking IsWeight area jet operator scale sections)

section Smooth

variable {N : Phase → Phase} {J : Phase → Phase →L[ℝ] Phase} {u : ℂ → Phase} {X : Finset ℂ}

/-- The inverse complex frames along a smooth map are smooth. -/
theorem contDiffOn_inverse_frame (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0})
    (hu : ContDiffOn ℝ ∞ u (upperHalf \ X)) (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hi : ∀ z ∈ upperHalf \ X, (complexFrame J (u z)).IsInvertible) :
    ContDiffOn ℝ ∞ (fun z => (complexFrame J (u z)).inverse) (upperHalf \ X) := fun z hz =>
  ContDiffAt.comp_contDiffWithinAt (f := fun z => complexFrame J (u z)) z
    (hi z hz).contDiffAt_map_inverse
      ((contDiffAt_complexFrame hJ (h0 z hz)).comp_contDiffWithinAt z (hu z hz))

/-- The term of order zero of the linearised equation is smooth. -/
theorem contDiffOn_linearTerm (hN : ContDiffOn ℝ ∞ N {x | x.2 ≠ 0})
    (hJ : ContDiffOn ℝ ∞ J {x | x.2 ≠ 0}) (hu : ContDiffOn ℝ ∞ u (upperHalf \ X))
    (h0 : ∀ z ∈ upperHalf \ X, (u z).2 ≠ 0)
    (hi : ∀ z ∈ upperHalf \ X, (complexFrame J (u z)).IsInvertible) :
    ContDiffOn ℝ ∞ (linearTerm N J u) (upperHalf \ X) := by
  have hP : ContDiffOn ℝ ∞ (fun z => complexFrame J (u z)) (upperHalf \ X) := fun z hz =>
    (contDiffAt_complexFrame hJ (h0 z hz)).comp_contDiffWithinAt z (hu z hz)
  have hPi := contDiffOn_inverse_frame hJ hu h0 hi
  have hJu : ContDiffOn ℝ ∞ (fun z => J (u z)) (upperHalf \ X) := hJ.comp hu h0
  have hdJ : ContDiffOn ℝ ∞ (fun z => fderiv ℝ J (u z)) (upperHalf \ X) :=
    (hJ.fderiv_of_isOpen isOpen_fibre_ne_zero (by simp)).comp hu h0
  have hdN : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (fderiv ℝ N) (u z)) (upperHalf \ X) :=
    ((hN.fderiv_of_isOpen isOpen_fibre_ne_zero (m := ∞) (by simp)).fderiv_of_isOpen
      isOpen_fibre_ne_zero (by simp)).comp hu h0
  have hd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℂ → F}
      (hf : ContDiffOn ℝ ∞ f (upperHalf \ X)) :
      ContDiffOn ℝ ∞ (fderivWithin ℝ f upperHalf) (upperHalf \ X) := fun z hz =>
    ((ScaledHalfPlane.contDiffWithinAt_of_sdiff hf hz).fderivWithin_right
      ScaledHalfPlane.uniqueDiffOn_upperHalf (by simp) hz.1).mono sdiff_subset
  refine contDiffOn_clm_apply.2 fun h => ContDiffOn.congr (f := fun z =>
    (complexFrame J (u z)).inverse (fderivWithin ℝ (fun w => complexFrame J (u w)) upperHalf z 1 h +
        J (u z) (fderivWithin ℝ (fun w => complexFrame J (u w)) upperHalf z Complex.I h) +
        fderiv ℝ J (u z) (complexFrame J (u z) h) (fderivWithin ℝ u upperHalf z Complex.I)) -
      (complexFrame J (u z)).inverse (fderiv ℝ (fderiv ℝ N) (u z) (complexFrame J (u z) h)
        (fderivWithin ℝ u upperHalf z 1 + J (u z) (fderivWithin ℝ u upperHalf z Complex.I)))) ?_
    fun z hz => ?_
  · have h1 (a : ℂ) := ((hd hP).clm_apply (contDiffOn_const (c := a))).clm_apply
      (contDiffOn_const (c := h))
    have h2 (a : ℂ) := (hd hu).clm_apply (contDiffOn_const (c := a))
    have h3 := hP.clm_apply (contDiffOn_const (c := h))
    exact (hPi.clm_apply (((h1 1).add (hJu.clm_apply (h1 Complex.I))).add
      ((hdJ.clm_apply h3).clm_apply (h2 Complex.I)))).sub
        (hPi.clm_apply ((hdN.clm_apply h3).clm_apply ((h2 1).add (hJu.clm_apply (h2 Complex.I)))))
  · rw [linearTerm_eq hN hJ hz.1
      (ScaledHalfPlane.contDiffWithinAt_of_sdiff hu hz |>.differentiableWithinAt (by simp))
      (h0 z hz) (hi z hz)]
    rfl

end Smooth

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {T : Target}

/-- The boundary spaces on the cone are totally real. -/
theorem IsRetraction.eq_zero_of_mem_boundarySpace (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) {x : Phase} (hx : x ∈ L) {v : Vec}
    (hv : v ∈ boundarySpace N T.acs x) (hv' : Complex.I • v ∈ boundarySpace N T.acs x) :
    v = 0 := by
  have hx0 : x.2 ≠ 0 := hL.subset hx
  obtain ⟨φ, W, h0, -, hφ, hφ', -, hφW⟩ := hL.straight x hx
  obtain ⟨_, -, hP⟩ := exists_complexFrame_bound h𝒯 ‖x.1‖
  have hi := (hP T hT x hx0 le_rfl).1
  have h1 : T.acs x (complexFrame T.acs x v) = complexFrame T.acs x (Complex.I • v) := by
    rw [complexFrame_smul (h𝒯.apply_apply T hT x hx0)]
    simp [turn]
  have h2 := hL.liouvillePairing_eq_zero hφ hφ' hφW h0 hx (hN.fderiv_mem hφ hφW h0 hx hx0 hv)
    (hN.fderiv_mem hφ hφW h0 hx hx0 hv')
  by_contra h3
  refine (h𝒯.liouvillePairing_pos T hT x hx0 (complexFrame T.acs x v) fun h4 => h3 ?_).ne' ?_
  · exact hi.injective (h4.trans (map_zero _).symm)
  · rw [h1]
    exact h2

/-- **Weak solutions of the linearised equation are smooth** up to the edge. -/
theorem IsRetraction.exists_smooth_solution (h𝒯 : IsFamily 𝒯) (hT : T ∈ 𝒯)
    (hL : IsLagrangianCone L) (hN : IsRetraction L N) {X : Finset ℂ} {C C' : ℝ} {w : ℂ → ℝ}
    {u : ℂ → Phase} (hX : IsMarking X) (hw : IsWeight X C w) (hu : IsBoundedMap L X C' u)
    {f : ℂ → Vec} (hf : ContDiffOn ℝ ∞ f (upperHalf \ X))
    {ξ : sections X w fun s => boundarySpace N T.acs (u s)}
    (h : (operator X w (fun s => boundarySpace N T.acs (u s)) (linearTerm N T.acs u) ξ : ℂ → _)
      =ᵐ[area X w] fun z => scale X z • f z) :
    ∃ v : ℂ → Vec, ContDiffOn ℝ ∞ v (upperHalf \ X) ∧
      (∀ s : ℝ, (s : ℂ) ∉ X → v s ∈ boundarySpace N T.acs (u s)) ∧ ξ.1 =ᵐ[area X w] jet X v ∧
      ∀ z ∈ upperHalf \ X,
        fderivWithin ℝ v upperHalf z 1 + Complex.I • fderivWithin ℝ v upperHalf z Complex.I +
          linearTerm N T.acs u z (v z) = f z := by
  have hJ := h𝒯.contDiffOn_acs T hT
  have hi (x : Phase) (hx : x.2 ≠ 0) : (complexFrame T.acs x).IsInvertible := by
    obtain ⟨_, -, hP⟩ := exists_complexFrame_bound h𝒯 ‖x.1‖
    exact (hP T hT x hx le_rfl).1
  have hB := contDiffOn_linearTerm hN.contDiffOn hJ hu.contDiffOn hu.fibre_ne_zero
    fun z hz => hi _ (hu.fibre_ne_zero z hz)
  obtain ⟨M, hM⟩ := hN.exists_norm_linearTerm_le h𝒯 C'
  have hBb := ScaledHalfPlane.isBoundedField_symbol (w := w) hX hB.continuousOn
    (hM T hT X u hX hu).2
  obtain ⟨_, -, hrep⟩ := ScaledHalfPlane.exists_representative 3 X.card C
  obtain ⟨v, hv, hvb, hξv, -⟩ := hrep X w hX le_rfl hw _ ξ
  have hin := fun (z : ℂ) (hz : 0 < z.im) =>
    ScaledHalfPlane.contDiffAt_of_equation hX hw hB hBb hf h hv hξv hz
  have hD := hN.contDiffOn_displacementPart hJ hi
  have hsm : ContDiffOn ℝ ∞ v (upperHalf \ X) := fun z hz => by
    rcases (show 0 ≤ z.im from hz.1).eq_or_lt with h0 | h0
    · obtain ⟨s, rfl⟩ : ∃ s : ℝ, (s : ℂ) = z := ⟨z.re, Complex.ext rfl (by simpa using h0)⟩
      have hsL := hu.boundary s hz.2
      have his := hi _ (hL.subset hsL)
      refine (ScaledHalfPlane.contDiffWithinAt_of_field (P := displacementPart N T.acs (u s))
        (fun a h1 h2 => ?_) hB hf hv hin (Φ := fun z => .id ℝ Vec +
          (displacementPart N T.acs (u s) - displacementPart N T.acs (u z)))
        (contDiffOn_const.add (contDiffOn_const.sub (hD.comp hu.contDiffOn hu.fibre_ne_zero)))
        hz.2 (by simp) ?_).mono sdiff_subset
      · refine hN.eq_zero_of_mem_boundarySpace h𝒯 hT hL hsL ?_ ?_ <;>
          rwa [boundarySpace_eq_ker his]
      · have h1 : ∀ᶠ t : ℝ in 𝓝 s, (t : ℂ) ∉ X :=
          Complex.continuous_ofReal.continuousAt.eventually
            (X.finite_toSet.isClosed.isOpen_compl.mem_nhds hz.2)
        filter_upwards [h1] with t ht
        have h2 := hvb t ht
        rw [boundarySpace_eq_ker (hi _ (hL.subset (hu.boundary t ht)))] at h2
        have h3 : displacementPart N T.acs (u t) (v t) = 0 := h2
        simp [h3, hN.displacementPart_displacementPart hL hsL his]
    · exact (hin z h0).1.contDiffWithinAt
  exact ⟨v, hsm, hvb, ScaledHalfPlane.ae_eq_jet hX hw hξv fun z hz => (hin z hz).1,
    ScaledHalfPlane.equation_of_pos hX hB.continuousOn hf.continuousOn hsm fun z hz => (hin z hz).2⟩

end KnotContact
