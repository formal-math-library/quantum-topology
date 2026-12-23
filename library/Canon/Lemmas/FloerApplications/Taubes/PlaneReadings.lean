/-
The end of the hyperboloid plane read in its coordinate.
-/
import Canon.Lemmas.EmbeddedContact.End
import Canon.Lemmas.FloerApplications.Taubes.HyperbolicOrientation
import Canon.Lemmas.FloerApplications.Taubes.PlaneBorders
import Canon.Lemmas.FloerApplications.Taubes.PlaneReading
import Canon.Lemmas.FloerApplications.Taubes.PlaneSwitch

/-!
# The end of the plane in its coordinate

At the circle the framing of the data reads a section at one point of the end.  In the frame of the
plane this is a negative multiple of the real part, and the switch of the end is a multiple of one
switch on the coordinate plane.

## Main results

* `FarFloer.Taubes.HyperboloidPlane.endBorder_eq`, `endForm_sectionOf`: the border of the end.
* `FarFloer.Taubes.HyperboloidPlane.switchFunction_point`: the switch.
* `FarFloer.Taubes.HyperboloidPlane.relSign_origin_end`: the end against the origin.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter EmbeddedContact EmbeddedContact.Hyperboloid
open Manifold3.RadialForm (Space3)
open SingularInstanton (Border relSign)

noncomputable section

namespace FarFloer.Taubes.HyperboloidPlane

open PlaneChart

variable {ι : Type} {u : ι → Parametrisation Space3} (lab : EndLabels u)
  (e : Σ k, (u k).Domain) (T : ℝ)

/-- The real part that the framing of the circle reads at the end. -/
def endForm (η : SectionAlong u) (_ : Fin 1) : ℝ :=
  (lab.readSection Hyperbolic.orientationData e T η 0 0).re

theorem endBorder_eq : lab.endBorder Hyperbolic.orientationData e T =
    (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ : Border (SectionAlong u) (FormAlong u)) :=
  congrArg (fun z => (⟨0, 1, z⟩ : Border (SectionAlong u) (FormAlong u)))
    (Prod.ext (funext fun j => j.elim0) rfl)

/-- The point where the framing reads. -/
def endSite : (u e.1).Domain :=
  (u e.1).endPoint e.2 1 (Real.exp (-(2 * Real.pi) * T), -lab.turn e.1 e.2)

theorem readSection_origin (hσ : lab.sign e.1 e.2 = 1) (η : SectionAlong u) :
    lab.readSection Hyperbolic.orientationData e T η 0 0 =
      frameCoordinate form adaptedStructure Hyperbolic.radialField
        ((u e.1).map (endSite lab e T)).2 (η e.1 (endSite lab e T)).2 := by
  simp [EndLabels.readSection, endSite, hσ, Hyperbolic.orientationData]

/-- The reading is an admitted form. -/
theorem mem_normalForms_endForm (hσ : lab.sign e.1 e.2 = 1)
    (hz : endSite lab e T ∈ (u e.1).interior) (i : Fin 1) :
    (fun η => endForm lab e T η i) ∈ normalForms u := by
  let y := ((u e.1).map (endSite lab e T)).2
  let a : Space := Hyperbolic.radialField y
  let b : Space := adaptedStructure y (Hyperbolic.radialField y)
  let dα : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) form y
  have hupd : ∀ x : Space, Function.update ![b, 0] 1 x = ![b, x] := fun x => by
    funext j
    fin_cases j <;> rfl
  refine ⟨e.1, endSite lab e T, hz, (-(dα ![a, b])⁻¹) •
    (dα.toContinuousMultilinearMap.toContinuousLinearMap ![b, 0] 1).comp
      (ContinuousLinearMap.snd ℝ ℝ Space), funext fun η => ?_⟩
  rw [endForm, readSection_origin lab e T hσ]
  simp only [b, y] at hupd
  simp [frameCoordinate, y, a, b, dα, div_eq_inv_mul, hupd]
  exact Or.inl rfl

variable {lab e T} (P : ∀ k, PlaneChart (u k))

/-- **The reading in the coordinate**. -/
theorem endForm_sectionOf (hσ : lab.sign e.1 e.2 = 1)
    (hz : endSite lab e T ∈ (u e.1).interior) {w : ℂ} (hw : w ≠ 0)
    (hzw : (P e.1).coord (endSite lab e T) = w) (h : ℂ → ℂ) (i : Fin 1) :
    endForm lab e T (sectionOf P h) i = -(normalScale w / Real.sqrt 2) * (h w).re := by
  have hpt : (P e.1).point w = endSite lab e T := by rw [← hzw, (P e.1).point_coord _ hz]
  rw [endForm, readSection_origin lab e T hσ, sectionOf_of_mem P h hz, hzw, ← hpt,
    (P e.1).map_point, frameCoordinate_planeVector hw, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]

variable [Unique ι] {p : (u default).Domain}

open Classical in
/-- The switch of one positive end in the coordinate. -/
theorem switchFunction_point (hp : (u default).punctures = {p})
    (hσ : lab.sign default p = 1) (r : ℝ) (w : ℂ) :
    lab.switchFunction T r default ((P default).point w) =
      r * (P default).endSwitch p T w := by
  have h0 : ((u default).punctures.filter fun q => lab.sign default q = -1) = ∅ := by
    rw [hp, Finset.filter_singleton, if_neg (by rw [hσ]; decide)]
  have h1 : ((u default).punctures.filter fun q => lab.sign default q = 1) = {p} := by
    rw [hp, Finset.filter_singleton, if_pos hσ]
  rw [EndLabels.switchFunction, h0, h1, Finset.sum_empty, Finset.sum_singleton, mul_zero, zero_add,
    PlaneChart.endSwitch]
  split_ifs <;> simp

theorem IsSwitch.const_mul {β : ℂ → ℝ} {R r : ℝ} (hβ : IsSwitch β R) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    IsSwitch (fun w => r * β w) R :=
  ⟨contDiff_const.mul hβ.contDiff, fun w => ⟨mul_nonneg h0 (hβ.mem w).1,
    mul_le_one₀ h1 (hβ.mem w).1 (hβ.mem w).2⟩, hβ.nonneg, fun s t hs => by
    show r * _ = (0 : ℝ)
    rw [hβ.eq_zero_of_le s t hs, mul_zero]⟩

variable [∀ k, T2Space (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]

/-- **The end against the origin**: where the kernel has a positive real part at the point of the
reading, the border of the end frames the operator with the sign minus one against the origin. -/
theorem relSign_origin_end {e : Σ k, (u k).Domain} {β : (k : ι) → (u k).Domain → ℝ}
    (hσ : lab.sign e.1 e.2 = 1) (hz : endSite lab e T ∈ (u e.1).interior) {w : ℂ} (hw : w ≠ 0)
    (hzw : (P e.1).coord (endSite lab e T) = w)
    (hG : (originBorder P).IsFraming (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u))
    (huniq : ∀ h, IsPlaneSection h → (h 0).re = 0 →
      (∀ w, switchedEquation (fun w => β default ((P default).point w)) h w = 0) → h = 0)
    {k : ℂ → ℂ} (hk : IsPlaneSection k) (hk0 : (k 0).re = 1)
    (hkeq : ∀ w, switchedEquation (fun w => β default ((P default).point w)) k w = 0)
    (hpos : 0 < (k w).re) :
    Border.IsFraming (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ :
        Border (SectionAlong u) (FormAlong u)) (normalOperator form adaptedStructure u β)
      (normalSections form adaptedStructure u) (normalTargets form adaptedStructure u)
      (normalForms u) ∧
    relSign (normalOperator form adaptedStructure u β) (normalSections form adaptedStructure u)
      (normalTargets form adaptedStructure u) (normalForms u) (originBorder P)
      (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ : Border (SectionAlong u) (FormAlong u)) = -1 := by
  set c := normalScale w / Real.sqrt 2
  have hc : 0 < c := div_pos (normalScale_pos w) (Real.sqrt_pos.2 two_pos)
  have hq := fun h i => endForm_sectionOf P hσ hz hw hzw h i
  have hlin := isLinearMap_normalOperator P β
  have hE : Border.IsFraming (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ :
      Border (SectionAlong u) (FormAlong u)) (normalOperator form adaptedStructure u β)
      (sectionSpace P : Set (SectionAlong u)) (targetSpace P : Set (FormAlong u))
      (normalForms u) := by
    refine isFraming_of_injective hlin hG rfl (fun j => j.elim0)
      (mem_normalForms_endForm lab e T hσ hz) (fun a ha b hb => funext fun i => ?_)
      (fun r a ha => funext fun i => ?_) ?_
    · obtain ⟨h₁, -, rfl⟩ := (mem_sectionSpace P).1 ha
      obtain ⟨h₂, -, rfl⟩ := (mem_sectionSpace P).1 hb
      show endForm lab e T _ i = endForm lab e T _ i + endForm lab e T _ i
      rw [← sectionOf_add, hq, hq, hq, Complex.add_re, mul_add]
    · obtain ⟨h₁, -, rfl⟩ := (mem_sectionSpace P).1 ha
      show endForm lab e T _ i = r * endForm lab e T _ i
      rw [← sectionOf_smul, hq, hq, Complex.re_ofReal_mul]
      ring
    · rintro ⟨a, x⟩ hx he
      obtain ⟨h, hh, rfl⟩ := (mem_sectionSpace P).1 hx
      have h1 := congrArg Prod.fst he
      have h2 := congrFun (congrArg Prod.snd he) (0 : Fin 1)
      simp [Border.extend, Border.Q, Border.ψ, Border.M,
        normalOperator_eq_switched P β hh] at h1 h2
      have heq := congrFun (formOf_injective P (h1.trans (formOf_zero P).symm))
      set r := (h 0).re
      have := huniq _ (hh.combination hk (-r)) (by simp [r, hk0]) fun x => by
        rw [switchedEquation_combination _ (hh.1.differentiable (by simp))
          (hk.1.differentiable (by simp)), heq, hkeq]
        simp
      have e1 : ∀ x, h x = (r : ℂ) * k x := fun x => by
        have := congrFun this x
        simp at this
        linear_combination this
      rw [hq] at h2
      have hr : r = 0 := by
        rw [e1, Complex.re_ofReal_mul] at h2
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (neg_ne_zero.2 hc.ne')
        · exact (mul_eq_zero.1 h).resolve_right hpos.ne'
      refine Prod.ext ?_ (funext fun j => j.elim0)
      show sectionOf P h = 0
      rw [show h = fun _ => 0 from funext fun x => by simp [e1, hr], sectionOf_zero]
  refine ⟨hE, ?_⟩
  have hD : normalOperator form adaptedStructure u β (sectionOf P k) = 0 := by
    rw [normalOperator_eq_switched P β hk, funext hkeq, formOf_zero]
  have hk1 : sectionOf P k ≠ 0 := fun h0 => by
    have := sectionOf_injective P (h0.trans (sectionOf_zero P).symm)
    simp [this] at hk0
  refine (relSign_one_equation (U0 := sectionSpace P) (T0 := targetSpace P) hlin hG hE ⟨rfl, rfl⟩
    ⟨rfl, rfl⟩ (sectionOf_mem P hk) hD hk1 (0 : Fin 1) (0 : Fin 1)).trans ?_
  have hQk : Border.Q (⟨0, 1, Fin.elim0, endForm lab e T, 0⟩ :
      Border (SectionAlong u) (FormAlong u)) (sectionOf P k) (0 : Fin 1) = -c * (k w).re := hq k 0
  rw [originBorder_Q P k, hQk, hk0, mul_one,
    sign_neg (mul_neg_of_pos_of_neg (normalScale_pos 0)
      (mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hpos))]
  rfl

end FarFloer.Taubes.HyperboloidPlane

end
