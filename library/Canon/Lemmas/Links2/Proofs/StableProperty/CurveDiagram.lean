import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BoxFamily
import Canon.Published2.StableProperty
import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Stable properties of the curves of a diagram

A property of the curves of a diagram is open in families, in the sense of
`Canon.MarkedSurface.CurveDiagram.IsOpenInFamilies`, if in every smooth family of curves with fixed
ends it holds at an open set of times.  The official stable properties are about maps of one
manifold.  An annulus contains a loop, its core, and an arc, a segment across it.  So the loops and
the arcs of a diagram are restrictions of maps of the annulus, and the properties that are open in
families become the stable ones relative to the boundary of the annulus.

## Main results

* `Published2.Links.StableProperty.isOpenInFamilies_iff`
-/

open Set Filter Topology Canon.MarkedSurface Canon.MarkedSurface.CurveDiagram
open scoped Manifold ContDiff Real

noncomputable section

namespace Published2.Links.StableProperty

/-- The curve that a map of the annulus draws: a loop is the image of the core of the annulus, and
an arc is the image of a segment across the annulus. -/
def annulusCurve {X : Type*} (isArc : Bool) (f : Circle × unitInterval → X) (t : ℝ) : X :=
  bif isArc then f (1, projIcc 0 1 zero_le_one t)
  else f (Circle.exp (2 * π * t), ⟨1 / 2, by norm_num, by norm_num⟩)

variable {S : Canon.MarkedSurface} {B : CurveDiagram S}

/-- The curves drawn by a smooth family of maps of the annulus, which is constant on the boundary
and begins with the ends of the diagram, form a family of curves with fixed ends. -/
private theorem isShapedFamily_annulusCurve
    {G : ℝ → Fin B.numCurves → Circle × unitInterval → S.carrier}
    (hG : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡∂ 2) ∞
      fun p : ℝ × (Circle × unitInterval) => G p.1 i p.2)
    (hA : ∀ s i, EqOn (G s i) (G 0 i) (univ ×ˢ {0, 1}))
    (h0 : ∀ e ∈ B.ends, annulusCurve (B.isArc e.1) (G 0 e.1) (endParam e.2) =
      B.curve e.1 (endParam e.2)) :
    B.IsShapedFamily fun s i => annulusCurve (B.isArc i) (G s i) := by
  refine ⟨fun i => ?_, fun s i hi t => ?_, fun s e he => (?_ : _ = _).trans (h0 e he)⟩
  · cases hi : B.isArc i
    · have h1 : ContDiff ℝ ∞ fun t : ℝ => 2 * π * t := contDiff_const.mul contDiff_id
      exact ((hG i).comp (contMDiff_fst.prodMk (((contMDiff_circleExp.comp h1.contMDiff).comp
        contMDiff_snd).prodMk contMDiff_const))).contMDiffOn
    · exact (hG i).comp_contMDiffOn (contMDiffOn_fst.prodMk (contMDiffOn_const.prodMk
        (contMDiffOn_projIcc.comp contMDiffOn_snd fun p hp => hp.2)))
  · simp only [hi, annulusCurve, cond_false, mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi]
  · obtain ⟨i, b⟩ := e
    have hi : B.isArc i = true := by simpa [CurveDiagram.ends] using he
    simp only [hi, annulusCurve, cond_true]
    refine hA s i ⟨mem_univ _, ?_⟩
    cases b
    · simp [endParam]
    · simp [endParam]

/-- A smooth family of curves with fixed ends is drawn, after a shift of time, by a smooth family of
maps of the annulus that is constant on the boundary. -/
private theorem exists_annulusCurve_eq {F : ℝ → Fin B.numCurves → ℝ → S.carrier}
    (hF : B.IsShapedFamily F) (s₀ : ℝ) :
    ∃ G : ℝ → Fin B.numCurves → Circle × unitInterval → S.carrier,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) (𝓡∂ 2) ∞
        fun p : ℝ × (Circle × unitInterval) => G p.1 i p.2) ∧
      (∀ s i, EqOn (G s i) (G 0 i) (univ ×ˢ {0, 1})) ∧
      ∀ s i, EqOn (annulusCurve (B.isArc i) (G s i)) (F (s₀ + s) i) (paramDomain (B.isArc i)) := by
  let G : ℝ → Fin B.numCurves → Circle × unitInterval → S.carrier := fun s i p =>
    bif B.isArc i then F (s₀ + s) i p.2
    else F (s₀ + 4 * (p.2 * (1 - p.2)) * s) i (Complex.arg p.1 / (2 * π))
  have hper : ∀ i, B.isArc i = false → ∀ s (z : Circle) u, Circle.exp u = z →
      F s i (Complex.arg z / (2 * π)) = F s i (u / (2 * π)) := fun i hi s z u hu =>
    Manifold.eq_of_circleExp_eq (γ := fun u => F s i (u / (2 * π))) (fun u => by
      simp only [add_div, div_self Real.two_pi_pos.ne', hF.periodic s i hi _])
      ((Circle.exp_arg z).trans hu.symm)
  have hc : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡∂ 1))) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × (Circle × unitInterval) => (p.2.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  refine ⟨G, fun i => ?_, fun s i p hp => ?_, fun s i t ht => ?_⟩
  · have h := hF.contMDiffOn i
    cases hi : B.isArc i
    · intro p
      rw [hi, paramDomain, cond_false, univ_prod_univ, contMDiffOn_univ] at h
      have e : (fun p : ℝ × (Circle × unitInterval) => G p.1 i p.2) = fun q =>
          F (s₀ + 4 * (q.2.2 * (1 - q.2.2)) * q.1) i
            (Manifold.circleSection p.2.1 q.2.1 / (2 * π)) :=
        funext fun q => by
          simp only [G, hi, cond_false]
          exact hper i hi _ _ _ (Manifold.circleExp_circleSection _ _)
      have h1 : ContDiff ℝ ∞ fun a : ℝ × ℝ => s₀ + 4 * (a.1 * (1 - a.1)) * a.2 := by fun_prop
      have h2 : ContDiff ℝ ∞ fun a : ℝ => a / (2 * π) := by fun_prop
      rw [e]
      exact h.contMDiffAt.comp p
        ((h1.contMDiff.comp (hc.prodMk_space contMDiff_fst)).contMDiffAt.prodMk
          (h2.contMDiff.contMDiffAt.comp p ((Manifold.contMDiffAt_circleSection p.2.1).comp p
            (contMDiff_fst.comp contMDiff_snd).contMDiffAt)))
    · have h1 : ContDiff ℝ ∞ fun a : ℝ => s₀ + a := by fun_prop
      simp only [G, hi, cond_true]
      exact h.comp_contMDiff ((h1.contMDiff.comp contMDiff_fst).prodMk hc)
        fun p => ⟨mem_univ _, by rw [hi]; exact p.2.2.2⟩
  · have hp2 : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
      rcases hp.2 with h | h
      · exact .inl (congrArg Subtype.val h)
      · exact .inr (congrArg Subtype.val h)
    cases hi : B.isArc i
    · simp only [G, hi, cond_false]
      rcases hp2 with h | h <;> simp [h]
    · simp only [G, hi, cond_true]
      have he : ∀ b, (i, b) ∈ B.ends := fun b => by simp [CurveDiagram.ends, hi]
      rcases hp2 with h | h
      · rw [h]
        exact (hF.end_eq _ _ (he false)).trans (hF.end_eq _ _ (he false)).symm
      · rw [h]
        exact (hF.end_eq _ _ (he true)).trans (hF.end_eq _ _ (he true)).symm
  · cases hi : B.isArc i
    · simp only [annulusCurve, G, hi, cond_false]
      rw [hper i hi _ _ (2 * π * t) rfl, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
      norm_num
    · simp only [annulusCurve, G, hi, cond_true]
      rw [hi] at ht
      rw [projIcc_of_mem _ ht]

/-- **Properties that are open in families.**  Let `P` be a property of the curves of the diagram
`B`.  In every smooth family of curves with fixed ends it holds at an open set of times exactly when
* `P` depends only on the values of the curves at their parameters, which for an arc are the numbers
  between `0` and `1`;
* for tuples of maps of the annulus, one for each curve, to draw curves with the ends of `B` and
  with the property `P` is a stable property relative to the boundary of the annulus. -/
theorem isOpenInFamilies_iff {P : (Fin B.numCurves → ℝ → S.carrier) → Prop} :
    B.IsOpenInFamilies P ↔
      (∀ c c', B.IsShapedCurves c →
        (∀ e ∈ B.ends, c e.1 (endParam e.2) = B.curve e.1 (endParam e.2)) →
        (∀ i, EqOn (c i) (c' i) (paramDomain (B.isArc i))) → P c → P c') ∧
      Published2.StableProperty.IsStable ℝ ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) (univ ×ˢ {0, 1})
        fun f : Fin B.numCurves → Circle × unitInterval → S.carrier =>
          (∀ e ∈ B.ends, annulusCurve (B.isArc e.1) (f e.1) (endParam e.2) =
            B.curve e.1 (endParam e.2)) ∧ P fun i => annulusCurve (B.isArc i) (f i) := by
  have hend : ∀ e ∈ B.ends, endParam e.2 ∈ paramDomain (B.isArc e.1) := fun e he => by
    obtain ⟨i, b⟩ := e
    have hi : B.isArc i = true := by simpa [CurveDiagram.ends] using he
    cases b <;> simp [hi, paramDomain, endParam]
  constructor
  · refine fun h => ⟨fun c c' hc he hcc hP => ?_, fun G hG hA hP => ?_⟩
    · have hF : B.IsShapedFamily fun s => if s = 0 then c else c' := by
        have hd : ∀ s i, EqOn ((if s = (0 : ℝ) then c else c') i) (c i) (paramDomain (B.isArc i)) :=
          fun s i t ht => by
            split_ifs
            · rfl
            · exact (hcc i ht).symm
        refine ⟨fun i => ?_, fun s i hi t => ?_, fun s e hes => ?_⟩
        · exact ((hc.contMDiffOn i).comp contMDiffOn_snd fun p hp => hp.2).congr
            fun p hp => hd p.1 i hp.2
        · have hm : ∀ t, t ∈ paramDomain (B.isArc i) := fun t => by rw [hi]; exact mem_univ t
          rw [hd s i (hm _), hd s i (hm _), hc.periodic i hi]
        · rw [hd s e.1 (hend e hes), he e hes]
      have h1 := h _ hF 0 (by simpa using hP)
      obtain ⟨s, hs, hs0⟩ := ((eventually_nhdsWithin_of_eventually_nhds (s := {0}ᶜ) h1).and
        self_mem_nhdsWithin).exists
      rwa [if_neg (by simpa using hs0)] at hs
    · have hF := isShapedFamily_annulusCurve hG hA hP.1
      exact (h _ hF 0 hP.2).mono fun s hs => ⟨fun e he => hF.end_eq s e he, hs⟩
  · rintro ⟨hd, hS⟩ F hF s₀ hP
    obtain ⟨G, hG, hA, hGF⟩ := exists_annulusCurve_eq hF s₀
    have h0 : ∀ e ∈ B.ends, annulusCurve (B.isArc e.1) (G 0 e.1) (endParam e.2) =
        B.curve e.1 (endParam e.2) := fun e he => (hGF 0 e.1 (hend e he)).trans (hF.end_eq _ e he)
    have hG' := isShapedFamily_annulusCurve hG hA h0
    have hP0 : P fun i => annulusCurve (B.isArc i) (G 0 i) :=
      hd _ _ (hF.isShapedCurves s₀) (hF.end_eq s₀)
        (fun i t ht => by rw [hGF 0 i ht, add_zero]) hP
    have h1 := (hS G hG hA ⟨h0, hP0⟩).mono fun s hs =>
      hd _ (F (s₀ + s)) (hG'.isShapedCurves s) (hG'.end_eq s) (fun i => hGF s i) hs.2
    rwa [← map_add_left_nhds_zero, eventually_map]

end Published2.Links.StableProperty

end
