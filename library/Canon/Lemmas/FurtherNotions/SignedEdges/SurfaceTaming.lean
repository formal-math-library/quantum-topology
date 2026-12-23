/-
Families of complex structures on a surface are tamed.
-/
import Canon.Lemmas.FurtherNotions.SignedEdges.ConstantStrip

/-!
# Families of complex structures on a surface

On a manifold of complex dimension one all taming forms at a point agree up to a positive factor and
every line is isotropic.  A smooth family of almost complex structures over the strip that agrees
with the orientation at one point of the strip does so at all of them.  So a family that begins at a
tamed path is tamed by the standard form, and its constant strips have the sign one.

## Main results

* `FurtherNotions.SignedEdges.taming_pos_iff`: positivity does not depend on the taming form.
* `FurtherNotions.SignedEdges.BeginsAt`: families of complex structures that are constant in time before
  and after a bounded time, and begin at a given path.
* `FurtherNotions.SignedEdges.BeginsAt.pos`: over a tamed path such a family is tamed.
* `FurtherNotions.SignedEdges.BeginsAt.isTamedJoining`: it is a tamed joining of its two ends.
* `FurtherNotions.SignedEdges.BeginsAt.isCommonForm`: one form tames it at each point of the tori.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation HeegaardFloer.PathCoefficients
open FarFloer.ContactIndependence (HasStripSign familyPaths)

noncomputable section

namespace FurtherNotions.SignedEdges

section Plane

variable {β : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ} {v w : Fin 1 → ℂ}

/-- A vector that is not zero spans the plane over the complex numbers. -/
theorem eq_smul_of_ne_zero (hv : v ≠ 0) (w : Fin 1 → ℂ) : w = (w 0 / v 0) • v := by
  have h0 : v 0 ≠ 0 := fun h => hv (funext fun k => by rw [Subsingleton.elim k 0, h, Pi.zero_apply])
  refine funext fun k => ?_
  rw [Subsingleton.elim k 0, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ h0]

/-- The value of a taming form of the plane. -/
theorem taming_apply (hβ : IsTamingForm β) (hv : v ≠ 0) (w : Fin 1 → ℂ) :
    β v w = (w 0 / v 0).im * β v (Complex.I • v) := by
  have hvv : β v v = 0 := by
    have := hβ.skew v v
    linarith
  have e : w = (w 0 / v 0).re • v + (w 0 / v 0).im • (Complex.I • v) := by
    conv_lhs => rw [eq_smul_of_ne_zero hv w]
    refine funext fun k => ?_
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
    conv_lhs => rw [← Complex.re_add_im (w 0 / v 0)]
    ring
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, hvv, smul_zero, zero_add, smul_eq_mul]

/-- Positivity does not depend on the taming form. -/
theorem taming_pos_iff (hβ : IsTamingForm β) (hv : v ≠ 0) :
    0 < β v w ↔ 0 < (w 0 / v 0).im := by
  rw [taming_apply hβ hv w, mul_pos_iff_of_pos_right (hβ.pos v hv)]

/-- A complex structure of the plane turns every vector off its line. -/
theorem im_div_ne_zero {A : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)} (hA : ∀ v, A (A v) = -v) (hv : v ≠ 0) :
    (A v 0 / v 0).im ≠ 0 := by
  intro h
  have e : A v = (A v 0 / v 0).re • v := by
    conv_lhs => rw [eq_smul_of_ne_zero hv (A v)]
    refine funext fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    congr 1
    exact Complex.ext rfl (h.trans (Complex.ofReal_im _).symm)
  set c := (A v 0 / v 0).re
  have h2 : (c * c + 1) • v = 0 := by
    have := hA v
    rw [e, map_smul, e, smul_smul] at this
    rw [add_smul, one_smul, this, neg_add_cancel]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · nlinarith [mul_self_nonneg c]
  · exact hv h3

/-- Every line is isotropic. -/
theorem isotropic_of_image (hβ : IsTamingForm β) {A : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ)}
    (hv : v ∈ A '' realVectors 1) (hw : w ∈ A '' realVectors 1) : β v w = 0 := by
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨q, hq, rfl⟩ := hw
  by_cases h0 : A p = 0
  · rw [h0, map_zero, zero_apply]
  have hp0 : p ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have hc : (q 0 / p 0).im = 0 := by
    simp [Complex.div_im, show (p 0).im = 0 from hp 0, show (q 0).im = 0 from hq 0]
  have e : A q = (q 0 / p 0).re • A p := by
    conv_lhs => rw [eq_smul_of_ne_zero hp0 q, map_smul]
    refine funext fun k => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    congr 1
    exact Complex.ext rfl (hc.trans (Complex.ofReal_im _).symm)
  have hvv : β (A p) (A p) = 0 := by
    have := hβ.skew (A p) (A p)
    linarith
  rw [e, map_smul, hvv, smul_zero]

end Plane

section Family

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {K : StripFamily 𝓘(ℝ, Fin 1 → ℂ) X}

/-- **Positivity spreads over the strip**: a family of almost complex structures that agrees with
the orientation at one point of the strip does so at all of them. -/
theorem im_div_pos (hK : IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) K) (x : X) {v v₀ : Fin 1 → ℂ}
    (hv : v ≠ 0) (hv₀ : v₀ ≠ 0) {s s₀ t t₀ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h : 0 < ((show Fin 1 → ℂ from K s₀ t₀ x v₀) 0 / v₀ 0).im) :
    0 < ((show Fin 1 → ℂ from K s t x v) 0 / v 0).im := by
  let A : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) := fun w => K w.1 w.2 x
  have hA : ContinuousOn A (Icc (0 : ℝ) 1 ×ˢ univ) := by
    have h1 := (contDiffOn_coefficients_family (J := fun w : ℝ × ℝ => K w.1 w.2) hK.2
      x).continuousOn
    have h2 := h1.comp (f := fun w : ℝ × ℝ => (w, extChartAt 𝓘(ℝ, Fin 1 → ℂ) x x))
      (continuous_id.prodMk continuous_const).continuousOn
      fun w hw => ⟨hw, mem_extChartAt_target x⟩
    exact h2.congr fun w _ => (coefficients_self (fun _ => K w.1 w.2) x 0).symm
  set D : Set ((ℝ × ℝ) × (Fin 1 → ℂ)) := (Icc (0 : ℝ) 1 ×ˢ univ) ×ˢ {0}ᶜ
  have hD : IsPreconnected D := by
    refine ((convex_Icc (0 : ℝ) 1).isPreconnected.prod isPreconnected_univ).prod ?_
    refine (isConnected_compl_singleton_of_one_lt_rank ?_ _).isPreconnected
    rw [← Module.finrank_eq_rank, show Module.finrank ℝ (Fin 1 → ℂ) = 2 by
      simp [Module.finrank_pi_fintype]]
    norm_num
  have hne : ∀ {v : Fin 1 → ℂ}, v ≠ 0 → v 0 ≠ 0 := fun hv h =>
    hv (funext fun k => by rw [Subsingleton.elim k 0, h, Pi.zero_apply])
  have hf : ContinuousOn (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => (A a.1 a.2 0 / a.2 0).im) D := by
    refine Complex.continuous_im.comp_continuousOn (ContinuousOn.div ?_ ?_ fun a ha => hne ha.2)
    · exact (continuous_apply 0).comp_continuousOn
        ((hA.comp continuousOn_fst fun a ha => ha.1).clm_apply continuousOn_snd)
    · exact ((continuous_apply 0).comp continuous_snd).continuousOn
  by_contra hc
  obtain ⟨a, ha, ha0⟩ := hD.intermediate_value (a := ((s, t), v)) (b := ((s₀, t₀), v₀))
    ⟨⟨hs, mem_univ _⟩, hv⟩ ⟨⟨hs₀, mem_univ _⟩, hv₀⟩ hf ⟨not_lt.1 hc, h.le⟩
  exact im_div_ne_zero (A := A a.1) (fun v => hK.1 a.1.1 ha.1.1 a.1.2 x v) ha.2 ha0

end Family

section Joining

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ}

/-- The family `K` over the strip is one of almost complex structures that is the path `J` before
the time `-T` and does not change after the time `T`. -/
structure BeginsAt (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (T : ℝ) : Prop where
  /-- The structures are almost complex. -/
  complex : IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K
  /-- The beginning. -/
  early : ∀ t < -T, ∀ s ∈ Icc (0 : ℝ) 1, K s t = J s
  /-- The end. -/
  late : ∀ t > T, ∀ t' > T, ∀ s ∈ Icc (0 : ℝ) 1, K s t = K s t'

/-- **A family on a surface that begins at a tamed path is tamed by every taming form.** -/
theorem BeginsAt.pos (hd : d = 1) (hK : BeginsAt K J T) (hJ : IsTamedPath Tα Tβ J)
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : IsTamingForm β) (x : X) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (t : ℝ) {v : Fin d → ℂ} (hv : v ≠ 0) : 0 < β v (K s t x v) := by
  subst hd
  obtain ⟨γ, hγ, hpos, -⟩ := hJ.2 x
  refine (taming_pos_iff hβ hv).2 (im_div_pos hK.complex x hv hv hs hs (t₀ := -T - 1) ?_)
  rw [hK.early _ (by linarith) s hs]
  exact (taming_pos_iff hγ hv).1 (hpos s hs v hv)

/-- The tangent vectors of the tori of a surface are isotropic. -/
theorem isotropic_surface (hd : d = 1) (F : FramedTori (d := d) Tα Tβ)
    {β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ} (hβ : IsTamingForm β) (x : X) :
    (x ∈ Tα → ∀ v ∈ tangentVectors Tα x, ∀ w ∈ tangentVectors Tα x, β v w = 0) ∧
      (x ∈ Tβ → ∀ v ∈ tangentVectors Tβ x, ∀ w ∈ tangentVectors Tβ x, β v w = 0) := by
  subst hd
  refine ⟨fun hx v hv w hw => ?_, fun hx v hv w hw => ?_⟩
  · exact isotropic_of_image hβ (F.image_α x hx ▸ hv) (F.image_α x hx ▸ hw)
  · exact isotropic_of_image hβ (F.image_β x hx ▸ hv) (F.image_β x hx ▸ hw)

/-- The standard form is common to all the structures of the family at every crossing. -/
theorem BeginsAt.isCommonForm (hd : d = 1) (hK : BeginsAt K J T) (hJ : IsTamedPath Tα Tβ J)
    (F : FramedTori (d := d) Tα Tβ) (x : ↥(Tα ∩ Tβ)) :
    IsCommonForm x (familyPaths K J) (standardForm d) := by
  have hβ := isTamingForm_standardForm d
  have hi := isotropic_surface hd F hβ (x : X)
  refine ⟨hβ, fun t s hs v hv => ?_, hi.1 x.2.1, hi.2 x.2.2⟩
  show 0 < standardForm d v (familyPaths K J t s x v)
  simp only [familyPaths, if_pos hs]
  exact hK.pos hd hJ hβ x hs t hv

/-- **The paths of a family on a surface that begins at a tamed path form a tamed joining.** -/
theorem BeginsAt.isTamedJoining (hd : d = 1) (hK : BeginsAt K J T) (hJ : IsTamedPath Tα Tβ J)
    (F : FramedTori (d := d) Tα Tβ) : IsTamedJoining Tα Tβ (familyPaths K J) (|T| + 1) := by
  have hT := le_abs_self T
  have hT' := neg_abs_le T
  refine ⟨fun t => ⟨⟨fun s hs p v => ?_, ?_⟩, fun x => ⟨standardForm d,
    isTamingForm_standardForm d, fun s hs v hv => ?_, isotropic_surface hd F
      (isTamingForm_standardForm d) x⟩⟩, fun t ht => ?_, fun t ht => ?_, fun z => ?_⟩
  · simp only [familyPaths, if_pos hs]
    exact hK.complex.1 s hs t p v
  · exact (hK.complex.2.comp ((contMDiff_fst.prodMk_space contMDiff_const).prodMk
      contMDiff_snd).contMDiffOn fun a ha => ⟨⟨ha.1, mem_univ t⟩, mem_univ _⟩).congr
      fun a ha => by simp only [familyPaths, if_pos ha.1, Function.comp_apply]
  · show 0 < standardForm d v (familyPaths K J t s x v)
    simp only [familyPaths, if_pos hs]
    exact hK.pos hd hJ (isTamingForm_standardForm d) x hs t hv
  · funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [familyPaths, if_pos hs]
      rw [hK.early t (by linarith) s hs, hK.early _ (by linarith) s hs]
    · simp only [familyPaths, if_neg hs]
  · funext s
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · simp only [familyPaths, if_pos hs]
      exact hK.late _ (by linarith) _ (by linarith) s hs
    · simp only [familyPaths, if_neg hs]
  · refine ((contDiffOn_coefficients_family (J := fun w : ℝ × ℝ => K w.1 w.2) hK.complex.2 z).comp
      (f := fun a : ℝ × (ℝ × (Fin d → ℂ)) => ((a.2.1, a.1), a.2.2))
      (((contDiff_fst.comp contDiff_snd).prodMk contDiff_fst).prodMk
        (contDiff_snd.comp contDiff_snd)).contDiffOn
      fun a ha => ⟨⟨ha.2.1, mem_univ _⟩, ha.2.2⟩).congr fun a ha => ?_
    simp only [coefficients, familyPaths, if_pos ha.2.1]
    rfl

end Joining

end FurtherNotions.SignedEdges

end
