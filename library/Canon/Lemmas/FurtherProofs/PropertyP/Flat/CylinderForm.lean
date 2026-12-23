/-
Closed two-forms on a cylinder over a closed three-manifold.
-/
import Canon.Lemmas.Analysis.ParametricInterval
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ExactSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CylinderForm.Basic

/-!
# Closed two-forms on a cylinder

A closed two-form on the cylinder `ℝ × N` over a closed three-manifold which is integrable far out
is exact.  The slices at two times differ by the exterior derivative of the integral of the part
with the time, so the integrals of a slice against harmonic one-forms do not depend on the time, and
they vanish.

## Main results

* `FurtherProofs.PropertyP.extDeriv_cylinderFrame_zero_succ`,
  `FurtherProofs.PropertyP.extDeriv_cylinderFrame_succ_succ`: exterior derivatives on a cylinder.
* `FurtherProofs.PropertyP.IsClosedTwoForm.exists_temporalPrimitive`: the primitive without
  component in the direction of time.
-/

open Set MeasureTheory Manifold
open Manifold.FrameHodge
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {g g' : ℝ × N → ℍ[ℝ]}

variable [T2Space N] [CompactSpace N] {f : Fin 3 → (y : N) → TangentSpace I y}
  (hf : IsLocalFrameOn I E ∞ f univ)

include hf in
/-- The derivatives in the directions of the slices commute with that of the time. -/
theorem hasDerivAt_frameDeriv_slice (hg : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg' : ∀ p : ℝ × N, HasDerivAt (fun s => g (s, p.2)) (g' p) p.1) (i : Fin 3) (t : ℝ) (y : N) :
    HasDerivAt (fun s => frameDeriv f i (fun z => g (s, z)) y)
      (frameDeriv f i (fun z => g' (t, z)) y) t := by
  have hF := isLocalFrameOn_cylinderFrame hf
  have h1 : ∀ k, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (frameDeriv (cylinderFrame f) k g) :=
    fun k => contMDiff_frameDeriv (contMDiffOn_univ.1 (hF.contMDiffOn k)) hg
  have h0 : frameDeriv (cylinderFrame f) 0 g = g' := funext fun p =>
    (frameDeriv_cylinderFrame_zero ((hg p).mdifferentiableAt (by simp))).trans (hg' p).deriv
  have h2 : ∀ s z, frameDeriv (cylinderFrame f) i.succ g (s, z) =
      frameDeriv f i (fun z => g (s, z)) z := fun s z =>
    frameDeriv_cylinderFrame_succ ((hg (s, z)).mdifferentiableAt (by simp)) i
  have h3 := frameDeriv_frameDeriv_sub hF 0 i.succ hg (t, y)
  simp only [structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl), zero_smul,
    Finset.sum_const_zero] at h3
  rw [frameDeriv_cylinderFrame_zero ((h1 _ _).mdifferentiableAt (by simp)), h0,
    frameDeriv_cylinderFrame_succ (((h0 ▸ h1 0 :) _).mdifferentiableAt (by simp)),
    sub_eq_zero] at h3
  simp only [h2] at h3
  rw [← h3]
  have h4 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun s : ℝ => frameDeriv (cylinderFrame f) i.succ g (s, y) :=
    (h1 i.succ).comp (contMDiff_id.prodMk contMDiff_const)
  exact ((h4.contDiff.differentiable (by simp) t).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => (h2 s y).symm)).hasDerivAt

variable {F : Fin 4 → Fin 4 → ℝ × N → ℍ[ℝ]} {a : Fin 4 → ℝ × N → ℍ[ℝ]}

/-- The exterior derivative of a one-form on a cylinder, the part with the time. -/
theorem extDeriv_cylinderFrame_zero_succ (ha : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (i : Fin 3) (t : ℝ) (y : N) : extDeriv (isLocalFrameOn_cylinderFrame hf) a 0 i.succ (t, y) =
      deriv (fun s => a i.succ (s, y)) t - frameDeriv f i (fun z => a 0 (t, z)) y := by
  have h : ∀ i, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (a i) (t, y) := fun i =>
    (ha i _).mdifferentiableAt (by simp)
  simp only [extDeriv, frameDeriv_cylinderFrame_zero (h i.succ),
    frameDeriv_cylinderFrame_succ (h 0),
    structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl), zero_smul, Finset.sum_const_zero,
    sub_zero]

/-- The exterior derivative of a one-form on a cylinder, the part of the slices. -/
theorem extDeriv_cylinderFrame_succ_succ (ha : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i))
    (i j : Fin 3) (t : ℝ) (y : N) :
    extDeriv (isLocalFrameOn_cylinderFrame hf) a i.succ j.succ (t, y) =
      extDeriv hf (fun i z => a i.succ (t, z)) i j y := by
  have h : ∀ i, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (a i) (t, y) := fun i =>
    (ha i _).mdifferentiableAt (by simp)
  simp only [extDeriv, frameDeriv_cylinderFrame_succ (h _), Fin.sum_univ_succ (n := 3),
    structureFunction_cylinderFrame_time hf, structureFunction_cylinderFrame_succ hf, zero_smul,
    zero_add]

namespace IsClosedTwoForm

variable {hf} (hF : IsClosedTwoForm (isLocalFrameOn_cylinderFrame hf) F)
include hF

/-- The slices of a closed two-form are closed. -/
theorem slice (t : ℝ) : IsClosedTwoForm hf fun i j y => F i.succ j.succ (t, y) := by
  refine ⟨fun i j => (hF.contMDiff _ _).comp (contMDiff_const.prodMk contMDiff_id),
    fun i j y => hF.neg _ _ _, fun i j k y => ?_⟩
  have h : ∀ i j, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (F i j) (t, y) := fun i j =>
    (hF.contMDiff i j _).mdifferentiableAt (by simp)
  have h1 := hF.closed i.succ j.succ k.succ (t, y)
  simpa only [frameDeriv_cylinderFrame_succ (h _ _), Fin.sum_univ_succ (n := 3),
    structureFunction_cylinderFrame_time hf, structureFunction_cylinderFrame_succ hf, zero_smul,
    zero_add] using h1

/-- The derivative in time of the slices of a closed two-form. -/
theorem hasDerivAt_slice (i j : Fin 3) (t : ℝ) (y : N) :
    HasDerivAt (fun s => F i.succ j.succ (s, y))
      (extDeriv hf (fun i z => F 0 i.succ (t, z)) i j y) t := by
  have h : ∀ i j, MDifferentiableAt (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) (F i j) (t, y) := fun i j =>
    (hF.contMDiff i j _).mdifferentiableAt (by simp)
  have h0 : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℍ[ℝ]) ∞ fun s : ℝ => F i.succ j.succ (s, y) :=
    (hF.contMDiff _ _).comp (contMDiff_id.prodMk contMDiff_const)
  refine ((h0.contDiff.differentiable (by simp)) t).hasDerivAt.congr_deriv ?_
  have h1 := hF.closed 0 i.succ j.succ (t, y)
  have h2 : ∀ w : N → ℍ[ℝ], frameDeriv f i (fun z => -w z) y = -frameDeriv f i w y := fun w =>
    congrArg (fun L : TangentSpace I y →L[ℝ] ℍ[ℝ] => L (f i y))
      (mfderiv_neg (I := I) (f := w) (x := y))
  simp only [frameDeriv_cylinderFrame_zero (h _ _), frameDeriv_cylinderFrame_succ (h _ _),
    structureFunction_cylinderFrame_eq_zero hf (Or.inl rfl),
    structureFunction_cylinderFrame_eq_zero hf (Or.inr rfl), zero_smul, zero_add, add_zero,
    Fin.sum_univ_succ (n := 3), structureFunction_cylinderFrame_time hf,
    structureFunction_cylinderFrame_succ hf, h2, hF.neg 0 (Fin.succ _), smul_neg,
    Finset.sum_neg_distrib] at h1
  rw [extDeriv, sub_eq_add_neg, ← h1]
  abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N]

/-- **A closed two-form on a cylinder which is integrable far out is exact.**  The primitive has no
component in the direction of time. -/
theorem exists_temporalPrimitive {t₀ : ℝ}
    (hint : ∀ i j, Integrable (F i j) ((volume.restrict (Ioi t₀)).prod (frameVolume f))) :
    ∃ a : Fin 4 → ℝ × N → ℍ[ℝ], (∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) ∧ a 0 = 0 ∧
      extDeriv (isLocalFrameOn_cylinderFrame hf) a = F := by
  have hfin := SeibergWitten.isFiniteMeasure_frameVolume hf
  set b : Fin 3 → ℝ × N → ℍ[ℝ] := fun i p => ∫ s in (0 : ℝ)..p.1, F 0 i.succ (s, p.2)
  have hb : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (b i) := fun i =>
    contMDiff_integral_time (hF.contMDiff 0 i.succ)
  have hbt : ∀ i t, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun z => b i (t, z) := fun i t =>
    (hb i).comp (contMDiff_const.prodMk contMDiff_id)
  have hb' : ∀ i (p : ℝ × N), HasDerivAt (fun s => b i (s, p.2)) (F 0 i.succ p) p.1 := fun i p =>
    (((hF.contMDiff 0 i.succ).continuous.comp
      (Continuous.prodMk_left p.2)).integral_hasStrictDerivAt 0 p.1).hasDerivAt
  -- the slices at two times differ by an exact form
  have h1 : ∀ i j t y, extDeriv hf (fun i z => b i (t, z)) i j y =
      F i.succ j.succ (t, y) - F i.succ j.succ (0, y) := fun i j t y => by
    have hd : ∀ t, HasDerivAt (fun s => extDeriv hf (fun i z => b i (s, z)) i j y -
        F i.succ j.succ (s, y)) 0 t := fun t => by
      have h2 := ((hasDerivAt_frameDeriv_slice hf (hb j) (hb' j) i t y).sub
        (hasDerivAt_frameDeriv_slice hf (hb i) (hb' i) j t y)).sub
        (HasDerivAt.fun_sum fun l (_ : l ∈ Finset.univ) =>
          (hb' l (t, y)).fun_const_smul (structureFunction hf i j l y))
      exact (h2.sub (hF.hasDerivAt_slice i j t y)).congr_deriv (sub_self _)
    have h3 := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
      (fun t => (hd t).deriv) t 0
    have h4 : extDeriv hf (fun i z => b i (0, z)) i j y = 0 := by
      simp [extDeriv, b, frameDeriv_constant]
    rw [h4, zero_sub] at h3
    rw [← sub_eq_zero, ← sub_add, h3, neg_add_cancel]
  -- the integrals against harmonic forms are constant in time, and integrable
  have h2 : ∀ v : ℍ[ℝ], ∀ h ∈ harmonicForms hf,
      ∫ y, ∑ k : Fin 3, ⟪v, F (k + 1).succ (k + 2).succ (0, y)⟫ * h y k ∂frameVolume f = 0 :=
      fun v h hh => by
    have hhs := (contMDiff_and_signature_eq_zero hh).1
    have hhk : ∀ k, Continuous fun y => h y k := fun k => (continuous_apply k).comp hhs.continuous
    have hi : ∀ t, Integrable (fun y => ∑ k : Fin 3,
        ⟪v, F (k + 1).succ (k + 2).succ (t, y)⟫ * h y k) (frameVolume f) := fun t =>
      (continuous_finsetSum _ fun k _ => (continuous_const.inner
        ((hF.contMDiff _ _).continuous.comp (continuous_const.prodMk continuous_id))).mul
          (hhk k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : ∀ t,
        ∫ y, ∑ k : Fin 3, ⟪v, F (k + 1).succ (k + 2).succ (t, y)⟫ * h y k ∂frameVolume f =
          ∫ y, ∑ k : Fin 3, ⟪v, F (k + 1).succ (k + 2).succ (0, y)⟫ * h y k ∂frameVolume f :=
        fun t => by
      have h4 := integral_sum_frameCurl_mul_eq_zero hf (c := fun y i => ⟪v, b i (t, y)⟫)
        (contMDiff_pi_space.2 fun i => (innerSL ℝ v).contMDiff.comp (hbt i t)) hhs
          ((mem_harmonicForms hf).1 hh).2.1
      simp only [← inner_extDeriv hf (fun i => hbt i t), h1, inner_sub_right, sub_mul,
        Finset.sum_sub_distrib] at h4
      exact sub_eq_zero.1 ((integral_sub (hi t) (hi 0)).symm.trans h4)
    have h5 : Integrable (fun p : ℝ × N => ∑ k : Fin 3,
        ⟪v, F (k + 1).succ (k + 2).succ p⟫ * h p.2 k)
        ((volume.restrict (Ioi t₀)).prod (frameVolume f)) := by
      refine integrable_finsetSum _ fun k _ => ?_
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hhk k).continuousOn
      exact ((hint _ _).const_inner v).mul_bdd (c := C)
        ((hhk k).comp continuous_snd).aestronglyMeasurable (ae_of_all _ fun p => hC _ (mem_univ _))
    have h6 := h5.integral_prod_left
    simp only [h3] at h6
    by_contra h7
    have h8 := (integrableOn_const_iff (μ := volume) (s := Ioi t₀) (by simp)).1 h6
    simp [h7] at h8
  obtain ⟨u, hu, h3⟩ := (hF.slice 0).exists_extDeriv_eq h2
  have h4 : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × N => u i p.2 + b i p := fun i =>
    ((hu i).comp contMDiff_snd).add (hb i)
  set a : Fin 4 → ℝ × N → ℍ[ℝ] := Fin.cons 0 fun i p => u i p.2 + b i p with hadef
  have ha : ∀ i, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ (a i) := fun i =>
    Fin.cases contMDiff_const h4 i
  have hda := isClosedTwoForm_extDeriv (isLocalFrameOn_cylinderFrame hf) ha
  have h5 : ∀ i t y, extDeriv (isLocalFrameOn_cylinderFrame hf) a 0 (Fin.succ i) (t, y) =
      F 0 i.succ (t, y) := fun i t y => by
    rw [extDeriv_cylinderFrame_zero_succ hf ha]
    simp only [hadef, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, frameDeriv_constant, sub_zero]
    exact ((hb' i (t, y)).const_add (u i y)).deriv
  refine ⟨a, ha, rfl, ?_⟩
  funext i j ⟨t, y⟩
  refine Fin.cases (Fin.cases ?_ (fun j => h5 j t y) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i
  · rw [hda.apply_self, hF.apply_self]
  · rw [hda.neg, hF.neg, h5]
  · have hadd : ∀ i j, frameDeriv f i (fun z => u j z + b j (t, z)) y =
        frameDeriv f i (u j) y + frameDeriv f i (fun z => b j (t, z)) y := fun i j =>
      frameDeriv_fun_add f i ((hu j y).mdifferentiableAt (by simp))
        ((hbt j t y).mdifferentiableAt (by simp))
    have h6 := h1 i j t y
    rw [← congrFun (congrFun (congrFun h3 i) j) y, eq_sub_iff_add_eq] at h6
    rw [extDeriv_cylinderFrame_succ_succ hf ha, ← h6]
    simp only [extDeriv, hadef, Fin.cons_succ, hadd, smul_add, Finset.sum_add_distrib]
    abel

end IsClosedTwoForm

end FurtherProofs.PropertyP
