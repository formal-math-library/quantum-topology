/-
Smooth curves between two nearly symmetric paths.
-/
import Canon.Lemmas.FloerAnalysis.TRI.FamilyInterpolation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Between two paths

Two nearly symmetric paths for the same open set and metric are the ends of a smooth curve of such
paths: their deviations from `i` are joined by a segment.  Where both are products with `i` in one
complex linear frame, so are the paths of the curve.

## Main definitions

* `FurtherProofs.FloerNaturality.blendPath`: the curve.

## Main results

* `FurtherProofs.FloerNaturality.isNearlySymmetricPathFor_blendPath`,
  `FurtherProofs.FloerNaturality.contMDiffOn_blendPath`: it is a smooth curve of such paths.
* `FurtherProofs.FloerNaturality.blendPath_pair`: products.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Scaling

noncomputable section

namespace FurtherProofs.FloerNaturality

section Algebra

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℝ F]

/-- Endomorphisms that are products with a bijective one of `ℂ` in a frame are invertible when their
factor is, and so are their inverses. -/
theorem inverse_pair {T : E × ℂ →L[ℝ] F} (hT : Function.Bijective T) {G : F →L[ℝ] F}
    {H : E →L[ℝ] E} {z : ℂ} (hz : z ≠ 0) (hH : IsUnit H)
    (hG : ∀ a τ, G (T (a, τ)) = T (H a, z * τ)) :
    IsUnit G ∧ ∀ a τ, Ring.inverse G (T (a, z * τ)) = T (Ring.inverse H a, τ) := by
  have hH' := ContinuousLinearMap.isUnit_iff_bijective.1 hH
  have hG' : IsUnit G := isUnit_of_injective fun a b hab => by
    obtain ⟨a, rfl⟩ := hT.2 a
    obtain ⟨b, rfl⟩ := hT.2 b
    have h := hT.1 ((hG a.1 a.2).symm.trans (hab.trans (hG b.1 b.2)))
    exact congrArg T (Prod.ext (hH'.1 (congrArg Prod.fst h))
      (mul_left_cancel₀ hz (congrArg Prod.snd h)))
  refine ⟨hG', fun a τ => ?_⟩
  calc Ring.inverse G (T (a, z * τ)) = Ring.inverse G (G (T (Ring.inverse H a, τ))) := by
        rw [hG, show H (Ring.inverse H a) = a from
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ hH) a]
    _ = _ := DFunLike.congr_fun (Ring.inverse_mul_cancel _ hG') _

variable {T : E × ℂ →L[ℝ] F} (hT : Function.Bijective T)
  (hTI : ∀ a τ, T (Complex.I • a, Complex.I * τ) = Complex.I • T (a, τ))
include hT hTI

/-- The deviation from `i` of a product with `i` in a complex linear frame. -/
theorem deviation_pair {B : F →L[ℝ] F} {K : E →L[ℝ] E} (hK : IsUnit (K + mulI E))
    (hB : ∀ a τ, B (T (a, τ)) = T (K a, Complex.I * τ)) (a : E) (τ : ℂ) :
    deviation B (T (a, τ)) = T (deviation K a, 0) := by
  have h1 : ∀ a τ, (B + mulI F) (T (a, τ)) = T ((K + mulI E) a, 2 * Complex.I * τ) := fun a τ => by
    show B (T (a, τ)) + Complex.I • T (a, τ) = T (K a + Complex.I • a, _)
    rw [hB, ← hTI, ← map_add, Prod.mk_add_mk]
    ring_nf
  have h2 := (inverse_pair hT (mul_ne_zero two_ne_zero Complex.I_ne_zero) hK h1).2
    (Complex.I • a - K a) 0
  show Ring.inverse (B + mulI F) (Complex.I • T (a, τ) - B (T (a, τ))) = _
  rw [← hTI, hB, ← map_sub, Prod.mk_sub_mk, sub_self]
  rwa [mul_zero] at h2

/-- The structure with a given deviation is a product with `i` in a complex linear frame when the
deviation is one with zero. -/
theorem ofDeviation_pair {μ : F →L[ℝ] F} {ν : E →L[ℝ] E} (hν : IsUnit (1 + ν))
    (hμ : ∀ a τ, μ (T (a, τ)) = T (ν a, 0)) (a : E) (τ : ℂ) :
    ofDeviation μ (T (a, τ)) = T (ofDeviation ν a, Complex.I * τ) := by
  have h1 : ∀ a τ, (1 + μ) (T (a, τ)) = T ((1 + ν) a, 1 * τ) := fun a τ => by
    show T (a, τ) + μ (T (a, τ)) = T (a + ν a, _)
    rw [hμ, ← map_add, Prod.mk_add_mk, add_zero, one_mul]
  have h2 := (inverse_pair hT one_ne_zero hν h1).2 a τ
  rw [one_mul] at h2
  show (1 + μ) (Complex.I • Ring.inverse (1 + μ) (T (a, τ))) = _
  rw [h2, ← hTI, h1, one_mul]
  rfl

end Algebra

section Path

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (J₀ J₁ : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- The weights of the curve. -/
def blendWeight : Fin 2 → ℝ × ℝ → ℝ :=
  ![fun a => 1 - Real.smoothTransition a.1, fun a => Real.smoothTransition a.1]

/-- The two paths as families. -/
def blendFamily : Fin 2 → ℝ × ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x :=
  ![fun a => J₀ a.2, fun a => J₁ a.2]

/-- The curve from the path `J₀` at the times `t ≤ 0` to `J₁` at the times `t ≥ 1`. -/
def blendPath (t : ℝ) : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x := fun s =>
  open Classical in
  if s ∈ Icc (0 : ℝ) 1 then
    interpolatedFamily blendWeight (blendFamily J₀ J₁) (t, s)
  else if t ≤ 0 then J₀ s else J₁ s

variable {J₀ J₁}

/-- The weights are smooth, non-negative and have sum one. -/
theorem blendWeight_properties (k : Fin 2) : ContDiff ℝ ∞ (blendWeight k) ∧
    (∀ a, 0 ≤ blendWeight k a) ∧ ∀ a, ∑ k, blendWeight k a = 1 := by
  refine ⟨?_, ?_, fun a => by simp [blendWeight]⟩
  · fin_cases k
    · exact contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)
    · exact Real.smoothTransition.contDiff.comp contDiff_fst
  · fin_cases k
    · exact fun a => sub_nonneg.2 (Real.smoothTransition.le_one _)
    · exact fun a => Real.smoothTransition.nonneg _

variable {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  (h₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀)
  (h₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₁)
include h₀ h₁

/-- They are smooth families of nearly symmetric structures. -/
theorem blendFamily_properties (k : Fin 2) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
        (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
          (⟨a.2.1, blendFamily J₀ J₁ k a.1 a.2.1 a.2.2⟩ :
            TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
        ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) ∧
      ∀ a ∈ univ ×ˢ Icc (0 : ℝ) 1,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => blendFamily J₀ J₁ k a := by
  fin_cases k
  exacts [⟨contMDiffOn_path_comp h₀.1 contDiff_snd.contDiffOn fun a ha => ha.2,
      fun a ha => isNearlySymmetricPathFor_const h₀ ha.2⟩,
    ⟨contMDiffOn_path_comp h₁.1 contDiff_snd.contDiffOn fun a ha => ha.2,
      fun a ha => isNearlySymmetricPathFor_const h₁ ha.2⟩]

variable (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
  (hg : ∀ (p : S) (v w : ℂ), g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
include hV hg

/-- **The curve is smooth.** -/
theorem contMDiffOn_blendPath :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) =>
        (⟨a.2.1, blendPath J₀ J₁ a.1.1 a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) :=
  (contMDiffOn_interpolatedFamily hV hg (fun k => (blendFamily_properties h₀ h₁ k).1)
    (fun k => (blendFamily_properties h₀ h₁ k).2) (fun k => (blendWeight_properties k).1.contDiffOn)
    (fun k a _ => (blendWeight_properties k).2.1 a)
    fun a _ => ((blendWeight_properties 0).2.2 a).le).congr fun a ha => by
      rw [blendPath, if_pos ha.1.2]

/-- **Its members are nearly symmetric.** -/
theorem isNearlySymmetricPathFor_blendPath (t : ℝ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (blendPath J₀ J₁ t) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h : ∀ s ∈ Icc (0 : ℝ) 1, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g
      fun _ => blendPath J₀ J₁ t s := fun s hs => by
    rw [blendPath, if_pos hs]
    exact isNearlySymmetricPathFor_interpolatedFamily hV hg
      (fun k => (blendFamily_properties h₀ h₁ k).1) (fun k => (blendFamily_properties h₀ h₁ k).2)
      (fun k => (blendWeight_properties k).1.contDiffOn)
      (fun k a _ => (blendWeight_properties k).2.1 a)
      (fun a _ => ((blendWeight_properties 0).2.2 a).le) ⟨mem_univ _, hs⟩
  have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin d → ℂ).tangent) ∞
      fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) => ((t, a.1), a.2) :=
    (contMDiff_const.prodMk_space contMDiff_fst).prodMk contMDiff_snd
  exact ⟨⟨fun s hs => (h s hs).1.1 0 h0, (contMDiffOn_blendPath h₀ h₁ hV hg).comp hm.contMDiffOn
      fun a ha => ⟨⟨mem_univ _, ha.1⟩, mem_univ _⟩⟩,
    fun s hs => (h s hs).2.1 0 h0, fun s hs => (h s hs).2.2 0 h0⟩

/-- **Its ends.** -/
theorem blendPath_eq {t : ℝ} : (t ≤ 0 → blendPath J₀ J₁ t = J₀) ∧
    (1 ≤ t → blendPath J₀ J₁ t = J₁) := by
  refine ⟨fun ht => funext fun s => ?_, fun ht => funext fun s => ?_⟩ <;> rw [blendPath]
  · split_ifs with hs
    · refine interpolatedFamily_eq hV hg (k := 0)
        ((blendFamily_properties h₀ h₁ 0).2 (t, s) ⟨mem_univ _, hs⟩) ?_ fun j hj => ?_
      · exact (congrArg (1 - ·) (Real.smoothTransition.zero_of_nonpos ht)).trans (sub_zero 1)
      · rw [Fin.eq_one_of_ne_zero j hj]
        exact Real.smoothTransition.zero_of_nonpos ht
    · rfl
  · split_ifs with hs ht0
    · refine interpolatedFamily_eq hV hg (k := 1)
        ((blendFamily_properties h₀ h₁ 1).2 (t, s) ⟨mem_univ _, hs⟩) ?_ fun j hj => ?_
      · exact Real.smoothTransition.one_of_one_le ht
      · obtain rfl : j = 0 := by omega
        exact (congrArg (1 - ·) (Real.smoothTransition.one_of_one_le ht)).trans (sub_self 1)
    · linarith
    · rfl

/-- **Products.**  Where both paths are products with `i` in one complex linear frame, so are those
of the curve. -/
theorem blendPath_pair {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d' : ℕ}
    {K₀ K₁ : ℝ → ∀ y : SymmetricProductSpace S' d',
      TangentSpace 𝓘(ℝ, Fin d' → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d' → ℂ) y} {t s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d} {y : SymmetricProductSpace S' d'}
    {T : (Fin d → ℂ) × ℂ →L[ℝ] (Fin d' → ℂ)} (hT : Function.Bijective T)
    (hTI : ∀ a τ, T (Complex.I • a, Complex.I * τ) = Complex.I • T (a, τ))
    (hK₀ : ∀ a τ, K₀ s y (T (a, τ)) = T (J₀ s x a, Complex.I * τ))
    (hK₁ : ∀ a τ, K₁ s y (T (a, τ)) = T (J₁ s x a, Complex.I * τ)) (a : Fin d → ℂ) (τ : ℂ) :
    blendPath K₀ K₁ t s y (T (a, τ)) = T (blendPath J₀ J₁ t s x a, Complex.I * τ) := by
  have hF := fun k => (blendFamily_properties h₀ h₁ k).2 (t, s) ⟨mem_univ _, hs⟩
  have hu := fun k => (isUnit_add_mulI_of_nearlySymmetric hV hg (hF k) x).2
  have hB : ∀ k a τ, blendFamily K₀ K₁ k (t, s) y (T (a, τ)) =
      T (blendFamily J₀ J₁ k (t, s) x a, Complex.I * τ) := fun k => by
    fin_cases k
    exacts [hK₀, hK₁]
  set ν : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    ∑ k, blendWeight k (t, s) • deviation (modelMap (blendFamily J₀ J₁ k (t, s) x)) with hν
  rw [blendPath, blendPath, if_pos hs, if_pos hs]
  refine ofDeviation_pair (ν := ν) hT hTI (combination_properties hV hg hF
    (fun k => (blendWeight_properties k).2.1 (t, s)) ((blendWeight_properties 0).2.2 (t, s)).le x).1
    (fun a τ => ?_) a τ
  have h2 := fun k => deviation_pair hT hTI (hu k) (hB k) a τ
  show _ = T.comp (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ) (ν a)
  rw [hν, sum_apply, sum_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => (congrArg (blendWeight k (t, s) • ·) (h2 k)).trans
    (map_smul (T.comp (ContinuousLinearMap.inl ℝ (Fin d → ℂ) ℂ)) _ _).symm

/-- Where the paths agree, the curve is constant. -/
theorem blendPath_apply_of_eq {t s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : SymmetricProductSpace S d}
    (h : J₀ s x = J₁ s x) : blendPath J₀ J₁ t s x = J₀ s x := by
  obtain ⟨hsq, hu⟩ := isUnit_add_mulI_of_nearlySymmetric hV hg
    ((blendFamily_properties h₀ h₁ 0).2 (t, s) ⟨mem_univ _, hs⟩) x
  have hB : ∀ k, modelMap (blendFamily J₀ J₁ k (t, s) x) = modelMap (J₀ s x) := fun k => by
    fin_cases k
    exacts [rfl, congrArg modelMap h.symm]
  rw [blendPath, if_pos hs]
  show ofDeviation (∑ k, blendWeight k (t, s) • deviation (modelMap (blendFamily J₀ J₁ k (t, s) x)))
    = _
  simp_rw [hB]
  rw [← Finset.sum_smul, (blendWeight_properties 0).2.2, one_smul]
  exact ofDeviation_deviation hsq hu

end Path

end FurtherProofs.FloerNaturality

end
