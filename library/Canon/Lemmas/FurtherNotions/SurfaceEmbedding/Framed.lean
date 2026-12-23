/-
The unattached bases of ribbons along an isotopy of embedded ribbon graphs over a surface.
-/
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Bent
import Canon.Lemmas.FurtherNotions.SurfaceEmbedding.Tilt
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Framed curves near an unattached base

Along an isotopy of embedded ribbon graphs the ribbons stay framed and injective near an unattached
base when they are tilted and straightened there, by an amount that does not depend on the time.

## Main statement

* `FurtherNotions.SurfaceEmbedding.exists_framed_near_end`.
-/

open FurtherNotions FurtherNotions.SurfaceDeformation
open Set CategoryTheory MonoidalCategory Function Bundle TopologicalSpace RibbonGraphB
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceEmbedding

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {Γ : RibbonGraphB}
  {x : Γ.Colouring C}

section

variable {γ : Fin Γ.ribbons → ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- The ribbons of an embedded ribbon graph lie over `U`, at heights from `0` to `1`. -/
theorem IsEmbedding.strand_mem_Icc (h : IsEmbedding U A B x γ ν κ) (r : Fin Γ.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (γ r s).1 ∈ U ∧ (γ r s).2 ∈ Icc (0 : ℝ) 1 := by
  by_cases hr : ∀ e, Γ.IsFree (r, e) → s ≠ level e
  · exact ⟨(h.strand_mem r s hs hr).1, Ioo_subset_Icc_self (h.strand_mem r s hs hr).2⟩
  · push Not at hr
    obtain ⟨e, he, rfl⟩ := hr
    obtain ⟨top, a, ha, -, -, h3, -⟩ := h.free_end (r, e) he
    rw [h3]
    refine ⟨?_, level_mem_Icc top⟩
    cases top
    · exact A.mem_surface a ha
    · exact B.mem_surface a ha

/-- A ribbon does not leave the bottom downwards or the top upwards. -/
theorem IsEmbedding.outward_mul_deriv_nonneg (h : IsEmbedding U A B x γ ν κ) (r : Fin Γ.ribbons)
    {e top : Bool} (he : (γ r (level e)).2 = level top) :
    0 ≤ outward e * outward top * deriv (fun s => (γ r s).2) (level e) := by
  have hd : HasFDerivWithinAt (fun s => (γ r s).2) (fderiv ℝ (fun s => (γ r s).2) (level e))
      (Icc 0 1) (level e) :=
    ((h.strand_contMDiff r).2.differentiable (by simp) _).hasFDerivAt.hasFDerivWithinAt
  have hy : level (!e) - level e ∈ posTangentConeAt (Icc (0 : ℝ) 1) (level e) :=
    sub_mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (0 : ℝ) 1).segment_subset (level_mem_Icc e) (level_mem_Icc !e))
  have hf : fderiv ℝ (fun s => (γ r s).2) (level e) (level (!e) - level e) =
      (level (!e) - level e) * deriv (fun s => (γ r s).2) (level e) := by
    rw [← fderiv_apply_one_eq_deriv, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  cases top
  · have h1 : IsMinOn (fun s => (γ r s).2) (Icc 0 1) (level e) := fun s hs =>
      he.trans_le (by simpa [level] using (h.strand_mem_Icc r hs).2.1)
    have h2 := h1.localize.hasFDerivWithinAt_nonneg hd hy
    rw [hf] at h2
    cases e <;> simpa [outward, level] using h2
  · have h1 : IsMaxOn (fun s => (γ r s).2) (Icc 0 1) (level e) := fun s hs =>
      LE.le.trans (by simpa [level] using (h.strand_mem_Icc r hs).2.2) he.ge
    have h2 := h1.localize.hasFDerivWithinAt_nonpos hd hy
    rw [hf] at h2
    cases e <;> simpa [outward, level] using h2

end

variable {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ} {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ}
  {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- **Ribbons tilted near an unattached base.** Near an unattached base of the ribbon `r` its points
over the surface are passed at the pace `l`, and the function `h` is added to its heights. For all
times of an isotopy the new curve is injective and framed there, as long as the pace is not negative
and the additional height makes up for a loss of speed. -/
theorem exists_framed_near_end (hs : IsSmoothFamily univ γ ν κ)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsEmbedding U A B x (fun r s => γ r (t, s)) (fun r s => ν r (t, s))
      fun c q => κ c (t, q)) (r : Fin Γ.ribbons) {e top : Bool} {ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M}
    (hend : ∀ t ∈ Icc (0 : ℝ) 1, γ r (t, level e) = (ξ.proj, level top) ∧
      ν r (t, level e) = ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0)) :
    ∃ a > 0, ∃ ε > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ l h : ℝ → ℝ, Differentiable ℝ l → Differentiable ℝ h →
      (∀ s, |s - level e| < ε → |l s - level e| < ε ∧ 0 ≤ deriv l s ∧
        0 < a * deriv l s + outward e * outward top * deriv h s) →
      InjOn (fun s => ((γ r (t, l s)).1, (γ r (t, l s)).2 + h s)) {s | |s - level e| < ε} ∧
        ∀ s, |s - level e| < ε → LinearIndependent ℝ
          ![spaceDeriv (fun s => ((γ r (t, l s)).1, (γ r (t, l s)).2 + h s)) s 1,
            ν r (t, l s)] := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (γ r p).1 := by
    have h := (hs.strand r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h2 : ContDiff ℝ ∞ fun p => (γ r p).2 := by
    have h := (hs.strand r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p =>
      (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) := by
    have h := (hs.framing r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have h4 : ContDiff ℝ ∞ fun p => (ν r p).2.2 := by
    have h := (hs.framing r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (γ r) := h1.prodMk h2.contMDiff
  set c := chartAt (ℝ × ℝ) ξ.proj with hc
  have hJ : IsOpen ((fun z => (γ r z).1) ⁻¹' c.source) := c.open_source.preimage h1.continuous
  have h0J (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (γ r (t, level e)).1 ∈ c.source := by
    rw [(hend t ht).1]
    exact mem_chart_source _ _
  set V : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => fderiv ℝ (chartCoord ξ.proj (γ r)) z (0, 1) with hV
  set N : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => mapDeriv c (γ r z).1 (ν r z) with hN
  have hV' (t s : ℝ) (hts : (γ r (t, s)).1 ∈ c.source) :
      V (t, s) = mapDeriv c (γ r (t, s)).1 (spaceDeriv (fun s => γ r (t, s)) s 1) := by
    have := spaceDeriv_reclock hf (T := fun _ => t) (s := s) (differentiableAt_const _)
    rw [deriv_const] at this
    rw [this, ← fderiv_chartCoord (hf.mdifferentiableAt (by simp)) hts]
  have hVc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt V (t, level e) :=
    (((contDiffAt_chartCoord hf.contMDiffAt (h0J t ht)).fderiv_right (m := 0)
      (by simp)).continuousAt).clm_apply continuousAt_const
  have hNc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContinuousAt N (t, level e) :=
    (contDiffOn_mapDeriv_chart h3 h4 ξ.proj).continuousOn.continuousAt (hJ.mem_nhds (h0J t ht))
  have hpos (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 ≤ outward e * outward top * (V (t, level e)).2.2 := by
    rw [hV' t _ (h0J t ht)]
    have h5 := (hE t ht).outward_mul_deriv_nonneg r (e := e) (top := top)
      (congrArg Prod.snd (hend t ht).1)
    rwa [← fderiv_apply_one_eq_deriv] at h5
  have hi (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      LinearIndependent ℝ ![V (t, level e), N (t, level e)] := by
    rw [hV' t _ (h0J t ht)]
    exact (linearIndependent_map_iff (mapDeriv_chart_injective (h0J t ht)) _ _).2
      ((hE t ht).framing_independent r _ (level_mem_Icc e))
  obtain ⟨a, ha, ε, hε, H⟩ := exists_cone (σ := outward e * outward top)
    (by cases e <;> cases top <;> simp [outward]) isCompact_Icc hVc hNc
    (fun t ht => congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) (hend t ht).2) hpos hi
  -- near the end the curves lie over the chart
  obtain ⟨ε', hε', hJ'⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
      (x₀ := level e) (P := fun s t => (γ r (t, s)).1 ∈ c.source) fun t ht =>
        (h1.continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt.eventually
          (c.open_source.mem_nhds (h0J t ht)))
  refine ⟨a, ha, min ε ε', lt_min hε hε', fun t ht l h hl hh hlh => ?_⟩
  obtain ⟨⟨f, hf3, hfV⟩, hind⟩ := H t ht
  set g : ℝ → M × ℝ := fun s => ((γ r (t, l s)).1, (γ r (t, l s)).2 + h s) with hg
  have hmem (s : ℝ) (h' : |s - level e| < min ε ε') : (g s).1 ∈ c.source :=
    hJ' (y := l s) ((hlh s h').1.trans_le (min_le_right _ _)) t ht
  have hd (s : ℝ) (h' : |s - level e| < min ε ε') : HasDerivAt (chartCoord ξ.proj g)
      (deriv l s • V (t, l s) + (0, 0, deriv h s)) s := by
    have h5 : HasDerivAt (fun s => (t, l s)) (deriv l s • ((0 : ℝ), (1 : ℝ))) s := by
      simpa using (hasDerivAt_const s t).prodMk (hl s).hasDerivAt
    have h6 := ((contDiffAt_chartCoord hf.contMDiffAt (hmem s h')).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun s => (t, l s)) s h5
    rw [map_smul] at h6
    have h7 : HasDerivAt (fun s => ((0 : ℝ), (0 : ℝ), h s)) (0, 0, deriv h s) s :=
      (hasDerivAt_const s 0).prodMk ((hasDerivAt_const s 0).prodMk (hh s).hasDerivAt)
    refine (h6.add h7).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    simp [chartCoord, hg]
  refine ⟨?_, fun s h' => ?_⟩
  · have hI : {s | |s - level e| < min ε ε'} = Metric.ball (level e) (min ε ε') := by
      ext s
      simp [Real.dist_eq]
    have hmono : StrictMonoOn (fun s => f (chartCoord ξ.proj g s))
        {s | |s - level e| < min ε ε'} := by
      rw [hI]
      refine strictMonoOn_of_deriv_pos (convex_ball _ _)
        (fun s h' => (f.continuous.continuousAt.comp
          (hd s (hI.symm ▸ h' :)).continuousAt).continuousWithinAt) fun s h' => ?_
      replace h' : |s - level e| < min ε ε' := by
        have := interior_subset h'
        rwa [← hI] at this
      have h9 : deriv (fun s => f (chartCoord ξ.proj g s)) s =
          f (deriv l s • V (t, l s) + (0, 0, deriv h s)) :=
        (f.hasFDerivAt.comp_hasDerivAt s (hd s h')).deriv
      rw [h9, map_add, map_smul, hf3, smul_eq_mul]
      obtain ⟨h5, h6, h7⟩ := hlh s h'
      have h8 := hfV (l s) (h5.trans_le (min_le_left _ _))
      nlinarith
    refine fun s h' s' h'' heq => hmono.injOn h' h'' ?_
    simp only [chartCoord, heq]
  · obtain ⟨h5, h6, h7⟩ := hlh s h'
    have h8 := hind (l s) (h5.trans_le (min_le_left _ _)) _ _ h6 h7
    have h9 : DifferentiableAt ℝ (fun s => (t, l s)) s := (differentiableAt_const t).prodMk (hl s)
    have h9 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) g s :=
      (MDifferentiableAt.comp s (h1.mdifferentiableAt (by simp)) h9.mdifferentiableAt).prodMk
        (((h2.differentiable (by simp) _).comp s h9).add (hh s)).mdifferentiableAt
    have h10 := fderiv_chartCoord h9 (hmem s h') 1
    rw [fderiv_apply_one_eq_deriv, (hd s h').deriv] at h10
    rw [h10] at h8
    exact (linearIndependent_map_iff (mapDeriv_chart_injective (hmem s h')) _ _).1 h8

end FurtherNotions.SurfaceEmbedding

end
