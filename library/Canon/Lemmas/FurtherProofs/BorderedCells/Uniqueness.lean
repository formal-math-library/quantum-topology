/-
A cell carries at most one curve.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.Model
import Canon.Lemmas.FurtherProofs.BorderedCells.CellReading
import Canon.Lemmas.FurtherProofs.BorderedCells.CellWeight

/-!
# Uniqueness

Two maps of the disc of a cell to the strip that are holomorphic for the same path of structures and
have the same edge values have the same real part.  So they differ by a translation of the strip,
and the curves with the domain of the cell are, up to translation, at most one.

## Main results

* `FurtherProofs.BorderedCells.IsWeight.eq_of_isCompared`: the real parts.
* `FurtherProofs.BorderedCells.subsingleton_moduliSpace`: at most one curve.
-/

open Set Filter Metric MeasureTheory HeegaardFloer BorderedFloer BorderedFloer.Strips
  FloerTheory.BorderedNice
open scoped Topology Manifold Real

noncomputable section

namespace FurtherProofs.BorderedCells

/-- An open set of the disc contains an arc about the centre over an arc that avoids a given finite
set. -/
theorem exists_arc {N S : Set ℂ} (hN : IsOpen N) {z₀ : ℂ} (hz₀ : z₀ ∈ N) (hNb : N ⊆ ball 0 1)
    (hS : S.Finite) : ∃ r ∈ Ioo (0 : ℝ) 1, ∃ a b : ℝ, -π ≤ a ∧ a < b ∧ b ≤ π ∧
      ∀ t ∈ Icc a b, circleMap 0 1 t ∉ S ∧ circleMap 0 r t ∈ N := by
  obtain ⟨ε, hε, hεN⟩ := Metric.isOpen_iff.1 hN z₀ hz₀
  obtain ⟨z₁, hz₁, him⟩ : ∃ z₁ ∈ N, z₁.im ≠ 0 := by
    rcases eq_or_ne z₀.im 0 with h | h
    · refine ⟨z₀ + (ε / 2 : ℝ) * Complex.I, hεN ?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
        exact half_lt_self hε
      · simp [h, hε.ne']
    · exact ⟨z₀, hz₀, h⟩
  have hz0 : z₁ ≠ 0 := fun h => him (by simp [h])
  have harg : circleMap 0 ‖z₁‖ z₁.arg = z₁ := by
    rw [circleMap_zero, Complex.norm_mul_exp_arg_mul_I]
  have hnb : z₁.arg ∈ Ioo (-π) π := ⟨Complex.neg_pi_lt_arg z₁, lt_of_le_of_ne (Complex.arg_le_pi z₁)
    fun h => him (Complex.arg_eq_pi_iff.1 h).2⟩
  have hopen : IsOpen (Ioo (-π) π ∩ circleMap 0 ‖z₁‖ ⁻¹' N) :=
    isOpen_Ioo.inter (hN.preimage (continuous_circleMap 0 _))
  obtain ⟨δ, hδ, hδN⟩ := Metric.isOpen_iff.1 hopen _ ⟨hnb, by rwa [mem_preimage, harg]⟩
  have hfin : {t ∈ Ioo (-π) π | circleMap 0 1 t ∈ S}.Finite := by
    refine Set.Finite.of_finite_image (hS.subset (image_subset_iff.2 fun t ht => ht.2))
      ((injOn_circleMap_of_abs_sub_le (c := 0) (a := -π) (b := π) one_ne_zero (by
        rw [abs_sub_comm, abs_of_nonneg] <;> linarith [Real.pi_pos])).mono fun t ht => ?_)
    rw [uIoc_of_le (by linarith [Real.pi_pos])]
    exact Ioo_subset_Ioc_self ht.1
  obtain ⟨t₂, ht₂, ht₂S⟩ : (ball z₁.arg δ \ {t ∈ Ioo (-π) π | circleMap 0 1 t ∈ S}).Nonempty := by
    rw [Real.ball_eq_Ioo]
    exact ((Ioo_infinite (by linarith)).sdiff hfin).nonempty
  have ht₂S' : circleMap 0 1 t₂ ∉ S := fun h => ht₂S ⟨(hδN ht₂).1, h⟩
  obtain ⟨η, hη, hηN⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter (hS.isClosed.isOpen_compl.preimage
    (continuous_circleMap 0 1))) t₂ ⟨ht₂, ht₂S'⟩
  have hz1 := mem_ball_zero_iff.1 (hNb hz₁)
  have hsub : Icc t₂ (t₂ + η / 2) ⊆ ball t₂ η := fun t ht => by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨‖z₁‖, ⟨norm_pos_iff.2 hz0, hz1⟩, t₂, t₂ + η / 2, (hδN ht₂).1.1.le, by linarith,
    (hδN (hηN (hsub ⟨by linarith, le_rfl⟩)).1).1.2.le, fun t ht => ⟨(hηN (hsub ht)).2,
      (hδN (hηN (hsub ht)).1).2⟩⟩

/-- **The real parts** of two maps that are holomorphic for the same structures and have the same
limits at the circle off a finite set agree. -/
theorem IsWeight.eq_of_isCompared {κ : ℝ → ℂ → ℂ →L[ℝ] ℂ} {T : ℂ → ℂ →L[ℝ] ℂ} {S : Set ℂ}
    {w p₀ q₀ p₁ q₁ : ℂ → ℝ} {M L : ℝ} (hw : IsWeight κ S w) (hS : S.Finite)
    (he : IntegrableOn (fun z => w z * ‖fderiv ℝ p₀ z‖ ^ 2) (ball 0 1)) (hM : 1 ≤ M) (hL : 0 ≤ L)
    (h : IsCompared (ball 0 1) κ T p₀ q₀ p₁ q₁ M L 0)
    (hlim : ∀ c : ℂ, ‖c‖ = 1 → c ∉ S → Tendsto (fun z => p₁ z - p₀ z) (𝓝[ball 0 1] c) (𝓝 0)) :
    EqOn p₁ p₀ (ball 0 1) := by
  have hB := isOpen_ball (x := (0 : ℂ)) (ε := 1)
  intro z hz
  by_contra hne
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ 0 < σ * (p₁ z - p₀ z) := by
    rcases lt_or_gt_of_ne hne with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  set η := σ * (p₁ z - p₀ z) / 2
  have hη : 0 < η := half_pos hpos
  have hc : ContinuousOn (fun z => σ * (p₁ z - p₀ z)) (ball 0 1) :=
    continuousOn_const.mul (h.contDiffOn₁.1.continuousOn.sub h.contDiffOn₀.1.continuousOn)
  obtain ⟨r, hr, a, b, ha, hab, hb, harc⟩ := exists_arc (hc.isOpen_inter_preimage hB isOpen_Ioi)
    (show z ∈ ball 0 1 ∩ _ ⁻¹' Ioi η from ⟨hz, half_lt_self hpos⟩) inter_subset_left hS
  obtain ⟨K, hK⟩ := hw.exists_le_mul he hM hL ha hab hb hr.1 hr.2 fun t ht => (harc t ht).1
  have hle : ∀ δ > 0, η ≤ K * δ := fun δ hδ =>
    hK T p₁ q₁ 0 δ σ η h hlim le_rfl hδ hδ.le hσ fun t ht => (harc t ht).2.2.le
  have hK0 : 0 < K := by linarith [hle 1 one_pos]
  have h1 := hle (η / (2 * K)) (by positivity)
  have h2 : K * (η / (2 * K)) = η / 2 := by field_simp
  linarith

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {n : H.Surface → ℤ}
  {J : H.StructureFamily} {V : Set H.Surface}

/-- **Two curves over a cell** for the same path of structures differ by a translation. -/
theorem exists_translate_eq {C : Cell H x y ρs n} {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {w₀ w₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (h₀ : w₀ ∈ tautMaps H J x y n ρs) (h₁ : w₁ ∈ tautMaps H J x y n ρs) :
    ∃ τ, w₁ = FloerAnalysis.translate τ w₀ := by
  obtain ⟨X₀, _, _, Pm₀, Pp₀, E₀, u₀, v₀, hc₀, hn₀, hw₀⟩ := h₀
  obtain ⟨X₁, _, _, Pm₁, Pp₁, E₁, u₁, v₁, hc₁, hn₁, hw₁⟩ := h₁
  have := hc₀.source.1
  have := hc₀.source.2
  have := hc₁.source.1
  have := hc₁.source.2
  obtain ⟨f₀, hf₀, hfv₀⟩ := exists_isCellMap C hc₀ hn₀ hJ
  obtain ⟨f₁, hf₁, hfv₁⟩ := exists_isCellMap C hc₁ hn₁ hJ
  obtain ⟨w, hw, hwi⟩ := exists_isWeight_integrableOn hΦ hn₀.1 hJ
  obtain ⟨M, L, hM, hL, hML⟩ := exists_structure_bounds hJ
  have hcomp := hf₀.isCompared hΦ hf₁ hJ hJ (by linarith) hL hML le_rfl zero_le_one
    fun r _ a v => by rw [zero_mul]; exact norm_le_zero_iff.2 (sub_self _)
  have hre : EqOn (fun z => (f₁ (Φ z)).re) (fun z => (f₀ (Φ z)).re) (ball 0 1) :=
    hw.eq_of_isCompared hΦ.finite_cornerSet (hwi X₀ J V Pm₀ Pp₀ E₀ u₀ v₀ f₀ hJ hc₀ hn₀ hf₀ hfv₀)
      (by linarith) hL hcomp fun c hc hcS => hf₀.tendsto_sub hΦ hf₁ hc hcS
  -- the imaginary parts differ by a constant
  have him : ∀ z ∈ ball (0 : ℂ) 1, (f₁ (Φ z)).im - (f₀ (Φ z)).im =
      (f₁ (Φ 0)).im - (f₀ (Φ 0)).im := fun z hz => by
    have hd : ∀ {g : ℂ → ℝ}, ContDiffOn ℝ 2 g (ball 0 1) → ∀ z ∈ ball (0 : ℂ) 1,
        DifferentiableAt ℝ g z := fun hg z hz =>
      (hg.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hz)
    refine (convex_ball (0 : ℂ) 1).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (f := fun z => (f₁ (Φ z)).im - (f₀ (Φ z)).im)
      ((hcomp.contDiffOn₁.2.sub hcomp.contDiffOn₀.2).differentiableOn (by simp)) (fun y hy => ?_)
      hz (mem_ball_self one_pos)
    rw [fderivWithin_of_isOpen isOpen_ball hy, fderiv_fun_sub (hd hcomp.contDiffOn₁.2 y hy)
      (hd hcomp.contDiffOn₀.2 y hy), hf₁.fderiv_im hΦ hy, hf₀.fderiv_im hΦ hy,
      (hre.eventuallyEq_of_mem (isOpen_ball.mem_nhds hy)).fderiv_eq,
      show (f₁ (Φ y)).re = _ from hre hy, sub_self]
  set τ := (f₁ (Φ 0)).im - (f₀ (Φ 0)).im
  refine ⟨-τ, eq_of_isReadBy (isReadBy hΦ hc₁ hn₁ hJ hf₁ hfv₁ hw₁) (fun z hz a => ?_)
    (dense_nodup hc₁ hw₁)⟩
  rw [(isReadBy hΦ hc₀ hn₀ hJ hf₀ hfv₀ hw₀).translate
    (fun z hz => hf₀.re_mem _ (hΦ.bijOn_ball.mapsTo hz)) (-τ) z hz a]
  refine or_congr_right (exists_congr fun ζ => and_congr_right fun hζ => ?_)
  have e : f₀ (Φ ζ) - (-τ : ℝ) * Complex.I = f₁ (Φ ζ) :=
    Complex.ext (by simpa using (hre hζ).symm) (by simp; linarith [him ζ hζ])
  simp only [e]

/-- **A cell carries at most one curve** up to translation. -/
theorem subsingleton_moduliSpace {C : Cell H x y ρs n} {Φ : ℂ → H.Surface} (hΦ : C.IsDiscParam Φ)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) :
    (H.imageModuliSpace J x y n ρs).Subsingleton := by
  rintro _ ⟨Γ₀, hΓ₀, rfl⟩ _ ⟨Γ₁, hΓ₁, rfl⟩
  obtain ⟨w₀, hw₀, rfl⟩ := exists_graph_eq hΓ₀
  obtain ⟨w₁, hw₁, rfl⟩ := exists_graph_eq hΓ₁
  obtain ⟨τ, rfl⟩ := exists_translate_eq hΦ hJ hw₀ hw₁
  rw [translates_graph_translate]

end FurtherProofs.BorderedCells
