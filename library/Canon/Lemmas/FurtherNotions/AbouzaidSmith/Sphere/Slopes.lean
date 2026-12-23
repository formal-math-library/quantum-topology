/-
The slopes of the discs between two spheres in a quadric.
-/
import Canon.Lemmas.FurtherNotions.AbouzaidSmith.Sphere.Discs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Lines
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootMarks

/-!
# Slopes of the discs

The value at the first root of a matrix in the quadric is a singular matrix, with a slope.  At the
centre of the strip the discs over the bigon have every slope that is not zero, each once.

## Main results

* `FurtherNotions.AbouzaidSmith.Sphere.slope_rootValue`,
  `FurtherNotions.AbouzaidSmith.Sphere.form_lineCondition`: the slope and its derivative.
* `FurtherNotions.AbouzaidSmith.Sphere.existsUnique_disc`: the disc with a given slope.
-/

open Set Metric EmbeddedKahler HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open SymplecticKhovanov (Slice fibre symmetricPoints)
open SeidelSmith (slope rootValue IsDiscBetween lineCondition)
open SeidelSmith.PointCondition (centre)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.AbouzaidSmith.Sphere

theorem centred_zero :
    FurtherProofs.SeidelSmith.centred (n := 1) (fun k => (symmetricPoints 1 k : ℂ)) 0 = -1 := by
  simp [FurtherProofs.SeidelSmith.centred, symmetricPoints, Fin.sum_univ_two]

/-- The value at the first root. -/
theorem rootValue_zero (Q : Slice 1) : rootValue (fun k => (symmetricPoints 1 k : ℂ)) Q 0 =
    !![-(1 + (entries Q).2.2), -(entries Q).1; -(entries Q).2.1, (entries Q).2.2 - 1] := by
  have h : ∀ a b : Fin 2, FurtherProofs.SeidelSmith.tail Q a b =
      Polynomial.monomial 0 (Q.1 (0, a, b)) := fun a b => by
    change (∑ j : Fin 1, (Polynomial.monomial (1 - 1 - j.val) (Q.1 (j, a, b)) : Polynomial ℂ)) = _
    simp
  have h1 := entry_one_one Q
  ext a b
  rw [rootValue, centred_zero]
  fin_cases a <;> fin_cases b <;>
    simp [FurtherProofs.SeidelSmith.value, FurtherProofs.SeidelSmith.blockPolynomial, h,
      entries_apply]
  · ring
  · linear_combination -h1

/-- The slope of the line at the first root. -/
theorem slope_rootValue {Q : Slice 1} (hQ : Q ∈ fibre 1 fun k => (symmetricPoints 1 k : ℂ))
    (h : 1 + (entries Q).2.2 ≠ 0) : slope (rootValue (fun k => (symmetricPoints 1 k : ℂ)) Q 0) =
      (entries Q).2.1 / (1 + (entries Q).2.2) := by
  have h1 := mem_fibre_iff.1 hQ
  have h2 := SeidelSmith.slope_mul (A := rootValue (fun k => (symmetricPoints 1 k : ℂ)) Q 0)
    (by rw [rootValue_zero, Matrix.det_fin_two_of]; linear_combination -h1)
    (fun h0 => h (by
      have h3 := congrFun h0 0
      rw [rootValue_zero] at h3
      exact neg_eq_zero.1 h3)) 0
  rw [rootValue_zero] at h2 ⊢
  rw [eq_div_iff h]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  linear_combination -h2

theorem one_add_movedBigon_ne_zero (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) : 1 + movedBigon a q ≠ 0 :=
  fun h => one_sub_bigonStrip_sq_ne_zero (q := (q.1, q.2 + a)) ⟨hq.1, trivial⟩ (by
    change 1 - movedBigon a q ^ 2 = 0
    linear_combination (1 - movedBigon a q) * h)

/-- The size of the slopes along the discs. -/
theorem norm_sq_slope (a : ℝ) {q : ℝ × ℝ} (hq : q ∈ strip) :
    ‖sideEntry (movedBigon a q) / (1 + movedBigon a q)‖ ^ 2 =
      Real.exp (-(Real.pi / 2) * (q.2 + a)) := by
  have hq' : (q.1, q.2 + a) ∈ strip := ⟨hq.1, trivial⟩
  have h1 := one_add_movedBigon_ne_zero a hq
  have h2 := one_sub_bigonStrip hq'
  rw [← norm_halfExp (q.1, q.2 + a), ← norm_pow, div_pow, sideEntry_sq]
  congr 1
  change 1 - movedBigon a q = halfExp (endCoord (q.1, q.2 + a)) * (1 + movedBigon a q) at h2
  rw [div_eq_iff (pow_ne_zero 2 h1)]
  linear_combination (1 + movedBigon a q) * h2

theorem centre_mem_strip : centre ∈ strip := ⟨by norm_num [centre], trivial⟩

/-- Every slope that is not zero occurs once at the centre of the strip. -/
theorem existsUnique_slope {κ : ℂ} (hκ : κ ≠ 0) : ∃! p : ℝ × Circle,
    slope (rootValue (fun k => (symmetricPoints 1 k : ℂ))
      (bigonPoint p.2 (movedBigon p.1 centre)) 0) = κ := by
  have hc := centre_mem_strip
  have h1 : ∀ p : ℝ × Circle, slope (rootValue (fun k => (symmetricPoints 1 k : ℂ))
      (bigonPoint p.2 (movedBigon p.1 centre)) 0) = (p.2⁻¹ : Circle) *
        (sideEntry (movedBigon p.1 centre) /
          (1 + movedBigon p.1 centre)) := fun p => by
    rw [slope_rootValue (mem_fibre_iff.2 (bigonPoint_quadric _ _)), entries_bigonPoint, mul_div_assoc]
    rw [entries_bigonPoint]
    exact one_add_movedBigon_ne_zero _ hc
  simp only [h1]
  have h2 := fun a => norm_sq_slope a hc
  generalize hs : (fun a : ℝ => sideEntry (movedBigon a centre) /
    (1 + movedBigon a centre)) = s
  have hs' := congrFun hs
  simp only [hs'] at h2 ⊢
  have hκ' : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ‖κ‖ ^ 2 = Real.exp (-(Real.pi / 2) * a) := by
    refine ⟨-(4 / Real.pi) * Real.log ‖κ‖, ?_⟩
    rw [← Real.exp_log (pow_pos hκ' 2), Real.log_pow]
    congr 1
    field_simp
    push_cast
    ring
  simp only [centre, zero_add] at h2
  have h3 : ‖s a‖ = ‖κ‖ := by rw [← sq_eq_sq₀ (norm_nonneg _) hκ'.le, h2, ha]
  obtain ⟨c, hc⟩ : ∃ c : Circle, (c : ℂ) = s a / κ :=
    ⟨⟨s a / κ, mem_sphere_zero_iff_norm.2 (by rw [norm_div, h3, div_self hκ'.ne'])⟩, rfl⟩
  refine ⟨(a, c), ?_, ?_⟩
  · dsimp only
    rw [Circle.coe_inv, inv_mul_eq_iff_eq_mul₀ c.coe_ne_zero, hc, div_mul_cancel₀ _ hκ]
  · rintro ⟨b, c'⟩ h5
    dsimp only at h5
    obtain rfl : b = a := by
      have h6 := congrArg (‖·‖ ^ 2) h5
      rw [norm_mul, Circle.norm_coe, one_mul, h2, ha, Real.exp_eq_exp] at h6
      exact mul_left_cancel₀ (neg_ne_zero.2 (by positivity)) h6
    refine Prod.ext rfl (Circle.ext ?_)
    rw [Circle.coe_inv, inv_mul_eq_iff_eq_mul₀ c'.coe_ne_zero] at h5
    rw [hc, h5, mul_div_cancel_right₀ _ hκ]

section Quadric

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin (2 * 1) → ℂ) M] {ι : M → Slice 1}
  (hι : IsKahlerEmbedding (d := 2 * 1) ι)
  (hr : range ι = fibre 1 fun k => (symmetricPoints 1 k : ℂ))
include hι hr

open scoped Matrix.Norms.Frobenius in
omit hr in
/-- The values at the roots are smooth. -/
theorem contMDiff_rootValue (k : Fin (2 * 1)) (i j : Fin 2) :
    ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) k i j := by
  have h1 : ContDiff ℝ ∞ fun Q : Slice 1 => rootValue (fun k => (symmetricPoints 1 k : ℂ)) Q k :=
    contDiff_pi.1 ((SeidelSmith.contDiff_rootValue 1).comp (contDiff_const.prodMk contDiff_id)) k
  exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).contDiff.comp
    h1).contMDiff.comp hι.1.contMDiff

/-- The tangent vectors of the quadric. -/
theorem tangent_quadric (m : M) (w : Fin (2 * 1) → ℂ) : 2 * (entries (ι m)).2.2 * (entries (differentialAt ι m w)).2.2 +
      ((entries (differentialAt ι m w)).1 * (entries (ι m)).2.1 +
        (entries (ι m)).1 * (entries (differentialAt ι m w)).2.1) = 0 := by
  have he : HasFDerivAt (𝕜 := ℂ) entries (entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ) (ι m) :=
    entries.hasFDerivAt
  have h1 := SeidelSmith.hasMFDerivAt_comp_embedding hι
    (((he.snd.snd.pow 2).add (he.fst.mul he.snd.fst)).restrictScalars ℝ)
  have h2 : ∀ x, (entries (ι x)).2.2 ^ 2 + (entries (ι x)).1 * (entries (ι x)).2.1 = 1 := fun x =>
    mem_fibre_iff.1 (hr ▸ mem_range_self x)
  have h3 := hasMFDerivAt_const (I := 𝓘(ℝ, Fin (2 * 1) → ℂ)) (I' := 𝓘(ℝ, ℂ)) (1 : ℂ) m
  have h4 := hasMFDerivAt_unique h1 (h3.congr_of_eventuallyEq (Filter.Eventually.of_forall h2))
  have h5 : (2 • (entries (ι m)).2.2 ^ (2 - 1)) * (entries (differentialAt ι m w)).2.2 +
      ((entries (ι m)).1 * (entries (differentialAt ι m w)).2.1 +
        (entries (ι m)).2.1 * (entries (differentialAt ι m w)).1) = 0 :=
    congrArg (fun L : (Fin (2 * 1) → ℂ) →L[ℝ] ℂ => L w) h4
  simp only [nsmul_eq_mul, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at h5
  linear_combination h5

/-- The derivative of the slope. -/
theorem form_lineCondition (m : M) (w : Fin (2 * 1) → ℂ)
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin (2 * 1) → ℂ) 𝓘(ℝ, ℂ) ∞ fun x =>
      rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0 i j) (h0 : 1 + (entries (ι m)).2.2 ≠ 0) :
    (lineCondition (fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0) hv).form m w =
      ((entries (differentialAt ι m w)).2.1 * (1 + (entries (ι m)).2.2) -
        (entries (ι m)).2.1 * (entries (differentialAt ι m w)).2.2) / (1 + (entries (ι m)).2.2) ^ 2 := by
  have he : HasFDerivAt (𝕜 := ℂ) entries (entries : Slice 1 →L[ℂ] ℂ × ℂ × ℂ) (ι m) :=
    entries.hasFDerivAt
  have h1 := SeidelSmith.hasMFDerivAt_comp_embedding hι
    ((he.snd.fst.mul ((hasDerivAt_inv h0).comp_hasFDerivAt (ι m)
      (he.snd.snd.const_add 1))).restrictScalars ℝ)
  have h2 : ∀ᶠ x in 𝓝 m, slope (rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0) =
      (entries (ι x)).2.1 * (1 + (entries (ι x)).2.2)⁻¹ := by
    have hc : Continuous fun x => 1 + (entries (ι x)).2.2 := continuous_const.add
      (continuous_snd.comp (continuous_snd.comp (entries.continuous.comp hι.1.contMDiff.continuous)))
    filter_upwards [(isOpen_ne.preimage hc).mem_nhds h0] with x hx
    rw [slope_rootValue (hr ▸ mem_range_self x) hx, div_eq_mul_inv]
  have h3 : (lineCondition (fun x => rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι x) 0) hv).form
      m w = (entries (ι m)).2.1 * (-((1 + (entries (ι m)).2.2) ^ 2)⁻¹ *
        (entries (differentialAt ι m w)).2.2) + (1 + (entries (ι m)).2.2)⁻¹ *
          (entries (differentialAt ι m w)).2.1 :=
    congrArg (fun L : (Fin (2 * 1) → ℂ) →L[ℝ] ℂ => L w) (h1.congr_of_eventuallyEq h2).mfderiv
  rw [h3]
  field_simp
  ring

/-- **There is one disc of every slope** that is not zero. -/
theorem existsUnique_disc [IsManifold 𝓘(ℝ, Fin (2 * 1) → ℂ) ∞ M] {x y : M} (hx : ι x = pole (-1))
    (hy : ι y = pole 1) {κ : ℂ} (hκ : κ ≠ 0) : ∃! u : C(closedBall (0 : ℂ) 1, M),
      IsDiscBetween (ι ⁻¹' roundSphere) (ι ⁻¹' bentSphere) (complexStructurePath (d := 2 * 1) M) x y u ∧
        slope (rootValue (fun k => (symmetricPoints 1 k : ℂ)) (ι (stripForm u centre)) 0) = κ := by
  obtain ⟨⟨a, c⟩, h1, h2⟩ := existsUnique_slope hκ
  obtain ⟨u, hu, huc⟩ := exists_disc hι hr hx hy a c
  refine ⟨u, ⟨hu, by rwa [embedding_stripForm huc centre_mem_strip]⟩, fun v ⟨hv, hvs⟩ => ?_⟩
  obtain ⟨rfl, -⟩ | ⟨-, -, b, c', hvc⟩ := disc_cases hι hr hv
  · have h3 := congrArg (fun Q => (entries Q).2.2.re) (hx.symm.trans hy)
    simp only [entries_pole, Complex.ofReal_re] at h3
    norm_num at h3
  · rw [embedding_stripForm hvc centre_mem_strip] at hvs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h2 (b, c') hvs)
    exact ContinuousMap.ext fun z => hι.1.isEmbedding.injective ((hvc z).trans (huc z).symm)

end Quadric

end FurtherNotions.AbouzaidSmith.Sphere
