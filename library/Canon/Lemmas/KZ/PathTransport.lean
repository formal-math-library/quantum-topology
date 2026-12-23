/-
The holonomy of the Knizhnik–Zamolodchikov form on the configuration space of distinct points.
-/
import Canon.Lemmas.Analysis.FlatTransport.Degree
import Canon.Lemmas.KZ.ConfigurationTransport
import Canon.Topology.ConfigurationSpace.Maps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Homotopy.Lifting

/-!
# The holonomy on the configuration space

For elements `T a b` with the infinitesimal braid relations every path of ordered configurations
of distinct points has a holonomy in the power series over the algebra: the transport of the
Knizhnik–Zamolodchikov form.  It depends only on the homotopy class with fixed ends, it turns a
path followed by another into the product, and on the loops at one point it is a homomorphism from
the fundamental group to the opposite monoid, because the product `p * q` of that group runs `q`
first.  Its term of degree one is given by the increments of logarithms of the differences of the
points.

## Main results

* `KZ.pathTransport_trans`, `KZ.pathTransport_congr`, `KZ.transportHom`.
* `KZ.coeff_one_pathTransport`.
* `KZ.map_pathTransport_of_primitive`: group-likeness.
-/

open Set MeasureTheory
open scoped unitInterval

noncomputable section

namespace KZ

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (T : Fin n → Fin n → A)

/-- The points of a path of configurations, extended to all times. -/
def pathPoints {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) (t : ℝ) : Fin n → ℂ :=
  (γ.extend t).1

/-- The points of a path move continuously. -/
lemma continuous_pathPoints {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    Continuous (pathPoints γ) :=
  continuous_subtype_val.comp γ.continuous_extend

/-- The points of a path are distinct. -/
lemma mapsTo_pathPoints {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) (s : Set ℝ) :
    MapsTo (pathPoints γ) s (distinctTuples n) :=
  fun t _ => (γ.extend t).2

/-- The holonomy of a path of configurations. -/
def pathTransport {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) : PowerSeries A :=
  configTransport T (pathPoints γ)

/-- The term of degree zero of the holonomy is one. -/
theorem coeff_zero_pathTransport {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    PowerSeries.coeff 0 (pathTransport T γ) = 1 :=
  FlatTransport.constantCoeff_algTransport _ _ _ _

/-- The term of degree `k` of the holonomy has degree `k`. -/
theorem coeff_pathTransport_mem (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]
    (hT : ∀ a b, T a b ∈ 𝒜 1) {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) (k : ℕ) :
    PowerSeries.coeff k (pathTransport T γ) ∈ 𝒜 k :=
  FlatTransport.coeff_algTransport_mem 𝒜 pairForm (T := fun p : Fin n × Fin n => T p.1 p.2)
    (fun p => hT p.1 p.2) _ _ k

variable {T}
variable (hflat : FlatTransport.IsAlgFlat pairForm (fun p : Fin n × Fin n => T p.1 p.2)
  (distinctTuples n))
include hflat

/-- The holonomy of a path followed by a path is the product. -/
theorem pathTransport_trans {x y z : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (δ : Path y z) : pathTransport T (γ.trans δ) = pathTransport T γ * pathTransport T δ := by
  refine hflat.algTransport_eq_mul (isOpen_distinctTuples n)
    (continuous_pathPoints γ).continuousOn (mapsTo_pathPoints γ _)
    (continuous_pathPoints δ).continuousOn (mapsTo_pathPoints δ _)
    (continuous_pathPoints _).continuousOn (mapsTo_pathPoints _ _) (fun t ht => ?_) fun t ht => ?_
  · have h2 : t / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [pathPoints, Path.extend_apply _ h2, Path.trans_apply]
    rw [dif_pos (show t / 2 ≤ 1 / 2 by linarith [ht.2]), Path.extend_apply _ ht]
    congr 2
    exact Subtype.ext (mul_div_cancel₀ t two_ne_zero)
  · have h2 : (1 + t) / 2 ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    simp only [pathPoints, Path.extend_apply _ h2, Path.trans_apply]
    rcases eq_or_lt_of_le ht.1 with rfl | h0
    · rw [dif_pos (by norm_num), Path.extend_zero]
      simp
    · rw [dif_neg (by simp; linarith), Path.extend_apply _ ht]
      congr 2
      exact Subtype.ext (by simp; ring)

/-- Homotopic paths have the same holonomy. -/
theorem pathTransport_congr {x y : TopCat.configurationSpace (Fin n) ℂ} {γ δ : Path x y}
    (h : γ.Homotopic δ) : pathTransport T γ = pathTransport T δ := by
  obtain ⟨F⟩ := h
  have key := hflat.algTransport_eq_of_homotopy (isOpen_distinctTuples n)
    (H := fun q : ℝ × ℝ => (F (projIcc 0 1 zero_le_one q.1, projIcc 0 1 zero_le_one q.2)).1)
    (by fun_prop) (fun q _ => (F _).2) (fun s _ => by simp) (fun s _ => by simp)
  have e : ∀ ε : Path x y, pathPoints ε =
      fun t => (ε (projIcc 0 1 zero_le_one t)).1 := fun ε => rfl
  simpa [pathTransport, configTransport, e, Function.comp_def] using key

/-- A constant path has holonomy one. -/
theorem pathTransport_refl (x : TopCat.configurationSpace (Fin n) ℂ) :
    pathTransport T (Path.refl x) = 1 := by
  have h := hflat.algTransport_const (isOpen_distinctTuples n) (x := x.1) x.2
  have e : pathPoints (Path.refl x) = fun _ => x.1 := rfl
  simpa [pathTransport, configTransport, e] using h

/-- The holonomy homomorphism of the fundamental group; the product of the fundamental group
runs the right factor first, whence the opposite monoid. -/
def transportHom (x : TopCat.configurationSpace (Fin n) ℂ) :
    FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x →* (PowerSeries A)ᵐᵒᵖ where
  toFun p := MulOpposite.op (Quotient.lift (fun γ : Path x x => pathTransport T γ)
    (fun _ _ h => pathTransport_congr hflat h) (FundamentalGroup.toPath p))
  map_one' := congrArg MulOpposite.op (pathTransport_refl hflat x)
  map_mul' p q := by
    induction p using Path.Homotopic.Quotient.ind with
    | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk δ => exact congrArg MulOpposite.op (pathTransport_trans hflat δ γ)

/-- **Group-like values.** An algebra map that sends every `T a b` to the sum of its images
under two maps with commuting images sends the holonomy to the product of the two images. -/
theorem map_pathTransport_of_primitive {C : Type*} [Ring C] [Algebra ℂ C] (φ ι₀ ι₁ : A →ₐ[ℂ] C)
    (hcomm : ∀ a b c d, Commute (ι₀ (T a b)) (ι₁ (T c d)))
    (hφ : ∀ a b, φ (T a b) = ι₀ (T a b) + ι₁ (T a b))
    {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y) :
    PowerSeries.map φ.toRingHom (pathTransport T γ) =
      PowerSeries.map ι₀.toRingHom (pathTransport T γ) *
        PowerSeries.map ι₁.toRingHom (pathTransport T γ) :=
  hflat.map_algTransport_of_primitive (isOpen_distinctTuples n) φ ι₀ ι₁
    (fun p q => hcomm p.1 p.2 q.1 q.2) (fun p => hφ p.1 p.2)
    (continuous_pathPoints γ).continuousOn (mapsTo_pathPoints γ _)

omit hflat in
/-- The increment of a continuous logarithm of the difference of two points along a segment
without collisions is the integral of the logarithmic differential. -/
theorem integral_pairForm_lineMap {a b : Fin n → ℂ} (p : Fin n × Fin n)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, pointDiff p (AffineMap.lineMap a b s) ≠ 0) {L : ℝ → ℂ}
    (hL : ContinuousOn L (Icc 0 1))
    (hexp : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (L s) = pointDiff p (AffineMap.lineMap a b s)) :
    ∫ s in (0 : ℝ)..1, pairForm p (AffineMap.lineMap a b s) (b - a) =
      (4 * Real.pi * Complex.I)⁻¹ * (L 1 - L 0) := by
  set d : ℝ → ℂ := fun s => pointDiff p (AffineMap.lineMap a b s)
  have hd : ∀ s, HasDerivAt d (pointDiff p (b - a)) s := fun s =>
    ((pointDiff p).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s AffineMap.hasDerivAt_lineMap
  -- near a point of the segment the logarithm is a differentiable branch
  have hderiv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt L ((d s)⁻¹ * pointDiff p (b - a)) s := by
    intro s hs
    have hs' := Ioo_subset_Icc_self hs
    have hd0 : d s ≠ 0 := hne s hs'
    set g : ℝ → ℂ := fun u => Complex.log (d u / d s) + L s
    have hg : HasDerivAt g ((d s)⁻¹ * pointDiff p (b - a)) s := by
      have h1 := ((hd s).div_const (d s)).clog_real
        (by rw [div_self hd0]; exact Complex.one_mem_slitPlane)
      have h2 := h1.add_const (L s)
      simpa [g, div_eq_mul_inv, mul_comm, hd0] using h2
    refine hg.congr_of_eventuallyEq ?_
    have hLc : ContinuousAt L s := hL.continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hgc : ContinuousAt g s := hg.continuousAt
    have hnear : ∀ᶠ u in nhds s, ‖L u - g u‖ < 2 * Real.pi := by
      have h0 : ContinuousAt (fun u => ‖L u - g u‖) s := (hLc.sub hgc).norm
      refine h0.eventually_lt continuousAt_const ?_
      simp [g, div_self hd0, Real.pi_pos]
    filter_upwards [hnear, Icc_mem_nhds hs.1 hs.2] with u hu hu'
    have he : Complex.exp (L u - g u) = 1 := by
      rw [Complex.exp_sub, hexp u hu', Complex.exp_add, hexp s hs',
        Complex.exp_log (div_ne_zero (hne u hu') hd0), div_mul_cancel₀ _ hd0]
      exact div_self (hne u hu')
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 he
    rw [hk] at hu
    rcases eq_or_ne k 0 with rfl | hk0
    · exact sub_eq_zero.1 (by simpa using hk)
    · exfalso
      rw [norm_mul, Complex.norm_intCast] at hu
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have h2 : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
        simp [Real.pi_pos.le]
      rw [h2] at hu
      nlinarith [Real.pi_pos]
  have hcont : ContinuousOn (fun s => (d s)⁻¹ * pointDiff p (b - a)) (Icc 0 1) :=
    ((continuousOn_of_forall_continuousAt fun s _ => (hd s).continuousAt).inv₀ hne).mul
      continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hL hderiv
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp [pairForm, d]
  ring

/-- **Degree one.** The term of degree one of the holonomy is the sum over the ordered pairs of
`(4πi)⁻¹` times the increment of a logarithm of the difference of the two points, times `T a b`. -/
theorem coeff_one_pathTransport {x y : TopCat.configurationSpace (Fin n) ℂ} (γ : Path x y)
    (Δ : Fin n × Fin n → ℂ) (hdiag : ∀ a, Δ (a, a) = 0)
    (hΔ : ∀ p : Fin n × Fin n, p.1 ≠ p.2 →
      ∃ L : C(I, ℂ), (∀ s, Complex.exp (L s) = (γ s).1 p.1 - (γ s).1 p.2) ∧ L 1 - L 0 = Δ p) :
    PowerSeries.coeff 1 (pathTransport T γ) =
      ∑ p : Fin n × Fin n, ((4 * Real.pi * Complex.I)⁻¹ * Δ p) • T p.1 p.2 := by
  obtain ⟨N, hN⟩ := FlatTransport.exists_isFine (isOpen_distinctTuples n)
    (continuous_pathPoints γ).continuousOn (mapsTo_pathPoints γ (Icc 0 1))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN.1
  rw [pathTransport, configTransport, hflat.algTransport_eq_algPolyProd (isOpen_distinctTuples n)
    hN, FlatTransport.coeff_one_algPolyProd, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  rcases eq_or_ne p.1 p.2 with hp | hp
  · have : Δ p = 0 := by
      rw [show p = (p.1, p.1) from Prod.ext rfl hp.symm]
      exact hdiag _
    rw [this, mul_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [pairForm_apply, hp]
  obtain ⟨L, hL, hL1⟩ := hΔ p hp
  set Lx : ℝ → ℂ := fun t => L (projIcc 0 1 zero_le_one t)
  have hLc : Continuous Lx := L.continuous.comp continuous_projIcc
  have hLe : ∀ t, Complex.exp (Lx t) = pointDiff p (pathPoints γ t) := fun t => by
    simp [Lx, hL, pathPoints, Path.extend, IccExtend]
  have step : ∀ j < N, ∫ s in (0 : ℝ)..1, pairForm p (AffineMap.lineMap
        (FlatTransport.sample (pathPoints γ) N j) (FlatTransport.sample (pathPoints γ) N (j + 1)) s)
        (FlatTransport.sample (pathPoints γ) N (j + 1) -
          FlatTransport.sample (pathPoints γ) N j) =
      (4 * Real.pi * Complex.I)⁻¹ * (Lx ((j + 1 : ℕ) / N) - Lx ((j : ℝ) / N)) := by
    intro j hj
    obtain ⟨U, _, hU, hUX, hmaps⟩ := hN.2 j hj
    set c := pathPoints γ
    set a : ℝ := (j : ℝ) / N
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / N
    have hab : a ≤ b := div_le_div_of_nonneg_right (by simp) hN'.le
    have ha := hmaps (left_mem_Icc.2 hab)
    have hb := hmaps (right_mem_Icc.2 hab)
    -- a logarithm along the segment, moved continuously from the one along the path
    have hne : ∀ z ∈ U, pointDiff p z ≠ 0 := fun z hz =>
      sub_ne_zero.2 fun e => hp (hUX hz e)
    let K : ℝ × ℝ → ℂ := fun q => pointDiff p
      ((1 - projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) • c (AffineMap.lineMap a b
        (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ)) +
      (projIcc (0 : ℝ) 1 zero_le_one q.1 : ℝ) • AffineMap.lineMap (c a) (c b)
        (projIcc (0 : ℝ) 1 zero_le_one q.2 : ℝ))
    have hK0 : ∀ q, K q ≠ 0 := fun q => hne _ (hU (hmaps (by
        rw [← uIcc_of_le hab, ← segment_eq_uIcc]
        exact lineMap_mem_segment ℝ _ _ (projIcc (0 : ℝ) 1 zero_le_one q.2).2))
      (hU.lineMap_mem ha hb (projIcc (0 : ℝ) 1 zero_le_one q.2).2)
      (sub_nonneg.2 (projIcc (0 : ℝ) 1 zero_le_one q.1).2.2)
      (projIcc (0 : ℝ) 1 zero_le_one q.1).2.1 (by ring))
    have hKc : Continuous K := by
      have := continuous_pathPoints γ
      simp only [K, AffineMap.lineMap_apply_module]
      fun_prop
    have cov := Complex.isCoveringMap_exp
    let H : C(I × I, {z : ℂ // z ≠ 0}) :=
      ⟨fun q => ⟨K (q.1, q.2), hK0 _⟩, by fun_prop⟩
    let f₀ : C(I, ℂ) := ⟨fun s => Lx (AffineMap.lineMap a b (s : ℝ)), by
      simp only [AffineMap.lineMap_apply_module]; fun_prop⟩
    have h0 : ∀ s : I, H (0, s) = (⟨Complex.exp (f₀ s), Complex.exp_ne_zero _⟩ :
        {z : ℂ // z ≠ 0}) := fun s => Subtype.ext (by simp [H, K, f₀, hLe, c])
    let G := cov.liftHomotopy H f₀ h0
    have hG : ∀ q, Complex.exp (G q) = K (q.1, q.2) := fun q =>
      congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H f₀ h0) q)
    have hfix : ∀ e : I, (∀ u : I, K (u, e) = K (0, e)) → G (1, e) = G (0, e) := by
      intro e he
      refine cov.const_of_comp (A := I) (g := fun u => G (u, e))
        (G.continuous.comp (by fun_prop)) (fun u u' => Subtype.ext ?_) 1 0
      show Complex.exp (G (u, e)) = Complex.exp (G (u', e))
      rw [hG, hG]
      exact (he u).trans (he u').symm
    have hGe : ∀ e : I, (e = 0 ∨ e = 1) → G (1, e) = Lx (AffineMap.lineMap a b (e : ℝ)) := by
      intro e he
      rw [hfix e fun u => ?_]
      · exact cov.liftHomotopy_zero H f₀ h0 e
      · rcases he with rfl | rfl <;>
          simp [K, c, AffineMap.lineMap_apply_module] <;> ring
    have := integral_pairForm_lineMap p (a := c a) (b := c b)
      (fun s hs => hne _ (hU.lineMap_mem ha hb hs))
      (L := fun s => G (1, projIcc (0 : ℝ) 1 zero_le_one s))
      (G.continuous.comp (by fun_prop)).continuousOn
      (fun s hs => by simp [hG, K, projIcc_of_mem _ hs])
    simpa [hGe, projIcc_left, projIcc_right, FlatTransport.sample, c, a, b] using this
  rw [Finset.sum_congr rfl fun j hj => step j (Finset.mem_range.1 hj), ← Finset.mul_sum,
    Finset.sum_range_sub (fun j => Lx ((j : ℕ) / (N : ℝ))), div_self hN'.ne']
  simp [Lx, hL1]

end KZ

end
