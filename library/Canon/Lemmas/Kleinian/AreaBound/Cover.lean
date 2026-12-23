/-
The area of a surface whose boundary map comes from a covered disc.
-/
import Canon.Lemmas.Kleinian.AreaBound.Surjective
import Canon.Lemmas.Kleinian.AreaBound.Triangles
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Area from a cover of the model disc

A group acts on the half-plane through real matrices, and a continuous map `Φ` of the closed disc,
injective on the circle, goes into the closed disc of forms of trace two.  If the disc has a cover
with centres as in `exists_mem_convexHull`, and the images of the centres of the sets about each
point are, as forms up to positive factors, translates of those of a fixed finite family of `M`
indices, then a fundamental domain has area at most a bound depending on `M` alone.  So the area of
a deformed surface is bounded by the combinatorics of a cover of the original one.

## Main definitions

* `Kleinian.AreaBound.diskForm`: a point of the closed disc as a form.

## Main results

* `Kleinian.AreaBound.exists_volume_le_of_cover`: the bound.
-/

open Metric Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

noncomputable section

namespace Kleinian.AreaBound

/-- A point of the closed disc as a non-negative form of trace two. -/
def diskForm (u : ℂ) : Fin 3 → ℝ :=
  ![1 + u.re, u.im, 1 - u.re]

/-- The two linear forms whose squares add up to the form of a point. -/
def diskRoot (u : ℂ) : Bool → Fin 2 → ℝ
  | false => ![√(1 + u.re), u.im / √(1 + u.re)]
  | true => ![0, √(1 - u.re - u.im ^ 2 / (1 + u.re))]

/-- The form of a point of the closed disc is a sum of two squares. -/
theorem diskForm_eq_sum {u : ℂ} (hu : ‖u‖ ≤ 1) :
    diskForm u = ∑ b, squareForm (diskRoot u b) := by
  have hn : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have h : Complex.normSq u ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg u]
    simp [Complex.normSq_apply] at h
    nlinarith
  have ha : 0 ≤ 1 + u.re := by nlinarith [sq_nonneg u.im]
  rcases eq_or_lt_of_le ha with h | h
  · have him : u.im = 0 := by
      have : u.im ^ 2 ≤ 0 := by nlinarith
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    ext i
    fin_cases i <;> simp [diskForm, diskRoot, squareForm, ← h, him]
    rw [Real.sq_sqrt (by linarith)]
  · have hc : 0 ≤ 1 - u.re - u.im ^ 2 / (1 + u.re) := by
      rw [sub_nonneg, div_le_iff₀ h]
      nlinarith
    have hs : 0 < √(1 + u.re) := Real.sqrt_pos.2 h
    ext i
    fin_cases i <;> simp [diskForm, diskRoot, squareForm, Real.sq_sqrt h.le,
      Real.sq_sqrt hc, div_pow]
    field_simp

/-- The point of the disc of forms of a point of the half-plane. -/
def formPoint (z : ℍ) : ℂ :=
  ⟨(z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1), 2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1)⟩

/-- It lies in the open disc, and its form is that of the point up to a positive factor. -/
theorem formPoint_spec (z : ℍ) : formPoint z ∈ ball (0 : ℂ) 1 ∧
    pointForm z = ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)) • diskForm (formPoint z) := by
  have hy := z.im_pos
  set D := z.re ^ 2 + z.im ^ 2 + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨?_, ?_⟩
  · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, formPoint, ← hD]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, div_lt_one (by positivity), hD]
    nlinarith
  · ext i
    fin_cases i <;> simp [pointForm, diskForm, formPoint, ← hD] <;> field_simp <;> rw [hD] <;> ring

/-- The form of a convex combination. -/
theorem diskForm_sum {ι : Type*} {t : Finset ι} {c : ι → ℝ} (hc : ∑ i ∈ t, c i = 1) (u : ι → ℂ) :
    diskForm (∑ i ∈ t, c i • u i) = ∑ i ∈ t, c i • diskForm (u i) := by
  ext k
  fin_cases k <;> simp [diskForm, Finset.sum_apply, Complex.re_sum, Complex.im_sum, mul_add,
    mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, hc]

/-- **Area from a cover.** -/
theorem exists_volume_le_of_cover (M : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (G : Type*) [Group G] [Countable G] [MulAction G ℍ]
      [SMulInvariantMeasure G ℍ (volume : Measure ℍ)] (ρ : G → SL(2, ℝ)) (F : Set ℍ) (A : Type*)
      (S : A → Set ℂ) (s : A → ℂ) (Φ : ℂ → ℂ) (A₀ : Finset A),
      (∀ (g : G) (τ : ℍ), g • τ = ρ g • τ) → IsFundamentalDomain G F (volume : Measure ℍ) →
      ContinuousOn Φ (closedBall 0 1) → MapsTo Φ (closedBall 0 1) (closedBall 0 1) →
      MapsTo Φ (sphere 0 1) (sphere 0 1) → InjOn Φ (sphere 0 1) →
      (∀ a, s a ∈ closedBall (0 : ℂ) 1) → (∀ a, IsOpen (S a)) → ball (0 : ℂ) 1 ⊆ ⋃ a, S a →
      (∀ ξ ∈ sphere (0 : ℂ) 1, ∀ ε > 0, ∃ δ > 0, ∀ z ∈ ball (0 : ℂ) 1, dist z ξ < δ →
        ∀ a, z ∈ S a → dist (s a) ξ < ε) →
      A₀.card ≤ M →
      (∀ z ∈ ball (0 : ℂ) 1, ∃ g : G, ∀ a, z ∈ S a → ∃ a₀ ∈ A₀, ∃ k : ℝ, 0 ≤ k ∧
        diskForm (Φ (s a)) = k • formAct (ρ g) (diskForm (Φ (s a₀)))) →
      volume F ≤ C := by
  classical
  obtain ⟨C, hC, hspan⟩ := exists_volume_span_le (Fin M × Bool)
  refine ⟨C, hC, fun G _ _ _ _ ρ F A S s Φ A₀ hρ hF hΦ hmaps hsph hinj hs hS hcover hlim hM
    hact => ?_⟩
  let emb : A₀ → Fin M := fun a => ⟨A₀.equivFin a, (A₀.equivFin a).2.trans_le hM⟩
  have hemb : Function.Injective emb := fun a b h => A₀.equivFin.injective (Fin.ext (Fin.ext_iff.1 h :))
  let w : Fin M × Bool → Fin 2 → ℝ := fun p =>
    if h : ∃ a : A₀, emb a = p.1 then diskRoot (Φ (s h.choose)) p.2 else 0
  have hw : ∀ (a : A₀) (b : Bool), w (emb a, b) = diskRoot (Φ (s a)) b := fun a b => by
    have h : ∃ a' : A₀, emb a' = emb a := ⟨a, rfl⟩
    simp only [w, dif_pos h, hemb h.choose_spec]
  set T : Set ℍ := {z | ∃ c : Fin M × Bool → ℝ, (∀ i, 0 ≤ c i) ∧
    pointForm z = ∑ i, c i • squareForm (w i)}
  -- every orbit meets `T`
  have hmeet : ∀ τ : ℍ, ∃ g : G, g⁻¹ • τ ∈ T := fun τ => by
    obtain ⟨hball, hform⟩ := formPoint_spec τ
    obtain ⟨z, hz, hzw⟩ := exists_mem_convexHull hΦ hmaps hsph hinj hs hS hcover hlim hball
    obtain ⟨g, hg⟩ := hact z hz
    obtain ⟨ι, _, c, u, hc0, hc1, hu, hsum⟩ := mem_convexHull_iff_exists_fintype.1 hzw
    choose a ha hau using hu
    choose a₀ ha₀ k hk hka using fun i => hg (a i) (ha i)
    refine ⟨g, fun p => ∑ i with emb ⟨a₀ i, ha₀ i⟩ = p.1,
      (τ.re ^ 2 + τ.im ^ 2 + 1) / (2 * τ.im) * c i * k i, fun p => Finset.sum_nonneg fun i _ => by
        have := τ.im_pos
        have := hc0 i
        have := hk i
        positivity, ?_⟩
    set κ : ℝ := (τ.re ^ 2 + τ.im ^ 2 + 1) / (2 * τ.im)
    have e1 : pointForm τ = formAct (ρ g)
        (∑ i, (κ * c i * k i) • diskForm (Φ (s (a₀ i)))) := by
      rw [map_sum, hform, ← hsum, diskForm_sum hc1, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← hau i, Function.comp_apply, hka i, smul_smul, smul_smul]
    have e2 : pointForm (g⁻¹ • τ) = ∑ i, (κ * c i * k i) • diskForm (Φ (s (a₀ i))) := by
      have hinj' : Function.Injective (formAct (ρ g)) := fun v v' h => by
        have hcomp : ∀ v, formAct (ρ g)⁻¹ (formAct (ρ g) v) = v := fun v => by
          have hdet : ρ g 0 0 * ρ g 1 1 - ρ g 0 1 * ρ g 1 0 = 1 := by
            have := (ρ g).2
            rwa [Matrix.det_fin_two] at this
          ext j
          fin_cases j <;> simp [formAct, Matrix.SpecialLinearGroup.coe_inv,
            Matrix.adjugate_fin_two]
          · linear_combination (v 0 * (ρ g 0 0 * ρ g 1 1 - ρ g 0 1 * ρ g 1 0 + 1)) * hdet
          · linear_combination (v 1 * (ρ g 0 0 * ρ g 1 1 - ρ g 0 1 * ρ g 1 0 + 1)) * hdet
          · linear_combination (v 2 * (ρ g 0 0 * ρ g 1 1 - ρ g 0 1 * ρ g 1 0 + 1)) * hdet
        rw [← hcomp v, h, hcomp]
      refine hinj' ?_
      rw [← e1, ← pointForm_smul, ← hρ, smul_inv_smul]
    rw [e2, Fintype.sum_prod_type]
    simp only [← Finset.smul_sum]
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun i => emb ⟨a₀ i, ha₀ i⟩)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [← hi.2, diskForm_eq_sum (mem_closedBall_zero_iff.1 (hmaps (hs _)))]
    simp only [hw]
  have : MeasurableConstSMul G ℍ := ⟨fun g => by
    simp only [hρ]
    exact (isometry_smul ℍ (ρ g)).continuous.measurable⟩
  set T' := toMeasurable volume T
  calc volume F ≤ volume (⋃ g : G, g • T' ∩ F) := measure_mono fun τ hτ => by
        obtain ⟨g, hg⟩ := hmeet τ
        exact mem_iUnion.2 ⟨g, ⟨_, subset_toMeasurable _ _ hg, smul_inv_smul g τ⟩, hτ⟩
    _ ≤ ∑' g : G, volume (g • T' ∩ F) := measure_iUnion_le _
    _ = volume T' := (hF.measure_eq_tsum T').symm
    _ = volume T := measure_toMeasurable T
    _ ≤ C := hspan w

end Kleinian.AreaBound
