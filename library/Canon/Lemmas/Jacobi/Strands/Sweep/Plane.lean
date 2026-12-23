/-
Random segments in a plane with a value in an algebra, and their iterated integrals along levels.
-/
import Canon.Lemmas.Jacobi.Strands.Iterated
import Canon.Lemmas.Jacobi.Strands.Sweep.Steps
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random lines in a plane

Every index has a value in an algebra, a positive degree, and a random line in the plane of pairs
(parameter, level) with a density at each level, which is a step function of the level.  At one
level the lines give points of the parameter and so iterated integrals over an interval; the
transport of degree `N` is their sum over the lists of degree `N`, paired with a linear functional.

The lines are flat on a region when, degree by degree, the jumps inside the region are the
commutators at the crossings.

## Main definitions

* `Jacobi.Strands.Sweep.Field`: the random lines.
* `Jacobi.Strands.Sweep.Field.IsFlat`: the hypotheses.
* `Jacobi.Strands.Sweep.Field.transport`: the iterated integrals at a level.
* `Jacobi.Strands.Sweep.Field.crossWeight`: the density where a line is crossed.

## Main results

* `Jacobi.Strands.Sweep.Field.transport_eq_sum_integral`
* `Jacobi.Strands.Sweep.Field.measurable_transport`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Set

noncomputable section

namespace Jacobi.Strands.Sweep

/-- The value at `t` of the affine function with these two coefficients. -/
def lineAt (l : ℝ × ℝ) (t : ℝ) : ℝ := l.1 + l.2 * t

variable {ι A : Type*} {X : ι → Type*}

/-- Random lines with values and degrees. -/
structure Field (ι : Type*) (X : ι → Type*) (A : Type*) where
  /-- The value of an index. -/
  value : ι → A
  /-- The degree of an index. -/
  deg : ι → ℕ
  deg_pos : ∀ i, 0 < deg i
  /-- The density at a level. -/
  density : ∀ i, ℝ → X i → ℝ
  /-- The two coefficients of the parameter as a function of the level. -/
  line : ∀ i, X i → ℝ × ℝ
  /-- The number of possible jumps. -/
  jumps : ι → ℕ
  /-- The levels of the jumps. -/
  time : ∀ i, X i → Fin (jumps i) → ℝ
  /-- The sizes of the jumps. -/
  size : ∀ i, X i → Fin (jumps i) → ℝ

namespace Field

variable (F : Field ι X A)

/-- The parameter at a level. -/
def param (i : ι) (t : ℝ) (u : X i) : ℝ := lineAt (F.line i u) t

/-- The point of the plane on a line at a level. -/
def point (i : ι) (t : ℝ) (u : X i) : ℝ × ℝ := (F.param i t u, t)

/-- The level at which a line crosses `l`. -/
def crossTime (l : ℝ × ℝ) (i : ι) (u : X i) : ℝ :=
  (l.1 - (F.line i u).1) / ((F.line i u).2 - l.2)

/-- The density at the crossing of `l`, counted with the direction in which `l` passes. -/
def crossWeight (l : ℝ × ℝ) (i : ι) (u : X i) : ℝ :=
  Real.sign (l.2 - (F.line i u).2) * F.density i (F.crossTime l i u) u

theorem lineAt_crossTime (l : ℝ × ℝ) (i : ι) (u : X i) (h : (F.line i u).2 ≠ l.2) :
    F.param i (F.crossTime l i u) u = lineAt l (F.crossTime l i u) := by
  have h' : (F.line i u).2 - l.2 ≠ 0 := sub_ne_zero.2 h
  rw [param, lineAt, lineAt, crossTime]
  field_simp
  ring

section Lists

variable [Finite ι]

/-- There are finitely many lists of degree `N`. -/
theorem finite_lists (N : ℕ) : {L : List ι | (L.map F.deg).sum = N}.Finite := by
  refine Set.Finite.subset (List.finite_length_le ι N) fun L hL => ?_
  simp only [mem_ofPred_eq] at hL ⊢
  have := List.card_nsmul_le_sum (L.map F.deg) 1 fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact F.deg_pos i
  simp at this
  omega

/-- The lists of degree `N`. -/
def lists (N : ℕ) : Finset (List ι) := (F.finite_lists N).toFinset

theorem mem_lists {N : ℕ} {L : List ι} : L ∈ F.lists N ↔ (L.map F.deg).sum = N :=
  Set.Finite.mem_toFinset _

theorem lists_zero : F.lists 0 = {[]} := by
  ext L
  rw [mem_lists, Finset.mem_singleton]
  constructor
  · intro h
    cases L with
    | nil => rfl
    | cons i L => have := F.deg_pos i; simp at h; omega
  · rintro rfl; rfl

/-- A sum over the lists of positive degree, by the first entry. -/
theorem sum_lists [Fintype ι] {N : ℕ} (hN : N ≠ 0) {M : Type*} [AddCommMonoid M]
    (f : List ι → M) :
    ∑ L ∈ F.lists N, f L =
      ∑ i ∈ Finset.univ.filter (fun i => F.deg i ≤ N),
        ∑ L ∈ F.lists (N - F.deg i), f (i :: L) := by
  rw [Finset.sum_sigma']
  symm
  refine Finset.sum_bij (fun x _ => x.1 :: x.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨i, L⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, mem_lists, List.map_cons, List.sum_cons] at h ⊢
    omega
  · rintro ⟨i, L⟩ _ ⟨j, M⟩ _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro L hL
    rw [mem_lists] at hL
    cases L with
    | nil => simp at hL; omega
    | cons i L =>
      simp only [List.map_cons, List.sum_cons] at hL
      exact ⟨⟨i, L⟩, by simp [mem_lists]; omega, rfl⟩

end Lists

variable [∀ i, MeasureSpace (X i)]

section Value

variable [Ring A] [Algebra ℝ A] [Fintype ι]

/-- The sum over the lists of degree `N` of the iterated integrals at the level `t` over `(a, b)`
times the value of `φ` at the product of the values, the least parameter on the left. -/
def transport (φ : A →ₗ[ℝ] ℝ) (N : ℕ) (t a b : ℝ) : ℝ :=
  ∑ L ∈ F.lists N,
    iterated (fun i => F.density i t) (fun i => F.param i t) L a b * φ (L.map F.value).prod

theorem transport_zero (φ : A →ₗ[ℝ] ℝ) (t a b : ℝ) : F.transport φ 0 t a b = φ 1 := by
  simp [transport, lists_zero, iterated]

theorem transport_eq_zero (φ : A →ₗ[ℝ] ℝ) {N : ℕ} (hN : N ≠ 0) (t : ℝ) {a b : ℝ} (hab : b ≤ a) :
    F.transport φ N t a b = 0 := by
  rw [transport, F.sum_lists hN]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun L _ => ?_
  rw [iterated_cons_eq_zero _ _ hab, zero_mul]

end Value

variable [Ring A] [Algebra ℝ A]

/-- The hypotheses on the random lines: measurability, integrable bounds, no density on a point
and no jump on a line, step functions of the level in the region, and flatness up to degree
`D`. -/
structure IsFlat [Fintype ι] (U : Set (ℝ × ℝ)) (D : ℕ) : Prop where
  measurable_density : ∀ i, Measurable fun q : ℝ × X i => F.density i q.1 q.2
  measurable_line : ∀ i, Measurable (F.line i)
  measurable_time : ∀ i j, Measurable fun u => F.time i u j
  measurable_size : ∀ i j, Measurable fun u => F.size i u j
  bound : ∀ i, ∃ B : X i → ℝ, Integrable B ∧
    ∀ u, (∀ t, |F.density i t u| ≤ B u) ∧ ∀ j, |F.size i u j| ≤ B u
  level : ∀ i t c, ∀ᵐ u, F.param i t u = c → F.density i t u = 0
  jump_line : ∀ i (p q r : ℝ), p ≠ 0 ∨ q ≠ 0 → ∀ᵐ u, ∀ j, F.size i u j ≠ 0 →
    F.point i (F.time i u j) u ∈ U →
      p * F.param i (F.time i u j) u + q * F.time i u j + r ≠ 0
  step : ∀ i, ∀ᵐ u, StepOn {t | F.point i t u ∈ U ∧ ∀ j, F.size i u j ≠ 0 → F.time i u j ≠ t}
    (fun t => F.density i t u) Finset.univ (F.time i u) (F.size i u)
  curvature : ∀ d ≤ D, ∀ (φ : A →ₗ[ℝ] ℝ) (ψ : ℝ × ℝ → ℝ), Measurable ψ →
    (∀ q ∉ U, ψ q = 0) → (∃ C, ∀ q, |ψ q| ≤ C) →
    ∑ i ∈ Finset.univ.filter (fun i => F.deg i = d),
        φ (F.value i) * ∫ u, ∑ j, F.size i u j * ψ (F.point i (F.time i u j) u) =
      ∑ i, ∑ k ∈ Finset.univ.filter (fun k => F.deg i + F.deg k = d),
        φ (F.value i * F.value k) *
          ∫ u, ∫ u', Real.sign ((F.line i u).2 - (F.line k u').2) *
            (F.density i (F.crossTime (F.line i u) k u') u *
              F.density k (F.crossTime (F.line i u) k u') u') *
            ψ (F.point i (F.crossTime (F.line i u) k u') u)

variable {F} [Fintype ι] {U : Set (ℝ × ℝ)} {D : ℕ}

namespace IsFlat

variable (h : F.IsFlat U D)
include h

theorem measurable_param (i : ι) : Measurable fun q : ℝ × X i => F.param i q.1 q.2 := by
  have := h.measurable_line i
  unfold Field.param lineAt
  fun_prop

theorem isDensityFamily (t : ℝ) :
    IsDensityFamily (fun i => F.density i t) (fun i => F.param i t) where
  integrable i := by
    obtain ⟨B, hB, hle⟩ := h.bound i
    exact hB.mono' ((h.measurable_density i).comp measurable_prodMk_left).aestronglyMeasurable
      (ae_of_all _ fun u => (hle u).1 t)
  measurable i := (h.measurable_param i).comp measurable_prodMk_left
  level i c := h.level i t c

theorem transport_eq_sum_integral {N : ℕ} (hN : N ≠ 0) (φ : A →ₗ[ℝ] ℝ) (t a b : ℝ) :
    F.transport φ N t a b = ∑ i ∈ Finset.univ.filter (fun i => F.deg i ≤ N),
      ∫ u in {u | F.param i t u ∈ Ioo a b}, F.density i t u *
        F.transport (φ ∘ₗ LinearMap.mulLeft ℝ (F.value i)) (N - F.deg i) t (F.param i t u) b := by
  rw [Field.transport, F.sum_lists hN]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∀ L, Integrable fun u => F.density i t u *
      (iterated (fun i => F.density i t) (fun i => F.param i t) L (F.param i t u) b *
        φ (F.value i * (L.map F.value).prod)) := fun L => by
    simpa only [mul_assoc] using (integrable_step (h.isDensityFamily t) i L b).mul_const
      (φ (F.value i * (L.map F.value).prod))
  simp only [Field.transport, LinearMap.comp_apply, LinearMap.mulLeft_apply, Finset.mul_sum]
  rw [integral_finsetSum _ fun L _ => (hi L).integrableOn]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [iterated, List.map_cons, List.prod_cons, ← integral_mul_const]
  exact integral_congr_ae (ae_of_all _ fun u => mul_assoc _ _ _)

theorem measurable_iterated [∀ i, SigmaFinite (volume : Measure (X i))] (L : List ι) :
    Measurable fun q : ℝ × ℝ × ℝ =>
      iterated (fun i => F.density i q.1) (fun i => F.param i q.1) L q.2.1 q.2.2 := by
  induction L with
  | nil => exact measurable_const
  | cons i L ih =>
    simp only [iterated_cons_eq_indicator (h.isDensityFamily _)]
    refine (StronglyMeasurable.integral_prod_right' (ν := (volume : Measure (X i)))
      (f := fun q : (ℝ × ℝ × ℝ) × X i => {u | F.param i q.1.1 u ∈ Ioo q.1.2.1 q.1.2.2}.indicator
        (fun u => F.density i q.1.1 u * iterated (fun i => F.density i q.1.1)
          (fun i => F.param i q.1.1) L (F.param i q.1.1 u) q.1.2.2) q.2) ?_).measurable
    have hp : Measurable fun q : (ℝ × ℝ × ℝ) × X i => F.param i q.1.1 q.2 :=
      (h.measurable_param i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hb : Measurable fun q : (ℝ × ℝ × ℝ) × X i => q.1.2.2 :=
      measurable_snd.comp (measurable_snd.comp measurable_fst)
    refine (Measurable.ite (MeasurableSet.inter ?_ ?_) ?_ measurable_const).stronglyMeasurable
    · exact measurableSet_lt (measurable_fst.comp (measurable_snd.comp measurable_fst)) hp
    · exact measurableSet_lt hp hb
    · exact ((h.measurable_density i).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (ih.comp ((measurable_fst.comp measurable_fst).prodMk (hp.prodMk hb)))

theorem measurable_transport [∀ i, SigmaFinite (volume : Measure (X i))] (φ : A →ₗ[ℝ] ℝ)
    (N : ℕ) : Measurable fun q : ℝ × ℝ × ℝ => F.transport φ N q.1 q.2.1 q.2.2 :=
  Finset.measurable_sum _ fun L _ => (h.measurable_iterated L).mul_const _

theorem exists_bound (φ : A →ₗ[ℝ] ℝ) (N : ℕ) : ∃ C, ∀ t a b, |F.transport φ N t a b| ≤ C := by
  choose B hB hle using h.bound
  have hL : ∀ L t a b, |iterated (fun i => F.density i t) (fun i => F.param i t) L a b| ≤
      (L.map fun i => ∫ u, B i u).prod := fun L t a b => by
    refine (abs_iterated_le (h.isDensityFamily t) L a b).trans ?_
    refine List.prod_map_le_prod_map₀ _ _ (fun i _ => integral_nonneg fun u => abs_nonneg _)
      fun i _ => ?_
    exact integral_mono ((h.isDensityFamily t).integrable i).abs (hB i) fun u => (hle i u).1 t
  exact ⟨∑ L ∈ F.lists N, (L.map fun i => ∫ u, B i u).prod * |φ (L.map F.value).prod|,
    fun t a b => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun L _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hL L t a b) (abs_nonneg _))⟩

theorem measurable_crossTime (l : ℝ × ℝ) (i : ι) : Measurable (F.crossTime l i) := by
  have := h.measurable_line i
  unfold Field.crossTime
  fun_prop

theorem measurable_crossWeight (l : ℝ × ℝ) (i : ι) : Measurable (F.crossWeight l i) := by
  have hs : Measurable Real.sign :=
    Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const)
  exact (hs.comp (measurable_const.sub (measurable_snd.comp (h.measurable_line i)))).mul
    ((h.measurable_density i).comp ((h.measurable_crossTime l i).prodMk measurable_id))

theorem integrable_crossWeight (l : ℝ × ℝ) (i : ι) : Integrable (F.crossWeight l i) := by
  obtain ⟨B, hB, hle⟩ := h.bound i
  refine hB.mono' (h.measurable_crossWeight l i).aestronglyMeasurable (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs, Field.crossWeight, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((hle u).1 _)
  rcases Real.sign_apply_eq (l.2 - (F.line i u).2) with e | e | e <;> simp [e]

end IsFlat

end Field

end Jacobi.Strands.Sweep

end
