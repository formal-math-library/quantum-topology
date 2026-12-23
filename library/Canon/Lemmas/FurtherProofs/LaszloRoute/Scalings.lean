/-
Horizontal curves of the connection of Tsuchiya, Ueno and Yamada are known from their lines.
-/
import Canon.QuantumRep.SUn.Vacua
import Mathlib.Topology.UnitInterval

/-!
# Scalings of horizontal curves of vacua

A curve of vacua is horizontal for the projective connection after scaling by numbers, and this
can be tested near each time: local scalings are glued along the line of times by factors
`exp (α + β t)`.  Near a time where the vacua have a frame that the connection moves by one number,
two horizontal curves that give the same line at one time give the same line at all times.

## Main results

* `LaszloRoute.exists_scaling`: local scalings are glued.
* `LaszloRoute.exists_eq_smul`: horizontal curves with one common line have the same lines.
-/

noncomputable section

open scoped MatrixGroups Topology
open FlatConnection QuantumRep.SUn Filter Set

namespace LaszloRoute

variable {g N : ℕ} {hN : 2 ≤ N} {K : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}

/-- The condition of the connection of Tsuchiya, Ueno and Yamada on a curve `Φ` of vacua over the
path `c`, at the time `t`. -/
def IsHorizontalAt (hN : 2 ≤ N) (K : ℕ) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ))
    (Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)) (t : ℝ) : Prop :=
  (Φ t ∈ vacuaFibre hN K (c t) ∧ Φ t ≠ 0) ∧
    (∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v ∧
      ℓ.IsExpansionAtZero fun s => v (Complex.I + s)) ∧
    ∀ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ), IsVectorFieldLift c t v →
      ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) →
        ∃ a : ℂ, ∀ u, HasDerivAt (fun τ => Φ τ u)
          (Φ t (vectorFieldOperator hN K ℓ u) + a * Φ t u) t

/-- A curve of vacua is horizontal when it is so at every time. -/
theorem isWZWHorizontal_iff {Φ : ℝ → Module.Dual ℂ (vacuumModule hN K)} :
    IsWZWHorizontal hN K c Φ ↔ ∀ t, IsHorizontalAt hN K c Φ t :=
  forall_and.symm

variable {Φ Φ' Φ'' : ℝ → Module.Dual ℂ (vacuumModule hN K)} {t : ℝ}

/-- A curve that is horizontal at one time has a derivative there at each vector. -/
theorem IsHorizontalAt.differentiableAt (h : IsHorizontalAt hN K c Φ t)
    (u : vacuumModule hN K) : DifferentiableAt ℝ (fun τ => Φ τ u) t := by
  obtain ⟨-, ⟨v, ℓ, hv, hℓ⟩, h⟩ := h
  obtain ⟨a, ha⟩ := h v ℓ hv hℓ
  exact (ha u).differentiableAt

/-- Multiples of a horizontal curve by differentiable numbers are horizontal. -/
theorem IsHorizontalAt.smul (h : IsHorizontalAt hN K c Φ t) {b : ℝ → ℂ}
    (hb : DifferentiableAt ℝ b t) (hb₀ : b t ≠ 0) :
    IsHorizontalAt hN K c (fun τ => b τ • Φ τ) t := by
  refine ⟨⟨Submodule.smul_mem _ _ h.1.1, smul_ne_zero hb₀ h.1.2⟩, h.2.1, fun v ℓ hv hℓ => ?_⟩
  obtain ⟨a, ha⟩ := h.2.2 v ℓ hv hℓ
  refine ⟨a + deriv b t / b t, fun u => (hb.hasDerivAt.mul (ha u)).congr_deriv ?_⟩
  simp only [LinearMap.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- A curve that follows one horizontal curve before the time `t` and another after it is
horizontal at `t` when the two have the same value and the same derivative there. -/
theorem IsHorizontalAt.glue (h : IsHorizontalAt hN K c Φ t) (h' : IsHorizontalAt hN K c Φ' t)
    (heq : Φ t = Φ' t) (hd : ∀ u, deriv (fun τ => Φ τ u) t = deriv (fun τ => Φ' τ u) t)
    (hle : Φ'' =ᶠ[𝓝[≤] t] Φ) (hge : Φ'' =ᶠ[𝓝[≥] t] Φ') : IsHorizontalAt hN K c Φ'' t := by
  have h₀ : Φ'' t = Φ t := hle.eq_of_nhdsWithin self_mem_Iic
  refine ⟨h₀ ▸ h.1, h.2.1, fun v ℓ hv hℓ => ?_⟩
  obtain ⟨a, ha⟩ := h.2.2 v ℓ hv hℓ
  refine ⟨a, fun u => ?_⟩
  have h₁ : HasDerivWithinAt (fun τ => Φ'' τ u)
      (Φ'' t (vectorFieldOperator hN K ℓ u) + a * Φ'' t u) (Iic t) t := by
    rw [h₀]
    exact (ha u).hasDerivWithinAt.congr_of_eventuallyEq
      (hle.mono fun τ hτ => congrArg (· u) hτ) (congrArg (· u) h₀)
  have h₂ : HasDerivWithinAt (fun τ => Φ'' τ u)
      (Φ'' t (vectorFieldOperator hN K ℓ u) + a * Φ'' t u) (Ici t) t := by
    rw [h₀, ← (ha u).deriv, hd u]
    exact (h'.differentiableAt u).hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      (hge.mono fun τ hτ => congrArg (· u) hτ) (congrArg (· u) (h₀.trans heq))
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := t)]
  exact h₁.union h₂

/-- Two horizontal curves with the same line at one time have the same value and derivative there
after one of them is multiplied by `exp (α + β t)`. -/
theorem IsHorizontalAt.exists_exp (h : IsHorizontalAt hN K c Φ t)
    (h' : IsHorizontalAt hN K c Φ' t) (hr : ∃ r : ℂ, Φ t = r • Φ' t) :
    ∃ α β : ℂ, Φ t = Complex.exp (α + β * t) • Φ' t ∧ ∀ u,
      deriv (fun τ => Φ τ u) t = deriv (fun τ : ℝ => (Complex.exp (α + β * τ) • Φ' τ) u) t := by
  obtain ⟨r, hr⟩ := hr
  have hr₀ : r ≠ 0 := by
    rintro rfl
    exact h.1.2 (by simpa using hr)
  obtain ⟨v, ℓ, hv, hℓ⟩ := h.2.1
  obtain ⟨a, ha⟩ := h.2.2 v ℓ hv hℓ
  obtain ⟨a', ha'⟩ := h'.2.2 v ℓ hv hℓ
  have hexp : Complex.exp (Complex.log r - (a - a') * t + (a - a') * t) = r := by
    rw [sub_add_cancel, Complex.exp_log hr₀]
  refine ⟨Complex.log r - (a - a') * t, a - a', by rw [hexp, hr], fun u => ?_⟩
  have h₁ : HasDerivAt (fun τ : ℝ => Complex.exp (Complex.log r - (a - a') * t + (a - a') * τ))
      (r * (a - a')) t := by
    have := (((hasDerivAt_id t).ofReal_comp.const_mul (a - a')).const_add
      (Complex.log r - (a - a') * t)).cexp
    simpa [Complex.exp_log hr₀] using this
  refine (ha u).deriv.trans ((h₁.mul (ha' u)).congr_deriv ?_).deriv.symm
  rw [hexp, hr]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The condition at one time depends on the curve near that time only. -/
theorem IsHorizontalAt.congr (h : IsHorizontalAt hN K c Φ t) (he : Φ' =ᶠ[𝓝 t] Φ) :
    IsHorizontalAt hN K c Φ' t :=
  h.glue h rfl (fun _ => rfl) (he.filter_mono nhdsWithin_le_nhds)
    (he.filter_mono nhdsWithin_le_nhds)

variable {Ψ : ℝ → Module.Dual ℂ (vacuumModule hN K)}

/-- Scalings that are horizontal on two intervals with a common end are glued. -/
theorem exists_scaling_join {x y z : ℝ} {a b : ℝ → ℂ}
    (ha : ∀ t ∈ Icc x y, IsHorizontalAt hN K c (fun τ => a τ • Ψ τ) t)
    (hb : ∀ t ∈ Icc y z, IsHorizontalAt hN K c (fun τ => b τ • Ψ τ) t) (hxy : x ≤ y)
    (hyz : y ≤ z) :
    ∃ d : ℝ → ℂ, ∀ t ∈ Icc x z, IsHorizontalAt hN K c (fun τ => d τ • Ψ τ) t := by
  have hy := ha y ⟨hxy, le_rfl⟩
  have hy' := hb y ⟨le_rfl, hyz⟩
  obtain ⟨α, β, h₀, hd⟩ := hy.exists_exp hy' ⟨a y / b y, by
    rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul hy'.1.2)]⟩
  have hexp (t : ℝ) : DifferentiableAt ℝ (fun τ : ℝ => Complex.exp (α + β * τ)) t := by
    fun_prop
  refine ⟨fun τ => if τ ≤ y then a τ else Complex.exp (α + β * τ) * b τ, fun t ht => ?_⟩
  rcases lt_trichotomy t y with hty | rfl | hty
  · refine (ha t ⟨ht.1, hty.le⟩).congr ?_
    filter_upwards [eventually_lt_nhds hty] with τ hτ
    rw [if_pos hτ.le]
  · refine hy.glue (hy'.smul (hexp t) (Complex.exp_ne_zero _)) h₀ hd ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      rw [if_pos (mem_Iic.1 hτ)]
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      rcases eq_or_lt_of_le (mem_Ici.1 hτ) with rfl | hτ
      · simpa using h₀
      · rw [if_neg hτ.not_ge, mul_smul]
  · refine ((hb t ⟨hty.le, ht.2⟩).smul (hexp t) (Complex.exp_ne_zero _)).congr ?_
    filter_upwards [eventually_gt_nhds hty] with τ hτ
    rw [if_neg hτ.not_ge, mul_smul]

/-- Local scalings are glued on every compact interval. -/
theorem exists_scaling_Icc
    (h : ∀ t₀, ∃ a : ℝ → ℂ, ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN K c (fun τ => a τ • Ψ τ) t)
    {x z : ℝ} (hxz : x ≤ z) :
    ∃ d : ℝ → ℂ, ∀ t ∈ Icc x z, IsHorizontalAt hN K c (fun τ => d τ • Ψ τ) t := by
  choose a ha using h
  choose U hU using fun t₀ => eventually_nhds_iff.1 (ha t₀)
  obtain ⟨s, hs₀, hs, ⟨m, hm⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hxz
    (c := fun t₀ => Subtype.val ⁻¹' U t₀) (fun t₀ => (hU t₀).2.1.preimage continuous_subtype_val)
    fun t _ => mem_iUnion.2 ⟨t, (hU t).2.2⟩
  have key (n : ℕ) : ∃ d : ℝ → ℂ, ∀ t ∈ Icc x (s n),
      IsHorizontalAt hN K c (fun τ => d τ • Ψ τ) t := by
    induction n with
    | zero =>
      refine ⟨a x, fun t ht => ?_⟩
      obtain rfl : t = x := le_antisymm (by simpa [hs₀] using ht.2) ht.1
      exact (hU t).1 t (hU t).2.2
    | succ n ih =>
      obtain ⟨d, hd⟩ := ih
      obtain ⟨i, hi⟩ := hc n
      refine exists_scaling_join hd (b := a i) (fun t ht => (hU i).1 t ?_) (s n).2.1
        (hs n.le_succ)
      exact hi (a := ⟨t, (s n).2.1.trans ht.1, ht.2.trans (s (n + 1)).2.2⟩) ht
  simpa [hm m le_rfl] using key m

/-- A sequence over the integers with given differences. -/
theorem exists_sub_eq (α : ℤ → ℂ) : ∃ A : ℤ → ℂ, ∀ n, A (n + 1) = A n + α n := by
  refine ⟨fun n => ∑ i ∈ Finset.Ico 0 n, α i - ∑ i ∈ Finset.Ico n 0, α i, fun n => ?_⟩
  dsimp only
  rcases le_or_gt 0 n with hn | hn
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.Ico_eq_empty_of_le (by omega : (0 : ℤ) ≤ n + 1),
      ← Finset.insert_Ico_right_eq_Ico_add_one hn, Finset.sum_insert (by simp)]
    simp [add_comm]
  · rw [Finset.Ico_eq_empty_of_le hn.le, Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ 0),
      ← Finset.insert_Ico_add_one_left_eq_Ico hn, Finset.sum_insert (by simp)]
    simp

/-- **Local scalings of a curve of vacua are glued**: if near every time some multiples of `Ψ`
satisfy the condition of the projective connection, then some multiples of `Ψ`, by numbers of
which none is zero, are horizontal along the whole path. -/
theorem exists_scaling
    (h : ∀ t₀, ∃ a : ℝ → ℂ, ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN K c (fun τ => a τ • Ψ τ) t) :
    ∃ a : ℝ → ℂ, (∀ t, a t ≠ 0) ∧ IsWZWHorizontal hN K c fun t => a t • Ψ t := by
  have hI (n : ℤ) : ∃ d : ℝ → ℂ, ∀ t ∈ Icc (n : ℝ) (n + 1),
      IsHorizontalAt hN K c (fun τ => d τ • Ψ τ) t :=
    exists_scaling_Icc h (by linarith)
  choose b hb using hI
  have hl (n : ℤ) : IsHorizontalAt hN K c (fun τ => b n τ • Ψ τ) (n + 1 : ℤ) :=
    hb n _ (by push_cast; constructor <;> linarith)
  have hr (n : ℤ) : IsHorizontalAt hN K c (fun τ => b n τ • Ψ τ) n :=
    hb n _ (by constructor <;> linarith)
  have hj (n : ℤ) := (hl n).exists_exp (hr (n + 1)) ⟨b n (n + 1 : ℤ) / b (n + 1) (n + 1 : ℤ), by
    rw [smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (hr (n + 1)).1.2)]⟩
  choose α β h₀ hd using hj
  obtain ⟨A, hA⟩ := exists_sub_eq α
  obtain ⟨B, hB⟩ := exists_sub_eq β
  have hexp (n : ℤ) (t : ℝ) :
      DifferentiableAt ℝ (fun τ : ℝ => Complex.exp (A n + B n * τ)) t := by
    fun_prop
  have hmul (n : ℤ) (τ : ℝ) : Complex.exp (A (n + 1) + B (n + 1) * τ) =
      Complex.exp (A n + B n * τ) * Complex.exp (α n + β n * τ) := by
    rw [hA, hB, ← Complex.exp_add]
    ring_nf
  have key : ∀ t, IsHorizontalAt hN K c
      (fun τ => (Complex.exp (A ⌊τ⌋ + B ⌊τ⌋ * τ) * b ⌊τ⌋ τ) • Ψ τ) t := fun t => by
    rcases eq_or_lt_of_le (Int.floor_le t) with ht | ht
    · obtain ⟨n, hn⟩ : ∃ n : ℤ, ⌊t⌋ = n + 1 := ⟨⌊t⌋ - 1, by ring⟩
      obtain rfl : t = (n + 1 : ℤ) := by rw [← hn, ht]
      have h₁ := (hl n).smul (hexp n _) (Complex.exp_ne_zero _)
      have h₂ := (hr (n + 1)).smul (hexp (n + 1) _) (Complex.exp_ne_zero _)
      have he : Complex.exp (A n + B n * ((n + 1 : ℤ) : ℝ)) • b n (n + 1 : ℤ) • Ψ (n + 1 : ℤ) =
          Complex.exp (A (n + 1) + B (n + 1) * ((n + 1 : ℤ) : ℝ)) •
            b (n + 1) (n + 1 : ℤ) • Ψ (n + 1 : ℤ) := by
        rw [hmul, mul_smul, ← h₀]
      refine h₁.glue h₂ he (fun u => ?_) ?_ ?_
      · have h₃ := ((hr (n + 1)).smul (b := fun τ : ℝ => Complex.exp (α n + β n * τ))
          (by fun_prop) (Complex.exp_ne_zero _)).differentiableAt u
        simp_rw [hmul, mul_smul]
        refine ((hexp n _).hasDerivAt.mul ((hl n).differentiableAt u).hasDerivAt).deriv.trans
          (((hexp n _).hasDerivAt.mul h₃.hasDerivAt).deriv.trans ?_).symm
        rw [hd, h₀]
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (lt_mem_nhds (by push_cast; linarith : (n : ℝ) < (n + 1 : ℤ)))] with τ h₃ h₄
        rcases eq_or_lt_of_le (mem_Iic.1 h₃) with rfl | h₃
        · rw [Int.floor_intCast, he, mul_smul]
        · rw [Int.floor_eq_iff.2 ⟨h₄.le, by simpa using h₃⟩, mul_smul]
      · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (by linarith : ((n + 1 : ℤ) : ℝ) < (n + 1 : ℤ) + 1))] with τ h₃ h₄
        rw [Int.floor_eq_iff.2 ⟨h₃, h₄⟩, mul_smul]
    · refine ((hb ⌊t⌋ t ⟨ht.le, (Int.lt_floor_add_one t).le⟩).smul (hexp ⌊t⌋ t)
        (Complex.exp_ne_zero _)).congr ?_
      filter_upwards [eventually_gt_nhds ht, eventually_lt_nhds (Int.lt_floor_add_one t)]
        with τ h₁ h₂
      rw [Int.floor_eq_iff.2 ⟨h₁.le, h₂⟩, mul_smul]
  exact ⟨_, fun t => left_ne_zero_of_smul (key t).1.2, isWZWHorizontal_iff.2 key⟩

/-- At the time `t` the curves `F` give a basis of the vacua, which the connection moves by one
number. -/
def IsFrameAt (hN : 2 ≤ N) (K : ℕ) (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) {d : ℕ}
    (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)) (t : ℝ) : Prop :=
  LinearIndependent ℂ (fun i => F i t) ∧
    vacuaFibre hN K (c t) ≤ Submodule.span ℂ (range fun i => F i t) ∧
    ∃ (v : ℂ → ℂ) (ℓ : LaurentSeries ℂ) (a : ℂ), IsVectorFieldLift c t v ∧
      ℓ.IsExpansionAtZero (fun s => v (Complex.I + s)) ∧ ∀ i u, HasDerivAt (fun τ => F i τ u)
        (F i t (vectorFieldOperator hN K ℓ u) + a * F i t u) t

/-- Independent linear forms have a dual system of vectors. -/
theorem exists_dual_system {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ}
    {f : Fin d → Module.Dual ℂ V} (hf : LinearIndependent ℂ f) :
    ∃ u : Fin d → V, ∀ i j, f i (u j) = if i = j then 1 else 0 := by
  have hs : LinearMap.range (LinearMap.pi f) = ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    refine hφ ((Pi.basisFun ℂ (Fin d)).ext fun i => ?_)
    refine Fintype.linearIndependent_iff.1 hf (fun i => φ (Pi.basisFun ℂ _ i))
      (LinearMap.ext fun u => ?_) i
    have : φ (LinearMap.pi f u) = 0 := hφ' ⟨u, rfl⟩
    rw [← (Pi.basisFun ℂ (Fin d)).sum_repr (LinearMap.pi f u), map_sum] at this
    simpa [mul_comm] using this
  choose u hu using fun j : Fin d => LinearMap.range_eq_top.1 hs (Pi.single j 1)
  exact ⟨u, fun i j => by simpa [Pi.single_apply] using congrFun (hu j) i⟩

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {d : ℕ} {F : Fin d → ℝ → Module.Dual ℂ V}
  {φ : ℝ → Module.Dual ℂ V}

/-- A curve of linear forms in the spans of a frame has differentiable coordinates. -/
theorem exists_differentiable_coordinates {t₀ : ℝ} (hF : LinearIndependent ℂ fun i => F i t₀)
    (hFd : ∀ᶠ t in 𝓝 t₀, ∀ i u, DifferentiableAt ℝ (fun τ => F i τ u) t)
    (hφd : ∀ᶠ t in 𝓝 t₀, ∀ u, DifferentiableAt ℝ (fun τ => φ τ u) t)
    (hφ : ∀ᶠ t in 𝓝 t₀, φ t ∈ Submodule.span ℂ (range fun i => F i t)) :
    ∃ x : ℝ → Fin d → ℂ, ∀ᶠ t in 𝓝 t₀, φ t = ∑ i, x t i • F i t ∧
      ∀ i, DifferentiableAt ℝ (fun τ => x τ i) t := by
  obtain ⟨u, hu⟩ := exists_dual_system hF
  have hd (F' : Fin d → ℝ → Module.Dual ℂ V) {t : ℝ}
      (h : ∀ i u, DifferentiableAt ℝ (fun τ => F' i τ u) t) :
      DifferentiableAt ℝ (fun τ => (Matrix.of fun j i => F' i τ (u j)).det) t := by
    simp_rw [Matrix.det_apply', Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (DifferentiableAt.fun_finsetProd fun i _ => h i (u (σ i))).const_mul _
  let M (τ : ℝ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun j i => F i τ (u j)
  let x (τ : ℝ) (i : Fin d) : ℂ := (M τ).cramer (fun j => φ τ (u j)) i / (M τ).det
  have hM : ∀ᶠ t in 𝓝 t₀, (M t).det ≠ 0 := by
    refine (hd F hFd.self_of_nhds).continuousAt.eventually_ne ?_
    have : (Matrix.of fun j i => F i t₀ (u j)) = 1 := by
      ext j i
      simp [hu, Matrix.one_apply, eq_comm]
    rw [this]
    simp
  refine ⟨x, ?_⟩
  filter_upwards [hφ, hFd, hφd, hM] with t h₁ h₂ h₃ h₄
  constructor
  · obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 h₁
    have hm : (fun j => φ t (u j)) = (M t).mulVec y := by
      ext j
      simp [← hy, M, Matrix.mulVec, dotProduct, mul_comm]
    have : x t = y := by
      ext i
      simp only [x]
      rw [hm, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
        mul_div_cancel_left₀ _ h₄]
    rw [this, hy]
  · intro i
    have he (τ : ℝ) : (M τ).cramer (fun j => φ τ (u j)) i =
        (Matrix.of fun j i' => Function.update F i φ i' τ (u j)).det := by
      rw [Matrix.cramer_apply]
      congr 1
      ext j i'
      rcases eq_or_ne i' i with rfl | hi
      · simp
      · simp [hi, M]
    simp only [x, he]
    refine (hd _ fun i' u => ?_).fun_div (hd F h₂) h₄
    rcases eq_or_ne i' i with rfl | hi
    · simpa using h₃ u
    · simpa [hi] using h₂ i' u

/-- If an operator moves a frame and a curve of linear forms, each up to a number, then the
coordinates of the curve move by the difference of the two numbers. -/
theorem hasDerivAt_coordinates {t : ℝ} (hF : LinearIndependent ℂ fun i => F i t)
    {x : ℝ → Fin d → ℂ} (hx : ∀ᶠ τ in 𝓝 t, φ τ = ∑ i, x τ i • F i τ)
    (hxd : ∀ i, DifferentiableAt ℝ (fun τ => x τ i) t) {D : V → V} {a b : ℂ}
    (ha : ∀ i u, HasDerivAt (fun τ => F i τ u) (F i t (D u) + a * F i t u) t)
    (hb : ∀ u, HasDerivAt (fun τ => φ τ u) (φ t (D u) + b * φ t u) t) (i : Fin d) :
    HasDerivAt (fun τ => x τ i) ((b - a) * x t i) t := by
  refine (hxd i).hasDerivAt.congr_deriv (sub_eq_zero.1 ?_)
  refine Fintype.linearIndependent_iff.1 hF
    (fun i => deriv (fun τ => x τ i) t - (b - a) * x t i) (LinearMap.ext fun w => ?_) i
  have h₁ := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => (hxd i).hasDerivAt.mul (ha i w)
  have h₂ := (h₁.congr_of_eventuallyEq (f₁ := fun τ => φ τ w)
    (hx.mono fun τ hτ => by simp [hτ])).unique (hb w)
  rw [hx.self_of_nhds] at h₂
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
    Finset.mul_sum, ← Finset.sum_add_distrib] at h₂ ⊢
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h₂
  rw [← h₂]
  exact Finset.sum_congr rfl fun i _ => by ring

end Coordinates

/-- The coordinates of a horizontal curve in a frame move by one number. -/
theorem exists_coordinates {d : ℕ} {F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)} {t₀ : ℝ}
    (hF : ∀ᶠ t in 𝓝 t₀, IsFrameAt hN K c F t) (hΦ : ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN K c Φ t) :
    ∃ x : ℝ → Fin d → ℂ, ∀ᶠ t in 𝓝 t₀, Φ t = ∑ i, x t i • F i t ∧
      ∃ β : ℂ, ∀ i, HasDerivAt (fun τ => x τ i) (β * x t i) t := by
  obtain ⟨x, hx⟩ := exists_differentiable_coordinates hF.self_of_nhds.1
    (hF.mono fun t ⟨_, _, _, _, _, _, _, h⟩ i u => (h i u).differentiableAt)
    (hΦ.mono fun t => IsHorizontalAt.differentiableAt) ((hF.and hΦ).mono fun t h => h.1.2.1 h.2.1.1)
  refine ⟨x, ?_⟩
  filter_upwards [hx, hx.eventually_nhds, hF, hΦ] with t h₁ h₂ h₃ h₄
  obtain ⟨v, ℓ, a, hv, hℓ, ha⟩ := h₃.2.2
  obtain ⟨b, hb⟩ := h₄.2.2 v ℓ hv hℓ
  exact ⟨h₁.1, b - a, hasDerivAt_coordinates h₃.1 (h₂.mono fun _ => And.left) h₁.2 ha hb⟩

/-- The line of a horizontal curve has constant coordinates in a frame. -/
theorem exists_constant_coordinates {d : ℕ} {F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)}
    {t₀ : ℝ} (hF : ∀ᶠ t in 𝓝 t₀, IsFrameAt hN K c F t)
    (hΦ : ∀ᶠ t in 𝓝 t₀, IsHorizontalAt hN K c Φ t) :
    ∃ y : Fin d → ℂ, ∀ᶠ t in 𝓝 t₀, ∃ r : ℂ, r ≠ 0 ∧ Φ t = r • ∑ i, y i • F i t := by
  obtain ⟨x, hx⟩ := exists_coordinates hF hΦ
  obtain ⟨i, hi⟩ : ∃ i, x t₀ i ≠ 0 := by
    by_contra! h
    exact hΦ.self_of_nhds.1.2 (by simp [hx.self_of_nhds.1, h])
  have hi' : ∀ᶠ t in 𝓝 t₀, x t i ≠ 0 := by
    obtain ⟨β, hβ⟩ := hx.self_of_nhds.2
    exact (hβ i).continuousAt.eventually_ne hi
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hx.and hi')
  refine ⟨fun j => x t₀ j / x t₀ i, ?_⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hε] with t ht
  refine ⟨x t i, (hball t ht).2, ?_⟩
  have hj (j : Fin d) : x t j / x t i = x t₀ j / x t₀ i := by
    have hd : ∀ τ ∈ Metric.ball t₀ ε, HasDerivAt (fun τ => x τ j / x τ i) 0 τ := fun τ hτ => by
      obtain ⟨⟨-, β, hβ⟩, h⟩ := hball τ hτ
      refine ((hβ j).div (hβ i) h).congr_deriv ?_
      rw [div_eq_zero_iff]
      left
      ring
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t₀ ε).isPreconnected
      (fun τ hτ => (hd τ hτ).differentiableAt.differentiableWithinAt) (fun τ hτ => (hd τ hτ).deriv)
      ht (Metric.mem_ball_self hε)
  rw [(hball t ht).1.1, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← hj, mul_div_cancel₀ _ (hball t ht).2]

/-- **Horizontal curves that give the same line at one time give the same line at all times**, when
near every time the vacua have a frame that the connection moves by one number. -/
theorem exists_eq_smul
    (hF : ∀ t₀, ∃ (d : ℕ) (F : Fin d → ℝ → Module.Dual ℂ (vacuumModule hN K)),
      ∀ᶠ t in 𝓝 t₀, IsFrameAt hN K c F t)
    (h : IsWZWHorizontal hN K c Φ) (h' : IsWZWHorizontal hN K c Φ') {t₀ : ℝ}
    (h₀ : ∃ b : ℂ, Φ t₀ = b • Φ' t₀) (t : ℝ) : ∃ b : ℂ, b ≠ 0 ∧ Φ t = b • Φ' t := by
  let P (t : ℝ) : Prop := ∃ b : ℂ, b ≠ 0 ∧ Φ t = b • Φ' t
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun s => by
    obtain ⟨d, F, hF⟩ := hF s
    obtain ⟨y, hy⟩ := exists_constant_coordinates hF (.of_forall (isWZWHorizontal_iff.1 h))
    obtain ⟨y', hy'⟩ := exists_constant_coordinates hF (.of_forall (isWZWHorizontal_iff.1 h'))
    have key : ∀ᶠ t in 𝓝 s, P t ↔ ∃ b : ℂ, b ≠ 0 ∧ y = b • y' := by
      filter_upwards [hF, hy, hy'] with t h₁ ⟨r, hr, h₂⟩ ⟨r', hr', h₃⟩
      constructor
      · rintro ⟨b, hb, h₄⟩
        refine ⟨b * r' / r, by positivity, funext fun i => ?_⟩
        have := Fintype.linearIndependent_iff.1 h₁.1 (fun i => r * y i - b * r' * y' i) (by
          rw [h₂, h₃, smul_smul, ← sub_eq_zero, Finset.smul_sum, Finset.smul_sum,
            ← Finset.sum_sub_distrib] at h₄
          simpa only [smul_smul, ← sub_smul] using h₄) i
        rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hr]
        linear_combination this
      · rintro ⟨b, hb, rfl⟩
        refine ⟨r * b / r', by positivity, ?_⟩
        rw [h₂, h₃, smul_smul, div_mul_cancel₀ _ hr', mul_smul, Finset.smul_sum (r := b)]
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
    filter_upwards [key] with t ht
    exact propext (ht.trans key.self_of_nhds.symm)
  refine (hP.apply_eq_of_preconnectedSpace t t₀).mpr ?_
  obtain ⟨b, hb⟩ := h₀
  exact ⟨b, fun h₀ => (h.1 t₀).2 (by rw [hb, h₀, zero_smul]), hb⟩

end LaszloRoute

end
