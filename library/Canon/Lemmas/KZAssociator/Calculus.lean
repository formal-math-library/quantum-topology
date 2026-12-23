import Canon.Lemmas.RingTheory.GradedCompletion
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Calculus for functions with values in a graded completion

This file collects the analytic tools of the Knizhnik–Zamolodchikov proof track. They are stated
for an arbitrary complex algebra `A` with a multiplicative family of subspaces `𝒜 d`; no topology
on `A` is used.

* **Weak calculus.** A function `f : 𝕜 → M` into a complex vector space is weakly differentiable
  at `x` with derivative `f'` (`KZAssociator.WHasDerivAt`) when `ℓ ∘ f` has derivative `ℓ f'` at
  `x` for every linear functional `ℓ`. Weak limits (`KZAssociator.WTendsto`) are defined in the
  same way.
* **Algebra in a graded completion.** Components of products, the inverse of a series with
  constant term `1`, and the one-parameter group `c ↦ exp (c a)` of an element `a` of degree one
  (`KZAssociator.expS`).
* **Calculus in a graded completion.** A function with values in `GradedCompletion 𝒜` is
  differentiated component by component (`KZAssociator.DHasDerivAt`). The file proves the rules
  of differentiation, uniqueness for the linear equation `S' = Ω S`, and the uniqueness of the
  constant in an asymptotic normal form.
-/

namespace KZAssociator

open Filter Topology

section Weak

variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]
variable {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

/-- Two vectors of a complex vector space on which all linear functionals agree are equal. -/
theorem eq_of_forall_dual_eq {m m' : M} (h : ∀ ℓ : M →ₗ[ℂ] ℂ, ℓ m = ℓ m') : m = m' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff ℂ (m - m')).1 fun ℓ => ?_
  rw [map_sub, sub_eq_zero]
  exact h ℓ

/-- A vector lies in a subspace as soon as every linear functional vanishing on the subspace
vanishes on it. -/
theorem mem_of_forall_dual_eq_zero (V : Submodule ℂ M) {m : M}
    (h : ∀ ℓ : M →ₗ[ℂ] ℂ, (∀ v ∈ V, ℓ v = 0) → ℓ m = 0) : m ∈ V := by
  by_contra hm
  obtain ⟨ℓ, hℓm, hℓV⟩ := Submodule.exists_le_ker_of_notMem hm
  exact hℓm (h ℓ fun v hv => hℓV hv)

/-- Coordinates on a finite-dimensional subspace, extended to the whole space: finitely many
vectors `b k` of the subspace and functionals `φ k` on the whole space with
`m = ∑ k, φ k m • b k` for every `m` of the subspace. -/
theorem exists_coordinates (V : Submodule ℂ M) [FiniteDimensional ℂ V] :
    ∃ (n : ℕ) (φ : Fin n → M →ₗ[ℂ] ℂ) (b : Fin n → M), (∀ k, b k ∈ V) ∧
      ∀ m ∈ V, m = ∑ k, φ k m • b k := by
  classical
  let b := Module.finBasis ℂ V
  choose φ hφ using fun k => LinearMap.exists_extend (b.coord k)
  refine ⟨_, φ, fun k => (b k : M), fun k => (b k).2, fun m hm => ?_⟩
  have hφ' : ∀ k (v : V), φ k (v : M) = b.coord k v := fun k v => by
    simpa using congr($(hφ k) v)
  have := b.sum_repr ⟨m, hm⟩
  have h2 := congr(V.subtype $this)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at h2
  refine h2.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
  have h3 := hφ' k ⟨m, hm⟩
  rw [Module.Basis.coord_apply] at h3
  rw [← h3]

/-- Weak differentiability: `f` has weak derivative `f'` at `x` if every linear functional of
`f` is differentiable at `x`, with derivative the same functional of `f'`. -/
def WHasDerivAt (f : 𝕜 → M) (f' : M) (x : 𝕜) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, HasDerivAt (fun y => ℓ (f y)) (ℓ f') x

namespace WHasDerivAt

variable {f g : 𝕜 → M} {f' g' : M} {x : 𝕜}

/-- A constant function has weak derivative zero. -/
theorem const (m : M) (x : 𝕜) : WHasDerivAt (fun _ : 𝕜 => m) 0 x := fun ℓ => by
  simpa using hasDerivAt_const x (ℓ m)

/-- The weak derivative of a sum. -/
theorem add (hf : WHasDerivAt f f' x) (hg : WHasDerivAt g g' x) :
    WHasDerivAt (fun y => f y + g y) (f' + g') x := fun ℓ => by
  simpa using (hf ℓ).fun_add (hg ℓ)

/-- The weak derivative of a difference. -/
theorem sub (hf : WHasDerivAt f f' x) (hg : WHasDerivAt g g' x) :
    WHasDerivAt (fun y => f y - g y) (f' - g') x := fun ℓ => by
  simpa using (hf ℓ).fun_sub (hg ℓ)

/-- The weak derivative of the negative. -/
theorem neg (hf : WHasDerivAt f f' x) : WHasDerivAt (fun y => -f y) (-f') x := fun ℓ => by
  simpa using (hf ℓ).fun_neg

/-- A linear map carries weak derivatives to weak derivatives. -/
theorem linear (φ : M →ₗ[ℂ] N) (hf : WHasDerivAt f f' x) :
    WHasDerivAt (fun y => φ (f y)) (φ f') x := fun ℓ => hf (ℓ.comp φ)

/-- The weak derivative of a constant complex multiple. -/
theorem const_smul (c : ℂ) (hf : WHasDerivAt f f' x) :
    WHasDerivAt (fun y => c • f y) (c • f') x := fun ℓ => by
  simpa using (hf ℓ).const_mul c

/-- Leibniz rule for a scalar function times a weakly differentiable function. -/
theorem smul {c : 𝕜 → ℂ} {c' : ℂ} (hc : HasDerivAt c c' x) (hf : WHasDerivAt f f' x) :
    WHasDerivAt (fun y => c y • f y) (c' • f x + c x • f') x := fun ℓ => by
  simpa using hc.fun_mul (hf ℓ)

/-- The weak derivative of a scalar function times a fixed vector. -/
theorem smul_const {c : 𝕜 → ℂ} {c' : ℂ} (hc : HasDerivAt c c' x) (m : M) :
    WHasDerivAt (fun y => c y • m) (c' • m) x := fun ℓ => by
  simpa using hc.mul_const (ℓ m)

/-- The weak derivative of a finite sum. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → 𝕜 → M} {F' : ι → M}
    (h : ∀ i ∈ s, WHasDerivAt (F i) (F' i) x) :
    WHasDerivAt (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, F' i) x := fun ℓ => by
  simpa using HasDerivAt.fun_sum fun i hi => h i hi ℓ

/-- The weak derivative is unique. -/
theorem unique (hf : WHasDerivAt f f' x) (hg : WHasDerivAt f g' x) : f' = g' :=
  eq_of_forall_dual_eq fun ℓ => (hf ℓ).unique (hg ℓ)

/-- A function that agrees near `x` with a weakly differentiable function has the same weak
derivative. -/
theorem congr_of_eventuallyEq (hf : WHasDerivAt f f' x) (h : g =ᶠ[𝓝 x] f) :
    WHasDerivAt g f' x := fun ℓ =>
  (hf ℓ).congr_of_eventuallyEq (h.mono fun y hy => by simp [hy])

/-- Leibniz rule through a bilinear map when the first factor stays in a finite-dimensional
subspace. -/
theorem bilin (B : M →ₗ[ℂ] N →ₗ[ℂ] P) {g : 𝕜 → N} {g' : N} (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (hf : WHasDerivAt f f' x) (hfV : ∀ y, f y ∈ V) (hf'V : f' ∈ V)
    (hg : WHasDerivAt g g' x) :
    WHasDerivAt (fun y => B (f y) (g y)) (B f' (g x) + B (f x) g') x := by
  intro ℓ
  obtain ⟨n, φ, b, -, hexp⟩ := exists_coordinates V
  have hfun : (fun y => ℓ (B (f y) (g y))) = fun y => ∑ k, φ k (f y) * ℓ (B (b k) (g y)) := by
    funext y
    conv_lhs => rw [hexp (f y) (hfV y)]
    simp [map_sum, LinearMap.sum_apply]
  rw [hfun]
  have hd : HasDerivAt (fun y => ∑ k, φ k (f y) * ℓ (B (b k) (g y)))
      (∑ k, (φ k f' * ℓ (B (b k) (g x)) + φ k (f x) * ℓ (B (b k) g'))) x :=
    HasDerivAt.fun_sum fun k _ => (hf (φ k)).mul (hg (ℓ.comp (B (b k))))
  convert hd using 1
  rw [Finset.sum_add_distrib]
  conv_lhs => rw [hexp f' hf'V, hexp (f x) (hfV x)]
  simp [map_sum, LinearMap.sum_apply]

/-- Chain rule: a weakly differentiable function of a complex variable composed with a scalar
function. -/
theorem scomp {F : ℂ → M} {F' : M} {h : 𝕜 → ℂ} {h' : ℂ} (hF : WHasDerivAt F F' (h x))
    (hh : HasDerivAt h h' x) : WHasDerivAt (fun y => F (h y)) (h' • F') x := fun ℓ => by
  rw [map_smul]
  exact HasDerivAt.scomp x (hF ℓ) hh

end WHasDerivAt

/-- A function whose weak derivative vanishes on an open preconnected set is constant there. -/
theorem eq_of_wHasDerivAt_zero {f : 𝕜 → M} {s : Set 𝕜} (hs : IsOpen s) (hs' : IsPreconnected s)
    (hf : ∀ x ∈ s, WHasDerivAt f 0 x) {x y : 𝕜} (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  refine eq_of_forall_dual_eq fun ℓ => ?_
  have hd : ∀ z ∈ s, HasDerivAt (fun w => ℓ (f w)) 0 z := fun z hz => by simpa using hf z hz ℓ
  exact hs.is_const_of_deriv_eq_zero hs'
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hx hy

/-- Weak convergence: `f` tends weakly to `m` along `l` if every linear functional of `f`
tends to the same functional of `m`. -/
def WTendsto {ι : Type*} (f : ι → M) (l : Filter ι) (m : M) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, Tendsto (fun i => ℓ (f i)) l (𝓝 (ℓ m))

namespace WTendsto

variable {ι : Type*} {l : Filter ι} {f g : ι → M} {m m' : M}

/-- A constant family converges weakly to its value. -/
theorem const (m : M) (l : Filter ι) : WTendsto (fun _ : ι => m) l m := fun _ =>
  tendsto_const_nhds

/-- Weak limits add. -/
theorem add (hf : WTendsto f l m) (hg : WTendsto g l m') :
    WTendsto (fun i => f i + g i) l (m + m') := fun ℓ => by
  simpa using (hf ℓ).add (hg ℓ)

/-- Weak limits subtract. -/
theorem sub (hf : WTendsto f l m) (hg : WTendsto g l m') :
    WTendsto (fun i => f i - g i) l (m - m') := fun ℓ => by
  simpa using (hf ℓ).sub (hg ℓ)

/-- A linear map carries weak limits to weak limits. -/
theorem linear (φ : M →ₗ[ℂ] N) (hf : WTendsto f l m) :
    WTendsto (fun i => φ (f i)) l (φ m) := fun ℓ => hf (ℓ.comp φ)

/-- The weak limit of a convergent scalar family times a weakly convergent family. -/
theorem smul {c : ι → ℂ} {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀)) (hf : WTendsto f l m) :
    WTendsto (fun i => c i • f i) l (c₀ • m) := fun ℓ => by
  simpa using hc.mul (hf ℓ)

/-- The weak limit of a convergent scalar family times a fixed vector. -/
theorem smul_const {c : ι → ℂ} {c₀ : ℂ} (hc : Tendsto c l (𝓝 c₀)) (m : M) :
    WTendsto (fun i => c i • m) l (c₀ • m) := fun ℓ => by
  simpa using hc.mul_const (ℓ m)

/-- The weak limit of a finite sum. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → M} {F' : κ → M}
    (h : ∀ k ∈ s, WTendsto (F k) l (F' k)) :
    WTendsto (fun i => ∑ k ∈ s, F k i) l (∑ k ∈ s, F' k) := fun ℓ => by
  simpa using tendsto_finsetSum s fun k hk => h k hk ℓ

/-- Weak limits along a nontrivial filter are unique. -/
theorem unique [l.NeBot] (hf : WTendsto f l m) (hg : WTendsto f l m') : m = m' :=
  eq_of_forall_dual_eq fun ℓ => tendsto_nhds_unique (hf ℓ) (hg ℓ)

/-- A family eventually equal to a weakly convergent family converges weakly to the same
limit. -/
theorem congr' (hf : WTendsto f l m) (h : g =ᶠ[l] f) : WTendsto g l m := fun ℓ =>
  (hf ℓ).congr' (h.mono fun i hi => by simp [hi])

/-- Weak convergence along a smaller filter. -/
theorem mono_left {l' : Filter ι} (hf : WTendsto f l m) (h : l' ≤ l) : WTendsto f l' m :=
  fun ℓ => (hf ℓ).mono_left h

/-- Weak convergence is preserved by composition with a map of the index types. -/
theorem comp {κ : Type*} {l' : Filter κ} {u : κ → ι} (hf : WTendsto f l m)
    (hu : Tendsto u l' l) : WTendsto (fun k => f (u k)) l' m := fun ℓ => (hf ℓ).comp hu

/-- The weak limit through a bilinear map when the first factor stays in a finite-dimensional
subspace. -/
theorem bilin (B : M →ₗ[ℂ] N →ₗ[ℂ] P) {g : ι → N} {n : N} (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (hf : WTendsto f l m) (hfV : ∀ i, f i ∈ V) (hmV : m ∈ V)
    (hg : WTendsto g l n) : WTendsto (fun i => B (f i) (g i)) l (B m n) := by
  intro ℓ
  obtain ⟨k, φ, b, -, hexp⟩ := exists_coordinates V
  have hfun : (fun i => ℓ (B (f i) (g i))) = fun i => ∑ j, φ j (f i) * ℓ (B (b j) (g i)) := by
    funext i
    conv_lhs => rw [hexp (f i) (hfV i)]
    simp [map_sum, LinearMap.sum_apply]
  have hlim : ℓ (B m n) = ∑ j, φ j m * ℓ (B (b j) n) := by
    conv_lhs => rw [hexp m hmV]
    simp [map_sum, LinearMap.sum_apply]
  rw [hfun, hlim]
  exact tendsto_finsetSum _ fun j _ => (hf (φ j)).mul (hg (ℓ.comp (B (b j))))

end WTendsto

/-- A weakly differentiable function is weakly continuous. -/
theorem WHasDerivAt.wTendsto {f : 𝕜 → M} {f' : M} {x : 𝕜} (hf : WHasDerivAt f f' x) :
    WTendsto f (𝓝 x) (f x) := fun ℓ => (hf ℓ).continuousAt

end Weak

section Ring

open PowerSeries Finset

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
variable {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- If the components of `T` vanish below degree `d`, so do those of `S * T`. -/
theorem component_mul_eq_zero_of_right {S T : GradedCompletion 𝒜} {d : ℕ}
    (hT : ∀ j < d, GradedCompletion.component 𝒜 j T = 0) {n : ℕ} (hn : n < d) :
    GradedCompletion.component 𝒜 n (S * T) = 0 := by
  rw [GradedCompletion.component_mul]
  refine sum_eq_zero fun p hp => ?_
  have : p.1 + p.2 = n := mem_antidiagonal.1 hp
  rw [hT p.2 (by omega), mul_zero]

/-- If the components of `T` vanish below degree `d`, the degree `d` component of `S * T` is
the product of the constant term of `S` with the degree `d` component of `T`. -/
theorem component_mul_of_right {S T : GradedCompletion 𝒜} {d : ℕ}
    (hT : ∀ j < d, GradedCompletion.component 𝒜 j T = 0) :
    GradedCompletion.component 𝒜 d (S * T) =
      GradedCompletion.component 𝒜 0 S * GradedCompletion.component 𝒜 d T := by
  rw [GradedCompletion.component_mul]
  refine (sum_eq_single (0, d) (fun p hp hne => ?_) (fun h => ?_)).trans rfl
  · have h1 : p.1 + p.2 = d := mem_antidiagonal.1 hp
    have h2 : p.2 < d := by
      rcases Nat.lt_or_ge p.2 d with h | h
      · exact h
      · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
    rw [hT p.2 h2, mul_zero]
  · exact absurd (mem_antidiagonal.2 (zero_add d)) h

/-- If the components of `S` vanish below degree `d`, the degree `d` component of `S * T` is
the product of the degree `d` component of `S` with the constant term of `T`. -/
theorem component_mul_of_left {S T : GradedCompletion 𝒜} {d : ℕ}
    (hS : ∀ j < d, GradedCompletion.component 𝒜 j S = 0) :
    GradedCompletion.component 𝒜 d (S * T) =
      GradedCompletion.component 𝒜 d S * GradedCompletion.component 𝒜 0 T := by
  rw [GradedCompletion.component_mul]
  refine (sum_eq_single (d, 0) (fun p hp hne => ?_) (fun h => ?_)).trans rfl
  · have h1 : p.1 + p.2 = d := mem_antidiagonal.1 hp
    have h2 : p.1 < d := by
      rcases Nat.lt_or_ge p.1 d with h | h
      · exact h
      · exact absurd (Prod.ext (by simp; omega) (by simp; omega)) hne
    rw [hS p.1 h2, zero_mul]
  · exact absurd (mem_antidiagonal.2 (add_zero d)) h

variable (𝒜)

/-- The element of the graded completion with prescribed components. -/
noncomputable def ofComponents (f : ℕ → A) (hf : ∀ d, f d ∈ 𝒜 d) : GradedCompletion 𝒜 :=
  ⟨PowerSeries.mk f, fun d => by simpa using hf d⟩

variable {𝒜}

theorem component_ofComponents (f : ℕ → A) (hf : ∀ d, f d ∈ 𝒜 d) (d : ℕ) :
    GradedCompletion.component 𝒜 d (ofComponents 𝒜 f hf) = f d := by
  simp [ofComponents]

/-- A series with constant term `1` times its inverse is `1`. -/
theorem mul_inverse {S : GradedCompletion 𝒜} (h : GradedCompletion.component 𝒜 0 S = 1) :
    S * Ring.inverse S = 1 :=
  Ring.mul_inverse_cancel S (GradedCompletion.isUnit_of_component_zero_eq_one S h)

/-- The inverse of a series with constant term `1`, times the series, is `1`. -/
theorem inverse_mul {S : GradedCompletion 𝒜} (h : GradedCompletion.component 𝒜 0 S = 1) :
    Ring.inverse S * S = 1 :=
  Ring.inverse_mul_cancel S (GradedCompletion.isUnit_of_component_zero_eq_one S h)

/-- The constant term of the inverse of a series with constant term `1` is `1`. -/
theorem component_zero_inverse {S : GradedCompletion 𝒜}
    (h : GradedCompletion.component 𝒜 0 S = 1) :
    GradedCompletion.component 𝒜 0 (Ring.inverse S) = 1 := by
  have h1 := congr(GradedCompletion.component 𝒜 0 $(mul_inverse h))
  rwa [GradedCompletion.component_zero_mul, h, one_mul, GradedCompletion.component_zero_one]
    at h1

/-- Components of a product with a degree one element on the left. -/
theorem component_ofHomogeneous_one_mul (a : 𝒜 1) (S : GradedCompletion 𝒜) (n : ℕ) :
    GradedCompletion.component 𝒜 (n + 1) (GradedCompletion.ofHomogeneous 𝒜 1 a * S) =
      a * GradedCompletion.component 𝒜 n S := by
  rw [GradedCompletion.component_mul]
  refine (sum_eq_single (1, n) (fun p hp hne => ?_) (fun h => ?_)).trans ?_
  · rw [GradedCompletion.component_ofHomogeneous, if_neg, zero_mul]
    intro h1
    exact hne (Prod.ext h1 (by have := mem_antidiagonal.1 hp; simp; omega))
  · exact absurd (mem_antidiagonal.2 (add_comm 1 n)) h
  · rw [GradedCompletion.component_ofHomogeneous, if_pos rfl]

/-- The constant term of a product with a degree one element on the left vanishes. -/
theorem component_zero_ofHomogeneous_one_mul (a : 𝒜 1) (S : GradedCompletion 𝒜) :
    GradedCompletion.component 𝒜 0 (GradedCompletion.ofHomogeneous 𝒜 1 a * S) = 0 := by
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_ofHomogeneous,
    if_neg (by norm_num), zero_mul]

/-- Components of a product with a degree one element on the right. -/
theorem component_mul_ofHomogeneous_one (a : 𝒜 1) (S : GradedCompletion 𝒜) (n : ℕ) :
    GradedCompletion.component 𝒜 (n + 1) (S * GradedCompletion.ofHomogeneous 𝒜 1 a) =
      GradedCompletion.component 𝒜 n S * a := by
  rw [GradedCompletion.component_mul]
  refine (sum_eq_single (n, 1) (fun p hp hne => ?_) (fun h => ?_)).trans ?_
  · rw [GradedCompletion.component_ofHomogeneous, if_neg, mul_zero]
    intro h1
    exact hne (Prod.ext (by have := mem_antidiagonal.1 hp; simp; omega) h1)
  · exact absurd (mem_antidiagonal.2 (show (n, 1).1 + (n, 1).2 = n + 1 from rfl)) h
  · rw [GradedCompletion.component_ofHomogeneous, if_pos rfl]

/-- The constant term of a product with a degree one element on the right vanishes. -/
theorem component_zero_mul_ofHomogeneous_one (a : 𝒜 1) (S : GradedCompletion 𝒜) :
    GradedCompletion.component 𝒜 0 (S * GradedCompletion.ofHomogeneous 𝒜 1 a) = 0 := by
  rw [GradedCompletion.component_zero_mul, GradedCompletion.component_ofHomogeneous,
    if_neg (by norm_num), mul_zero]

end Ring

section Exp

open PowerSeries Finset

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
variable {𝒜 : ℕ → Submodule K A} [SetLike.GradedMonoid 𝒜]

/-- Powers of an element of degree one are homogeneous. -/
theorem pow_mem_graded_one (a : 𝒜 1) (d : ℕ) : (a : A) ^ d ∈ 𝒜 d := by
  have h := SetLike.pow_mem_graded d a.2
  rwa [smul_eq_mul, mul_one] at h

/-- The exponential series `exp (c a) = ∑ (c ^ d / d!) a ^ d` of a multiple of an element `a`
of degree one. -/
noncomputable def expS (a : 𝒜 1) (c : K) : GradedCompletion 𝒜 :=
  ofComponents 𝒜 (fun d => ((d.factorial : K)⁻¹ * c ^ d) • (a : A) ^ d) fun d =>
    Submodule.smul_mem _ _ (pow_mem_graded_one a d)

theorem component_expS (a : 𝒜 1) (c : K) (d : ℕ) :
    GradedCompletion.component 𝒜 d (expS a c) = ((d.factorial : K)⁻¹ * c ^ d) • (a : A) ^ d :=
  component_ofComponents _ _ d

/-- `exp (0 a) = 1`. -/
theorem expS_zero (a : 𝒜 1) : expS a (0 : K) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_expS, GradedCompletion.component_one]
  rcases d with _ | d
  · simp
  · simp

/-- `exp ((c + c') a) = exp (c a) * exp (c' a)`. -/
theorem expS_add [CharZero K] (a : 𝒜 1) (c c' : K) :
    expS a (c + c') = expS a c * expS a c' := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, component_expS]
  have h1 : ∀ p ∈ antidiagonal n, GradedCompletion.component 𝒜 p.1 (expS a c) *
      GradedCompletion.component 𝒜 p.2 (expS a c') =
      (((p.1.factorial : K)⁻¹ * c ^ p.1) * ((p.2.factorial : K)⁻¹ * c' ^ p.2)) • (a : A) ^ n := by
    intro p hp
    rw [component_expS, component_expS, smul_mul_smul_comm, ← pow_add, mem_antidiagonal.1 hp]
  rw [sum_congr rfl h1, ← sum_smul]
  congr 1
  rw [(Commute.all c c').add_pow', mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h2 : (n.choose p.1 : K) = (n.factorial : K) * (p.1.factorial : K)⁻¹ *
      (p.2.factorial : K)⁻¹ := by
    have h3 := Nat.add_choose_mul_factorial_mul_factorial p.2 p.1
    rw [add_comm, mem_antidiagonal.1 hp, mul_right_comm] at h3
    have h4 : ((n.choose p.1 : ℕ) : K) * (p.1.factorial : K) * (p.2.factorial : K) =
        (n.factorial : K) := by exact_mod_cast h3
    have hp1 : (p.1.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hp2 : (p.2.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [← h4]
    field_simp
  have hn : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [nsmul_eq_mul, h2]
  field_simp

/-- `exp (-c a) * exp (c a) = 1`. -/
theorem expS_neg_mul [CharZero K] (a : 𝒜 1) (c : K) : expS a (-c) * expS a c = 1 := by
  rw [← expS_add, neg_add_cancel, expS_zero]

/-- `exp (c a) * exp (-c a) = 1`. -/
theorem expS_mul_neg [CharZero K] (a : 𝒜 1) (c : K) : expS a c * expS a (-c) = 1 := by
  rw [← expS_add, add_neg_cancel, expS_zero]

/-- The constant term of an exponential is `1`. -/
theorem component_zero_expS (a : 𝒜 1) (c : K) :
    GradedCompletion.component 𝒜 0 (expS a c) = 1 := by
  rw [component_expS]
  simp

/-- The degree one term of `exp (c a)` is `c a`. -/
theorem component_one_expS (a : 𝒜 1) (c : K) :
    GradedCompletion.component 𝒜 1 (expS a c) = c • (a : A) := by
  rw [component_expS]
  simp

/-- A series all of whose components commute with `a` commutes with `exp (c a)`. -/
theorem commute_expS (a : 𝒜 1) (c : K) {S : GradedCompletion 𝒜}
    (h : ∀ d, Commute (GradedCompletion.component 𝒜 d S) (a : A)) :
    Commute S (expS a c) := by
  refine GradedCompletion.ext fun n => ?_
  rw [GradedCompletion.component_mul, GradedCompletion.component_mul]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  refine sum_congr rfl fun p _ => ?_
  simp only [Prod.fst_swap, Prod.snd_swap, component_expS]
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  exact ((h p.2).pow_right p.1)

end Exp

section Calculus

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]
variable {𝕜 : Type*} [RCLike 𝕜] [NormedAlgebra 𝕜 ℂ]

/-- Componentwise weak differentiability of a function with values in a graded completion. -/
def DHasDerivAt (S : 𝕜 → GradedCompletion 𝒜) (S' : GradedCompletion 𝒜) (x : 𝕜) : Prop :=
  ∀ d, WHasDerivAt (fun y => GradedCompletion.component 𝒜 d (S y))
    (GradedCompletion.component 𝒜 d S') x

namespace DHasDerivAt

variable {𝒜} {S T : 𝕜 → GradedCompletion 𝒜} {S' T' : GradedCompletion 𝒜} {x : 𝕜}

/-- A constant function has derivative zero. -/
theorem const (c : GradedCompletion 𝒜) (x : 𝕜) : DHasDerivAt 𝒜 (fun _ : 𝕜 => c) 0 x :=
  fun d => by
    rw [map_zero]
    exact WHasDerivAt.const (GradedCompletion.component 𝒜 d c) x

/-- The derivative of a sum. -/
theorem add (hS : DHasDerivAt 𝒜 S S' x) (hT : DHasDerivAt 𝒜 T T' x) :
    DHasDerivAt 𝒜 (fun y => S y + T y) (S' + T') x := fun d => by
  simp only [map_add]
  exact (hS d).add (hT d)

/-- The derivative of a difference. -/
theorem sub (hS : DHasDerivAt 𝒜 S S' x) (hT : DHasDerivAt 𝒜 T T' x) :
    DHasDerivAt 𝒜 (fun y => S y - T y) (S' - T') x := fun d => by
  simp only [map_sub]
  exact (hS d).sub (hT d)

/-- The derivative of the negative. -/
theorem neg (hS : DHasDerivAt 𝒜 S S' x) : DHasDerivAt 𝒜 (fun y => -S y) (-S') x := fun d => by
  simp only [map_neg]
  exact (hS d).neg

/-- The derivative of a constant complex multiple. -/
theorem const_smul (c : ℂ) (hS : DHasDerivAt 𝒜 S S' x) :
    DHasDerivAt 𝒜 (fun y => c • S y) (c • S') x := fun d => by
  simp only [map_smul]
  exact (hS d).const_smul c

/-- Leibniz rule for a scalar function times a series-valued function. -/
theorem smul {c : 𝕜 → ℂ} {c' : ℂ} (hc : HasDerivAt c c' x) (hS : DHasDerivAt 𝒜 S S' x) :
    DHasDerivAt 𝒜 (fun y => c y • S y) (c' • S x + c x • S') x := fun d => by
  simp only [map_smul, map_add]
  exact (hS d).smul hc

/-- The derivative of a scalar function times a fixed series. -/
theorem smul_const {c : 𝕜 → ℂ} {c' : ℂ} (hc : HasDerivAt c c' x) (T : GradedCompletion 𝒜) :
    DHasDerivAt 𝒜 (fun y => c y • T) (c' • T) x := fun d => by
  simp only [map_smul]
  exact WHasDerivAt.smul_const hc _

/-- The derivative of a product with a constant on the left. -/
theorem const_mul (c : GradedCompletion 𝒜) (hS : DHasDerivAt 𝒜 S S' x) :
    DHasDerivAt 𝒜 (fun y => c * S y) (c * S') x := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WHasDerivAt.sum _ fun p _ =>
    (hS p.2).linear (LinearMap.mulLeft ℂ (GradedCompletion.component 𝒜 p.1 c))

/-- The derivative of a product with a constant on the right. -/
theorem mul_const (c : GradedCompletion 𝒜) (hS : DHasDerivAt 𝒜 S S' x) :
    DHasDerivAt 𝒜 (fun y => S y * c) (S' * c) x := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WHasDerivAt.sum _ fun p _ =>
    (hS p.1).linear (LinearMap.mulRight ℂ (GradedCompletion.component 𝒜 p.2 c))

/-- Leibniz rule for the product of two series-valued functions, when the graded pieces are
finite-dimensional. -/
theorem mul [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : DHasDerivAt 𝒜 S S' x)
    (hT : DHasDerivAt 𝒜 T T' x) :
    DHasDerivAt 𝒜 (fun y => S y * T y) (S' * T x + S x * T') x := fun d => by
  simp only [GradedCompletion.component_mul, map_add]
  rw [← sum_add_distrib]
  exact WHasDerivAt.sum _ fun p _ =>
    WHasDerivAt.bilin (LinearMap.mul ℂ A) (𝒜 p.1) (hS p.1)
      (fun y => GradedCompletion.component_mem _ _) (GradedCompletion.component_mem _ _) (hT p.2)

/-- A function that agrees near `x` with a differentiable function has the same derivative. -/
theorem congr_of_eventuallyEq (hS : DHasDerivAt 𝒜 S S' x) (h : T =ᶠ[𝓝 x] S) :
    DHasDerivAt 𝒜 T S' x := fun d =>
  (hS d).congr_of_eventuallyEq (h.mono fun _ hy => congrArg _ hy)

/-- The derivative is unique. -/
theorem unique (hS : DHasDerivAt 𝒜 S S' x) (hS' : DHasDerivAt 𝒜 S T' x) : S' = T' :=
  GradedCompletion.ext fun d => (hS d).unique (hS' d)

/-- Chain rule: a differentiable function of a complex variable composed with a scalar
function. -/
theorem scomp {F : ℂ → GradedCompletion 𝒜} {F' : GradedCompletion 𝒜} {h : 𝕜 → ℂ} {h' : ℂ}
    (hF : DHasDerivAt 𝒜 F F' (h x)) (hh : HasDerivAt h h' x) :
    DHasDerivAt 𝒜 (fun y => F (h y)) (h' • F') x := fun d => by
  simp only [map_smul]
  exact (hF d).scomp hh

end DHasDerivAt

variable {𝒜}

/-- The derivative of `y ↦ exp (c y a)` for an element `a` of degree one. -/
theorem dHasDerivAt_expS (a : 𝒜 1) {c : 𝕜 → ℂ} {c' : ℂ} {x : 𝕜} (hc : HasDerivAt c c' x) :
    DHasDerivAt 𝒜 (fun y => expS a (c y))
      (c' • (GradedCompletion.ofHomogeneous 𝒜 1 a * expS a (c x))) x := by
  intro d
  simp only [component_expS, map_smul]
  rcases d with _ | n
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul]
    rw [component_zero_ofHomogeneous_one_mul, smul_zero]
    exact WHasDerivAt.const _ x
  · rw [component_ofHomogeneous_one_mul, component_expS, mul_smul_comm, ← pow_succ', smul_smul]
    have h1 : HasDerivAt (fun y => (((n + 1).factorial : ℂ)⁻¹ * c y ^ (n + 1)))
        (((n + 1).factorial : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * c x ^ n * c')) x :=
      (hc.pow (n + 1)).const_mul _
    have h2 : ((n + 1).factorial : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * c x ^ n * c') =
        c' * ((n.factorial : ℂ)⁻¹ * c x ^ n) := by
      have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
      have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [h2] at h1
    exact WHasDerivAt.smul_const h1 _

/-- Uniqueness for the linear equation `D' = Ω D`: if the coefficient `Ω` has no constant term
on an open connected set and a solution vanishes at one point, it vanishes on the whole set. -/
theorem eq_zero_of_linear_ode {s : Set 𝕜} (hs : IsOpen s) (hs' : IsPreconnected s)
    {Ω D : 𝕜 → GradedCompletion 𝒜}
    (hΩ : ∀ x ∈ s, GradedCompletion.component 𝒜 0 (Ω x) = 0)
    (hD : ∀ x ∈ s, DHasDerivAt 𝒜 D (Ω x * D x) x) {x₀ : 𝕜} (hx₀ : x₀ ∈ s) (h0 : D x₀ = 0) :
    ∀ x ∈ s, D x = 0 := by
  have key : ∀ d, ∀ x ∈ s, GradedCompletion.component 𝒜 d (D x) = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      have hder : ∀ x ∈ s, WHasDerivAt (fun y => GradedCompletion.component 𝒜 d (D y)) 0 x := by
        intro x hx
        have h1 := hD x hx d
        have h2 : GradedCompletion.component 𝒜 d (Ω x * D x) = 0 := by
          rw [GradedCompletion.component_mul]
          refine sum_eq_zero fun p hp => ?_
          rcases Nat.eq_zero_or_pos p.1 with h | h
          · rw [h, hΩ x hx, zero_mul]
          · have : p.1 + p.2 = d := mem_antidiagonal.1 hp
            rw [ih p.2 (by omega) x hx, mul_zero]
        rwa [h2] at h1
      intro x hx
      rw [eq_of_wHasDerivAt_zero hs hs' hder hx hx₀, h0, map_zero]
  intro x hx
  exact GradedCompletion.ext fun d => by rw [key d x hx, map_zero]

/-- Two solutions of `G' = Ω G` on an open connected set that are related by a constant right
factor at one point are related by it everywhere. -/
theorem eq_mul_const_of_linear_ode {s : Set 𝕜} (hs : IsOpen s) (hs' : IsPreconnected s)
    {Ω G G₂ : 𝕜 → GradedCompletion 𝒜}
    (hΩ : ∀ x ∈ s, GradedCompletion.component 𝒜 0 (Ω x) = 0)
    (hG : ∀ x ∈ s, DHasDerivAt 𝒜 G (Ω x * G x) x)
    (hG₂ : ∀ x ∈ s, DHasDerivAt 𝒜 G₂ (Ω x * G₂ x) x) {x₀ : 𝕜} (hx₀ : x₀ ∈ s)
    {c : GradedCompletion 𝒜} (h0 : G₂ x₀ = G x₀ * c) : ∀ x ∈ s, G₂ x = G x * c := by
  have h := eq_zero_of_linear_ode (D := fun y => G₂ y - G y * c) hs hs' hΩ (fun x hx => by
    have h1 := (hG₂ x hx).sub ((hG x hx).mul_const c)
    rwa [mul_assoc, ← mul_sub] at h1) hx₀ (by rw [h0, sub_self])
  intro x hx
  exact sub_eq_zero.1 (h x hx)

variable (𝒜)

/-- Componentwise weak convergence of a family with values in a graded completion. -/
def DTendsto {ι : Type*} (S : ι → GradedCompletion 𝒜) (l : Filter ι)
    (T : GradedCompletion 𝒜) : Prop :=
  ∀ d, WTendsto (fun i => GradedCompletion.component 𝒜 d (S i)) l
    (GradedCompletion.component 𝒜 d T)

namespace DTendsto

variable {𝒜} {ι : Type*} {l : Filter ι} {S T : ι → GradedCompletion 𝒜}
  {S₀ T₀ : GradedCompletion 𝒜}

/-- A constant family converges to its value. -/
theorem const (c : GradedCompletion 𝒜) (l : Filter ι) : DTendsto 𝒜 (fun _ : ι => c) l c :=
  fun _ => WTendsto.const _ l

/-- Limits add. -/
theorem add (hS : DTendsto 𝒜 S l S₀) (hT : DTendsto 𝒜 T l T₀) :
    DTendsto 𝒜 (fun i => S i + T i) l (S₀ + T₀) := fun d => by
  simp only [map_add]
  exact (hS d).add (hT d)

/-- The limit of a product with a constant on the left. -/
theorem const_mul (c : GradedCompletion 𝒜) (hS : DTendsto 𝒜 S l S₀) :
    DTendsto 𝒜 (fun i => c * S i) l (c * S₀) := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WTendsto.sum _ fun p _ =>
    (hS p.2).linear (LinearMap.mulLeft ℂ (GradedCompletion.component 𝒜 p.1 c))

/-- The limit of a product with a constant on the right. -/
theorem mul_const (c : GradedCompletion 𝒜) (hS : DTendsto 𝒜 S l S₀) :
    DTendsto 𝒜 (fun i => S i * c) l (S₀ * c) := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WTendsto.sum _ fun p _ =>
    (hS p.1).linear (LinearMap.mulRight ℂ (GradedCompletion.component 𝒜 p.2 c))

/-- The limit of a product, when the graded pieces are finite-dimensional. -/
theorem mul [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : DTendsto 𝒜 S l S₀) (hT : DTendsto 𝒜 T l T₀) :
    DTendsto 𝒜 (fun i => S i * T i) l (S₀ * T₀) := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WTendsto.sum _ fun p _ =>
    WTendsto.bilin (LinearMap.mul ℂ A) (𝒜 p.1) (hS p.1)
      (fun i => GradedCompletion.component_mem _ _) (GradedCompletion.component_mem _ _) (hT p.2)

/-- Limits along a nontrivial filter are unique. -/
theorem unique [l.NeBot] (hS : DTendsto 𝒜 S l S₀) (hS' : DTendsto 𝒜 S l T₀) : S₀ = T₀ :=
  GradedCompletion.ext fun d => (hS d).unique (hS' d)

/-- A family eventually equal to a convergent family converges to the same limit. -/
theorem congr' (hS : DTendsto 𝒜 S l S₀) (h : T =ᶠ[l] S) : DTendsto 𝒜 T l S₀ := fun d =>
  (hS d).congr' (h.mono fun _ hi => congrArg _ hi)

/-- Convergence along a smaller filter. -/
theorem mono_left {l' : Filter ι} (hS : DTendsto 𝒜 S l S₀) (h : l' ≤ l) : DTendsto 𝒜 S l' S₀ :=
  fun d => (hS d).mono_left h

/-- Convergence is preserved by composition with a map of the index types. -/
theorem comp {κ : Type*} {l' : Filter κ} {u : κ → ι} (hS : DTendsto 𝒜 S l S₀)
    (hu : Tendsto u l' l) : DTendsto 𝒜 (fun k => S (u k)) l' S₀ := fun d => (hS d).comp hu

end DTendsto

variable {𝒜}

/-- If `c i → c₀` then `exp (c i a) → exp (c₀ a)`. -/
theorem dTendsto_expS {ι : Type*} {l : Filter ι} (a : 𝒜 1) {c : ι → ℂ} {c₀ : ℂ}
    (hc : Tendsto c l (𝓝 c₀)) :
    DTendsto 𝒜 (fun i => expS a (c i)) l (expS a c₀) := fun d => by
  simp only [component_expS]
  exact WTendsto.smul_const ((hc.pow d).const_mul _) _

/-- Uniqueness of the constant in an asymptotic normal form. Let `a` have degree one. If
`Q i = P i * exp (t i a) * c * exp (-t i a)` eventually along a nontrivial filter, for arbitrary
scalars `t i`, and both `P` and `Q` tend to `1`, then `c = 1`. -/
theorem eq_one_of_conj_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] (a : 𝒜 1)
    {P Q : ι → GradedCompletion 𝒜} {t : ι → ℂ} {c : GradedCompletion 𝒜}
    (h : ∀ᶠ i in l, Q i = P i * expS a (t i) * c * expS a (-t i))
    (hP : DTendsto 𝒜 P l 1) (hQ : DTendsto 𝒜 Q l 1) : c = 1 := by
  rw [← sub_eq_zero]
  refine GradedCompletion.ext fun d => ?_
  rw [map_zero]
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have hcomp : ∀ᶠ i in l, GradedCompletion.component 𝒜 d (Q i) =
        GradedCompletion.component 𝒜 d (P i) +
          GradedCompletion.component 𝒜 0 (P i) * GradedCompletion.component 𝒜 d (c - 1) := by
      refine h.mono fun i hi => ?_
      have h1 : Q i = P i + P i * expS a (t i) * (c - 1) * expS a (-t i) := by
        have h3 : P i * expS a (t i) * (c - 1) * expS a (-t i) =
            P i * expS a (t i) * c * expS a (-t i) - P i := by
          have h4 : P i * expS a (t i) * expS a (-t i) = P i := by
            rw [mul_assoc, expS_mul_neg, mul_one]
          rw [mul_sub, sub_mul, mul_one, h4]
        rw [h3, hi]
        abel
      have h2 : ∀ j < d, GradedCompletion.component 𝒜 j
          (P i * expS a (t i) * (c - 1)) = 0 := fun j hj =>
        component_mul_eq_zero_of_right ih hj
      rw [h1, map_add, component_mul_of_left h2, component_mul_of_right ih,
        GradedCompletion.component_zero_mul, component_zero_expS, component_zero_expS, mul_one,
        mul_one]
    have hlim1 : WTendsto (fun i => GradedCompletion.component 𝒜 d (P i) +
        GradedCompletion.component 𝒜 0 (P i) * GradedCompletion.component 𝒜 d (c - 1)) l
        (GradedCompletion.component 𝒜 d (1 : GradedCompletion 𝒜) +
          GradedCompletion.component 𝒜 0 (1 : GradedCompletion 𝒜) *
            GradedCompletion.component 𝒜 d (c - 1)) :=
      (hP d).add ((hP 0).linear (LinearMap.mulRight ℂ (GradedCompletion.component 𝒜 d (c - 1))))
    have hlim2 := (hQ d).congr' (hcomp.mono fun i hi => hi.symm)
    have huniq := hlim1.unique hlim2
    rw [GradedCompletion.component_zero_one, one_mul] at huniq
    exact add_eq_left.1 huniq

end Calculus

section Series

open Finset

/-- The power series with coefficients `c` has radius of convergence at least one: it converges
absolutely at every `r < 1`. -/
def SConv (c : ℕ → ℂ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun i => ‖c i‖ * r ^ i

namespace SConv

variable {c c' : ℕ → ℂ}

theorem summable_norm (hc : SConv c) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun i => ‖c i * z ^ i‖ := by
  simpa [norm_mul, norm_pow] using hc ‖z‖ (norm_nonneg z) hz

theorem summable (hc : SConv c) {z : ℂ} (hz : ‖z‖ < 1) : Summable fun i => c i * z ^ i :=
  (hc.summable_norm hz).of_norm

/-- A sequence dominated by a convergent one is convergent. -/
theorem of_le (hc : SConv c) (h : ∀ i, ‖c' i‖ ≤ ‖c i‖) : SConv c' := fun r hr0 hr1 =>
  (hc r hr0 hr1).of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 i))
    fun i => mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr0 i)

theorem add (hc : SConv c) (hc' : SConv c') : SConv fun i => c i + c' i := fun r hr0 hr1 =>
  ((hc r hr0 hr1).add (hc' r hr0 hr1)).of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 i)) fun i => by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0 i)

theorem const_mul (hc : SConv c) (a : ℂ) : SConv fun i => a * c i := fun r hr0 hr1 => by
  simpa [norm_mul, mul_assoc] using (hc r hr0 hr1).mul_left ‖a‖

theorem neg (hc : SConv c) : SConv fun i => -c i := hc.of_le fun i => by rw [norm_neg]

theorem sub (hc : SConv c) (hc' : SConv c') : SConv fun i => c i - c' i := by
  simpa [sub_eq_add_neg] using hc.add hc'.neg

theorem sum {κ : Type*} (s : Finset κ) {C : κ → ℕ → ℂ} (h : ∀ k ∈ s, SConv (C k)) :
    SConv fun i => ∑ k ∈ s, C k i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ _ _ => by simp
  | insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self k s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The shifted sequence. -/
theorem shift (hc : SConv c) : SConv fun i => c (i + 1) := by
  intro r hr0 hr1
  rcases hr0.eq_or_lt with h | h
  · subst h
    refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
    rw [Finset.mem_singleton] at hi
    rw [zero_pow hi, mul_zero]
  · have h1 := (summable_nat_add_iff 1).2 (hc r hr0 hr1)
    have h2 := h1.mul_left r⁻¹
    refine h2.congr fun i => ?_
    rw [pow_succ]
    field_simp

/-- A sequence is convergent as soon as the shifted sequence is. -/
theorem unshift (hc : SConv fun i => c (i + 1)) : SConv c := by
  intro r hr0 hr1
  refine (summable_nat_add_iff 1).1 ?_
  refine ((hc r hr0 hr1).mul_right r).congr fun i => ?_
  rw [pow_succ]
  ring

/-- A sequence with bounded terms is convergent. -/
theorem of_bounded {C : ℝ} (h : ∀ i, ‖c i‖ ≤ C) : SConv c := fun _ hr0 hr1 =>
  ((summable_geometric_of_lt_one hr0 hr1).mul_left C).of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 i))
    fun i => mul_le_mul_of_nonneg_right (h i) (pow_nonneg hr0 i)

/-- Multiplying the `i`-th coefficient by `i + 1` keeps the radius of convergence. -/
theorem mul_succ (hc : SConv c) : SConv fun i => ((i : ℂ) + 1) * c i := fun r hr0 hr1 => by
  obtain ⟨r', hrr', hr'1⟩ := exists_between hr1
  have hr'0 : 0 < r' := lt_of_le_of_lt hr0 hrr'
  have hq : |r / r'| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hr'0.le)]
    exact (div_lt_one hr'0).2 hrr'
  have hq0 : 0 ≤ r / r' := div_nonneg hr0 hr'0.le
  have hbd : ∃ C : ℝ, ∀ i : ℕ, ((i : ℝ) + 1) * (r / r') ^ i ≤ C := by
    have h1 := tendsto_self_mul_const_pow_of_abs_lt_one hq
    have h2 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq
    have h3 := h1.add h2
    obtain ⟨C, hC⟩ := h3.bddAbove_range
    refine ⟨C, fun i => ?_⟩
    have := hC (Set.mem_range_self i)
    simpa [add_mul] using this
  obtain ⟨C, hC⟩ := hbd
  refine ((hc r' hr'0.le hr'1).mul_left C).of_nonneg_of_le
    (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 i)) fun i => ?_
  have h4 : r ^ i = (r / r') ^ i * r' ^ i := by
    rw [← mul_pow, div_mul_cancel₀ _ hr'0.ne']
  have h5 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    push_cast
    ring
  rw [norm_mul, h5, h4]
  calc ((i : ℝ) + 1) * ‖c i‖ * ((r / r') ^ i * r' ^ i)
      = (((i : ℝ) + 1) * (r / r') ^ i) * (‖c i‖ * r' ^ i) := by ring
    _ ≤ C * (‖c i‖ * r' ^ i) :=
        mul_le_mul_of_nonneg_right (hC i) (mul_nonneg (norm_nonneg _) (pow_nonneg hr'0.le i))

/-- The coefficients of the derivative. -/
theorem deriv (hc : SConv c) : SConv fun i => ((i : ℂ) + 1) * c (i + 1) := by
  have h := hc.mul_succ.shift
  refine h.of_le fun i => ?_
  rw [norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h1 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
    have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    push_cast
    ring
  have h2 : ‖(((i + 1 : ℕ) : ℂ) + 1)‖ = (i : ℝ) + 2 := by
    have : (((i + 1 : ℕ) : ℂ) + 1) = ((i + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_natCast]
    push_cast
    ring
  rw [h1, h2]
  linarith

/-- The Cauchy product of two convergent sequences is convergent. -/
theorem conv (hc : SConv c) (hc' : SConv c') :
    SConv fun n => ∑ p ∈ antidiagonal n, c p.1 * c' p.2 := fun r hr0 hr1 => by
  have h1 : Summable fun i => ‖(‖c i‖ * r ^ i : ℝ)‖ := by
    simpa [abs_of_nonneg, hr0, pow_nonneg] using hc r hr0 hr1
  have h2 : Summable fun i => ‖(‖c' i‖ * r ^ i : ℝ)‖ := by
    simpa [abs_of_nonneg, hr0, pow_nonneg] using hc' r hr0 hr1
  have h3 := summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2
  refine h3.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 i)) fun n => ?_
  have h4 : ∑ p ∈ antidiagonal n, ‖c p.1‖ * r ^ p.1 * (‖c' p.2‖ * r ^ p.2) =
      (∑ p ∈ antidiagonal n, ‖c p.1‖ * ‖c' p.2‖) * r ^ n := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← mem_antidiagonal.1 hp, pow_add]
    ring
  rw [h4, Real.norm_of_nonneg (mul_nonneg (Finset.sum_nonneg fun p _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr0 n))]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 n)
  calc ‖∑ p ∈ antidiagonal n, c p.1 * c' p.2‖ ≤ ∑ p ∈ antidiagonal n, ‖c p.1 * c' p.2‖ :=
        norm_sum_le _ _
    _ = ∑ p ∈ antidiagonal n, ‖c p.1‖ * ‖c' p.2‖ := by simp only [norm_mul]

/-- The sum of the Cauchy product is the product of the sums. -/
theorem tsum_conv (hc : SConv c) (hc' : SConv c') {z : ℂ} (hz : ‖z‖ < 1) :
    ∑' n, (∑ p ∈ antidiagonal n, c p.1 * c' p.2) * z ^ n =
      (∑' i, c i * z ^ i) * ∑' i, c' i * z ^ i := by
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hc.summable_norm hz)
    (hc'.summable_norm hz)]
  refine tsum_congr fun n => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← mem_antidiagonal.1 hp, pow_add]
  ring

/-- Termwise differentiation of a power series inside the unit disc. -/
theorem hasDerivAt (hc : SConv c) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => ∑' i, c i * w ^ i) (∑' i : ℕ, ((i : ℂ) + 1) * c (i + 1) * z ^ i) z := by
  obtain ⟨r, hzr, hr1⟩ := exists_between hz
  have hr0 : 0 ≤ r := le_trans (norm_nonneg z) hzr.le
  have hu : Summable fun n : ℕ => ‖c n‖ * ((n : ℝ) * r ^ (n - 1)) := by
    refine (summable_nat_add_iff 1).1 ?_
    refine (hc.deriv r hr0 hr1).congr fun i => ?_
    have h1 : ‖((i : ℂ) + 1)‖ = (i : ℝ) + 1 := by
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]
      push_cast
      ring
    rw [norm_mul, h1]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have hmain := hasDerivAt_tsum_of_isPreconnected (g := fun n w => c n * w ^ n)
    (g' := fun n w => c n * ((n : ℂ) * w ^ (n - 1))) (t := Metric.ball (0 : ℂ) r) (y₀ := 0)
    (y := z) hu Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (c n))
    (fun n y hy => by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
        (norm_nonneg _)
      exact pow_le_pow_left₀ (norm_nonneg y) (mem_ball_zero_iff.1 hy).le _)
    (Metric.mem_ball_self (lt_of_le_of_lt (norm_nonneg z) hzr))
    (summable_of_ne_finset_zero (s := {0}) fun i hi => by
      rw [Finset.mem_singleton] at hi
      rw [zero_pow hi, mul_zero])
    (mem_ball_zero_iff.2 hzr)
  refine hmain.congr_deriv ?_
  have hs : Summable fun n : ℕ => c n * ((n : ℂ) * z ^ (n - 1)) := by
    refine Summable.of_norm_bounded hu fun n => ?_
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      (norm_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg z) hzr.le _
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one]
  exact tsum_congr fun i => by ring

end SConv

variable {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

/-- Weak summability: `f` has weak sum `m` if every linear functional of `f` is summable, with
sum the same functional of `m`. -/
def WHasSum {ι : Type*} (f : ι → M) (m : M) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, HasSum (fun i => ℓ (f i)) (ℓ m)

namespace WHasSum

variable {ι : Type*} {f : ι → M} {m m' : M}

theorem unique (h : WHasSum f m) (h' : WHasSum f m') : m = m' :=
  eq_of_forall_dual_eq fun ℓ => (h ℓ).unique (h' ℓ)

/-- The weak sum of a family in a subspace lies in the subspace. -/
theorem mem (V : Submodule ℂ M) (hf : ∀ i, f i ∈ V) (h : WHasSum f m) : m ∈ V :=
  mem_of_forall_dual_eq_zero V fun ℓ hℓ => by
    have h1 := h ℓ
    simp only [hℓ _ (hf _)] at h1
    exact h1.unique hasSum_zero

theorem linear (φ : M →ₗ[ℂ] N) (h : WHasSum f m) : WHasSum (fun i => φ (f i)) (φ m) :=
  fun ℓ => h (ℓ.comp φ)

end WHasSum

/-- A weakly summable family in a finite-dimensional subspace has a weak sum. -/
theorem exists_wHasSum {ι : Type*} {f : ι → M} (V : Submodule ℂ M) [FiniteDimensional ℂ V]
    (hf : ∀ i, f i ∈ V) (hs : ∀ ℓ : M →ₗ[ℂ] ℂ, Summable fun i => ℓ (f i)) :
    ∃ m, WHasSum f m := by
  obtain ⟨n, φ, b, -, hexp⟩ := exists_coordinates V
  refine ⟨∑ k, (∑' i, φ k (f i)) • b k, fun ℓ => ?_⟩
  have h1 : (fun i => ℓ (f i)) = fun i => ∑ k, φ k (f i) * ℓ (b k) := by
    funext i
    conv_lhs => rw [hexp (f i) (hf i)]
    simp [map_sum]
  rw [h1]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hasSum_sum fun k _ => ((hs (φ k)).hasSum).mul_right (ℓ (b k))

open Classical in
/-- The weak sum of a family, or `0` if there is none. -/
noncomputable def wsum {ι : Type*} (f : ι → M) : M :=
  if h : ∃ m, WHasSum f m then h.choose else 0

theorem WHasSum.wsum_eq {ι : Type*} {f : ι → M} {m : M} (h : WHasSum f m) : wsum f = m := by
  have h' : ∃ m, WHasSum f m := ⟨m, h⟩
  rw [wsum, dif_pos h']
  exact h'.choose_spec.unique h

theorem wsum_mem {ι : Type*} {f : ι → M} (V : Submodule ℂ M) (hf : ∀ i, f i ∈ V) :
    wsum f ∈ V := by
  by_cases h : ∃ m, WHasSum f m
  · rw [wsum, dif_pos h]
    exact h.choose_spec.mem V hf
  · rw [wsum, dif_neg h]
    exact V.zero_mem

/-- A sequence of vectors has weak radius of convergence at least one. -/
def WConv (u : ℕ → M) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, SConv fun i => ℓ (u i)

/-- The sum `∑ z ^ i • u i` of a power series with vector coefficients, in the weak sense. -/
noncomputable def psum (u : ℕ → M) (z : ℂ) : M :=
  wsum fun i => z ^ i • u i

theorem psum_mem {u : ℕ → M} (V : Submodule ℂ M) (hu : ∀ i, u i ∈ V) (z : ℂ) :
    psum u z ∈ V :=
  wsum_mem V fun i => V.smul_mem _ (hu i)

namespace WConv

variable {u v : ℕ → M}

theorem linear (φ : M →ₗ[ℂ] N) (hu : WConv u) : WConv fun i => φ (u i) :=
  fun ℓ => hu (ℓ.comp φ)

theorem add (hu : WConv u) (hv : WConv v) : WConv fun i => u i + v i := fun ℓ => by
  simpa using (hu ℓ).add (hv ℓ)

theorem sub (hu : WConv u) (hv : WConv v) : WConv fun i => u i - v i := fun ℓ => by
  simpa using (hu ℓ).sub (hv ℓ)

theorem neg (hu : WConv u) : WConv fun i => -u i := fun ℓ => by
  simpa using (hu ℓ).neg

theorem shift (hu : WConv u) : WConv fun i => u (i + 1) := fun ℓ => (hu ℓ).shift

theorem unshift (hu : WConv fun i => u (i + 1)) : WConv u := fun ℓ =>
  SConv.unshift (c := fun i => ℓ (u i)) (hu ℓ)

theorem deriv (hu : WConv u) : WConv fun i => ((i : ℂ) + 1) • u (i + 1) := fun ℓ => by
  simpa using (hu ℓ).deriv

/-- Multiplying the coefficients by scalars of norm at most one keeps the radius. -/
theorem smul_of_le (hu : WConv u) {s : ℕ → ℂ} (hs : ∀ i, ‖s i‖ ≤ 1) :
    WConv fun i => s i • u i := fun ℓ =>
  (hu ℓ).of_le fun i => by
    rw [map_smul, smul_eq_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs i)

theorem const_smul (hu : WConv u) (a : ℂ) : WConv fun i => a • u i := fun ℓ => by
  simpa using (hu ℓ).const_mul a

/-- A constant sequence has radius of convergence one. -/
theorem const (m : M) : WConv fun _ : ℕ => m := fun ℓ =>
  SConv.of_bounded (C := ‖ℓ m‖) fun _ => le_rfl

/-- A sequence that vanishes from the index one on has radius of convergence one. -/
theorem of_eq_zero (h : ∀ i, u (i + 1) = 0) : WConv u := fun ℓ =>
  SConv.of_bounded (C := ‖ℓ (u 0)‖) fun i => by
    rcases i with _ | i
    · exact le_rfl
    · rw [h i, map_zero, norm_zero]
      exact norm_nonneg _

theorem sum {κ : Type*} (s : Finset κ) {U : κ → ℕ → M} (h : ∀ k ∈ s, WConv (U k)) :
    WConv fun i => ∑ k ∈ s, U k i := fun ℓ => by
  simpa using SConv.sum s fun k hk => h k hk ℓ

/-- The Cauchy product through a bilinear map of two convergent sequences, the first with
values in a finite-dimensional subspace, is convergent. -/
theorem conv (B : M →ₗ[ℂ] N →ₗ[ℂ] P) (V : Submodule ℂ M) [FiniteDimensional ℂ V]
    (hu : WConv u) (huV : ∀ i, u i ∈ V) {w : ℕ → N} (hw : WConv w) :
    WConv fun n => ∑ p ∈ antidiagonal n, B (u p.1) (w p.2) := by
  intro ℓ
  obtain ⟨k, φ, b, -, hexp⟩ := exists_coordinates V
  have h1 : (fun n => ℓ (∑ p ∈ antidiagonal n, B (u p.1) (w p.2))) =
      fun n => ∑ j, ∑ p ∈ antidiagonal n, φ j (u p.1) * ℓ (B (b j) (w p.2)) := by
    funext n
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [hexp (u p.1) (huV p.1)]
    simp [map_sum, LinearMap.sum_apply]
  have h2 : SConv fun n => ∑ j, ∑ p ∈ antidiagonal n, φ j (u p.1) * ℓ (B (b j) (w p.2)) :=
    SConv.sum Finset.univ
      (C := fun j n => ∑ p ∈ antidiagonal n, φ j (u p.1) * ℓ (B (b j) (w p.2))) fun j _ =>
      SConv.conv (c := fun i => φ j (u i)) (c' := fun i => ℓ (B (b j) (w i))) (hu (φ j))
        (hw (ℓ.comp (B (b j))))
  exact h1 ▸ h2

end WConv

section PSum

variable {u v : ℕ → M} (V : Submodule ℂ M) [FiniteDimensional ℂ V]

/-- Inside the unit disc a convergent power series with coefficients in a finite-dimensional
subspace has a weak sum. -/
theorem wHasSum_psum (huV : ∀ i, u i ∈ V) (hu : WConv u) {z : ℂ} (hz : ‖z‖ < 1) :
    WHasSum (fun i => z ^ i • u i) (psum u z) := by
  obtain ⟨m, hm⟩ := exists_wHasSum V (fun i => V.smul_mem (z ^ i) (huV i)) fun ℓ => by
    have := (hu ℓ).summable hz
    refine this.congr fun i => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [psum, hm.wsum_eq]
  exact hm

/-- A linear functional of the sum of a power series. -/
theorem apply_psum (huV : ∀ i, u i ∈ V) (hu : WConv u) {z : ℂ} (hz : ‖z‖ < 1)
    (ℓ : M →ₗ[ℂ] ℂ) : ℓ (psum u z) = ∑' i, ℓ (u i) * z ^ i := by
  have h := (wHasSum_psum V huV hu hz ℓ).tsum_eq
  rw [← h]
  refine tsum_congr fun i => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- A linear map commutes with the sum of a power series. -/
theorem psum_linear (huV : ∀ i, u i ∈ V) (hu : WConv u) {z : ℂ} (hz : ‖z‖ < 1)
    (φ : M →ₗ[ℂ] N) : psum (fun i => φ (u i)) z = φ (psum u z) := by
  have h := (wHasSum_psum V huV hu hz).linear φ
  simp only [map_smul] at h
  exact h.wsum_eq

theorem psum_add (huV : ∀ i, u i ∈ V) (hu : WConv u) (hvV : ∀ i, v i ∈ V) (hv : WConv v)
    {z : ℂ} (hz : ‖z‖ < 1) : psum (fun i => u i + v i) z = psum u z + psum v z := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  have h := (wHasSum_psum V huV hu hz ℓ).add (wHasSum_psum V hvV hv hz ℓ)
  simpa [smul_add] using h

/-- The sum of a power series at `0` is its constant coefficient. -/
theorem psum_zero (u : ℕ → M) : psum u 0 = u 0 := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  have h := hasSum_single (f := fun i : ℕ => ℓ ((0 : ℂ) ^ i • u i)) 0 fun i hi => by
    rw [zero_pow hi, zero_smul, map_zero]
  simpa using h

/-- The sum of a series that stops after its constant coefficient. -/
theorem psum_of_eq_zero {u : ℕ → M} (h : ∀ i, u (i + 1) = 0) (z : ℂ) : psum u z = u 0 := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  have h1 := hasSum_single (f := fun i : ℕ => ℓ (z ^ i • u i)) 0 fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [h j, smul_zero, map_zero]
  simpa using h1

/-- The sum of a series with constant coefficients is a geometric series. -/
theorem psum_const (m : M) {z : ℂ} (hz : ‖z‖ < 1) :
    psum (fun _ : ℕ => m) z = (1 - z)⁻¹ • m := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  simpa using (hasSum_geometric_of_norm_lt_one hz).mul_right (ℓ m)

/-- Splitting off the constant coefficient. -/
theorem psum_shift (huV : ∀ i, u i ∈ V) (hu : WConv u) {z : ℂ} (hz : ‖z‖ < 1) :
    psum u z = u 0 + z • psum (fun i => u (i + 1)) z := by
  refine eq_of_forall_dual_eq fun ℓ => ?_
  rw [map_add, map_smul, apply_psum V huV hu hz, apply_psum V (fun i => huV (i + 1)) hu.shift hz,
    ((hu ℓ).summable hz).tsum_eq_zero_add, pow_zero, mul_one, smul_eq_mul, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun i => ?_
  rw [pow_succ]
  ring

/-- The sum of the Cauchy product through a bilinear map is the value of the bilinear map on
the sums. -/
theorem psum_conv (B : M →ₗ[ℂ] N →ₗ[ℂ] P) (huV : ∀ i, u i ∈ V) (hu : WConv u)
    (W : Submodule ℂ N) [FiniteDimensional ℂ W] {w : ℕ → N} (hwW : ∀ i, w i ∈ W) (hw : WConv w)
    {z : ℂ} (hz : ‖z‖ < 1) :
    psum (fun n => ∑ p ∈ antidiagonal n, B (u p.1) (w p.2)) z = B (psum u z) (psum w z) := by
  refine WHasSum.wsum_eq fun ℓ => ?_
  obtain ⟨k, φ, b, -, hexp⟩ := exists_coordinates V
  have h1 : ∀ n, ℓ (z ^ n • ∑ p ∈ antidiagonal n, B (u p.1) (w p.2)) =
      ∑ j, (∑ p ∈ antidiagonal n, φ j (u p.1) * ℓ (B (b j) (w p.2))) * z ^ n := by
    intro n
    rw [map_smul, smul_eq_mul, mul_comm, ← Finset.sum_mul, Finset.sum_comm, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_lhs => rw [hexp (u p.1) (huV p.1)]
    simp [map_sum, LinearMap.sum_apply]
  have h2 : ℓ (B (psum u z) (psum w z)) =
      ∑ j, (∑' i, φ j (u i) * z ^ i) * ∑' i, ℓ (B (b j) (w i)) * z ^ i := by
    conv_lhs => rw [hexp (psum u z) (psum_mem V huV z)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [apply_psum V huV hu hz]
    congr 1
    exact apply_psum W hwW hw hz (ℓ.comp (B (b j)))
  simp only [h1]
  rw [h2]
  refine hasSum_sum fun j _ => ?_
  have h3 := SConv.tsum_conv (c := fun i => φ j (u i)) (c' := fun i => ℓ (B (b j) (w i)))
    (hu (φ j)) (hw (ℓ.comp (B (b j)))) hz
  rw [← h3]
  exact ((SConv.conv (c := fun i => φ j (u i)) (c' := fun i => ℓ (B (b j) (w i))) (hu (φ j))
    (hw (ℓ.comp (B (b j))))).summable hz).hasSum

/-- Termwise differentiation of a power series with vector coefficients inside the unit
disc. -/
theorem wHasDerivAt_psum (huV : ∀ i, u i ∈ V) (hu : WConv u) {z : ℂ} (hz : ‖z‖ < 1) :
    WHasDerivAt (psum u) (psum (fun i => ((i : ℂ) + 1) • u (i + 1)) z) z := by
  intro ℓ
  have h1 := (hu ℓ).hasDerivAt hz
  have h2 : ℓ (psum (fun i => ((i : ℂ) + 1) • u (i + 1)) z) =
      ∑' i : ℕ, ((i : ℂ) + 1) * ℓ (u (i + 1)) * z ^ i := by
    rw [apply_psum V (fun i => V.smul_mem _ (huV (i + 1))) hu.deriv hz]
    refine tsum_congr fun i => ?_
    rw [map_smul, smul_eq_mul]
  rw [h2]
  refine h1.congr_of_eventuallyEq ?_
  have hopen : ∀ᶠ y in 𝓝 z, ‖y‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz
  exact hopen.mono fun y hy => apply_psum V huV hu hy ℓ

end PSum

end Series

end KZAssociator
