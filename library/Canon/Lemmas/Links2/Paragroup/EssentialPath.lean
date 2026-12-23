import Canon.Published2.Paragroup.EssentialPath
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The dimensions of the spaces of essential paths

Let `μ` be a positive eigenvector of a graph with the eigenvalue `β`, and `S_k` the Chebyshev
polynomials with `S_0 = 1`, `S_1 = x` and `S_(k+2) = x S_(k+1) - S_k`. An essential path of length
`k + 2` is a family of essential paths of length `k + 1`, one for every first step, whose first
contraction is zero. The first contractions of such families are the essential paths of length `k`,
as long as `S_(k+1)(β)` is not zero. So the dimensions satisfy the recursion of the polynomials.

## Main results

* `Published2.Paragroup.EssentialPath.finrank_eq_aeval`: the dimensions are the entries of the
  matrices `S_k(A)`, where `A` is the adjacency matrix.
* `Published2.Paragroup.EssentialPath.essentialPaths_eq_bot`: the essential paths have bounded
  length.
-/

namespace Published2.Paragroup.EssentialPath

open BipartiteMultigraph

variable {V : Type} {G : BipartiteMultigraph V} {μ : V → ℝ} {k : ℕ} {a b : V}

/-! ### Detours -/

/-- The square roots of a quotient of weights and of its inverse. -/
theorem sqrt_mul_sqrt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (√(x / y) : ℂ) * √(y / x) = 1 := by
  rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ hy.ne',
    div_self hx.ne', Real.sqrt_one, Complex.ofReal_one]

open Classical in
/-- The combination of paths that begin with a step from `a` and the same step back, followed by the
paths of `η`. -/
noncomputable def detour (μ : V → ℝ) (a : V) (η : List G.Dart → ℂ) : List G.Dart → ℂ
  | d :: e :: l => if d.src = a ∧ e = d.rev then (√(μ d.dst / μ a) : ℂ) * η l else 0
  | _ => 0

/-- A detour begins at its vertex. -/
theorem detour_cons_of_ne {η : List G.Dart → ℂ} {d : G.Dart} (hd : d.src ≠ a) (l : List G.Dart) :
    detour μ a η (d :: l) = 0 := by
  cases l with
  | nil => rfl
  | cons e l => exact if_neg fun h => hd h.1

/-- Detours are linear. -/
theorem detour_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (η : ι → List G.Dart → ℂ)
    (l : List G.Dart) :
    detour μ a (fun m => ∑ i ∈ t, c i * η i m) l = ∑ i ∈ t, c i * detour μ a (η i) l := by
  match l with
  | [] => simp [detour]
  | [d] => simp [detour]
  | d :: e :: l =>
    simp only [detour]
    split_ifs with h
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    · simp

open Classical in
/-- The combination of the paths of `η` with a detour at each of its vertices, with the coefficients
`(-1) ^ j * s j` from the last one to the first one. -/
noncomputable def detours (μ : V → ℝ) (s : ℕ → ℂ) :
    ℕ → V → (List G.Dart → ℂ) → List G.Dart → ℂ
  | 0, a, η, l => s 0 * detour μ a η l
  | k + 1, a, η, l => (-1) ^ (k + 1) * s (k + 1) * detour μ a η l +
    match l with
    | [] => 0
    | d :: l => if d.src = a then detours μ s k d.dst (fun m => η (d :: m)) l else 0

variable {s : ℕ → ℂ}

theorem detours_succ_cons {η : List G.Dart → ℂ} {d : G.Dart} (hd : d.src = a) (l : List G.Dart) :
    detours μ s (k + 1) a η (d :: l) = (-1) ^ (k + 1) * s (k + 1) * detour μ a η (d :: l) +
      detours μ s k d.dst (fun m => η (d :: m)) l := by
  rw [detours, if_pos hd]

/-- There is no detour without a step. -/
theorem detours_nil (k : ℕ) (a : V) (η : List G.Dart → ℂ) : detours μ s k a η [] = 0 := by
  cases k <;> simp [detours, detour]

/-- All paths begin at the vertex `a`. -/
theorem detours_cons_of_ne (k : ℕ) {η : List G.Dart → ℂ} {d : G.Dart} (hd : d.src ≠ a)
    (l : List G.Dart) : detours μ s k a η (d :: l) = 0 := by
  cases k <;> simp [detours, detour_cons_of_ne hd, hd]

/-- The sum of all detours is linear. -/
theorem detours_sum {ι : Type*} (t : Finset ι) (c : ι → ℂ) (η : ι → List G.Dart → ℂ) (k : ℕ)
    (a : V) (l : List G.Dart) :
    detours μ s k a (fun m => ∑ i ∈ t, c i * η i m) l = ∑ i ∈ t, c i * detours μ s k a (η i) l := by
  induction k generalizing a η l with
  | zero =>
    simp only [detours, detour_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  | succ k ih =>
    cases l with
    | nil => simp [detours_nil]
    | cons d l =>
      by_cases hd : d.src = a
      · simp only [detours_succ_cons hd, detour_sum, ih, mul_add, Finset.sum_add_distrib,
          Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      · simp [detours_cons_of_ne _ hd]

variable [Fintype V]

/-! ### The conditions on the first steps -/

/-- The contraction of the first two steps of a combination of paths from the vertex `v`. -/
noncomputable def contract (μ : V → ℝ) (v : V) (ξ : List G.Dart → ℂ) (l : List G.Dart) : ℂ :=
  ∑ e : Σ w, Fin (G.adj v w),
    (√(μ e.1 / μ v) : ℂ) * ξ (⟨v, e.1, e.2⟩ :: Dart.rev ⟨v, e.1, e.2⟩ :: l)

/-- The conditions on an essential path, with a sum over edges. -/
theorem mem_iff {ξ : List G.Dart → ℂ} : ξ ∈ essentialPaths G μ k a b ↔
    (∀ l, ξ l ≠ 0 → l.length = k ∧ IsPath a l b) ∧
      ∀ l l' v, contract μ v (fun m => ξ (l ++ m)) l' = 0 := by
  simp only [contract, Fintype.sum_sigma]
  rfl

/-- The essential paths of length zero. -/
theorem mem_zero_iff {ξ : List G.Dart → ℂ} : ξ ∈ essentialPaths G μ 0 a b ↔
    (∀ d l, ξ (d :: l) = 0) ∧ (a ≠ b → ξ [] = 0) := by
  rw [mem_iff]
  constructor
  · rintro ⟨h, -⟩
    refine ⟨fun d l => ?_, fun hab => ?_⟩
    · by_contra h0
      exact absurd (h _ h0).1 (by simp)
    · by_contra h0
      exact hab (h _ h0).2
  · rintro ⟨h, h'⟩
    refine ⟨fun l hl => ?_, fun l l' v => ?_⟩
    · cases l with
      | nil => exact ⟨rfl, by_contra fun hab => hl (h' hab)⟩
      | cons d l => exact absurd (h d l) hl
    · refine Finset.sum_eq_zero fun e _ => ?_
      cases l with
      | nil => exact mul_eq_zero_of_right _ (h _ _)
      | cons d l => exact mul_eq_zero_of_right _ (h _ _)

variable (G μ k a b) in
/-- The families of essential paths of length `k` to `b`, one for every first step from `a`. -/
def firstSteps : Submodule ℂ (List G.Dart → ℂ) where
  carrier := {ξ | ξ [] = 0 ∧ (∀ d : G.Dart, d.src ≠ a → ∀ l, ξ (d :: l) = 0) ∧
    ∀ d : G.Dart, d.src = a → (fun l => ξ (d :: l)) ∈ essentialPaths G μ k d.dst b}
  zero_mem' := ⟨rfl, fun _ _ _ => rfl, fun _ _ => zero_mem _⟩
  add_mem' h h' := ⟨by rw [Pi.add_apply, h.1, h'.1, add_zero],
    fun d hd l => by rw [Pi.add_apply, h.2.1 d hd, h'.2.1 d hd, add_zero],
    fun d hd => add_mem (h.2.2 d hd) (h'.2.2 d hd)⟩
  smul_mem' c _ h := ⟨mul_eq_zero_of_right _ h.1,
    fun d hd l => mul_eq_zero_of_right _ (h.2.1 d hd l),
    fun d hd => Submodule.smul_mem _ c (h.2.2 d hd)⟩

/-- An essential path of positive length is a family of shorter ones, one for every first step,
whose first contraction is zero. -/
theorem mem_succ_iff {ξ : List G.Dart → ℂ} : ξ ∈ essentialPaths G μ (k + 1) a b ↔
    ξ ∈ firstSteps G μ k a b ∧ ∀ l, contract μ a ξ l = 0 := by
  rw [mem_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨⟨?_, fun d hd l => ?_, fun d hd => mem_iff.2 ⟨fun l hl => ?_, fun l l' v => ?_⟩⟩,
      fun l => h' [] l a⟩
    · by_contra h0
      exact absurd (h _ h0).1 (by simp)
    · by_contra h0
      exact hd (h _ h0).2.1
    · obtain ⟨h1, h2⟩ := h _ hl
      exact ⟨by simpa using h1, h2.2⟩
    · exact h' (d :: l) l' v
  · rintro ⟨⟨h0, h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, fun l l' v => ?_⟩
    · cases l with
      | nil => exact absurd h0 hl
      | cons d l =>
        have hd : d.src = a := by_contra fun hd => hl (h1 d hd l)
        obtain ⟨h4, h5⟩ := (mem_iff.1 (h2 d hd)).1 l hl
        exact ⟨by simpa using h4, hd, h5⟩
    · cases l with
      | nil =>
        by_cases hv : v = a
        · subst hv
          exact h3 l'
        · exact Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ (h1 _ hv _)
      | cons d l =>
        by_cases hd : d.src = a
        · exact (mem_iff.1 (h2 d hd)).2 l l' v
        · exact Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ (h1 _ hd _)

/-! ### Contractions of detours -/

/-- Contracting the two steps of a detour. -/
theorem contract_detour {β : ℝ} (hμ : ∀ v, 0 < μ v)
    (hβ : ∑ w, (G.adj a w : ℝ) * μ w = β * μ a) (η : List G.Dart → ℂ) (l : List G.Dart) :
    contract μ a (detour μ a η) l = β * η l := by
  have h (e : Σ w, Fin (G.adj a w)) : (√(μ e.1 / μ a) : ℂ) *
      detour μ a η (⟨a, e.1, e.2⟩ :: Dart.rev ⟨a, e.1, e.2⟩ :: l) = (μ e.1 / μ a : ℝ) * η l := by
    rw [detour, if_pos ⟨rfl, rfl⟩, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hμ _).le (hμ _).le)]
  rw [contract, Finset.sum_congr rfl fun e _ => h e, ← Finset.sum_mul, ← Complex.ofReal_sum,
    Fintype.sum_sigma, ← mul_div_cancel_right₀ β (hμ a).ne', ← hβ, Finset.sum_div]
  refine congrArg (fun r : ℝ => (r : ℂ) * η l) (Finset.sum_congr rfl fun w _ => ?_)
  change ∑ _i : Fin (G.adj a w), μ w / μ a = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc]

/-- Contracting the second step of a detour with the next one. -/
theorem contract_detour_cons (hμ : ∀ v, 0 < μ v) {d : G.Dart} (hd : d.src = a)
    (η : List G.Dart → ℂ) (l : List G.Dart) :
    contract μ d.dst (fun m => detour μ a η (d :: m)) l = η (d :: l) := by
  subst hd
  rw [contract, Finset.sum_eq_single ⟨d.src, d.rev.index⟩]
  · rw [detour, if_pos ⟨rfl, rfl⟩, ← mul_assoc, sqrt_mul_sqrt (hμ _) (hμ _), one_mul]
    rfl
  · intro e _ he
    rw [detour, if_neg, mul_zero]
    rintro ⟨-, h⟩
    refine he (Sigma.ext (congrArg Dart.dst h) ?_)
    exact (Dart.ext_iff.1 h).2.2
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Contracting a step with the first step of a detour. -/
theorem sum_detour_rev (hμ : ∀ v, 0 < μ v) {η : List G.Dart → ℂ} (h : η ∈ firstSteps G μ k a b)
    (l : List G.Dart) : ∑ e : Σ w, Fin (G.adj a w), (√(μ e.1 / μ a) : ℂ) *
      detour μ e.1 (fun m => η (⟨a, e.1, e.2⟩ :: m)) (Dart.rev ⟨a, e.1, e.2⟩ :: l) = η l := by
  cases l with
  | nil => rw [h.1]; exact Finset.sum_eq_zero fun e _ => mul_zero _
  | cons d l =>
    by_cases hd : d.src = a
    · subst hd
      rw [Finset.sum_eq_single ⟨d.dst, d.index⟩]
      · rw [detour, if_pos ⟨rfl, rfl⟩, ← mul_assoc]
        exact (congrArg (· * _) (sqrt_mul_sqrt (hμ _) (hμ _))).trans (one_mul _)
      · intro e _ he
        rw [detour, if_neg, mul_zero]
        rintro ⟨-, h'⟩
        rw [Dart.rev_rev] at h'
        refine he (Sigma.ext (congrArg Dart.dst h').symm ?_)
        exact (Dart.ext_iff.1 h').2.2.symm
      · exact fun h => absurd (Finset.mem_univ _) h
    · rw [h.2.1 d hd]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [detour, if_neg, mul_zero]
      rintro ⟨-, rfl⟩
      exact hd rfl

/-- The steps after the first one of the detour of an essential path. -/
theorem detour_mem {η : List G.Dart → ℂ} (h : η ∈ essentialPaths G μ k a b) (d e : G.Dart) :
    (fun l => detour μ a η (d :: e :: l)) ∈ essentialPaths G μ k e.dst b := by
  by_cases hd : d.src = a ∧ e = d.rev
  · obtain ⟨rfl, rfl⟩ := hd
    have : (fun l => detour μ d.src η (d :: d.rev :: l)) = (√(μ d.dst / μ d.src) : ℂ) • η :=
      funext fun l => if_pos ⟨rfl, rfl⟩
    rw [this]
    exact Submodule.smul_mem _ _ h
  · have : (fun l => detour μ a η (d :: e :: l)) = 0 := funext fun l => if_neg hd
    rw [this]
    exact zero_mem _

/-- **The first contraction of the sum of all detours** of an essential path is a multiple of this
path, and its other contractions are zero. -/
theorem contract_detours {β : ℝ} (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v) (h0 : s 0 = 1) (h1 : s 1 = β)
    (hs : ∀ j, s (j + 2) = β * s (j + 1) - s j) {η : List G.Dart → ℂ}
    (hη : η ∈ essentialPaths G μ k a b) :
    (∀ l, contract μ a (detours μ s k a η) l = (-1) ^ k * s (k + 1) * η l) ∧
      detours μ s k a η ∈ firstSteps G μ (k + 1) a b := by
  have hne {a : V} (η : List G.Dart → ℂ) {d e : G.Dart} (he : e.src ≠ d.dst) (l : List G.Dart) :
      detour μ a η (d :: e :: l) = 0 := if_neg fun h => he (by rw [h.2]; rfl)
  induction k generalizing a η with
  | zero =>
    have h : detours μ s 0 a η = detour μ a η := funext fun l => by rw [detours, h0, one_mul]
    rw [h]
    refine ⟨fun l => by rw [contract_detour hμ (hβ a), pow_zero, one_mul, h1], rfl,
      fun d hd l => detour_cons_of_ne hd l, fun d hd => mem_succ_iff.2
        ⟨⟨rfl, fun e he l => hne η he l, fun e _ => detour_mem hη d e⟩, fun l => ?_⟩⟩
    rw [contract_detour_cons hμ hd, (mem_zero_iff.1 hη).1]
  | succ k ih =>
    obtain ⟨hη1, hη2⟩ := mem_succ_iff.1 hη
    constructor
    · intro l
      have key : ∑ e : Σ w, Fin (G.adj a w), (√(μ e.1 / μ a) : ℂ) *
          detours μ s k e.1 (fun m => η (⟨a, e.1, e.2⟩ :: m)) (Dart.rev ⟨a, e.1, e.2⟩ :: l) =
            (-1) ^ k * s k * η l := by
        cases k with
        | zero =>
          simp only [detours, h0, one_mul, pow_zero]
          exact sum_detour_rev hμ hη1 l
        | succ k =>
          have h2 : ∑ e : Σ w, Fin (G.adj a w), (√(μ e.1 / μ a) : ℂ) * detours μ s k a
              (fun m => η (⟨a, e.1, e.2⟩ :: Dart.rev ⟨a, e.1, e.2⟩ :: m)) l = 0 := by
            rw [← detours_sum]
            refine (congrArg (fun f => detours μ s k a f l) (funext hη2)).trans ?_
            simpa using detours_sum ∅ (fun _ : Unit => 0) (fun _ => 0) k a l
          calc _ = ∑ e : Σ w, Fin (G.adj a w), ((-1) ^ (k + 1) * s (k + 1) *
                  ((√(μ e.1 / μ a) : ℂ) * detour μ e.1 (fun m => η (⟨a, e.1, e.2⟩ :: m))
                    (Dart.rev ⟨a, e.1, e.2⟩ :: l)) + (√(μ e.1 / μ a) : ℂ) * detours μ s k a
                      (fun m => η (⟨a, e.1, e.2⟩ :: Dart.rev ⟨a, e.1, e.2⟩ :: m)) l) := by
                refine Finset.sum_congr rfl fun e _ => ?_
                rw [detours_succ_cons (a := e.1) (d := Dart.rev ⟨a, e.1, e.2⟩) rfl, mul_add,
                  mul_left_comm]
                rfl
            _ = _ := by
                rw [Finset.sum_add_distrib, h2, add_zero, ← Finset.mul_sum, sum_detour_rev hμ hη1]
      have h3 : contract μ a (detours μ s (k + 1) a η) l =
          (-1) ^ (k + 1) * s (k + 1) * contract μ a (detour μ a η) l + (-1) ^ k * s k * η l := by
        rw [← key, contract, contract, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [detours_succ_cons (d := ⟨a, e.1, e.2⟩) rfl, mul_add, mul_left_comm]
      rw [h3, contract_detour hμ (hβ a), hs]
      ring
    · refine ⟨detours_nil _ _ _, fun d hd l => detours_cons_of_ne _ hd l, fun d hd => ?_⟩
      obtain ⟨h2, h3, h4, h5⟩ := ih (hη1.2.2 d hd)
      have he : (fun l => detours μ s (k + 1) a η (d :: l)) = fun l =>
          (-1) ^ (k + 1) * s (k + 1) * detour μ a η (d :: l) +
            detours μ s k d.dst (fun m => η (d :: m)) l := funext fun l => detours_succ_cons hd l
      rw [he]
      refine mem_succ_iff.2 ⟨⟨?_, fun e he l => ?_, fun e he => ?_⟩, fun l => ?_⟩
      · exact (congrArg₂ (· + ·) (mul_zero _) h3).trans (add_zero 0)
      · exact (congrArg₂ (· + ·) (mul_eq_zero_of_right _ (hne η he l)) (h4 e he l)).trans
          (add_zero 0)
      · exact add_mem (Submodule.smul_mem _ ((-1) ^ (k + 1) * s (k + 1)) (detour_mem hη d e))
          (h5 e he)
      · have h6 : contract μ d.dst (fun l => (-1) ^ (k + 1) * s (k + 1) * detour μ a η (d :: l) +
            detours μ s k d.dst (fun m => η (d :: m)) l) l =
              (-1) ^ (k + 1) * s (k + 1) * contract μ d.dst (fun m => detour μ a η (d :: m)) l +
                contract μ d.dst (detours μ s k d.dst fun m => η (d :: m)) l := by
          simp only [contract, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
        rw [h6, contract_detour_cons hμ hd, h2]
        ring

/-! ### Dimensions -/

variable (G μ k a b)

/-- A family of essential paths, one for every edge from `a`. -/
noncomputable def firstStepsEquiv : firstSteps G μ k a b ≃ₗ[ℂ]
    ∀ e : Σ w, Fin (G.adj a w), essentialPaths G μ k e.1 b :=
  .ofBijective
    { toFun ξ e := ⟨fun l => ξ.1 (⟨a, e.1, e.2⟩ :: l), ξ.2.2.2 _ rfl⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl } <| by
    constructor
    · intro ξ η h
      refine Subtype.ext (funext fun l => ?_)
      cases l with
      | nil => rw [ξ.2.1, η.2.1]
      | cons d l =>
        by_cases hd : d.src = a
        · subst hd
          exact congrFun (congrArg Subtype.val (congrFun h ⟨d.dst, d.index⟩)) l
        · rw [ξ.2.2.1 d hd, η.2.2.1 d hd]
    · classical
      intro f
      refine ⟨⟨fun l => match l with
        | [] => 0
        | d :: l => if h : d.src = a then (f ⟨d.dst, d.index.cast (by rw [h])⟩).1 l else 0,
        rfl, fun d hd l => dif_neg hd, ?_⟩, ?_⟩
      · rintro d rfl
        simp only [dite_true]
        exact (f ⟨d.dst, d.index⟩).2
      · funext e
        refine Subtype.ext (funext fun l => ?_)
        exact dif_pos rfl

/-- Essential paths of length zero. -/
theorem finite_zero : Module.Finite ℂ (essentialPaths G μ 0 a b) :=
  .of_injective (M := essentialPaths G μ 0 a b) (N := ℂ)
    ((LinearMap.proj []).comp (essentialPaths G μ 0 a b).subtype) fun ξ η h => by
      refine Subtype.ext (funext fun l => ?_)
      cases l with
      | nil => exact h
      | cons d l => rw [(mem_zero_iff.1 ξ.2).1, (mem_zero_iff.1 η.2).1]

/-- There are finitely many paths. -/
instance finite (k : ℕ) (a b : V) : Module.Finite ℂ (essentialPaths G μ k a b) := by
  induction k generalizing a with
  | zero => exact finite_zero G μ a b
  | succ k ih =>
    have := Module.Finite.equiv (firstStepsEquiv G μ k a b).symm
    exact Submodule.finiteDimensional_of_le fun ξ hξ => (mem_succ_iff.1 hξ).1

instance : Module.Finite ℂ (firstSteps G μ k a b) :=
  Module.Finite.equiv (firstStepsEquiv G μ k a b).symm

/-- The dimension of the space of families. -/
theorem finrank_firstSteps : Module.finrank ℂ (firstSteps G μ k a b) =
    ∑ w, G.adj a w * Module.finrank ℂ (essentialPaths G μ k w b) := by
  rw [(firstStepsEquiv G μ k a b).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun w _ => ?_
  change ∑ _i : Fin (G.adj a w), Module.finrank ℂ (essentialPaths G μ k w b) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- The dimension of the space of essential paths of length zero. -/
theorem finrank_zero [DecidableEq V] :
    Module.finrank ℂ (essentialPaths G μ 0 a b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    classical
    refine (LinearEquiv.finrank_eq (N := ℂ) (.ofBijective
      ((LinearMap.proj []).comp (essentialPaths G μ 0 a a).subtype)
      ⟨fun ξ η h => ?_, fun c => ?_⟩)).trans (Module.finrank_self ℂ)
    · refine Subtype.ext (funext fun l => ?_)
      cases l with
      | nil => exact h
      | cons d l => rw [(mem_zero_iff.1 ξ.2).1, (mem_zero_iff.1 η.2).1]
    · exact ⟨⟨Pi.single [] c, mem_zero_iff.2
        ⟨fun d l => Pi.single_eq_of_ne (List.cons_ne_nil d l) c, fun h => absurd rfl h⟩⟩,
        Pi.single_eq_same (M := fun _ : List G.Dart => ℂ) [] c⟩
  · have : essentialPaths G μ 0 a b = ⊥ := (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun l => by
      cases l with
      | nil => exact (mem_zero_iff.1 hξ).2 h
      | cons d l => exact (mem_zero_iff.1 hξ).1 d l
    rw [this, finrank_bot]

/-- An essential path of length one is any combination of edges. -/
theorem essentialPaths_one : essentialPaths G μ 1 a b = firstSteps G μ 0 a b := by
  ext ξ
  refine ⟨fun h => (mem_succ_iff.1 h).1, fun h => mem_succ_iff.2 ⟨h, fun l =>
    Finset.sum_eq_zero fun e _ => mul_eq_zero_of_right _ ((mem_zero_iff.1 (h.2.2 _ rfl)).1 _ l)⟩⟩

/-- The dimension of the space of essential paths of length one. -/
theorem finrank_one : Module.finrank ℂ (essentialPaths G μ 1 a b) = G.adj a b := by
  classical
  rw [essentialPaths_one, finrank_firstSteps]
  simp [finrank_zero]

/-- The first contraction of a family of essential paths is an essential path. -/
noncomputable def firstContraction :
    firstSteps G μ (k + 1) a b →ₗ[ℂ] essentialPaths G μ k a b where
  toFun ξ := ⟨contract μ a ξ.1, by
    refine mem_iff.2 ⟨fun l hl => ?_, fun l l' v => ?_⟩
    · obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      obtain ⟨h1, h2⟩ := (mem_iff.1 (ξ.2.2.2 ⟨a, e.1, e.2⟩ rfl)).1 _ (right_ne_zero_of_mul he)
      exact ⟨by simpa using h1, h2.2⟩
    · simp only [contract, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun e _ => ?_
      have h := (mem_iff.1 (ξ.2.2.2 ⟨a, e.1, e.2⟩ rfl)).2 (Dart.rev ⟨a, e.1, e.2⟩ :: l) l' v
      simp only [mul_left_comm _ (√(μ e.1 / μ a) : ℂ), ← Finset.mul_sum]
      exact mul_eq_zero_of_right _ h⟩
  map_add' ξ η := Subtype.ext (funext fun l => by
    simp [contract, mul_add, Finset.sum_add_distrib])
  map_smul' c ξ := Subtype.ext (funext fun l => by
    simp [contract, Finset.mul_sum, mul_left_comm _ c])

/-- The recursion of the dimensions. -/
theorem finrank_add_two {s : ℕ → ℂ} {β : ℝ} (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v) (h0 : s 0 = 1) (h1 : s 1 = β)
    (hs : ∀ j, s (j + 2) = β * s (j + 1) - s j) (hk : s (k + 1) ≠ 0) :
    Module.finrank ℂ (essentialPaths G μ (k + 2) a b) +
      Module.finrank ℂ (essentialPaths G μ k a b) =
        ∑ w, G.adj a w * Module.finrank ℂ (essentialPaths G μ (k + 1) w b) := by
  have hr : LinearMap.range (firstContraction G μ k a b) = ⊤ := LinearMap.range_eq_top.2 fun η => by
    obtain ⟨h2, h3⟩ := contract_detours hμ hβ h0 h1 hs η.2
    refine ⟨((-1) ^ k * s (k + 1))⁻¹ • ⟨_, h3⟩, ?_⟩
    rw [map_smul]
    refine Subtype.ext (funext fun l => ?_)
    change _ * contract μ a (detours μ s k a η.1) l = _
    rw [h2, inv_mul_cancel_left₀ (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hk)]
  have hker : LinearMap.ker (firstContraction G μ k a b) =
      (essentialPaths G μ (k + 2) a b).submoduleOf (firstSteps G μ (k + 1) a b) := by
    ext ξ
    change _ ↔ ξ.1 ∈ essentialPaths G μ (k + 2) a b
    rw [LinearMap.mem_ker, mem_succ_iff, and_iff_right ξ.2, ← Subtype.coe_inj]
    exact funext_iff
  have hle : essentialPaths G μ (k + 2) a b ≤ firstSteps G μ (k + 1) a b := fun ξ hξ =>
    (mem_succ_iff.1 hξ).1
  have h := (firstContraction G μ k a b).finrank_range_add_finrank_ker
  rwa [hr, finrank_top, hker, (Submodule.submoduleOfEquivOfLe hle).finrank_eq, finrank_firstSteps,
    add_comm] at h

/-! ### Chebyshev polynomials -/

open Polynomial Polynomial.Chebyshev

variable {G μ k a b} {β : ℝ} {n : ℕ}

/-- The recursion of the dimensions, in terms of the Chebyshev polynomials. -/
theorem finrank_add_two_of_eval (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v)
    (hS : ∀ j : ℕ, j < n → (S ℝ j).eval β ≠ 0) (hk : k + 1 < n) :
    Module.finrank ℂ (essentialPaths G μ (k + 2) a b) +
      Module.finrank ℂ (essentialPaths G μ k a b) =
        ∑ w, G.adj a w * Module.finrank ℂ (essentialPaths G μ (k + 1) w b) := by
  refine finrank_add_two G μ k a b (s := fun j => ((S ℝ (j : ℕ)).eval β : ℝ)) hμ hβ (by simp)
    (by simp) (fun j => ?_) (Complex.ofReal_ne_zero.2 (hS _ hk))
  push_cast
  rw [S_add_two]
  simp

/-- **The dimensions of the spaces of essential paths** form the matrices `S_k(A)`, where `A` is the
adjacency matrix. -/
theorem finrank_eq_aeval [DecidableEq V] (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v)
    (hS : ∀ j : ℕ, j < n → (S ℝ j).eval β ≠ 0) (hk : k ≤ n) :
    (Module.finrank ℂ (essentialPaths G μ k a b) : ℤ) =
      aeval (Matrix.of fun v w => (G.adj v w : ℤ)) (S ℤ k) a b := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero => simp [finrank_zero, Matrix.one_apply]
  | one => simp [finrank_one]
  | more k ih ih' =>
    have h := congrArg (Nat.cast : ℕ → ℤ)
      (finrank_add_two_of_eval (k := k) (a := a) (b := b) hμ hβ hS (by omega))
    rw [Nat.cast_add, ih (by omega), ← eq_sub_iff_add_eq] at h
    rw [h, Nat.cast_add, Nat.cast_two, S_add_two, map_sub, map_mul, aeval_X, Matrix.sub_apply,
      Matrix.mul_apply]
    push_cast at ih' ⊢
    simp only [ih' (by omega), Matrix.of_apply]

/-- The dimensions, weighted by the eigenvector. -/
theorem sum_finrank_mul (hμ : ∀ v, 0 < μ v) (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v)
    (hS : ∀ j : ℕ, j < n → (S ℝ j).eval β ≠ 0) (hk : k ≤ n) :
    ∑ b, Module.finrank ℂ (essentialPaths G μ k a b) * μ b = (S ℝ k).eval β * μ a := by
  induction k using Nat.twoStepInduction generalizing a with
  | zero =>
    classical
    simp [finrank_zero]
  | one => simpa [finrank_one] using hβ a
  | more k ih ih' =>
    have h (b : V) := congrArg (Nat.cast : ℕ → ℝ)
      (finrank_add_two_of_eval (k := k) (a := a) (b := b) hμ hβ hS (by omega))
    simp only [Nat.cast_add, ← eq_sub_iff_add_eq] at h
    simp only [h, sub_mul, Finset.sum_sub_distrib, ih (by omega)]
    push_cast at ih' ⊢
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ih' (by omega), mul_left_comm _ (eval β _), hβ]
    rw [S_add_two, eval_sub, eval_mul, eval_X]
    ring

/-- **No essential path has length `n`** or more, if `S_n` is the first of the Chebyshev polynomials
that vanishes at the eigenvalue. -/
theorem essentialPaths_eq_bot (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v)
    (hS : ∀ j : ℕ, j < n → (S ℝ j).eval β ≠ 0) (h0 : (S ℝ n).eval β = 0) (hk : n ≤ k) :
    essentialPaths G μ k a b = ⊥ := by
  induction hk generalizing a with
  | refl =>
    have h := sum_finrank_mul (a := a) hμ hβ hS le_rfl
    rw [h0, zero_mul, Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
      mul_nonneg (Nat.cast_nonneg _) (hμ b).le] at h
    have h1 := (mul_eq_zero.1 (h b (Finset.mem_univ b))).resolve_right (hμ b).ne'
    exact Submodule.finrank_eq_zero.1 (by exact_mod_cast h1)
  | step hk ih =>
    refine (Submodule.eq_bot_iff _).2 fun ξ hξ => funext fun l => ?_
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := mem_succ_iff.1 hξ
    cases l with
    | nil => exact h1
    | cons d l =>
      by_cases hd : d.src = a
      · have h4 := h3 d hd
        rw [ih] at h4
        exact congrFun h4 l
      · exact h2 d hd l

/-- The rows of the matrices `S_k(A)` are determined by a recursion. -/
theorem aeval_eq [DecidableEq V] {t : ℕ → V → ℕ} {m : ℕ} (h0 : ∀ b, t 0 b = if a = b then 1 else 0)
    (h1 : ∀ b, t 1 b = G.adj a b)
    (h : ∀ k, k + 2 ≤ m → ∀ b, t (k + 2) b + t k b = ∑ c, t (k + 1) c * G.adj c b)
    (hk : k ≤ m) (b : V) : aeval (Matrix.of fun v w => (G.adj v w : ℤ)) (S ℤ k) a b = t k b := by
  induction k using Nat.twoStepInduction generalizing b with
  | zero => simp [Matrix.one_apply, h0]
  | one => simp [h1]
  | more k ih ih' =>
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (h k hk b)
    rw [Nat.cast_add, Nat.cast_two, S_add_two, mul_comm, map_sub, map_mul, aeval_X,
      Matrix.sub_apply, Matrix.mul_apply, ih (by omega)]
    push_cast at h2 ih'
    rw [Finset.sum_congr rfl fun c _ => by rw [ih' (by omega) c, Matrix.of_apply], ← h2]
    ring

/-- The dimensions of the spaces of essential paths from a vertex are determined by a recursion:
prolonging the paths of length `k + 1` by an edge gives those of length `k + 2` and of length
`k`. -/
theorem finrank_eq [DecidableEq V] (hμ : ∀ v, 0 < μ v)
    (hβ : ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v)
    (hS : ∀ j : ℕ, j < n → (S ℝ j).eval β ≠ 0) {t : ℕ → V → ℕ} {m : ℕ} (hm : m ≤ n)
    (h0 : ∀ b, t 0 b = if a = b then 1 else 0) (h1 : ∀ b, t 1 b = G.adj a b)
    (h : ∀ k, k + 2 ≤ m → ∀ b, t (k + 2) b + t k b = ∑ c, t (k + 1) c * G.adj c b)
    (hk : k ≤ m) (b : V) : Module.finrank ℂ (essentialPaths G μ k a b) = t k b :=
  Nat.cast_injective (R := ℤ)
    ((finrank_eq_aeval hμ hβ hS (hk.trans hm)).trans (aeval_eq h0 h1 h hk b))

/-! ### The eigenvalue of a Dynkin diagram -/

/-- The values of the Chebyshev polynomials at the eigenvalue of the Dynkin diagram `Aₙ`. -/
theorem eval_two_mul_cos (hn : 0 < n) (k : ℕ) :
    (S ℝ k).eval (2 * Real.cos (Real.pi / (n + 1))) =
      Real.sin ((k + 1) * Real.pi / (n + 1)) / Real.sin (Real.pi / (n + 1)) := by
  have h1 : (1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ hn
  have h2 : 0 < Real.sin (Real.pi / (n + 1)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos h1)
  rw [eq_div_iff h2.ne', S_two_mul_real_cos, mul_div_assoc, Int.cast_natCast]

/-- The first `n` Chebyshev polynomials do not vanish at the eigenvalue. -/
theorem eval_two_mul_cos_pos (hk : k < n) :
    0 < (S ℝ k).eval (2 * Real.cos (Real.pi / (n + 1))) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hk' : (k : ℝ) + 1 < n + 1 := by exact_mod_cast Nat.succ_lt_succ hk
  rw [eval_two_mul_cos (by omega)]
  refine div_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_)
  · rw [div_lt_iff₀ hn, mul_comm]
    exact mul_lt_mul_of_pos_left hk' Real.pi_pos
  · exact div_lt_self Real.pi_pos (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])

/-- The next Chebyshev polynomial vanishes at the eigenvalue. -/
theorem eval_two_mul_cos_self (hn : 0 < n) :
    (S ℝ n).eval (2 * Real.cos (Real.pi / (n + 1))) = 0 := by
  rw [eval_two_mul_cos hn, mul_comm, mul_div_assoc, div_self (by positivity), mul_one, Real.sin_pi,
    zero_div]

end Published2.Paragroup.EssentialPath
