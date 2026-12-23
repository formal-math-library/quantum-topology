/-
Asymptotic classes of families in a graded completion: tempered and negligible families.
-/
import Canon.Lemmas.KZAssociator.Calculus
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Tempered and negligible families in a graded completion

The holonomy of the Knizhnik–Zamolodchikov connection along a path that starts or ends near a
collision of points diverges like a power of the logarithm of the distance, in every degree.
This file contains the bookkeeping for such families `S ε`, `ε → 0⁺`, with values in a graded
completion, in the weak componentwise sense of `Canon.Lemmas.KZAssociator.Calculus`.

* A class of scalar families is a complex subspace `C` of `ι → ℂ`.  A family of vectors lies
  weakly in `C` if all its linear functionals do (`KZAssociator.WMem`), and a family in a graded
  completion lies in `C` if all its components do (`KZAssociator.DMem`).  Products of two
  families lie in a class `C₃` as soon as `C₁ C₂ ⊆ C₃` and the graded pieces are
  finite-dimensional (`KZAssociator.DMem.mul`).
* `KZAssociator.tempered` is the class of the functions of `ε > 0` that are `O(ε ^ (-α))` as
  `ε → 0⁺` for every `α > 0`, and `KZAssociator.negligible` that of the functions that are
  `O(ε ^ α)` for some `α > 0`.  Constants, convergent functions, `log ε` and its powers are
  tempered; tempered functions form a ring in which the negligible ones are an ideal, and
  negligible functions tend to zero.
* `KZAssociator.IsTempered`, `KZAssociator.IsNegligible`: the families in a graded completion
  whose components lie in these classes, and `KZAssociator.AsympEq`: two families differ by a
  negligible one.  Sums and products of tempered families are tempered, the product of a
  negligible and a tempered family is negligible, the inverse of a tempered family with constant
  term `1` is tempered, and asymptotic equality of tempered families is compatible with products
  and inverses (`KZAssociator.AsympEq.mul`, `KZAssociator.AsympEq.inverse`).
-/

open Filter Topology Asymptotics

noncomputable section

namespace KZAssociator

section WeakClass

variable {ι : Type*} {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P]

/-- Weak membership in a class of scalar families: every linear functional of the family of
vectors `f` lies in the class `C`. -/
def WMem (C : Submodule ℂ (ι → ℂ)) (f : ι → M) : Prop :=
  ∀ ℓ : M →ₗ[ℂ] ℂ, (fun i => ℓ (f i)) ∈ C

namespace WMem

variable {C C₁ C₂ C₃ : Submodule ℂ (ι → ℂ)} {f g : ι → M}

/-- The zero family lies in every class. -/
theorem zero (C : Submodule ℂ (ι → ℂ)) : WMem C (fun _ : ι => (0 : M)) := fun ℓ => by
  have h : (fun _ : ι => ℓ (0 : M)) = 0 := funext fun _ => map_zero ℓ
  rw [h]
  exact C.zero_mem

/-- The sum of two families of a class. -/
theorem add (hf : WMem C f) (hg : WMem C g) : WMem C (fun i => f i + g i) := fun ℓ => by
  have h : (fun i => ℓ (f i + g i)) = (fun i => ℓ (f i)) + fun i => ℓ (g i) :=
    funext fun _ => map_add ℓ _ _
  rw [h]
  exact C.add_mem (hf ℓ) (hg ℓ)

/-- The opposite of a family of a class. -/
theorem neg (hf : WMem C f) : WMem C (fun i => -f i) := fun ℓ => by
  have h : (fun i => ℓ (-f i)) = -fun i => ℓ (f i) := funext fun _ => map_neg ℓ _
  rw [h]
  exact C.neg_mem (hf ℓ)

/-- A linear map carries the families of a class to families of the class. -/
theorem linear (φ : M →ₗ[ℂ] N) (hf : WMem C f) : WMem C (fun i => φ (f i)) := fun ℓ =>
  hf (ℓ.comp φ)

/-- A constant multiple of a family of a class. -/
theorem const_smul (c : ℂ) (hf : WMem C f) : WMem C (fun i => c • f i) := fun ℓ => by
  have h : (fun i => ℓ (c • f i)) = c • fun i => ℓ (f i) := funext fun _ => map_smul ℓ _ _
  rw [h]
  exact C.smul_mem c (hf ℓ)

/-- A finite sum of families of a class. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → ι → M} (h : ∀ k ∈ s, WMem C (F k)) :
    WMem C (fun i => ∑ k ∈ s, F k i) := fun ℓ => by
  have h' : (fun i => ℓ (∑ k ∈ s, F k i)) = ∑ k ∈ s, fun i => ℓ (F k i) := by
    funext i
    rw [map_sum, Finset.sum_apply]
  rw [h']
  exact C.sum_mem fun k hk => h k hk ℓ

/-- A scalar family of a class times a fixed vector. -/
theorem smul_const {c : ι → ℂ} (hc : c ∈ C) (m : M) : WMem C (fun i => c i • m) := fun ℓ => by
  have h : (fun i => ℓ (c i • m)) = ℓ m • c := by
    funext i
    rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rw [h]
  exact C.smul_mem _ hc

/-- The image under a bilinear map of a family of the class `C₁` that stays in a
finite-dimensional subspace and a family of the class `C₂` lies in `C₃` if `C₁ C₂ ⊆ C₃`. -/
theorem bilin (B : M →ₗ[ℂ] N →ₗ[ℂ] P) {g : ι → N} (V : Submodule ℂ M)
    [FiniteDimensional ℂ V] (hf : WMem C₁ f) (hfV : ∀ i, f i ∈ V) (hg : WMem C₂ g)
    (hC : ∀ u ∈ C₁, ∀ v ∈ C₂, u * v ∈ C₃) : WMem C₃ (fun i => B (f i) (g i)) := by
  intro ℓ
  obtain ⟨k, φ, b, -, hexp⟩ := exists_coordinates V
  have hfun : (fun i => ℓ (B (f i) (g i))) =
      ∑ j, (fun i => φ j (f i)) * fun i => ℓ (B (b j) (g i)) := by
    funext i
    conv_lhs => rw [hexp (f i) (hfV i)]
    simp [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  rw [hfun]
  exact C₃.sum_mem fun j _ => hC _ (hf (φ j)) _ (hg (ℓ.comp (B (b j))))

/-- A family of a class lies in every larger class. -/
theorem mono (hf : WMem C₁ f) (h : C₁ ≤ C₂) : WMem C₂ f := fun ℓ => h (hf ℓ)

end WMem

end WeakClass

section Scalar

/-- The tempered functions of `ε > 0`: those that are `O(ε ^ (-α))` as `ε → 0⁺` for every
`α > 0`, as the powers of `log ε` are. -/
def tempered : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∀ α : ℝ, 0 < α → f =O[𝓝[>] 0] fun ε : ℝ => ε ^ (-α)}
  add_mem' := fun hf hg α hα => (hf α hα).add (hg α hα)
  zero_mem' := fun _ _ => isBigO_zero _ _
  smul_mem' := fun c _ hf α hα => (hf α hα).const_smul_left c

/-- The negligible functions of `ε > 0`: those that are `O(ε ^ α)` as `ε → 0⁺` for some
`α > 0`. -/
def negligible : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | ∃ α : ℝ, 0 < α ∧ f =O[𝓝[>] 0] fun ε : ℝ => ε ^ α}
  add_mem' := by
    rintro f g ⟨α, hα, hf⟩ ⟨β, hβ, hg⟩
    have key : ∀ γ : ℝ, min α β ≤ γ →
        (fun ε : ℝ => ε ^ γ) =O[𝓝[>] 0] fun ε : ℝ => ε ^ min α β := fun γ hγ => by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _),
        Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hγ
    exact ⟨min α β, lt_min hα hβ,
      (hf.trans (key α (min_le_left _ _))).add (hg.trans (key β (min_le_right _ _)))⟩
  zero_mem' := ⟨1, one_pos, isBigO_zero _ _⟩
  smul_mem' := by
    rintro c f ⟨α, hα, hf⟩
    exact ⟨α, hα, hf.const_smul_left c⟩

/-- A function that converges as `ε → 0⁺` is tempered. -/
theorem mem_tempered_of_tendsto {f : ℝ → ℂ} {c : ℂ} (h : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    f ∈ tempered := fun α hα => by
  refine (h.isBigO_one ℝ).trans (IsBigO.of_bound 1 ?_)
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
  rw [one_mul, norm_one, Real.norm_of_nonneg (Real.rpow_nonneg hε.1.le _)]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2 (neg_nonpos.2 hα.le)

/-- Constant functions are tempered. -/
theorem const_mem_tempered (c : ℂ) : (fun _ : ℝ => c) ∈ tempered :=
  mem_tempered_of_tendsto tendsto_const_nhds

/-- The product of two tempered functions is tempered. -/
theorem mul_mem_tempered {f g : ℝ → ℂ} (hf : f ∈ tempered) (hg : g ∈ tempered) :
    f * g ∈ tempered := fun α hα => by
  refine ((hf (α / 2) (half_pos hα)).mul (hg (α / 2) (half_pos hα))).congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← Real.rpow_add hε]
  congr 1
  ring

/-- The product of a negligible function and a tempered function is negligible. -/
theorem mul_mem_negligible {f g : ℝ → ℂ} (hf : f ∈ negligible) (hg : g ∈ tempered) :
    f * g ∈ negligible := by
  obtain ⟨α, hα, hf⟩ := hf
  refine ⟨α / 2, half_pos hα, (hf.mul (hg (α / 2) (half_pos hα))).congr' EventuallyEq.rfl ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← Real.rpow_add hε]
  congr 1
  ring

/-- The product of a tempered function and a negligible function is negligible. -/
theorem mul_mem_negligible' {f g : ℝ → ℂ} (hf : f ∈ tempered) (hg : g ∈ negligible) :
    f * g ∈ negligible := by
  rw [mul_comm]
  exact mul_mem_negligible hg hf

/-- A negligible function tends to zero. -/
theorem tendsto_zero_of_mem_negligible {f : ℝ → ℂ} (hf : f ∈ negligible) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨α, hα, hf⟩ := hf
  refine hf.trans_tendsto ?_
  exact (Filter.Tendsto.rpow_const_nhds_zero (f := fun ε : ℝ => ε) tendsto_id hα).mono_left
    nhdsWithin_le_nhds

/-- Negligible functions are tempered. -/
theorem negligible_le_tempered : negligible ≤ tempered := fun _ hf =>
  mem_tempered_of_tendsto (tendsto_zero_of_mem_negligible hf)

/-- The powers of a tempered function are tempered. -/
theorem pow_mem_tempered {f : ℝ → ℂ} (hf : f ∈ tempered) (n : ℕ) : f ^ n ∈ tempered := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact const_mem_tempered 1
  | succ n ih =>
    rw [pow_succ]
    exact mul_mem_tempered ih hf

/-- The logarithm is tempered. -/
theorem log_mem_tempered : (fun ε : ℝ => (Real.log ε : ℂ)) ∈ tempered := fun α hα => by
  have h1 := (isLittleO_log_rpow_nhdsGT_zero (neg_lt_zero.2 hα)).isBigO.norm_left
  have h2 : (fun ε : ℝ => ‖(Real.log ε : ℂ)‖) =O[𝓝[>] 0] fun ε : ℝ => ε ^ (-α) :=
    h1.congr_left fun ε => (Complex.norm_real _).symm
  exact h2.of_norm_left

/-- A function that is eventually a function bounded by a multiple of `ε ^ α`, with `α > 0`,
is negligible. -/
theorem mem_negligible_of_le {f : ℝ → ℂ} {α C : ℝ} (hα : 0 < α)
    (h : ∀ᶠ ε in 𝓝[>] 0, ‖f ε‖ ≤ C * ε ^ α) : f ∈ negligible := by
  refine ⟨α, hα, IsBigO.of_bound C ?_⟩
  filter_upwards [h, self_mem_nhdsWithin] with ε hε hpos
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hpos) _)]

/-- A function that is eventually dominated by a negligible function is negligible. -/
theorem mem_negligible_of_norm_le {f g : ℝ → ℂ} (hg : g ∈ negligible)
    (h : ∀ᶠ ε in 𝓝[>] 0, ‖f ε‖ ≤ ‖g ε‖) : f ∈ negligible := by
  obtain ⟨α, hα, hg⟩ := hg
  exact ⟨α, hα, (IsBigO.of_bound 1 (h.mono fun ε hε => by rwa [one_mul])).trans hg⟩

/-- A function eventually equal to a tempered function is tempered. -/
theorem mem_tempered_congr {f g : ℝ → ℂ} (hf : f ∈ tempered) (h : g =ᶠ[𝓝[>] 0] f) :
    g ∈ tempered := fun α hα => (hf α hα).congr' h.symm EventuallyEq.rfl

/-- A function eventually equal to a negligible function is negligible. -/
theorem mem_negligible_congr {f g : ℝ → ℂ} (hf : f ∈ negligible) (h : g =ᶠ[𝓝[>] 0] f) :
    g ∈ negligible := by
  obtain ⟨α, hα, hf⟩ := hf
  exact ⟨α, hα, hf.congr' h.symm EventuallyEq.rfl⟩

end Scalar

section Graded

open Finset

variable {A : Type*} [Ring A] [Algebra ℂ A] (𝒜 : ℕ → Submodule ℂ A) [SetLike.GradedMonoid 𝒜]
variable {ι : Type*}

/-- Componentwise weak membership in a class of scalar families: every linear functional of
every component of the family `S` in the graded completion lies in the class `C`. -/
def DMem (C : Submodule ℂ (ι → ℂ)) (S : ι → GradedCompletion 𝒜) : Prop :=
  ∀ d, WMem C (fun i => GradedCompletion.component 𝒜 d (S i))

namespace DMem

variable {𝒜} {C C₁ C₂ C₃ : Submodule ℂ (ι → ℂ)} {S T : ι → GradedCompletion 𝒜}

/-- The zero family lies in every class. -/
theorem zero (C : Submodule ℂ (ι → ℂ)) : DMem 𝒜 C (fun _ : ι => (0 : GradedCompletion 𝒜)) :=
  fun d => by
    simp only [map_zero]
    exact WMem.zero C

/-- The sum of two families of a class. -/
theorem add (hS : DMem 𝒜 C S) (hT : DMem 𝒜 C T) : DMem 𝒜 C (fun i => S i + T i) := fun d => by
  simp only [map_add]
  exact (hS d).add (hT d)

/-- The opposite of a family of a class. -/
theorem neg (hS : DMem 𝒜 C S) : DMem 𝒜 C (fun i => -S i) := fun d => by
  simp only [map_neg]
  exact (hS d).neg

/-- The product of a family of a class and a constant. -/
theorem mul_const (c : GradedCompletion 𝒜) (hS : DMem 𝒜 C S) :
    DMem 𝒜 C (fun i => S i * c) := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WMem.sum _ fun p _ =>
    (hS p.1).linear (LinearMap.mulRight ℂ (GradedCompletion.component 𝒜 p.2 c))

/-- The product of a family of the class `C₁` and a family of the class `C₂` lies in `C₃` if
`C₁ C₂ ⊆ C₃`, when the graded pieces are finite-dimensional. -/
theorem mul [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : DMem 𝒜 C₁ S) (hT : DMem 𝒜 C₂ T)
    (hC : ∀ u ∈ C₁, ∀ v ∈ C₂, u * v ∈ C₃) : DMem 𝒜 C₃ (fun i => S i * T i) := fun d => by
  simp only [GradedCompletion.component_mul]
  exact WMem.sum _ fun p _ =>
    WMem.bilin (LinearMap.mul ℂ A) (𝒜 p.1) (hS p.1)
      (fun i => GradedCompletion.component_mem _ _) (hT p.2) hC

/-- A family of a class lies in every larger class. -/
theorem mono (hS : DMem 𝒜 C₁ S) (h : C₁ ≤ C₂) : DMem 𝒜 C₂ S := fun d => (hS d).mono h

/-- A constant family lies in every class that contains the constant functions. -/
theorem const (h1 : (fun _ : ι => (1 : ℂ)) ∈ C) (c : GradedCompletion 𝒜) :
    DMem 𝒜 C (fun _ : ι => c) := fun d ℓ => by
  have h : (fun _ : ι => ℓ (GradedCompletion.component 𝒜 d c)) =
      ℓ (GradedCompletion.component 𝒜 d c) • fun _ : ι => (1 : ℂ) := by
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_one]
  rw [h]
  exact C.smul_mem _ h1

/-- The inverses of the members of a family of series with constant term `1` of a class that
contains the constants and is closed under products lie in the class, when the graded pieces
are finite-dimensional. -/
theorem inverse [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : DMem 𝒜 C S)
    (h1 : (fun _ : ι => (1 : ℂ)) ∈ C) (hC : ∀ u ∈ C, ∀ v ∈ C, u * v ∈ C)
    (h0 : ∀ i, GradedCompletion.component 𝒜 0 (S i) = 1) :
    DMem 𝒜 C (fun i => Ring.inverse (S i)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have h : (fun i => GradedCompletion.component 𝒜 0 (Ring.inverse (S i))) =
          fun _ : ι => (1 : ℂ) • (1 : A) := by
        funext i
        rw [component_zero_inverse (h0 i), one_smul]
      rw [h]
      exact WMem.smul_const h1 1
    · have hmem : ((0, d) : ℕ × ℕ) ∈ antidiagonal d := mem_antidiagonal.2 (zero_add d)
      have h : (fun i => GradedCompletion.component 𝒜 d (Ring.inverse (S i))) =
          fun i => -∑ p ∈ (antidiagonal d).erase (0, d),
            GradedCompletion.component 𝒜 p.1 (S i) *
              GradedCompletion.component 𝒜 p.2 (Ring.inverse (S i)) := by
        funext i
        have e := congr(GradedCompletion.component 𝒜 d $(mul_inverse (h0 i)))
        rw [GradedCompletion.component_mul, GradedCompletion.component_one,
          if_neg hd.ne', ← Finset.add_sum_erase _ _ hmem, h0 i, one_mul] at e
        exact eq_neg_of_add_eq_zero_left e
      rw [h]
      refine (WMem.sum _ fun p hp => ?_).neg
      have hp' := Finset.mem_erase.1 hp
      have hsum : p.1 + p.2 = d := mem_antidiagonal.1 hp'.2
      have hlt : p.2 < d := by
        rcases Nat.eq_zero_or_pos p.1 with h0' | hpos
        · exact absurd (Prod.ext h0' (by simp only; omega)) hp'.1
        · omega
      exact WMem.bilin (LinearMap.mul ℂ A) (𝒜 p.1) (hS p.1)
        (fun i => GradedCompletion.component_mem _ _) (ih p.2 hlt) hC

end DMem

/-- A tempered family in a graded completion: every linear functional of every component is a
tempered function of `ε > 0`, that is, `O(ε ^ (-α))` as `ε → 0⁺` for every `α > 0`. -/
def IsTempered (S : ℝ → GradedCompletion 𝒜) : Prop := DMem 𝒜 tempered S

/-- A negligible family in a graded completion: every linear functional of every component is
a negligible function of `ε > 0`, that is, `O(ε ^ α)` as `ε → 0⁺` for some `α > 0`. -/
def IsNegligible (S : ℝ → GradedCompletion 𝒜) : Prop := DMem 𝒜 negligible S

/-- Asymptotic equality of two families in a graded completion: their difference is
negligible. -/
def AsympEq (S T : ℝ → GradedCompletion 𝒜) : Prop := IsNegligible 𝒜 fun ε => S ε - T ε

variable {𝒜} {S T S' T' : ℝ → GradedCompletion 𝒜}

/-- A negligible family is tempered. -/
theorem IsNegligible.isTempered (h : IsNegligible 𝒜 S) : IsTempered 𝒜 S :=
  DMem.mono h negligible_le_tempered

/-- A constant family is tempered. -/
theorem isTempered_const (c : GradedCompletion 𝒜) : IsTempered 𝒜 fun _ : ℝ => c :=
  DMem.const (const_mem_tempered 1) c

namespace IsTempered

/-- The sum of two tempered families is tempered. -/
theorem add (hS : IsTempered 𝒜 S) (hT : IsTempered 𝒜 T) : IsTempered 𝒜 fun ε => S ε + T ε :=
  DMem.add hS hT

/-- The product of two tempered families is tempered. -/
theorem mul [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : IsTempered 𝒜 S) (hT : IsTempered 𝒜 T) :
    IsTempered 𝒜 fun ε => S ε * T ε :=
  DMem.mul hS hT fun _ hu _ hv => mul_mem_tempered hu hv

/-- The inverse of a tempered family of series with constant term `1` is tempered. -/
theorem inverse [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : IsTempered 𝒜 S)
    (h0 : ∀ ε, GradedCompletion.component 𝒜 0 (S ε) = 1) :
    IsTempered 𝒜 fun ε => Ring.inverse (S ε) :=
  DMem.inverse hS (const_mem_tempered 1) (fun _ hu _ hv => mul_mem_tempered hu hv) h0

/-- A family that is eventually equal to a tempered family is tempered. -/
theorem congr' (hS : IsTempered 𝒜 S) (h : T =ᶠ[𝓝[>] 0] S) : IsTempered 𝒜 T := fun d ℓ =>
  mem_tempered_congr (hS d ℓ) (h.mono fun _ hε => by simp only [hε])

end IsTempered

namespace IsNegligible

/-- The sum of two negligible families is negligible. -/
theorem add (hS : IsNegligible 𝒜 S) (hT : IsNegligible 𝒜 T) :
    IsNegligible 𝒜 fun ε => S ε + T ε :=
  DMem.add hS hT

/-- The negative of a negligible family is negligible. -/
theorem neg (hS : IsNegligible 𝒜 S) : IsNegligible 𝒜 fun ε => -S ε := DMem.neg hS

/-- The product of a negligible family and a tempered family is negligible. -/
theorem mul_isTempered [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : IsNegligible 𝒜 S)
    (hT : IsTempered 𝒜 T) : IsNegligible 𝒜 fun ε => S ε * T ε :=
  DMem.mul hS hT fun _ hu _ hv => mul_mem_negligible hu hv

/-- A family that is eventually equal to a negligible family is negligible. -/
theorem congr' (hS : IsNegligible 𝒜 S) (h : T =ᶠ[𝓝[>] 0] S) : IsNegligible 𝒜 T := fun d ℓ =>
  mem_negligible_congr (hS d ℓ) (h.mono fun _ hε => by simp only [hε])

end IsNegligible

/-- The product of a tempered family and a negligible family is negligible. -/
theorem IsTempered.mul_isNegligible [∀ d, FiniteDimensional ℂ (𝒜 d)] (hS : IsTempered 𝒜 S)
    (hT : IsNegligible 𝒜 T) : IsNegligible 𝒜 fun ε => S ε * T ε :=
  DMem.mul hS hT fun _ hu _ hv => mul_mem_negligible' hu hv

/-- The exponentials `exp (c(ε) a)` of the multiples of an element `a` of degree one by a
tempered function, such as a multiple of `log ε`, form a tempered family. -/
theorem isTempered_expS (a : 𝒜 1) {c : ℝ → ℂ} (hc : c ∈ tempered) :
    IsTempered 𝒜 fun ε => expS a (c ε) := fun d => by
  simp only [component_expS]
  have h : (fun ε => ((d.factorial : ℂ)⁻¹ * c ε ^ d)) ∈ tempered := by
    have h' := tempered.smul_mem ((d.factorial : ℂ)⁻¹) (pow_mem_tempered hc d)
    exact h'
  exact WMem.smul_const h _

namespace AsympEq

/-- Every family is asymptotically equal to itself. -/
theorem refl (S : ℝ → GradedCompletion 𝒜) : AsympEq 𝒜 S S := by
  unfold AsympEq
  simp only [sub_self]
  exact DMem.zero _

/-- Asymptotic equality is symmetric. -/
theorem symm (h : AsympEq 𝒜 S T) : AsympEq 𝒜 T S := by
  have h' := IsNegligible.neg h
  simp only [neg_sub] at h'
  exact h'

/-- Asymptotic equality is transitive. -/
theorem trans {U : ℝ → GradedCompletion 𝒜} (h : AsympEq 𝒜 S T) (h' : AsympEq 𝒜 T U) :
    AsympEq 𝒜 S U := by
  have h'' := IsNegligible.add h h'
  simp only [sub_add_sub_cancel] at h''
  exact h''

/-- Families that are eventually equal are asymptotically equal. -/
theorem of_eventuallyEq (h : S =ᶠ[𝓝[>] 0] T) : AsympEq 𝒜 S T :=
  IsNegligible.congr' (DMem.zero _) (h.mono fun _ hε => by
    show _ - _ = (0 : GradedCompletion 𝒜)
    rw [hε, sub_self])

/-- A family asymptotically equal to a tempered family is tempered. -/
theorem isTempered (h : AsympEq 𝒜 S T) (hT : IsTempered 𝒜 T) : IsTempered 𝒜 S := by
  have h' := (IsNegligible.isTempered h).add hT
  simp only [sub_add_cancel] at h'
  exact h'

/-- Asymptotic equality of tempered families is compatible with products. -/
theorem mul [∀ d, FiniteDimensional ℂ (𝒜 d)] (h : AsympEq 𝒜 S S') (h' : AsympEq 𝒜 T T')
    (hS' : IsTempered 𝒜 S') (hT' : IsTempered 𝒜 T') :
    AsympEq 𝒜 (fun ε => S ε * T ε) fun ε => S' ε * T' ε := by
  have hT : IsTempered 𝒜 T := h'.isTempered hT'
  have h1 := (IsNegligible.mul_isTempered h hT).add (IsTempered.mul_isNegligible hS' h')
  have e : (fun ε => (S ε - S' ε) * T ε + S' ε * (T ε - T' ε)) =
      fun ε => S ε * T ε - S' ε * T' ε := funext fun ε => by
    rw [sub_mul, mul_sub]
    abel
  unfold AsympEq
  rw [← e]
  exact h1

/-- Asymptotic equality is compatible with products with a constant on the right. -/
theorem mul_const (c : GradedCompletion 𝒜) (h : AsympEq 𝒜 S T) :
    AsympEq 𝒜 (fun ε => S ε * c) fun ε => T ε * c := by
  have h1 := DMem.mul_const c h
  simp only [sub_mul] at h1
  exact h1

/-- The inverses of two asymptotically equal tempered families of series with constant term
`1` are asymptotically equal. -/
theorem inverse [∀ d, FiniteDimensional ℂ (𝒜 d)] (h : AsympEq 𝒜 S T) (hT : IsTempered 𝒜 T)
    (hS0 : ∀ ε, GradedCompletion.component 𝒜 0 (S ε) = 1)
    (hT0 : ∀ ε, GradedCompletion.component 𝒜 0 (T ε) = 1) :
    AsympEq 𝒜 (fun ε => Ring.inverse (S ε)) fun ε => Ring.inverse (T ε) := by
  have hS : IsTempered 𝒜 S := h.isTempered hT
  have h1 := IsNegligible.mul_isTempered
    (IsTempered.mul_isNegligible (hS.inverse hS0) h.symm) (hT.inverse hT0)
  have e : (fun ε => Ring.inverse (S ε) * (T ε - S ε) * Ring.inverse (T ε)) =
      fun ε => Ring.inverse (S ε) - Ring.inverse (T ε) := funext fun ε => by
    rw [mul_sub, sub_mul, mul_assoc, mul_inverse (hT0 ε), mul_one, inverse_mul (hS0 ε), one_mul]
  unfold AsympEq
  rw [← e]
  exact h1

end AsympEq

end Graded

end KZAssociator

end
