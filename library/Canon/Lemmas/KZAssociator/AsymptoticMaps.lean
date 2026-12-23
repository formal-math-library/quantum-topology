/-
Tempered and negligible families under graded maps, linear images, and finite products.
-/
import Canon.Lemmas.KZAssociator.Asymptotic

/-!
# Asymptotic classes under maps and finite products

Complements to `Canon.Lemmas.KZAssociator.Asymptotic`, for families `S ε`, `ε → 0⁺`, with values
in a graded completion.

* The classes are stable under the maps of completions induced by linear maps and by
  homomorphisms of algebras that respect the degrees (`KZAssociator.DMem.mapL`,
  `KZAssociator.IsTempered.mapL`, `KZAssociator.IsNegligible.mapL`, `KZAssociator.AsympEq.mapL`,
  and `map` for homomorphisms), and so is convergence (`KZAssociator.DTendsto.mapL`).
* A linear functional of a linear image of a component of a negligible family tends to zero
  (`KZAssociator.IsNegligible.tendsto_apply`), and for a family asymptotically equal to a
  convergent one it tends to the same functional of the limit
  (`KZAssociator.AsympEq.tendsto_apply`).
* The multiplicative form of asymptotic equality: for a tempered family `X` of series with
  constant term `1`, a family is asymptotically equal to `X` if and only if it is
  `X ε * (1 + N ε)` with `N` negligible (`KZAssociator.asympEq_iff_exists_mul_one_add`).
* Finite products: products of tempered families are tempered, products of asymptotically equal
  tempered families are asymptotically equal (`KZAssociator.IsTempered.list_prod`,
  `KZAssociator.AsympEq.list_prod`); a product of exponentials `exp (c_j(ε) a_j)` with tempered
  exponents is tempered, with constant term `1` and tempered inverse, the product of the
  exponentials `exp (-c_j(ε) a_j)` in the reverse order.
* The logarithms of `ε ^ n` and of `r ε ^ n`, `r > 0`, are tempered functions of `ε`.
-/

open Filter Topology Asymptotics

noncomputable section

namespace KZAssociator

section Maps

variable {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {ℬ : ℕ → Submodule ℂ B} [SetLike.GradedMonoid ℬ]
  {ι : Type*} {C : Submodule ℂ (ι → ℂ)}

/-- The image of a family of a class under a linear map that respects the degrees lies in the
class. -/
theorem DMem.mapL {S : ι → GradedCompletion 𝒜} (hS : DMem 𝒜 C S) (f : A →ₗ[ℂ] B)
    (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) :
    DMem ℬ C fun i => GradedCompletion.mapL f hf (S i) := fun d => by
  simp only [GradedCompletion.component_mapL]
  exact (hS d).linear f

/-- The image of a family of a class under a homomorphism of algebras that respects the
degrees lies in the class. -/
theorem DMem.map {S : ι → GradedCompletion 𝒜} (hS : DMem 𝒜 C S) (φ : A →ₐ[ℂ] B)
    (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) :
    DMem ℬ C fun i => GradedCompletion.map φ hφ (S i) := fun d => by
  simp only [GradedCompletion.component_map]
  exact (hS d).linear φ.toLinearMap

/-- A linear image of a component of a family of a class lies weakly in the class. -/
theorem DMem.wMem_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : ι → GradedCompletion 𝒜} (hS : DMem 𝒜 C S) (κ : A →ₗ[ℂ] V) (m : ℕ) :
    WMem C fun i => κ (GradedCompletion.component 𝒜 m (S i)) :=
  (hS m).linear κ

/-- The image of a convergent family under the map of completions induced by a graded linear
map converges to the image of the limit. -/
theorem DTendsto.mapL {l : Filter ι} {S : ι → GradedCompletion 𝒜} {S₀ : GradedCompletion 𝒜}
    (f : A →ₗ[ℂ] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) (hS : DTendsto 𝒜 S l S₀) :
    DTendsto ℬ (fun i => GradedCompletion.mapL f hf (S i)) l (GradedCompletion.mapL f hf S₀) :=
  fun d => by
    simp only [GradedCompletion.component_mapL]
    exact (hS d).linear f

/-- The image of a convergent family under the map of completions induced by a graded algebra
map converges to the image of the limit. -/
theorem DTendsto.map {l : Filter ι} {S : ι → GradedCompletion 𝒜} {S₀ : GradedCompletion 𝒜}
    (φ : A →ₐ[ℂ] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) (hS : DTendsto 𝒜 S l S₀) :
    DTendsto ℬ (fun i => GradedCompletion.map φ hφ (S i)) l (GradedCompletion.map φ hφ S₀) :=
  fun d => by
    simp only [GradedCompletion.component_map]
    exact (hS d).linear φ.toLinearMap

/-- A linear functional of a linear image of a component of a convergent family tends to its
value at the limit. -/
theorem DTendsto.tendsto_apply {V : Type*} [AddCommGroup V] [Module ℂ V] {l : Filter ι}
    {S : ι → GradedCompletion 𝒜} {S₀ : GradedCompletion 𝒜} (hS : DTendsto 𝒜 S l S₀)
    (κ : A →ₗ[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) (m : ℕ) :
    Tendsto (fun i => ℓ (κ (GradedCompletion.component 𝒜 m (S i)))) l
      (𝓝 (ℓ (κ (GradedCompletion.component 𝒜 m S₀)))) :=
  hS m (ℓ ∘ₗ κ)

variable {S T : ℝ → GradedCompletion 𝒜}

/-- The image of a tempered family under a linear map that respects the degrees is tempered. -/
theorem IsTempered.mapL (hS : IsTempered 𝒜 S) (f : A →ₗ[ℂ] B)
    (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) :
    IsTempered ℬ fun ε => GradedCompletion.mapL f hf (S ε) :=
  DMem.mapL hS f hf

/-- The image of a tempered family under a homomorphism of algebras that respects the degrees
is tempered. -/
theorem IsTempered.map (hS : IsTempered 𝒜 S) (φ : A →ₐ[ℂ] B)
    (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) :
    IsTempered ℬ fun ε => GradedCompletion.map φ hφ (S ε) :=
  DMem.map hS φ hφ

/-- The image of a negligible family under a linear map that respects the degrees is
negligible. -/
theorem IsNegligible.mapL (hS : IsNegligible 𝒜 S) (f : A →ₗ[ℂ] B)
    (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) :
    IsNegligible ℬ fun ε => GradedCompletion.mapL f hf (S ε) :=
  DMem.mapL hS f hf

/-- The image of a negligible family under a homomorphism of algebras that respects the degrees
is negligible. -/
theorem IsNegligible.map (hS : IsNegligible 𝒜 S) (φ : A →ₐ[ℂ] B)
    (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) :
    IsNegligible ℬ fun ε => GradedCompletion.map φ hφ (S ε) :=
  DMem.map hS φ hφ

/-- Asymptotic equality is preserved by a linear map that respects the degrees. -/
theorem AsympEq.mapL (h : AsympEq 𝒜 S T) (f : A →ₗ[ℂ] B) (hf : ∀ d, ∀ a ∈ 𝒜 d, f a ∈ ℬ d) :
    AsympEq ℬ (fun ε => GradedCompletion.mapL f hf (S ε))
      fun ε => GradedCompletion.mapL f hf (T ε) := by
  have h1 := IsNegligible.mapL h f hf
  simp only [map_sub] at h1
  exact h1

/-- Asymptotic equality is preserved by a homomorphism of algebras that respects the
degrees. -/
theorem AsympEq.map (h : AsympEq 𝒜 S T) (φ : A →ₐ[ℂ] B) (hφ : ∀ d, ∀ a ∈ 𝒜 d, φ a ∈ ℬ d) :
    AsympEq ℬ (fun ε => GradedCompletion.map φ hφ (S ε))
      fun ε => GradedCompletion.map φ hφ (T ε) := by
  have h1 := IsNegligible.map h φ hφ
  simp only [map_sub] at h1
  exact h1

/-- **Linear images of a negligible family tend to zero.**  Every linear functional of a linear
image of a component of a negligible family tends to `0` as `ε → 0⁺`. -/
theorem IsNegligible.tendsto_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hS : IsNegligible 𝒜 S) (κ : A →ₗ[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) (m : ℕ) :
    Tendsto (fun ε => ℓ (κ (GradedCompletion.component 𝒜 m (S ε)))) (𝓝[>] 0) (𝓝 0) :=
  tendsto_zero_of_mem_negligible (hS m (ℓ ∘ₗ κ))

/-- **Linear images of a family asymptotically equal to a convergent one.**  If `S` is
asymptotically equal to `T` and `T` converges to `X`, component by component, then every linear
functional of a linear image of a component of `S ε` tends to its value at `X`. -/
theorem AsympEq.tendsto_apply_of_dTendsto {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X : GradedCompletion 𝒜} (h : AsympEq 𝒜 S T) (hT : DTendsto 𝒜 T (𝓝[>] 0) X)
    (κ : A →ₗ[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ) (m : ℕ) :
    Tendsto (fun ε => ℓ (κ (GradedCompletion.component 𝒜 m (S ε)))) (𝓝[>] 0)
      (𝓝 (ℓ (κ (GradedCompletion.component 𝒜 m X)))) := by
  have h1 := (IsNegligible.tendsto_apply h κ ℓ m).add (hT.tendsto_apply κ ℓ m)
  simp only [zero_add] at h1
  refine h1.congr fun ε => ?_
  rw [← map_add, ← map_add, ← map_add, sub_add_cancel]

/-- Every linear functional of a linear image of a component of a family asymptotically equal
to a constant tends to its value at the constant. -/
theorem AsympEq.tendsto_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    {X : GradedCompletion 𝒜} (h : AsympEq 𝒜 S fun _ => X) (κ : A →ₗ[ℂ] V) (ℓ : V →ₗ[ℂ] ℂ)
    (m : ℕ) :
    Tendsto (fun ε => ℓ (κ (GradedCompletion.component 𝒜 m (S ε)))) (𝓝[>] 0)
      (𝓝 (ℓ (κ (GradedCompletion.component 𝒜 m X)))) :=
  h.tendsto_apply_of_dTendsto (DTendsto.const X _) κ ℓ m

/-- Asymptotic equality may be tested on families that are eventually equal to the given
ones. -/
theorem AsympEq.congr' {S' T' : ℝ → GradedCompletion 𝒜} (h : AsympEq 𝒜 S T)
    (hS : S' =ᶠ[𝓝[>] 0] S) (hT : T' =ᶠ[𝓝[>] 0] T) : AsympEq 𝒜 S' T' :=
  ((AsympEq.of_eventuallyEq hS).trans h).trans (AsympEq.of_eventuallyEq hT).symm

end Maps

section Inverses

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- An element with a two-sided inverse `y` has `Ring.inverse` equal to `y`. -/
theorem inverse_eq_of_mul_eq_one {M : Type*} [MonoidWithZero M] {x y : M} (h1 : x * y = 1)
    (h2 : y * x = 1) : Ring.inverse x = y :=
  Ring.inverse_unit (⟨x, y, h1, h2⟩ : Mˣ)

/-- The constant term of a finite product of series with constant term `1` is `1`. -/
theorem component_zero_list_prod {κ : Type*} (l : List κ) {F : κ → GradedCompletion 𝒜}
    (h : ∀ k ∈ l, GradedCompletion.component 𝒜 0 (F k) = 1) :
    GradedCompletion.component 𝒜 0 (l.map F).prod = 1 := by
  induction l with
  | nil => exact GradedCompletion.component_zero_one
  | cons k l ih =>
    rw [List.map_cons, List.prod_cons, GradedCompletion.component_zero_mul,
      h k List.mem_cons_self, ih fun j hj => h j (List.mem_cons_of_mem _ hj), one_mul]

/-- The inverse of a finite product of series with constant term `1` is the product of the
inverses in the reverse order. -/
theorem inverse_list_prod {κ : Type*} (l : List κ) {F : κ → GradedCompletion 𝒜}
    (h : ∀ k ∈ l, GradedCompletion.component 𝒜 0 (F k) = 1) :
    Ring.inverse (l.map F).prod = (l.reverse.map fun k => Ring.inverse (F k)).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have hl : ∀ j ∈ l, GradedCompletion.component 𝒜 0 (F j) = 1 := fun j hj =>
      h j (List.mem_cons_of_mem _ hj)
    have hk := h k List.mem_cons_self
    have hP := component_zero_list_prod l hl
    rw [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ← ih hl]
    refine inverse_eq_of_mul_eq_one ?_ ?_
    · rw [mul_assoc, ← mul_assoc (l.map F).prod, mul_inverse hP, one_mul, mul_inverse hk]
    · rw [mul_assoc, ← mul_assoc (Ring.inverse (F k)), inverse_mul hk, one_mul, inverse_mul hP]

/-- The inverse of `exp (c a)` is `exp (-c a)`. -/
theorem inverse_expS (a : 𝒜 1) (c : ℂ) : Ring.inverse (expS a c) = expS a (-c) :=
  inverse_eq_of_mul_eq_one (expS_mul_neg a c) (expS_neg_mul a c)

/-- The constant term of a product of exponentials is `1`. -/
theorem component_zero_list_prod_expS {κ : Type*} (l : List κ) (a : κ → 𝒜 1) (c : κ → ℂ) :
    GradedCompletion.component 𝒜 0 (l.map fun k => expS (a k) (c k)).prod = 1 :=
  component_zero_list_prod l fun k _ => component_zero_expS (a k) (c k)

/-- The inverse of a product of exponentials `exp (c_k a_k)` is the product of the
exponentials `exp (-c_k a_k)` in the reverse order. -/
theorem inverse_list_prod_expS {κ : Type*} (l : List κ) (a : κ → 𝒜 1) (c : κ → ℂ) :
    Ring.inverse (l.map fun k => expS (a k) (c k)).prod =
      (l.reverse.map fun k => expS (a k) (-c k)).prod := by
  rw [inverse_list_prod l fun k _ => component_zero_expS (a k) (c k)]
  exact congrArg List.prod (List.map_congr_left fun k _ => inverse_expS (a k) (c k))

end Inverses

section Products

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  [∀ d, FiniteDimensional ℂ (𝒜 d)] {S T X N : ℝ → GradedCompletion 𝒜}

/-- A tempered family times `1 + N` with `N` negligible is asymptotically equal to the
family. -/
theorem AsympEq.mul_one_add (hX : IsTempered 𝒜 X) (hN : IsNegligible 𝒜 N) :
    AsympEq 𝒜 (fun ε => X ε * (1 + N ε)) X := by
  have h1 := hX.mul_isNegligible hN
  have e : (fun ε => X ε * N ε) = fun ε => X ε * (1 + N ε) - X ε := funext fun ε => by
    rw [mul_add, mul_one, add_sub_cancel_left]
  unfold AsympEq
  rw [← e]
  exact h1

/-- `1 + N` with `N` negligible times a tempered family is asymptotically equal to the
family. -/
theorem AsympEq.one_add_mul (hN : IsNegligible 𝒜 N) (hX : IsTempered 𝒜 X) :
    AsympEq 𝒜 (fun ε => (1 + N ε) * X ε) X := by
  have h1 := hN.mul_isTempered hX
  have e : (fun ε => N ε * X ε) = fun ε => (1 + N ε) * X ε - X ε := funext fun ε => by
    rw [add_mul, one_mul, add_sub_cancel_left]
  unfold AsympEq
  rw [← e]
  exact h1

/-- **The multiplicative form of asymptotic equality.**  For a tempered family `X` of series
with constant term `1`, a family `S` is asymptotically equal to `X` if and only if
`S ε = X ε * (1 + N ε)` for a negligible family `N`. -/
theorem asympEq_iff_exists_mul_one_add (hX : IsTempered 𝒜 X)
    (hX0 : ∀ ε, GradedCompletion.component 𝒜 0 (X ε) = 1) :
    AsympEq 𝒜 S X ↔ ∃ N, IsNegligible 𝒜 N ∧ ∀ ε, S ε = X ε * (1 + N ε) := by
  constructor
  · intro h
    refine ⟨fun ε => Ring.inverse (X ε) * (S ε - X ε), (hX.inverse hX0).mul_isNegligible h,
      fun ε => ?_⟩
    rw [mul_add, mul_one, ← mul_assoc, mul_inverse (hX0 ε), one_mul, add_sub_cancel]
  · rintro ⟨N, hN, hS⟩
    have e : S = fun ε => X ε * (1 + N ε) := funext hS
    rw [e]
    exact AsympEq.mul_one_add hX hN

/-- The multiplicative form of asymptotic equality, with the small factor on the left. -/
theorem asympEq_iff_exists_one_add_mul (hX : IsTempered 𝒜 X)
    (hX0 : ∀ ε, GradedCompletion.component 𝒜 0 (X ε) = 1) :
    AsympEq 𝒜 S X ↔ ∃ N, IsNegligible 𝒜 N ∧ ∀ ε, S ε = (1 + N ε) * X ε := by
  constructor
  · intro h
    refine ⟨fun ε => (S ε - X ε) * Ring.inverse (X ε), IsNegligible.mul_isTempered h
      (hX.inverse hX0), fun ε => ?_⟩
    rw [add_mul, one_mul, mul_assoc, inverse_mul (hX0 ε), mul_one, add_sub_cancel]
  · rintro ⟨N, hN, hS⟩
    have e : S = fun ε => (1 + N ε) * X ε := funext hS
    rw [e]
    exact AsympEq.one_add_mul hN hX

/-- A finite product of tempered families is tempered. -/
theorem IsTempered.list_prod {κ : Type*} (l : List κ) {F : κ → ℝ → GradedCompletion 𝒜}
    (h : ∀ k ∈ l, IsTempered 𝒜 (F k)) :
    IsTempered 𝒜 fun ε => (l.map fun k => F k ε).prod := by
  induction l with
  | nil => exact isTempered_const 1
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h k List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- **Finite products of asymptotically equal families.**  If the families `F k` are
asymptotically equal to tempered families `G k`, for the members `k` of a list, then the
products along the list are asymptotically equal. -/
theorem AsympEq.list_prod {κ : Type*} (l : List κ) {F G : κ → ℝ → GradedCompletion 𝒜}
    (h : ∀ k ∈ l, AsympEq 𝒜 (F k) (G k)) (hG : ∀ k ∈ l, IsTempered 𝒜 (G k)) :
    AsympEq 𝒜 (fun ε => (l.map fun k => F k ε).prod) fun ε => (l.map fun k => G k ε).prod := by
  induction l with
  | nil => exact AsympEq.refl _
  | cons k l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h k List.mem_cons_self).mul
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
        fun j hj => hG j (List.mem_cons_of_mem _ hj))
      (hG k List.mem_cons_self)
      (IsTempered.list_prod l fun j hj => hG j (List.mem_cons_of_mem _ hj))

/-- **Products of exponentials with tempered exponents.**  The product, along a list, of the
exponentials `exp (c_k(ε) a_k)` of multiples of elements `a_k` of degree one by tempered
functions `c_k` is a tempered family. -/
theorem isTempered_list_prod_expS {κ : Type*} (l : List κ) (a : κ → 𝒜 1) {c : κ → ℝ → ℂ}
    (hc : ∀ k ∈ l, c k ∈ tempered) :
    IsTempered 𝒜 fun ε => (l.map fun k => expS (a k) (c k ε)).prod :=
  IsTempered.list_prod l fun k hk => isTempered_expS (a k) (hc k hk)

/-- The inverse of a product of exponentials with tempered exponents is a tempered family. -/
theorem isTempered_inverse_list_prod_expS {κ : Type*} (l : List κ) (a : κ → 𝒜 1)
    {c : κ → ℝ → ℂ} (hc : ∀ k ∈ l, c k ∈ tempered) :
    IsTempered 𝒜 fun ε => Ring.inverse (l.map fun k => expS (a k) (c k ε)).prod :=
  (isTempered_list_prod_expS l a hc).inverse fun ε =>
    component_zero_list_prod_expS l a fun k => c k ε

end Products

section Logarithms

/-- The logarithm of a power of `ε` is a tempered function of `ε`. -/
theorem log_pow_mem_tempered (n : ℕ) : (fun ε : ℝ => (Real.log (ε ^ n) : ℂ)) ∈ tempered := by
  have h : (fun ε : ℝ => (Real.log (ε ^ n) : ℂ)) = (n : ℂ) • fun ε : ℝ => (Real.log ε : ℂ) := by
    funext ε
    rw [Real.log_pow, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h]
  exact tempered.smul_mem _ log_mem_tempered

/-- The logarithm of a positive multiple of a power of `ε` is a tempered function of `ε`. -/
theorem log_const_mul_pow_mem_tempered {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (fun ε : ℝ => (Real.log (r * ε ^ n) : ℂ)) ∈ tempered := by
  have h : (fun ε : ℝ => ((Real.log r : ℂ) + (Real.log (ε ^ n) : ℂ))) ∈ tempered :=
    tempered.add_mem (const_mem_tempered _) (log_pow_mem_tempered n)
  refine mem_tempered_congr h ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  rw [Real.log_mul hr.ne' (pow_pos hε' n).ne']
  push_cast
  rfl

end Logarithms

end KZAssociator

end
