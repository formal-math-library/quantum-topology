import Canon.Lemmas.GroupAlgebra.FreeGroupMagnus
import Canon.Lemmas.RingTheory.GradedCompletion

/-!
# Linear extensions of functions on a group to its group algebra

The linear extension `GroupAlgebra.lin R f` of a function on a group to the group algebra over
`R`: its values in a graded completion (`GroupAlgebra.lin_mem_degreeGE`) and its behaviour under
the change of coefficients from the integers (`GroupAlgebra.lin_intCast_eq_zero`).
-/

/-!
## Group rings and graded completions

The `R`-linear extension `GroupAlgebra.lin R f` to `R[G]` of a function `f` on a group `G` with
values in an `R`-module.  If `f` is a homomorphism from `G` to the multiplicative monoid of a
graded completion and every `f g` has constant term `1`, then the linear extension maps the
`n`-th power of the augmentation ideal into the series without terms of degree less than `n`
(`GroupAlgebra.lin_mem_degreeGE`).
-/

open MonoidAlgebra

namespace GroupAlgebra

section Lin

variable (R : Type*) [CommRing R] {G M : Type*} [AddCommGroup M] [Module R M]

/-- The `R`-linear extension to `R[G]` of a function on `G` with values in an `R`-module. -/
noncomputable def lin (f : G → M) : MonoidAlgebra R G →ₗ[R] M :=
  Finsupp.linearCombination R f ∘ₗ (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The linear extension in terms of the coefficients. -/
lemma lin_apply (f : G → M) (x : MonoidAlgebra R G) :
    lin R f x = Finsupp.linearCombination R f x.coeff :=
  rfl

/-- The linear extension on a basis element. -/
@[simp]
lemma lin_single (f : G → M) (g : G) (a : R) : lin R f (single g a) = a • f g := by
  simp [lin]

end Lin

section Completion

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {𝒜 : ℕ → Submodule R A}
  [SetLike.GradedMonoid 𝒜] {G : Type*} [Group G]

open GradedCompletion

/-- The linear extension of a multiplicative map is multiplicative. -/
lemma lin_mul (f : G →* GradedCompletion 𝒜) (x y : MonoidAlgebra R G) :
    lin R f (x * y) = lin R f x * lin R f y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, add_mul, h₁, h₂]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
    | single h b =>
      rw [single_mul_single, lin_single, lin_single, lin_single, map_mul, smul_mul_smul_comm]

/-- The constant term of the linear extension of a map whose values have constant term `1` is
the augmentation. -/
lemma component_zero_lin (f : G → GradedCompletion 𝒜) (hf : ∀ g, component 𝒜 0 (f g) = 1)
    (x : MonoidAlgebra R G) : component 𝒜 0 (lin R f x) = algebraMap R A (aug R G x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | single g a =>
    rw [lin_single, map_smul, hf, aug_single, Algebra.algebraMap_eq_smul_one]

/-- The linear extension of a multiplicative map whose values have constant term `1` carries the
`n`-th power of the augmentation ideal into the series without terms of degree less than `n`. -/
theorem lin_mem_degreeGE (f : G →* GradedCompletion 𝒜) (hf : ∀ g, component 𝒜 0 (f g) = 1)
    {n : ℕ} {x : MonoidAlgebra R G} (hx : x ∈ augPow R G n) : lin R f x ∈ degreeGE 𝒜 n := by
  induction n generalizing x with
  | zero =>
    rw [degreeGE_zero]
    exact Submodule.mem_top
  | succ n ih =>
    rw [augPow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      have ha' : lin R f a ∈ degreeGE 𝒜 1 := by
        rw [mem_degreeGE]
        intro d hd
        have hd0 : d = 0 := by omega
        rw [hd0, component_zero_lin f hf, mem_augSub.1 ha, map_zero]
      have h := mul_mem_degreeGE ha' (ih hb)
      rwa [lin_mul, add_comm]
    · intro a b ha hb
      rw [map_add]
      exact add_mem ha hb

end Completion

end GroupAlgebra

/-!
## Change of coefficients from the integers

The linear extension over a commutative ring `K` of a function on a group, evaluated on the image
of an element of the integral group ring, is its additive extension
(`GroupAlgebra.lin_mapRingHom_intCast`).  The `n`-th power of the augmentation ideal of `K[G]` is
spanned over `K` by the image of the `n`-th power of the augmentation ideal of `ℤ[G]`
(`GroupAlgebra.augPow_le_span_mapRingHom`), so an integer-valued function whose additive
extension kills the latter has a `K`-linear extension that kills the former
(`GroupAlgebra.lin_intCast_eq_zero`).
-/

open MonoidAlgebra

namespace GroupAlgebra

section Functions

variable (K : Type*) [CommRing K] {G : Type*}

/-- The additive extension of a function composed with an additive map. -/
lemma linExt_comp_addMonoidHom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B)
    (v : G → A) (z : MonoidAlgebra ℤ G) : linExt (fun g => f (v g)) z = f (linExt v z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c => rw [linExt_single, linExt_single, map_zsmul]

/-- The linear extension of a function composed with a map of groups. -/
lemma lin_comp_mapDomain {H M : Type*} [AddCommGroup M] [Module K M] (f : G → H) (v : H → M)
    (x : MonoidAlgebra K G) : lin K (fun g => v (f g)) x = lin K v (mapDomain f x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, mapDomain_add, map_add, hy, hz]
  | single g c => rw [mapDomain_single, lin_single, lin_single]

end Functions

variable (K : Type*) [CommRing K] {G : Type*} [Group G]

/-- The `K`-linear extension of a function with values in a `K`-module, on the image of an
element of the integral group ring, is the additive extension of the function. -/
lemma lin_mapRingHom_intCast {M : Type*} [AddCommGroup M] [Module K M] (v : G → M)
    (z : MonoidAlgebra ℤ G) :
    lin K v (mapRingHom G (Int.castRingHom K) z) = linExt v z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz]
  | single g c =>
    rw [mapRingHom_single, lin_single, linExt_single, eq_intCast, Int.cast_smul_eq_zsmul]

variable (G)

/-- The `n`-th power of the augmentation ideal of `K[G]` is spanned over `K` by the image of the
`n`-th power of the augmentation ideal of the integral group ring. -/
lemma augPow_le_span_mapRingHom (n : ℕ) :
    augPow K G n ≤
      Submodule.span K (mapRingHom G (Int.castRingHom K) '' (augPow ℤ G n : Set _)) := by
  induction n with
  | zero =>
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem (hy Submodule.mem_top) (hz Submodule.mem_top)
    | single g c =>
      have h : single g c = c • mapRingHom G (Int.castRingHom K) (single g (1 : ℤ)) := by
        rw [mapRingHom_single, eq_intCast, Int.cast_one, MonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Submodule.mem_top, rfl⟩)
  | succ n ih =>
    rw [augPow_succ]
    refine (mul_le_mul' (augSub_eq_span K G).le ih).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨g, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨(single g (1 : ℤ) - 1) * y,
      mul_mem_augPow_succ (single_sub_one_mem g) hy, ?_⟩
    rw [map_mul, map_sub, map_one, mapRingHom_single, eq_intCast, Int.cast_one]

variable {G}

/-- If the additive extension of an integer-valued function kills the `n`-th power of the
augmentation ideal of the integral group ring, then the `K`-linear extension of the function,
read in `K`, kills the `n`-th power of the augmentation ideal of `K[G]`. -/
theorem lin_intCast_eq_zero {n : ℕ} {v : G → ℤ} (hv : ∀ y ∈ augPow ℤ G n, linExt v y = 0)
    {x : MonoidAlgebra K G} (hx : x ∈ augPow K G n) : lin K (fun g => (v g : K)) x = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ (augPow_le_span_mapRingHom K G n hx)
  · rintro _ ⟨y, hy, rfl⟩
    rw [lin_mapRingHom_intCast]
    have h := linExt_comp_addMonoidHom (Int.castAddHom K) v y
    simp only [Int.coe_castAddHom] at h
    rw [h, hv y hy, Int.cast_zero]
  · exact map_zero _
  · intro a b _ _ ha hb
    rw [map_add, ha, hb, add_zero]
  · intro c a _ ha
    rw [map_smul, ha, smul_zero]

end GroupAlgebra
