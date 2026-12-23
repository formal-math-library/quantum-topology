/-
Generalised weight spaces of a Lie superalgebra for a nilpotent subalgebra of its even part.
-/
import Canon.Lemmas.LieSuper.Kac.EvenPart
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.TensorProduct

/-!
# Generalised weight spaces of a Lie superalgebra

Let `g` be a Lie superalgebra on `L` over a field of characteristic zero and `H` a nilpotent
subalgebra of the Lie algebra `g.part 0`.  Then `L` is a module over `H`, and this file relates
its generalised weight spaces to the bracket and to the Killing form `str (ad x ad y)` of `g`.

## Main results

* `LieSuperalgebraB.bracket_mem_genWeightSpace`: the bracket of generalised weight vectors of
  weights `χ₁` and `χ₂`, of any parity, has weight `χ₁ + χ₂`.
* `LieSuperalgebraB.mem_genWeightSpace_of_add_mem`: generalised weight spaces are graded.
* `LieSuperalgebraB.supertrace_bracket_comp_bracket_eq_zero_of_mem_genWeightSpace`: generalised
  weight spaces are orthogonal for the Killing form unless the weights add up to zero.
* `LieSuperalgebraB.eq_zero_of_mem_genWeightSpace_of_forall_neg`: a non-degenerate Killing form
  pairs the weights `χ` and `-χ` without kernel.
* `LieSuperalgebraB.eq_zero_of_mem_cartan_of_forall`: a non-degenerate Killing form is
  non-degenerate on a Cartan subalgebra of the even part.
* `LieSuperalgebraB.isLieAbelian_of_isCartanSubalgebra`: if the Killing form is non-degenerate,
  the Cartan subalgebras of the even part are commutative.
-/

open LieModule TensorProduct

/-- Generalised eigenvectors of an endomorphism `T` that is skew for a bilinear form are
orthogonal unless their eigenvalues add up to zero. -/
theorem LinearMap.BilinForm.apply_eq_zero_of_mem_maxGenEigenspace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) (T : Module.End K V)
    (hT : ∀ x y, B (T x) y = -B x (T y)) {c₁ c₂ : K} (hc : c₁ + c₂ ≠ 0) {x y : V}
    (hx : x ∈ T.maxGenEigenspace c₁) (hy : y ∈ T.maxGenEigenspace c₂) : B x y = 0 := by
  rw [Module.End.mem_maxGenEigenspace] at hx hy
  obtain ⟨n, hn⟩ := hx
  obtain ⟨m, hm⟩ := hy
  induction n generalizing m x y with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    rw [hn, map_zero, LinearMap.zero_apply]
  | succ n ihn =>
    induction m generalizing x y with
    | zero =>
      rw [pow_zero, Module.End.one_apply] at hm
      rw [hm, map_zero]
    | succ m ihm =>
      have h1 : B ((T - c₁ • 1) x) y = 0 :=
        ihn (by rw [← Module.End.mul_apply, ← pow_succ]; exact hn) (m + 1) hm
      have h2 : B x ((T - c₂ • 1) y) = 0 :=
        ihm hn (by rw [← Module.End.mul_apply, ← pow_succ]; exact hm)
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub,
        map_smul, smul_eq_mul, hT] at h1 h2
      have h3 : (c₁ + c₂) * B x y = 0 := by linear_combination -h1 - h2
      exact (mul_eq_zero.mp h3).resolve_left hc

namespace LieSuperalgebraB

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [AddCommGroup L] [Module K L]
  (g : LieSuperalgebraB K L)

/-- The bracket of a Lie superalgebra, as a morphism of modules over the even part from the
tensor square. -/
def bracketHom : L ⊗[K] L →ₗ⁅K, g.part 0⁆ L :=
  { TensorProduct.lift g.bracket with
    map_lie' := fun {a t} => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y =>
        simp only [LieModule.lie_tmul_right, AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          map_add, TensorProduct.lift.tmul, lie_even_apply]
        exact (g.bracket_bracket_of_mem_part_zero a.2 x y).symm
      | add t₁ t₂ h₁ h₂ =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at h₁ h₂ ⊢
        rw [lie_add, map_add, map_add, h₁, h₂, lie_add] }

/-- The value of `bracketHom` on `x ⊗ y` is the bracket of `x` and `y`. -/
@[simp]
theorem bracketHom_tmul (x y : L) : g.bracketHom (x ⊗ₜ[K] y) = g.bracket x y :=
  rfl

/-- The bracket of two generalised eigenvectors of the action of an even element is a
generalised eigenvector for the sum of the eigenvalues. -/
theorem bracket_mem_maxGenEigenspace (a : g.part 0) {c₁ c₂ : K} {x y : L}
    (hx : x ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) c₁)
    (hy : y ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) c₂) :
    g.bracket x y ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) (c₁ + c₂) := by
  apply LieModule.weight_vector_multiplication L L L g.bracketHom c₁ c₂ a
  simp only [LieModuleHom.coe_toLinearMap, Function.comp_apply, LinearMap.coe_comp,
    TensorProduct.mapIncl, LinearMap.mem_range]
  exact ⟨⟨x, hx⟩ ⊗ₜ ⟨y, hy⟩, by simp⟩

omit [CharZero K] in
/-- The action of an even element is skew for the Killing form. -/
theorem supertrace_bracket_bracket_comp_bracket {a : L} (ha : a ∈ g.part 0) (x y : L) :
    g.supertrace (g.bracket (g.bracket a x) ∘ₗ g.bracket y) =
      -g.supertrace (g.bracket x ∘ₗ g.bracket (g.bracket a y)) := by
  let κ : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  have hκ : ∀ x y : L, κ x y = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  have hinv := isInvariantForm_of_eq_supertrace hκ x a y
  rw [← hκ, ← hκ, g.bracket_eq_neg_of_mem_part_zero ha x, map_neg, LinearMap.neg_apply, hinv]

omit [CharZero K] in
/-- The polynomials in the action of an even element preserve the parts. -/
theorem pow_bracket_sub_smul_mem_part (a : g.part 0) (c : K) (k : ℕ) {i : ZMod 2} {x : L}
    (hx : x ∈ g.part i) : ((g.bracket (a : L) - c • 1) ^ k) x ∈ g.part i := by
  induction k generalizing x with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply]
    refine ih ?_
    rw [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact sub_mem (by simpa using g.bracket_mem 0 i a x a.2 hx) (Submodule.smul_mem _ _ hx)

omit [CharZero K] in
/-- The homogeneous components of a generalised eigenvector of the action of an even element
are generalised eigenvectors. -/
theorem mem_maxGenEigenspace_of_add_mem (a : g.part 0) {c : K} {u v : L} (hu : u ∈ g.part 0)
    (hv : v ∈ g.part 1)
    (h : u + v ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) c) :
    u ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) c ∧
      v ∈ Module.End.maxGenEigenspace (g.bracket (a : L)) c := by
  rw [Module.End.mem_maxGenEigenspace] at h
  obtain ⟨k, hk⟩ := h
  rw [map_add] at hk
  have hu' := g.pow_bracket_sub_smul_mem_part a c k hu
  have hv' := g.pow_bracket_sub_smul_mem_part a c k hv
  have h0 : ((g.bracket (a : L) - c • 1) ^ k) u = 0 := by
    have : ((g.bracket (a : L) - c • 1) ^ k) u ∈ g.part 0 ⊓ g.part 1 :=
      ⟨hu', by rw [eq_neg_of_add_eq_zero_left hk]; exact neg_mem hv'⟩
    rwa [g.isCompl.inf_eq_bot, Submodule.mem_bot] at this
  rw [h0, zero_add] at hk
  exact ⟨(Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, h0⟩,
    (Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨k, hk⟩⟩

variable (H : LieSubalgebra K (g.part 0)) [LieRing.IsNilpotent H]

/-- A vector lies in the generalised weight space of a weight `χ` of a nilpotent subalgebra `H` of
the even part if and only if it is a generalised eigenvector of the bracket with every `a` in `H`,
with eigenvalue `χ a`. -/
theorem mem_genWeightSpace_iff {χ : H → K} {x : L} :
    x ∈ genWeightSpace L χ ↔
      ∀ a : H, x ∈ Module.End.maxGenEigenspace (g.bracket ((a : g.part 0) : L)) (χ a) := by
  rw [LieModule.mem_genWeightSpace]
  simp only [Module.End.mem_maxGenEigenspace]
  rfl

/-- The bracket of two generalised weight vectors of a nilpotent subalgebra of the even part is
a generalised weight vector for the sum of the weights. -/
theorem bracket_mem_genWeightSpace {χ₁ χ₂ : H → K} {x y : L} (hx : x ∈ genWeightSpace L χ₁)
    (hy : y ∈ genWeightSpace L χ₂) : g.bracket x y ∈ genWeightSpace L (χ₁ + χ₂) := by
  rw [mem_genWeightSpace_iff] at hx hy ⊢
  exact fun a => g.bracket_mem_maxGenEigenspace a (hx a) (hy a)

/-- The homogeneous components of a generalised weight vector are generalised weight
vectors. -/
theorem mem_genWeightSpace_of_add_mem {χ : H → K} {u v : L} (hu : u ∈ g.part 0)
    (hv : v ∈ g.part 1) (h : u + v ∈ genWeightSpace L χ) :
    u ∈ genWeightSpace L χ ∧ v ∈ genWeightSpace L χ := by
  rw [mem_genWeightSpace_iff] at h
  exact ⟨(g.mem_genWeightSpace_iff H).mpr fun a => (g.mem_maxGenEigenspace_of_add_mem a hu hv (h a)).1,
    (g.mem_genWeightSpace_iff H).mpr fun a => (g.mem_maxGenEigenspace_of_add_mem a hu hv (h a)).2⟩

/-- Generalised weight vectors of a nilpotent subalgebra of the even part are orthogonal for the
Killing form unless their weights add up to zero. -/
theorem supertrace_bracket_comp_bracket_eq_zero_of_mem_genWeightSpace {χ₁ χ₂ : H → K} {x y : L}
    (hx : x ∈ genWeightSpace L χ₁) (hy : y ∈ genWeightSpace L χ₂) (hχ : χ₁ + χ₂ ≠ 0) :
    g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : H, χ₁ a + χ₂ a ≠ 0 := by
    by_contra hne
    push Not at hne
    exact hχ (funext hne)
  let κ : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  rw [mem_genWeightSpace_iff] at hx hy
  exact κ.apply_eq_zero_of_mem_maxGenEigenspace (g.bracket ((a : g.part 0) : L))
    (fun x y => g.supertrace_bracket_bracket_comp_bracket (a : g.part 0).2 x y) ha (hx a) (hy a)


/-- An even vector is a generalised weight vector of the Lie superalgebra exactly when it is one
of the even part. -/
theorem coe_mem_genWeightSpace_iff {χ : H → K} (y : g.part 0) :
    (y : L) ∈ genWeightSpace L χ ↔ y ∈ genWeightSpace (g.part 0) χ := by
  have key : ∀ (a : H) (k : ℕ) (y : g.part 0),
      ((((toEnd K H (g.part 0) a - χ a • 1) ^ k) y : g.part 0) : L) =
        ((toEnd K H L a - χ a • 1) ^ k) (y : L) := by
    intro a k
    induction k with
    | zero => intro y; rfl
    | succ k ih =>
      intro y
      rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
      rfl
  rw [LieModule.mem_genWeightSpace, LieModule.mem_genWeightSpace]
  refine forall_congr' fun a => exists_congr fun k => ?_
  rw [← key a k y, ZeroMemClass.coe_eq_zero]

/-- The elements of a nilpotent subalgebra of the even part are generalised weight vectors of
weight zero. -/
theorem coe_mem_genWeightSpace_zero {x : g.part 0} (hx : x ∈ H) :
    (x : L) ∈ genWeightSpace L (0 : H → K) := by
  rw [coe_mem_genWeightSpace_iff]
  exact LieAlgebra.toLieSubmodule_le_rootSpace_zero K (g.part 0) H
    ((LieSubalgebra.mem_toLieSubmodule x).mpr hx)

section Nondegenerate

variable [FiniteDimensional K L] [IsTriangularizable K H L]

/-- If the Killing form is non-degenerate, a generalised weight vector of weight `χ` that is
orthogonal to the generalised weight vectors of weight `-χ` is zero. -/
theorem eq_zero_of_mem_genWeightSpace_of_forall_neg
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0)
    {χ : H → K} {x : L} (hx : x ∈ genWeightSpace L χ)
    (h : ∀ y ∈ genWeightSpace L (-χ), g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) :
    x = 0 := by
  refine hκ x fun y => ?_
  have hy : y ∈ ⨆ β : H → K, genWeightSpace L β := by
    simp [iSup_genWeightSpace_eq_top K H L]
  induction hy using LieSubmodule.iSup_induction' with
  | mem β y hy =>
    by_cases hχβ : χ + β = 0
    · exact h y (by rwa [← eq_neg_of_add_eq_zero_right hχβ])
    · exact g.supertrace_bracket_comp_bracket_eq_zero_of_mem_genWeightSpace H hx hy hχβ
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [map_add, LinearMap.comp_add, map_add, h₁, h₂, add_zero]

variable [H.IsCartanSubalgebra]

omit [IsTriangularizable K H L] in
/-- The even generalised weight vectors of weight zero of a Cartan subalgebra of the even part
are its elements. -/
theorem mem_of_mem_genWeightSpace_zero {y : g.part 0}
    (hy : (y : L) ∈ genWeightSpace L (0 : H → K)) : y ∈ H := by
  rw [coe_mem_genWeightSpace_iff] at hy
  have h := LieAlgebra.rootSpace_zero_eq K (g.part 0) H
  rw [← LieSubalgebra.mem_toLieSubmodule, ← h]
  exact hy

/-- If the Killing form of a Lie superalgebra is non-degenerate, so is its restriction to a
Cartan subalgebra of the even part. -/
theorem eq_zero_of_mem_cartan_of_forall
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0)
    {x : g.part 0} (hx : x ∈ H)
    (h : ∀ y ∈ H, g.supertrace (g.bracket (x : L) ∘ₗ g.bracket ((y : g.part 0) : L)) = 0) :
    x = 0 := by
  let κ : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  have hκ' : ∀ x y : L, κ x y = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  have hx0 : (x : L) = 0 := by
    refine g.eq_zero_of_mem_genWeightSpace_of_forall_neg H hκ
      (g.coe_mem_genWeightSpace_zero H hx) fun y hy => ?_
    rw [neg_zero] at hy
    obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g 0 y
    obtain ⟨hu', -⟩ := g.mem_genWeightSpace_of_add_mem H hu hv hy
    have h1 := h ⟨u, hu⟩ (g.mem_of_mem_genWeightSpace_zero H (y := ⟨u, hu⟩) hu')
    have h2 := (isEvenForm_of_eq_supertrace hκ' (x : L) x.2 v hv).1
    rw [hκ'] at h2
    rw [map_add, LinearMap.comp_add, map_add, h1, h2, add_zero]
  exact Subtype.ext hx0

/-- If the Killing form of a Lie superalgebra is non-degenerate, the Cartan subalgebras of its
even part are commutative. -/
theorem isLieAbelian_of_isCartanSubalgebra
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0) :
    IsLieAbelian H := by
  refine (LieModule.disjoint_lowerCentralSeries_maxTrivSubmodule_iff K H H).mp
    (disjoint_iff_inf_le.mpr fun z hz => ?_)
  have h0 := LieModule.lowerCentralSeries_one_inf_center_le_ker_traceForm K H
    (g.partLieSubmodule 0) hz
  have h1 := LieModule.lowerCentralSeries_one_inf_center_le_ker_traceForm K H
    (g.partLieSubmodule 1) hz
  rw [LinearMap.mem_ker] at h0 h1
  have hz0 : (z : g.part 0) = 0 := by
    refine g.eq_zero_of_mem_cartan_of_forall H hκ z.2 fun y hy => ?_
    have e0 : LieModule.traceForm K (g.part 0) (g.partLieSubmodule 0) (z : g.part 0) y = 0 :=
      LinearMap.congr_fun h0 ⟨y, hy⟩
    have e1 : LieModule.traceForm K (g.part 0) (g.partLieSubmodule 1) (z : g.part 0) y = 0 :=
      LinearMap.congr_fun h1 ⟨y, hy⟩
    rw [g.supertrace_bracket_comp_bracket_even, e0, e1, sub_zero]
  simpa using hz0

end Nondegenerate

end LieSuperalgebraB
