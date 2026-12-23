/-
Schur's lemma for the invariant forms of a simple metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Casimir
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.LieSuper.SuperTriangle
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Invariant forms on a simple metrized Lie superalgebra

Let `g` be a simple Lie superalgebra of finite dimension over an algebraically closed field,
metrized by a form `B`. Every even invariant bilinear form `B'` on `g` is a multiple of `B`:
the endomorphism `φ` with `B' x y = B (φ x) y` preserves the degree and commutes with the
brackets, so each of its eigenspaces is an ideal. In particular two forms that metrize `g`
differ by a non-zero scalar, and the Killing form `str (ad x ad y)`, which is even and
invariant, is a multiple of `B`.

## Main results

* `LieSuperalgebraB.IsMetrized.exists_eq_smul_of_isSimple`: an even invariant form is a
  multiple of the metrizing form.
* `LieSuperalgebraB.IsMetrized.exists_ne_zero_eq_smul_of_isSimple`: two metrizing forms differ
  by a non-zero scalar.
* `LieSuperalgebraB.isEvenForm_of_eq_supertrace`,
  `LieSuperalgebraB.isInvariantForm_of_eq_supertrace`: the Killing form is even and invariant.
* `LieSuperalgebraB.IsMetrized.exists_supertrace_bracket_comp_bracket`: the Killing form is
  `2 t B` for a scalar `t`.
-/

namespace LieSuper

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  (part : ZMod 2 → Submodule k V) (hc : IsCompl (part 0) (part 1))

/-- The supertrace of an odd endomorphism of a finite-dimensional super vector space is zero. -/
theorem supertrace_eq_zero_of_degree_one {f : Module.End k V}
    (hf : ∀ (a : ZMod 2) (x : V), x ∈ part a → f x ∈ part (a + 1)) :
    supertrace part hc f = 0 := by
  have h0 : (part 0).projectionOnto (part 1) hc ∘ₗ f ∘ₗ (part 0).subtype = 0 := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      (Submodule.projectionOnto_apply_eq_zero_iff hc).2 (by simpa using hf 0 x x.2)]
    rfl
  have h1 : (part 1).projectionOnto (part 0) hc.symm ∘ₗ f ∘ₗ (part 1).subtype = 0 := by
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      (Submodule.projectionOnto_apply_eq_zero_iff hc.symm).2 (hf 1 x x.2)]
    rfl
  rw [supertrace_eq_trace_sub_trace, h0, h1, map_zero, map_zero, sub_zero]

end LieSuper

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B B' : LinearMap.BilinForm K L}

/-- For an even non-degenerate form, an element that is orthogonal to the part of degree
`i + 1` has degree `i`. -/
theorem IsMetrized.mem_part_of_forall_form_eq_zero (h : g.IsMetrized B) {i : ZMod 2} {z : L}
    (hz : ∀ y ∈ g.part (i + 1), B z y = 0) : z ∈ g.part i := by
  obtain ⟨u, hu, v, hv, rfl⟩ := LieSuper.exists_add_part g i z
  have hne' : ∀ j : ZMod 2, j ≠ j + 1 := by decide
  have hne := hne' i
  have hv0 : v = 0 := by
    refine h.nondegenerate.1 v fun y => ?_
    obtain ⟨p, hp, q, hq, rfl⟩ := LieSuper.exists_add_part g i y
    have h1 := hz q hq
    rw [map_add, LinearMap.add_apply, LieSuper.apply_eq_zero_of_ne h.even hne hu hq,
      zero_add] at h1
    rw [map_add, LieSuper.apply_eq_zero_of_ne h.even hne.symm hv hp, h1, add_zero]
  rw [hv0, add_zero]
  exact hu

section Schur

variable [FiniteDimensional K L]

/-- The endomorphism that represents a bilinear form `B'` through a non-degenerate form `B`:
`B' x y = B (φ x) y`. -/
theorem IsMetrized.exists_form_eq (h : g.IsMetrized B) (B' : LinearMap.BilinForm K L) :
    ∃ φ : Module.End K L, ∀ x y, B (φ x) y = B' x y :=
  ⟨(B.toDual h.nondegenerate).symm.toLinearMap ∘ₗ B', fun x y =>
    LinearMap.BilinForm.apply_toDual_symm_apply (hB := h.nondegenerate) (B' x) y⟩

/-- **Schur's lemma for invariant forms.** On a simple Lie superalgebra of finite dimension over
an algebraically closed field, metrized by `B`, every even invariant bilinear form is a multiple
of `B`. -/
theorem IsMetrized.exists_eq_smul_of_isSimple [IsAlgClosed K] (h : g.IsMetrized B)
    (hs : g.IsSimple) (he : g.IsEvenForm B') (hinv : g.IsInvariantForm B') :
    ∃ c : K, B' = c • B := by
  have hB := h.nondegenerate
  have hnt : Nontrivial L := by
    obtain ⟨x, y, hxy⟩ := hs.1
    exact ⟨⟨_, _, hxy⟩⟩
  obtain ⟨φ, hφ⟩ := h.exists_form_eq B'
  have hne : ∀ i : ZMod 2, i ≠ i + 1 := by decide
  -- `φ` preserves the degree
  have hdeg : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → φ x ∈ g.part i := fun i x hx =>
    h.mem_part_of_forall_form_eq_zero fun y hy => by
      rw [hφ]
      exact LieSuper.apply_eq_zero_of_ne he (hne i) hx hy
  -- `φ` commutes with the brackets
  have hcomm : ∀ x y, φ (g.bracket x y) = g.bracket (φ x) y := by
    intro x y
    refine sub_eq_zero.1 (hB.1 _ fun z => ?_)
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero, hφ, hinv, ← hφ, h.invariant]
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue φ
  -- the eigenspace is an ideal
  have hparts : ∀ x ∈ Module.End.eigenspace φ μ, ∀ i : ZMod 2, ∀ u ∈ g.part i,
      ∀ v ∈ g.part (i + 1), u + v = x → u ∈ Module.End.eigenspace φ μ := by
    intro x hx i u hu v hv huv
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [← huv, map_add, smul_add] at hx
    have h1 : φ u - μ • u = μ • v - φ v := by
      rw [sub_eq_sub_iff_add_eq_add, hx, add_comm]
    have h2 : φ u - μ • u ∈ g.part i :=
      Submodule.sub_mem _ (hdeg i u hu) (Submodule.smul_mem _ _ hu)
    have h3 : φ u - μ • u ∈ g.part (i + 1) := by
      rw [h1]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hv) (hdeg _ v hv)
    have h4 : φ u - μ • u = 0 := by
      have hd : Disjoint (g.part i) (g.part (i + 1)) := by
        rcases LieSuper.zmod_two_cases i with rfl | rfl
        · exact g.isCompl.disjoint
        · exact g.isCompl.disjoint.symm
      exact Submodule.disjoint_def.mp hd _ h2 h3
    exact sub_eq_zero.1 h4
  have hideal : g.IsIdeal (Module.End.eigenspace φ μ) := by
    refine ⟨fun x hx => ?_, fun x y hy => ?_⟩
    · obtain ⟨u, hu, v, hv, huv⟩ := LieSuper.exists_add_part g 0 x
      have hu' := hparts x hx 0 u hu v hv huv
      have hv' := hparts x hx (0 + 1) v hv u hu (by rw [add_comm]; exact huv)
      rw [← huv]
      exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨hu', hu⟩)
        (Submodule.mem_sup_right ⟨hv', by simpa using hv⟩)
    · -- homogeneous `x` and homogeneous `y` in the eigenspace
      have key : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j →
          y ∈ Module.End.eigenspace φ μ → g.bracket x y ∈ Module.End.eigenspace φ μ := by
        intro i j x y hx hy hy'
        rw [Module.End.mem_eigenspace_iff] at hy' ⊢
        rw [g.bracket_skew i j x y hx hy, map_neg, map_smul, hcomm, hy', map_smul,
          LinearMap.smul_apply, smul_neg, smul_comm]
      obtain ⟨u, hu, v, hv, huv⟩ := LieSuper.exists_add_part g 0 y
      have hu' := hparts y hy 0 u hu v hv huv
      have hv' := hparts y hy (0 + 1) v hv u hu (by rw [add_comm]; exact huv)
      obtain ⟨p, hp, q, hq, hpq⟩ := LieSuper.exists_add_part g 0 x
      have e : g.bracket x y =
          g.bracket p u + g.bracket p v + (g.bracket q u + g.bracket q v) := by
        rw [← huv, ← hpq]
        simp only [map_add, LinearMap.add_apply]
        abel
      rw [e]
      exact Submodule.add_mem _
        (Submodule.add_mem _ (key _ _ p u hp hu hu') (key _ _ p v hp hv hv'))
        (Submodule.add_mem _ (key _ _ q u hq hu hu') (key _ _ q v hq hv hv'))
  rcases hs.2 _ hideal with h0 | h1
  · exact absurd h0 hμ
  · refine ⟨μ, ?_⟩
    ext x y
    have hx : φ x = μ • x := Module.End.mem_eigenspace_iff.1 (h1 ▸ Submodule.mem_top)
    rw [← hφ, hx, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply]

/-- On a simple Lie superalgebra of finite dimension over an algebraically closed field, two
forms that metrize it differ by a non-zero scalar. -/
theorem IsMetrized.exists_ne_zero_eq_smul_of_isSimple [IsAlgClosed K] (h : g.IsMetrized B)
    (hs : g.IsSimple) (h' : g.IsMetrized B') : ∃ c : K, c ≠ 0 ∧ B' = c • B := by
  obtain ⟨c, hc⟩ := h.exists_eq_smul_of_isSimple hs h'.even h'.invariant
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨x, y, hxy⟩ := hs.1
  refine hxy (h'.nondegenerate.1 _ fun z => ?_)
  rw [hc, zero_smul, LinearMap.zero_apply, LinearMap.zero_apply]

/-- A form given by the supertrace of the product of two adjoint actions, the Killing form, is
even. -/
theorem isEvenForm_of_eq_supertrace
    (hκ : ∀ x y : L, B' x y = g.supertrace (g.bracket x ∘ₗ g.bracket y)) : g.IsEvenForm B' := by
  have hodd : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j → i + j = 1 →
      B' x y = 0 := by
    intro i j x y hx hy hij
    rw [hκ]
    refine LieSuper.supertrace_eq_zero_of_degree_one g.part g.isCompl fun a z hz => ?_
    have h1 := g.bracket_mem i (j + a) x _ hx (g.bracket_mem j a y z hy hz)
    rw [← add_assoc, hij, add_comm] at h1
    exact h1
  exact fun x hx y hy => ⟨hodd 0 1 x y hx hy rfl, hodd 1 0 y x hy hx rfl⟩

omit [FiniteDimensional K L] in
/-- A form given by the supertrace of the product of two adjoint actions, the Killing form, is
invariant. -/
theorem isInvariantForm_of_eq_supertrace
    (hκ : ∀ x y : L, B' x y = g.supertrace (g.bracket x ∘ₗ g.bracket y)) :
    g.IsInvariantForm B' := by
  -- homogeneous elements
  have key : ∀ (i j l : ZMod 2) (x y z : L), x ∈ g.part i → y ∈ g.part j → z ∈ g.part l →
      B' (g.bracket x y) z = B' x (g.bracket y z) := by
    intro i j l x y z hx hy hz
    have hX : ∀ (a : ZMod 2) (w : L), w ∈ g.part a → g.bracket x w ∈ g.part (a + i) :=
      fun a w hw => by rw [add_comm]; exact g.bracket_mem i a x w hx hw
    have hY : ∀ (a : ZMod 2) (w : L), w ∈ g.part a → g.bracket y w ∈ g.part (a + j) :=
      fun a w hw => by rw [add_comm]; exact g.bracket_mem j a y w hy hw
    have hZ : ∀ (a : ZMod 2) (w : L), w ∈ g.part a → g.bracket z w ∈ g.part (a + l) :=
      fun a w hw => by rw [add_comm]; exact g.bracket_mem l a z w hz hw
    have hXZ : ∀ (a : ZMod 2) (w : L), w ∈ g.part a →
        (g.bracket x * g.bracket z) w ∈ g.part (a + (l + i)) :=
      fun a w hw => by rw [← add_assoc]; exact hX _ _ (hZ a w hw)
    have hc := LieSuper.supertrace_mul_comm g.part g.isCompl hY hXZ
    rw [neg_one_pow_val_mul] at hc
    have hsign : ∀ i j l : ZMod 2, ksgn K i j * ksgn K j (l + i) = ksgn K j l := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      intro i j l
      rcases LieSuper.zmod_two_cases i with rfl | rfl <;>
        rcases LieSuper.zmod_two_cases j with rfl | rfl <;>
        rcases LieSuper.zmod_two_cases l with rfl | rfl <;> simp [ksgn, h11]
    rw [hκ, hκ, bracket_bracket_eq_comp_sub hx hy, bracket_bracket_eq_comp_sub hy hz]
    change g.supertrace ((g.bracket x * g.bracket y - ksgn K i j • (g.bracket y * g.bracket x)) *
        g.bracket z) = g.supertrace (g.bracket x *
          (g.bracket y * g.bracket z - ksgn K j l • (g.bracket z * g.bracket y)))
    rw [sub_mul, mul_sub, map_sub, map_sub, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
      mul_assoc, mul_assoc, hc, ← mul_assoc (g.bracket x), smul_eq_mul, smul_eq_mul, ← mul_assoc,
      hsign]
    simp only [mul_assoc]
  intro x y z
  obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := LieSuper.exists_add_part g 0 x
  obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
  obtain ⟨z₀, hz₀, z₁, hz₁, rfl⟩ := LieSuper.exists_add_part g 0 z
  simp only [map_add, LinearMap.add_apply, key _ _ _ _ _ _ hx₀ hy₀ hz₀,
    key _ _ _ _ _ _ hx₀ hy₀ hz₁, key _ _ _ _ _ _ hx₀ hy₁ hz₀, key _ _ _ _ _ _ hx₀ hy₁ hz₁,
    key _ _ _ _ _ _ hx₁ hy₀ hz₀, key _ _ _ _ _ _ hx₁ hy₀ hz₁, key _ _ _ _ _ _ hx₁ hy₁ hz₀,
    key _ _ _ _ _ _ hx₁ hy₁ hz₁]

/-- **Schur's lemma for the Killing form.** On a simple Lie superalgebra of finite dimension
over an algebraically closed field of characteristic zero, metrized by `B`, the Killing form
`str (ad x ad y)` is a multiple `2 t B(x, y)` of the form. -/
theorem IsMetrized.exists_supertrace_bracket_comp_bracket [IsAlgClosed K] [CharZero K]
    (h : g.IsMetrized B) (hs : g.IsSimple) :
    ∃ t : K, ∀ x y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 2 * t * B x y := by
  let κ : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  have hκ : ∀ x y : L, κ x y = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  obtain ⟨c, hc⟩ := h.exists_eq_smul_of_isSimple hs (isEvenForm_of_eq_supertrace hκ)
    (isInvariantForm_of_eq_supertrace hκ)
  refine ⟨c / 2, fun x y => ?_⟩
  rw [← hκ, hc, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  field_simp

end Schur

end LieSuperalgebraB
