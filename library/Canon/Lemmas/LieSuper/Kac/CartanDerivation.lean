/-
Derivations of a Lie superalgebra with a non-degenerate Killing form.
-/
import Canon.Lemmas.LieSuper.Kac.Defs

/-!
# Derivations and the Killing form of a Lie superalgebra

Tools for the construction of a Cartan subspace of a Lie superalgebra `g` whose Killing form
`(x, y) ↦ str (ad x ∘ ad y)` is non-degenerate.

## Main results

* `LieSuper.supertrace_eq_zero_of_isNilpotent`: the supertrace of a nilpotent endomorphism that
  preserves the degree is zero.
* `LieSuperalgebraB.supertrace_bracket_comp_bracket_eq_zero_of_bracket_eq_zero`: the Killing
  form vanishes on two odd elements all of whose brackets vanish.
* `LieSuperalgebraB.exists_bracket_eq_of_derivation`: if the Killing form is non-degenerate,
  every derivation that preserves the degree is `ad d` for an even element `d`.
-/

namespace LieSuper

variable {k : Type*} {V : Type*} [Field k] [AddCommGroup V] [Module k V]
  (part : ZMod 2 → Submodule k V) (hc : IsCompl (part 0) (part 1))

/-- The supertrace of a nilpotent endomorphism that preserves the degree is zero. -/
theorem supertrace_eq_zero_of_isNilpotent {f : Module.End k V}
    (hf : ∀ (a : ZMod 2) (x : V), x ∈ part a → f x ∈ part a) (hn : IsNilpotent f) :
    supertrace part hc f = 0 := by
  have hcomm : parityOperator part hc * f = f * parityOperator part hc := by
    have h := parityOperator_mul_of_degree part hc (i := 0) (f := f)
      (fun a x hx => by simpa using hf a x hx)
    simpa using h
  have hnil : IsNilpotent (parityOperator part hc * f) := by
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, ?_⟩
    rw [(show Commute (parityOperator part hc) f from hcomm).mul_pow, hn, mul_zero]
  rw [supertrace_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero

end LieSuper

namespace LieSuperalgebraB

open Jacobi.Diagram

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L}

/-- For odd `x` and `y`, `ad [x, y] = ad x ∘ ad y + ad y ∘ ad x`. -/
theorem bracket_bracket_of_mem_part_one {x y : L} (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) :
    g.bracket (g.bracket x y) = g.bracket x ∘ₗ g.bracket y + g.bracket y ∘ₗ g.bracket x := by
  rw [bracket_bracket_eq_comp_sub hx hy]
  simp [ksgn]

/-- The Killing form vanishes on two odd elements all of whose brackets vanish: `ad x ∘ ad y` is
then an even endomorphism of square zero. -/
theorem supertrace_bracket_comp_bracket_eq_zero_of_bracket_eq_zero (h2 : (2 : K) ≠ 0) {x y : L}
    (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) (hxx : g.bracket x x = 0) (hyy : g.bracket y y = 0)
    (hxy : g.bracket x y = 0) : g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0 := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hX : g.bracket x * g.bracket x = 0 := by
    have h := bracket_bracket_of_mem_part_one hx hx
    rw [hxx, map_zero] at h
    have h' : (2 : K) • (g.bracket x * g.bracket x) = 0 := by
      rw [two_smul]
      exact h.symm
    exact (smul_eq_zero.mp h').resolve_left h2
  have hY : g.bracket y * g.bracket y = 0 := by
    have h := bracket_bracket_of_mem_part_one hy hy
    rw [hyy, map_zero] at h
    have h' : (2 : K) • (g.bracket y * g.bracket y) = 0 := by
      rw [two_smul]
      exact h.symm
    exact (smul_eq_zero.mp h').resolve_left h2
  have hXY : g.bracket y * g.bracket x = -(g.bracket x * g.bracket y) := by
    have h := bracket_bracket_of_mem_part_one hx hy
    rw [hxy, map_zero] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  refine LieSuper.supertrace_eq_zero_of_isNilpotent g.part g.isCompl (fun a z hz => ?_) ⟨2, ?_⟩
  · have h := g.bracket_mem 1 (1 + a) x _ hx (g.bracket_mem 1 a y z hy hz)
    rwa [← add_assoc, h11, zero_add] at h
  · change (g.bracket x * g.bracket y) ^ 2 = 0
    calc (g.bracket x * g.bracket y) ^ 2
        = g.bracket x * (g.bracket y * g.bracket x) * g.bracket y := by
          rw [pow_two]; simp only [mul_assoc]
      _ = -(g.bracket x * g.bracket x * (g.bracket y * g.bracket y)) := by
          rw [hXY]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [hX, zero_mul, neg_zero]

/-- If the Killing form of a finite-dimensional Lie superalgebra is non-degenerate, every
derivation that preserves the degree is inner: it is `ad d` for an even element `d`.  Indeed
`y ↦ str (D ∘ ad y)` is the Killing form against some `d`, and `D - ad d` is orthogonal to
everything. -/
theorem exists_bracket_eq_of_derivation [FiniteDimensional K L]
    (hκ : ∀ x : L, (∀ y : L, g.supertrace (g.bracket x ∘ₗ g.bracket y) = 0) → x = 0)
    {D : Module.End K L} (hD0 : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → D x ∈ g.part i)
    (hD : ∀ x y : L, D (g.bracket x y) = g.bracket (D x) y + g.bracket x (D y)) :
    ∃ d ∈ g.part 0, D = g.bracket d := by
  let κ : LinearMap.BilinForm K L :=
    ((LinearMap.mul K (Module.End K L)).compl₁₂ g.bracket g.bracket).compr₂ g.supertrace
  have hκa : ∀ x y : L, κ x y = g.supertrace (g.bracket x ∘ₗ g.bracket y) := fun x y => rfl
  have hev := isEvenForm_of_eq_supertrace hκa
  let f : Module.Dual K L := g.supertrace ∘ₗ (LinearMap.mul K (Module.End K L) D) ∘ₗ g.bracket
  have hf : ∀ y, f y = g.supertrace (D * g.bracket y) := fun y => rfl
  have hinj : Function.Injective κ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hκ x fun y => by rw [← hκa, hx, LinearMap.zero_apply]
  have hsurj : Function.Surjective κ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).mp hinj
  obtain ⟨d, hd⟩ := hsurj f
  obtain ⟨d₀, hd₀, d₁, hd₁, rfl⟩ := LieSuper.exists_add_part g 0 d
  have hd1 : d₁ = 0 := by
    refine hκ d₁ fun y => ?_
    rw [← hκa]
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
    rw [map_add, (hev y₀ hy₀ d₁ hd₁).2, zero_add]
    have h1 : κ (d₀ + d₁) y₁ = f y₁ := by rw [hd]
    rw [map_add, LinearMap.add_apply, (hev d₀ hd₀ y₁ hy₁).1, zero_add] at h1
    rw [h1, hf]
    refine LieSuper.supertrace_eq_zero_of_degree_one g.part g.isCompl fun a z hz => ?_
    exact hD0 _ _ (by rw [add_comm]; exact g.bracket_mem 1 a y₁ z hy₁ hz)
  subst hd1
  rw [add_zero] at hd
  refine ⟨d₀, hd₀, ?_⟩
  -- the difference `E` is a derivation that preserves the degree, with `str (E ∘ ad y) = 0`
  set E : Module.End K L := D - g.bracket d₀ with hEdef
  have hE0 : ∀ (i : ZMod 2) (x : L), x ∈ g.part i → E x ∈ g.part i := fun i x hx =>
    Submodule.sub_mem _ (hD0 i x hx) (by simpa using g.bracket_mem 0 i d₀ x hd₀ hx)
  have hE : ∀ x : L, g.bracket (E x) = E * g.bracket x - g.bracket x * E := by
    intro x
    ext z
    simp only [hEdef, LinearMap.sub_apply, Module.End.mul_apply, map_sub, hD,
      g.bracket_bracket_of_mem_part_zero hd₀ x z]
    abel
  have hEtr : ∀ y : L, g.supertrace (E * g.bracket y) = 0 := by
    intro y
    rw [hEdef, sub_mul, map_sub, ← hf, ← hd, hκa]
    exact sub_self _
  have key : ∀ (i j : ZMod 2) (x y : L), x ∈ g.part i → y ∈ g.part j → κ (E x) y = 0 := by
    intro i j x y hx hy
    have hX : ∀ (a : ZMod 2) (w : L), w ∈ g.part a → g.bracket x w ∈ g.part (a + i) :=
      fun a w hw => by rw [add_comm]; exact g.bracket_mem i a x w hx hw
    have hEY : ∀ (a : ZMod 2) (w : L), w ∈ g.part a →
        (E * g.bracket y) w ∈ g.part (a + j) :=
      fun a w hw => hE0 _ _ (by rw [add_comm]; exact g.bracket_mem j a y w hy hw)
    have hc := LieSuper.supertrace_mul_comm g.part g.isCompl hX hEY
    rw [neg_one_pow_val_mul] at hc
    have h0 := hEtr (g.bracket x y)
    rw [bracket_bracket_eq_comp_sub hx hy] at h0
    change g.supertrace (E * (g.bracket x * g.bracket y -
      ksgn K i j • (g.bracket y * g.bracket x))) = 0 at h0
    rw [mul_sub, mul_smul_comm, map_sub, map_smul, smul_eq_mul, ← mul_assoc E] at h0
    rw [hκa]
    change g.supertrace (g.bracket (E x) * g.bracket y) = 0
    rw [hE, sub_mul, map_sub, mul_assoc (g.bracket x), hc, ← h0, mul_assoc, mul_assoc]
  have hEx : ∀ x : L, E x = 0 := by
    intro x
    refine hκ _ fun y => ?_
    rw [← hκa]
    obtain ⟨x₀, hx₀, x₁, hx₁, rfl⟩ := LieSuper.exists_add_part g 0 x
    obtain ⟨y₀, hy₀, y₁, hy₁, rfl⟩ := LieSuper.exists_add_part g 0 y
    simp only [map_add, LinearMap.add_apply, key _ _ _ _ hx₀ hy₀, key _ _ _ _ hx₀ hy₁,
      key _ _ _ _ hx₁ hy₀, key _ _ _ _ hx₁ hy₁, add_zero]
  ext x
  exact sub_eq_zero.mp (hEx x)

end LieSuperalgebraB
