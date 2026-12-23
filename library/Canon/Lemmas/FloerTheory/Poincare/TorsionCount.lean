/-
Counting classes killed by `U` in the range of a map from a torsion module.
-/
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Classes killed by `U` in the range of a torsion module

Let a map linear over `K[U]` leave a module on which `U` is locally nilpotent with a kernel of
dimension `n`.  Its range holds at most `n` independent classes killed by `U`: preimages of such
classes lie in `U⁻¹` of the kernel of the map, which is at most `n` dimensions larger than that
kernel on every part killed by a power of `U`.

## Main results

* `FloerTheory.Poincare.card_le_of_mem_range`: the count.
-/

open Module

noncomputable section

namespace FloerTheory.Poincare

variable {K : Type*} [Field K] {L M : Type*} [AddCommGroup L] [Module K L]
  [AddCommGroup M] [Module K M]

/-- The parts killed by powers of an endomorphism with a finite dimensional kernel are finite
dimensional. -/
theorem finiteDimensional_ker_pow (u : Module.End K L) [FiniteDimensional K (LinearMap.ker u)]
    (j : ℕ) : FiniteDimensional K (LinearMap.ker (u ^ j)) := by
  induction j with
  | zero => rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]; infer_instance
  | succ j ih =>
    refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker u ?_ ?_)
    · have hle : (LinearMap.ker (u ^ (j + 1))).map u ≤ LinearMap.ker (u ^ j) := by
        rintro _ ⟨x, hx, rfl⟩
        change (u ^ j) (u x) = 0
        rw [← Module.End.mul_apply, ← pow_succ]
        exact hx
      exact Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le hle)
    · exact Module.Finite.iff_fg.1
        (Submodule.finiteDimensional_of_le (S₂ := LinearMap.ker u) inf_le_right)

/-- **The count.**  A map that commutes with locally nilpotent `u` has in its range at most
`dim ker u` independent vectors killed by `w`. -/
theorem card_le_of_mem_range (u : Module.End K L) (w : Module.End K M) (g : L →ₗ[K] M)
    (hg : ∀ x, g (u x) = w (g x)) (hu : ∀ x, ∃ j : ℕ, (u ^ j) x = 0)
    [FiniteDimensional K (LinearMap.ker u)] {ι : Type*} [Fintype ι] {v : ι → M}
    (hv : LinearIndependent K v) (hrange : ∀ i, v i ∈ LinearMap.range g) (hker : ∀ i, w (v i) = 0) :
    Fintype.card ι ≤ finrank K (LinearMap.ker u) := by
  choose x hx using hrange
  choose j hj using fun i => hu (x i)
  set n := Finset.univ.sup j
  have := finiteDimensional_ker_pow u n
  let T : Submodule K L := LinearMap.ker (u ^ n) ⊓ (LinearMap.ker g).comap u
  have : FiniteDimensional K T := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional K (LinearMap.ker (u ^ n) ⊓ LinearMap.ker g : Submodule K L) :=
    Submodule.finiteDimensional_of_le inf_le_left
  have hmem : ∀ i, x i ∈ T := fun i => by
    refine ⟨?_, by rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker, hg, hx, hker]⟩
    change (u ^ n) (x i) = 0
    rw [show n = n - j i + j i from
      (Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ i) : j i ≤ n)).symm, pow_add,
      Module.End.mul_apply, hj, map_zero]
  -- `u` on `T` lands in the part of the kernel of `g`
  let φ : T →ₗ[K] (LinearMap.ker (u ^ n) ⊓ LinearMap.ker g : Submodule K L) :=
    (u ∘ₗ T.subtype).codRestrict _ fun t => ⟨by
      change (u ^ n) (u t) = 0
      rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply,
        LinearMap.mem_ker.1 t.2.1, map_zero], t.2.2⟩
  have hφ : finrank K (LinearMap.ker φ) ≤ finrank K (LinearMap.ker u) := by
    let r : LinearMap.ker φ →ₗ[K] LinearMap.ker u :=
      (T.subtype ∘ₗ (LinearMap.ker φ).subtype).codRestrict _ fun t =>
        congrArg Subtype.val t.2
    exact LinearMap.finrank_le_finrank_of_injective (f := r) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker u => (z : L)) h))
  let ψ : T →ₗ[K] M := g ∘ₗ T.subtype
  -- the kernel of `g` on `T` is that part
  let r : (LinearMap.ker (u ^ n) ⊓ LinearMap.ker g : Submodule K L) →ₗ[K] LinearMap.ker ψ :=
    { toFun := fun z => ⟨⟨z.1, z.2.1, by
          rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.mem_ker, hg,
            LinearMap.mem_ker.1 z.2.2, map_zero]⟩, z.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hψ := LinearMap.finrank_le_finrank_of_injective (f := r) fun a b h =>
    Subtype.ext (congrArg (fun z : LinearMap.ker ψ => (z.1 : L)) h)
  have hspan : Fintype.card ι ≤ finrank K (LinearMap.range ψ) := by
    let v' : ι → LinearMap.range ψ := fun i => ⟨v i, ⟨x i, hmem i⟩, hx i⟩
    exact (LinearIndependent.of_comp (LinearMap.range ψ).subtype (v := v') hv).fintype_card_le_finrank
  have h1 := ψ.finrank_range_add_finrank_ker
  have h2 := φ.finrank_range_add_finrank_ker
  have h3 := (LinearMap.range φ).finrank_le
  omega

end FloerTheory.Poincare

end
