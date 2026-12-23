/-
Vanishing of higher Tor for a right module with two generators and one relation.
-/
import Canon.Lemmas.FloerLinks.Webster.TorAcyclic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Right modules with two generators and one relation

A right module over `A` that is the sum of `(1 - e) A` and of the cokernel of a map
`δ : e A → e₀ A` has no higher `Tor` with a left module on which `δ` is injective, if `δ` is so on
`A`.

## Main definitions

* `FurtherTheory.Webster.IsTwoGenerated`: such a presentation.

## Main results

* `FurtherTheory.Webster.IsTwoGenerated.isTorAcyclic`: the higher `Tor` vanishes.
-/

universe u

noncomputable section

namespace FurtherTheory.Webster

open MulOpposite BalancedTensorProduct FloerLinks.Webster

variable {A S : Type u} [Ring A] [AddCommGroup S] [Module Aᵐᵒᵖ S]

/-- The right module `S` has the generators `c` and `d`, and their relations are those of the sum
of `(1 - e) A` and the cokernel of `δ : e A → e₀ A`. -/
structure IsTwoGenerated (c d : S) (e e₀ δ : A) : Prop where
  /-- The first idempotent. -/
  idem : e * e = e
  /-- The second idempotent. -/
  idem₀ : e₀ * e₀ = e₀
  /-- The map ends in the second idempotent. -/
  idem₀_mul : e₀ * δ = δ
  /-- The map begins in the first idempotent. -/
  mul_idem : δ * e = δ
  /-- The generators span. -/
  span : Submodule.span Aᵐᵒᵖ {c, d} = ⊤
  /-- The first generator lives outside of `e`. -/
  left : op e • c = 0
  /-- The second generator lives in `e₀`. -/
  right : op e₀ • d = d
  /-- The relation. -/
  relation : op δ • d = 0
  /-- There are no more relations. -/
  exists_eq : ∀ u v : A, op u • c + op v • d = 0 → e * u = u ∧ ∃ t, e₀ * v = δ * t

variable {c d : S} {e e₀ δ : A} (h : IsTwoGenerated c d e e₀ δ)

variable (c d) in
/-- The free cover of the two generators. -/
def pairCover : Aᵐᵒᵖ × Aᵐᵒᵖ →ₗ[Aᵐᵒᵖ] S :=
  (LinearMap.toSpanSingleton Aᵐᵒᵖ S c).coprod (LinearMap.toSpanSingleton Aᵐᵒᵖ S d)

/-- The value of the cover. -/
theorem pairCover_apply (x : Aᵐᵒᵖ × Aᵐᵒᵖ) : pairCover c d x = x.1 • c + x.2 • d := rfl

variable {N : Type u} [AddCommGroup N] [Module A N]

variable (A N) in
/-- Two copies of a left module from the free right module on two generators. -/
def pairTensor : BalancedTensorProduct A (Aᵐᵒᵖ × Aᵐᵒᵖ) N →+ N × N :=
  lift (AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun n => (x.1.unop • n, x.2.unop • n))
      fun n n' => by simp) fun x y => AddMonoidHom.ext fun n => by simp [add_smul])
    fun x r n => by simp [mul_smul]

include h

/-- Every element of a tensor product is a sum over the two generators. -/
theorem IsTwoGenerated.exists_eq_tmul (z : BalancedTensorProduct A S N) :
    ∃ x y : N, z = tmulHom A S N c x + tmulHom A S N d y := by
  induction z using tmul_induction with
  | zero => exact ⟨0, 0, by simp⟩
  | add z z' hz hz' =>
    obtain ⟨x, y, rfl⟩ := hz
    obtain ⟨x', y', rfl⟩ := hz'
    exact ⟨x + x', y + y', by simp only [map_add]; abel⟩
  | tmul s n =>
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (h.span.ge (Submodule.mem_top (x := s)))
    refine ⟨a.unop • n, b.unop • n, ?_⟩
    rw [← tmulHom_balanced, ← tmulHom_balanced, map_add, AddMonoidHom.add_apply]
    rfl

/-- The relations make a sum over the two generators zero. -/
theorem IsTwoGenerated.tmul_add_tmul_eq_zero {x y t : N} (hx : x = e • x)
    (hy : e₀ • y = δ • t) : tmulHom A S N c x + tmulHom A S N d y = 0 := by
  rw [hx, ← tmulHom_balanced, h.left, ← h.right, tmulHom_balanced, hy, ← tmulHom_balanced,
    h.relation]
  simp

/-- The first `Tor` vanishes where the relation is injective. -/
theorem IsTwoGenerated.torOneVanishes (hN : ∀ n : N, δ • n = 0 → e • n = 0) :
    TorOneVanishes A S N := by
  let K := LinearMap.ker (pairCover (A := A) c d)
  let κ₁ : K := ⟨(op e, 0), by rw [LinearMap.mem_ker, pairCover_apply]; simp [h.left]⟩
  let κ₂ : K := ⟨(0, op (1 - e₀)), by
    rw [LinearMap.mem_ker, pairCover_apply]; simp [sub_smul, h.right]⟩
  let κ₃ : K := ⟨(0, op δ), by rw [LinearMap.mem_ker, pairCover_apply]; simp [h.relation]⟩
  have hsurj : Function.Surjective (pairCover (A := A) c d) := fun x => by
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (h.span.ge (Submodule.mem_top (x := x)))
    exact ⟨(a, b), hab⟩
  have key (z : BalancedTensorProduct A K N) : ∃ x y t : N, z =
      tmulHom A K N κ₁ x + tmulHom A K N κ₂ y + tmulHom A K N κ₃ t := by
    induction z using tmul_induction with
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add z z' hz hz' =>
      obtain ⟨x, y, t, rfl⟩ := hz
      obtain ⟨x', y', t', rfl⟩ := hz'
      exact ⟨x + x', y + y', t + t', by simp only [map_add]; abel⟩
    | tmul k n =>
      obtain ⟨⟨u, v⟩, huv⟩ := k
      obtain ⟨h1, t, h2⟩ := h.exists_eq u.unop v.unop huv
      refine ⟨u.unop • n, v.unop • n, t • n, ?_⟩
      rw [← tmulHom_balanced, ← tmulHom_balanced, ← tmulHom_balanced, ← AddMonoidHom.add_apply,
        ← AddMonoidHom.add_apply, ← map_add, ← map_add]
      refine congrArg (fun k => tmulHom A K N k n) (Subtype.ext (Prod.ext ?_ ?_))
      · have h3 : u = u * op e := (congrArg op h1).symm
        simpa [κ₁, κ₂, κ₃] using h3
      · have h3 : v * op e₀ = op t * op δ := congrArg op h2
        simp [κ₁, κ₂, κ₃, mul_sub, h3]
  refine torOneVanishes_of_injective (f := K.subtype) (g := pairCover (A := A) c d)
    (LinearMap.exact_subtype_ker_map _) hsurj ((injective_iff_map_eq_zero _).2 fun z hz => ?_)
    (isTorAcyclic_of_projective_left 0)
  obtain ⟨x, y, t, rfl⟩ := key z
  have h1 := congrArg (pairTensor A N) hz
  have h2 : e • x = 0 ∧ (1 - e₀) • y + δ • t = 0 := by simpa [pairTensor, κ₁, κ₂, κ₃] using h1
  have h3 : δ • t = 0 := by
    have h4 := congrArg (e₀ • ·) h2.2
    simpa [smul_smul, sub_smul, smul_sub, h.idem₀, h.idem₀_mul] using h4
  have h4 : (1 - e₀) • y = 0 := by simpa [h3] using h2.2
  have e₁ : op e • κ₁ = κ₁ := Subtype.ext (Prod.ext (congrArg op h.idem) (smul_zero _))
  have e₂ : op (1 - e₀) • κ₂ = κ₂ := Subtype.ext (Prod.ext (smul_zero _)
    (congrArg op (by simp [mul_sub, sub_mul, h.idem₀] : (1 - e₀) * (1 - e₀) = 1 - e₀)))
  have e₃ : op e • κ₃ = κ₃ := Subtype.ext (Prod.ext (smul_zero _) (congrArg op h.mul_idem))
  rw [← e₁, ← e₂, ← e₃, tmulHom_balanced, tmulHom_balanced, tmulHom_balanced, h2.1, h4, hN t h3]
  simp

/-- **The higher `Tor` vanishes** where the relation is injective. -/
theorem IsTwoGenerated.isTorAcyclic (hA : ∀ a : A, δ * a = 0 → e * a = 0)
    (hN : ∀ n : N, δ • n = 0 → e • n = 0) : IsTorAcyclic A S N := fun n => by
  induction n generalizing N with
  | zero => exact h.torOneVanishes hN
  | succ n ih =>
    refine ih (N := syzygy A N) fun x hx => Subtype.ext (Finsupp.ext fun j => hA _ ?_)
    exact DFunLike.congr_fun (congrArg Subtype.val hx) j

end FurtherTheory.Webster

end
