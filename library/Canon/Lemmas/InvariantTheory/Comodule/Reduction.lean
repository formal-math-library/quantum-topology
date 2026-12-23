/-
Invariant subquotients of Poisson comodule algebras and reduction in stages.
-/
import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.Operations

/-!
# Reduction by invariants

The invariants of a Poisson coaction are closed under the bracket, and the ideal spanned by
elements that bracket to the ideal with a given element is preserved by bracketing with it, so
a bracket descends to invariant subquotients.  For two commuting coactions the invariants of
one are stable under the other, and reduction by both can be carried out in stages.

## Main results

* `PoissonAlgebra.bracket_mem_span`, `PoissonAlgebra.mapOfSurjective`: descending a bracket.
* `RightComodule.bracket_mem_invariants`: the bracket of invariants is invariant.
* `RightComodule.isStable_invariants_of_commute`: invariants of one coaction are stable under
  a commuting one.
* `RightComodule.IsAlgebraCoaction.map_mem_span_of_mem_sup`,
  `RightComodule.exists_mem_invariants_inf_of_isEquivariant`: the two halves of reduction in
  stages.
-/

noncomputable section

open Coalgebra TensorProduct

namespace PoissonAlgebra

variable {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]

/-- The bracket is skew-symmetric. -/
theorem bracket_swap (P : PoissonAlgebra R A) (a b : A) : P.bracket a b = -P.bracket b a := by
  have := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
  rw [add_comm] at this
  exact eq_neg_of_add_eq_zero_left this

/-- An element that brackets a spanning set into its ideal brackets the ideal into itself. -/
theorem bracket_mem_span (P : PoissonAlgebra R A) {s : Set A} {f : A}
    (hf : ∀ x ∈ s, P.bracket f x ∈ Ideal.span s) {y : A} (hy : y ∈ Ideal.span s) :
    P.bracket f y ∈ Ideal.span s := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact hf x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul d x hxs hx =>
    rw [smul_eq_mul, P.leibniz]
    exact add_mem (Ideal.mul_mem_left _ _ hxs) (Ideal.mul_mem_left _ _ hx)

/-- A bracket descends along a surjection from a closed subalgebra whose kernel it preserves. -/
theorem exists_mapOfSurjective (P : PoissonAlgebra R A) (S : Subalgebra R A)
    (hS : ∀ a ∈ S, ∀ b ∈ S, P.bracket a b ∈ S) (π : S →ₐ[R] B) (hπ : Function.Surjective π)
    (hker : ∀ a b : S, π b = 0 → π ⟨P.bracket a b, hS a a.2 b b.2⟩ = 0) :
    ∃ Q : PoissonAlgebra R B,
      ∀ a b : S, Q.bracket (π a) (π b) = π ⟨P.bracket a b, hS a a.2 b b.2⟩ := by
  let br : S → S → B := fun a b ↦ π ⟨P.bracket a b, hS a a.2 b b.2⟩
  have hadd : ∀ a b c : S, br a (b + c) = br a b + br a c := fun a b c ↦ by
    simp only [br, ← map_add]
    exact congrArg π (Subtype.ext (map_add (P.bracket a) (b : A) c))
  have hswap : ∀ a b : S, br a b = -br b a := fun a b ↦ by
    simp only [br, ← map_neg]
    exact congrArg π (Subtype.ext (P.bracket_swap a b))
  have hcong : ∀ a b b' : S, π b = π b' → br a b = br a b' := fun a b b' h ↦ by
    have h' := hadd a (b - b') b'
    rw [sub_add_cancel, show br a (b - b') = 0 from hker a _ (by rw [map_sub, h, sub_self]),
      zero_add] at h'
    exact h'
  have hcong' : ∀ a a' b : S, π a = π a' → br a b = br a' b := fun a a' b h ↦ by
    rw [hswap, hcong b a a' h, ← hswap]
  let g : B → S := Function.surjInv hπ
  have hg : ∀ x, π (g x) = x := Function.surjInv_eq hπ
  have key : ∀ a b : S, br (g (π a)) (g (π b)) = br a b := fun a b ↦
    (hcong _ _ b (hg _)).trans (hcong' _ a b (hg _))
  let f : B →ₗ[R] B →ₗ[R] B := LinearMap.mk₂ R (fun x y ↦ br (g x) (g y))
    (fun x x' y ↦ by
      rw [hswap, hcong _ (g (x + x')) (g x + g x') (by rw [map_add, hg, hg, hg]), hadd,
        neg_add, ← hswap, ← hswap])
    (fun c x y ↦ by
      rw [hcong' _ (c • g x) _ (by rw [map_smul, hg, hg]), ← map_smul]
      exact congrArg π (Subtype.ext (LinearMap.map_smul₂ P.bracket c (g x : A) (g y : A))))
    (fun x y y' ↦ by
      rw [hcong _ _ (g y + g y') (by rw [map_add, hg, hg, hg]), hadd])
    (fun c x y ↦ by
      rw [hcong _ _ (c • g y) (by rw [map_smul, hg, hg]), ← map_smul]
      exact congrArg π (Subtype.ext (map_smul (P.bracket (g x)) c (g y : A))))
  have hf : ∀ a b : S, f (π a) (π b) = br a b := fun a b ↦ by
    simp only [f, LinearMap.mk₂_apply, key]
  refine ⟨⟨f, fun x ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩, hf⟩
  · simp only [f, LinearMap.mk₂_apply, br]
    exact (congrArg π (Subtype.ext (P.bracket_self _))).trans (map_zero π)
  · obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    obtain ⟨c, rfl⟩ := hπ z
    simp only [hf, br, ← map_add]
    exact congrArg π (Subtype.ext (P.jacobi a b c))
  · obtain ⟨a, rfl⟩ := hπ x
    obtain ⟨b, rfl⟩ := hπ y
    obtain ⟨c, rfl⟩ := hπ z
    simp only [← map_mul, hf, br, ← map_add]
    exact congrArg π (Subtype.ext (P.leibniz a b c))

end PoissonAlgebra

namespace RightComodule

section Poisson

variable {k H A : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]

/-- When a coaction carries the bracket to the bracket on the first leg times the product on
the second, the bracket of invariants is invariant. -/
theorem bracket_mem_invariants {P : RightComodule k H A} (br₀ : PoissonAlgebra k A)
    (hP : ∀ a b, P.coact (br₀.bracket a b) =
      TensorProduct.map (TensorProduct.lift br₀.bracket) (LinearMap.mul' k H)
        (TensorProduct.tensorTensorTensorComm k A H A H (P.coact a ⊗ₜ P.coact b)))
    {a b : A} (ha : a ∈ P.invariants) (hb : b ∈ P.invariants) :
    br₀.bracket a b ∈ P.invariants := by
  rw [mem_invariants, hP, mem_invariants.mp ha, mem_invariants.mp hb]
  simp

/-- The Reynolds operator preserves stable submodules. -/
theorem IsStable.reynolds_mem {P : RightComodule k H A} {W : Submodule k A} (hW : P.IsStable W)
    (μ : H →ₗ[k] k) {a : A} (ha : a ∈ W) : P.reynolds μ a ∈ W := by
  obtain ⟨y, hy⟩ := hW a ha
  rw [reynolds_apply, ← hy, rid_lTensor_rTensor]
  exact (TensorProduct.rid k W (μ.lTensor W y)).2

end Poisson

section Commute

variable {k H H' M : Type*} [Field k] [CommRing H] [Bialgebra k H] [CommRing H'] [Bialgebra k H']
  [AddCommGroup M] [Module k M]

/-- Two coactions commute when applying them in either order gives the same result. -/
def Commutes (P : RightComodule k H M) (Q : RightComodule k H' M) : Prop :=
  ∀ m, P.coact.rTensor H' (Q.coact m) =
    TensorProduct.rightComm k M H' H (Q.coact.rTensor H (P.coact m))

/-- The invariants of one coaction are stable under a commuting one. -/
theorem isStable_invariants_of_commute {P : RightComodule k H M} {Q : RightComodule k H' M}
    (h : P.Commutes Q) : Q.IsStable P.invariants := by
  intro m hm
  let d : M →ₗ[k] M ⊗[k] H := P.coact - (TensorProduct.mk k M H).flip 1
  have hex : Function.Exact P.invariants.subtype d := by
    intro x
    simp only [d, LinearMap.sub_apply, sub_eq_zero, Set.mem_range, Submodule.subtype_apply]
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, hy⟩ ↦ hy ▸ y.2⟩
  refine (Module.Flat.rTensor_exact H' hex (Q.coact m)).mp ?_
  simp only [d, LinearMap.rTensor_sub, LinearMap.sub_apply, h m, mem_invariants.mp hm,
    LinearMap.rTensor_tmul, sub_eq_zero]
  induction Q.coact m using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => simp
  | add x y hx hy => simp only [map_add, add_tmul, hx, hy]

/-- An invariant of a quotient of the invariants of a first coaction lifts to a common
invariant of the two coactions. -/
theorem exists_mem_invariants_inf_of_isEquivariant {P : RightComodule k H M}
    {Q : RightComodule k H' M} (h : P.Commutes Q) {N : Type*} [AddCommGroup N] [Module k N]
    {T : RightComodule k H' N} {f : M →ₗ[k] N} (hf : Q.IsEquivariant T f) {μ : H' →ₗ[k] k}
    (hμ : IsNormalizedIntegral μ) {n : N} (hn : n ∈ T.invariants)
    (himg : ∃ m ∈ P.invariants, f m = n) : ∃ m ∈ P.invariants ⊓ Q.invariants, f m = n := by
  obtain ⟨m, hm, rfl⟩ := himg
  obtain ⟨y, hy⟩ := isStable_invariants_of_commute h m hm
  refine ⟨Q.reynolds μ m, ⟨?_, Q.reynolds_mem_invariants hμ m⟩,
    (hf.reynolds_apply μ m).trans (T.reynolds_of_mem hμ hn)⟩
  rw [reynolds_apply, ← hy, rid_lTensor_rTensor]
  exact (TensorProduct.rid k P.invariants (μ.lTensor P.invariants y)).2

end Commute

section Stages

variable {k H A B : Type*} [CommRing k] [CommRing H] [Bialgebra k H] [CommRing A] [Algebra k A]
  [CommRing B] [Algebra k B]

/-- An invariant in `I + (s)`, for `s` a set of invariants, maps into the ideal spanned by the
image of `s` in the invariant subquotient by `I`. -/
theorem IsAlgebraCoaction.map_mem_span_of_mem_sup {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {I : Ideal A}
    (hI : P.IsStable (I.restrictScalars k)) (π : hP.invariantSubalgebra →ₐ[k] B)
    (hπ : ∀ x : hP.invariantSubalgebra, (x : A) ∈ I → π x = 0)
    {s : Set hP.invariantSubalgebra} {x : hP.invariantSubalgebra}
    (hx : (x : A) ∈ I ⊔ Ideal.span (Subtype.val '' s)) : π x ∈ Ideal.span (π '' s) := by
  have hall : ∀ y ∈ Ideal.span (Subtype.val '' s), ∀ c : A,
      π ⟨P.reynolds μ (c * y), P.reynolds_mem_invariants hμ _⟩ ∈ Ideal.span (π '' s) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨z, hz, rfl⟩ := hz
      intro c
      rw [show (⟨P.reynolds μ (c * (z : A)), P.reynolds_mem_invariants hμ _⟩ :
          hP.invariantSubalgebra) = z * ⟨P.reynolds μ c, P.reynolds_mem_invariants hμ c⟩ from
        Subtype.ext (by rw [mul_comm c]; exact hP.reynolds_mul μ z.2 c), map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨z, hz, rfl⟩)
    | zero =>
      intro c
      rw [show (⟨P.reynolds μ (c * 0), P.reynolds_mem_invariants hμ _⟩ :
          hP.invariantSubalgebra) = 0 from Subtype.ext (by simp), map_zero]
      exact zero_mem _
    | add u v _ _ hu hv =>
      intro c
      rw [show (⟨P.reynolds μ (c * (u + v)), P.reynolds_mem_invariants hμ _⟩ :
          hP.invariantSubalgebra) = ⟨P.reynolds μ (c * u), P.reynolds_mem_invariants hμ _⟩ +
            ⟨P.reynolds μ (c * v), P.reynolds_mem_invariants hμ _⟩ from
        Subtype.ext (by rw [mul_add]; exact map_add _ _ _), map_add]
      exact add_mem (hu c) (hv c)
    | smul d u _ hu =>
      intro c
      simpa [smul_eq_mul, mul_assoc] using hu (c * d)
  obtain ⟨i, hi, y, hy, hiy⟩ := Submodule.mem_sup.mp hx
  have hxeq : x = ⟨P.reynolds μ i, P.reynolds_mem_invariants hμ i⟩ +
      ⟨P.reynolds μ (1 * y), P.reynolds_mem_invariants hμ _⟩ := Subtype.ext <| by
    rw [one_mul]
    exact ((map_add _ i y).symm.trans ((congrArg _ hiy).trans (P.reynolds_of_mem hμ x.2))).symm
  rw [hxeq, map_add]
  exact add_mem ((hπ ⟨P.reynolds μ i, P.reynolds_mem_invariants hμ i⟩
    (hI.reynolds_mem μ hi)).symm ▸ Ideal.zero_mem _) (hall y hy 1)

end Stages

end RightComodule
