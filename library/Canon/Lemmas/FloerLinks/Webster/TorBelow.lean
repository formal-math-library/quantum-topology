/-
Vanishing of Tor below a degree along a chain of ideals.
-/
import Canon.Lemmas.FloerLinks.Webster.CornerFreeness
import Canon.Lemmas.FloerLinks.Webster.Moves.TorTransitive
import Canon.Lemmas.FloerLinks.Webster.StandardDimension
import Canon.Lemmas.FloerLinks.Webster.TorDimension
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Vanishing of Tor below a degree

If each step of a chain of ideals `J 0`, `J 1`, … has a module killed by `J r` that maps onto
`A / J (r + 1)` and whose `Tor_p` with a right module `M` vanishes for `p ≤ r`, then
`Tor_p(M, N) = 0` for `p < r` and every `N` killed by `J r`, by dimension shifting. Along the
strata of a tensor product algebra this puts the `Tor` of the module of a box and a standard
module in one degree (compare Webster, Corollary 7.10).

## Main definitions

* `FloerLinks.Webster.TorVanishesBelow`: `Tor_p` vanishes for `p < r`.

## Main results

* `FloerLinks.Webster.TorVanishesBelow.of_shortExact`: the step along a short exact sequence.
* `FloerLinks.Webster.torVanishesBelow_of_chain`: the vanishing along a chain of ideals.
* `FloerLinks.Webster.TorVanishesBelow.concentrated_of_isSemisimpleRing`: over a semisimple
  quotient only one degree is left.
* `FloerLinks.Webster.torVanishesBelow_tensor`: modules induced along a bimodule that `M`
  kills have no `Tor` with `M`.
-/

noncomputable section

universe u

open MulOpposite BalancedTensorProduct

namespace FloerLinks.Webster

variable (A : Type u) [Ring A] (M : Type u) [AddCommGroup M] [Module Aᵐᵒᵖ M]

/-- `Tor_p(M, N)` vanishes for `p < r`. -/
def TorVanishesBelow (r : ℕ) (N : Type u) [AddCommGroup N] [Module A N] : Prop :=
  (0 < r → Subsingleton (BalancedTensorProduct A M N)) ∧
    ∀ n, n + 1 < r → TorVanishes A M n N

variable {A M} {K F N : Type u} [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F]
  [AddCommGroup N] [Module A N] {i : K →ₗ[A] F} {p : F →ₗ[A] N}

/-- If `Tor_p` of the kernel vanishes for `p < r` and that of the module for `p < r + 1`, then
that of the cokernel vanishes for `p < r + 1`. -/
theorem TorVanishesBelow.of_shortExact (hi : Function.Injective i) (hip : Function.Exact i p)
    (hp : Function.Surjective p) {r : ℕ} (hK : TorVanishesBelow A M r K)
    (hF : TorVanishesBelow A M (r + 1) F) : TorVanishesBelow A M (r + 1) N := by
  refine ⟨fun _ => ?_, fun n hn => ?_⟩
  · have := hF.1 r.succ_pos
    exact (map_surjective (φ := (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M)) Function.surjective_id
      hp).subsingleton
  · obtain ⟨hKsub, hKtor⟩ := hK
    cases n with
    | zero =>
      have := hKsub (by omega)
      exact torOneVanishes_of_injective_right hip hp (Function.injective_of_subsingleton _) (hF.2 0 hn)
    | succ n =>
      exact TorVanishes.of_shortExact_quotient hi hip hp (hKtor n (by omega)) (hF.2 _ hn)

/-- Sums of copies keep the vanishing below a degree. -/
theorem TorVanishesBelow.finsupp (ι : Type u) {r : ℕ} (h : TorVanishesBelow A M r N) :
    TorVanishesBelow A M r (ι →₀ N) := by
  refine ⟨fun hr => ?_, fun n hn => (h.2 n hn).finsupp_right ι⟩
  have := h.1 hr
  exact (tensorFinsupp_injective (A := A) (M := M) (N := N) ι).subsingleton

/-- A module that is a finite sum of pieces keeps the vanishing below a degree. -/
theorem TorVanishesBelow.of_fintype {ι : Type*} [Fintype ι] {N' : ι → Type u}
    [∀ m, AddCommGroup (N' m)] [∀ m, Module A (N' m)] (s : ∀ m, N →ₗ[A] N' m)
    (t : ∀ m, N' m →ₗ[A] N) (h : ∀ x, ∑ m, t m (s m x) = x) {r : ℕ}
    (hN : ∀ m, TorVanishesBelow A M r (N' m)) : TorVanishesBelow A M r N := by
  classical
  refine ⟨fun hr => subsingleton_of_forall_eq 0 fun z => ?_, fun n hn =>
    TorVanishes.of_family_right s t (fun x => ⟨Finset.univ, fun T hT => by
      rw [Finset.eq_univ_of_forall fun m => hT (Finset.mem_univ m)]
      exact h x⟩) fun m => (hN m).2 n hn⟩
  induction z using tmul_induction with
  | zero => rfl
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul a x =>
    rw [← h x, map_sum]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := (hN m).1 hr
    have h0 := congrArg (map (LinearMap.id : M →ₗ[Aᵐᵒᵖ] M) (t m))
      (Subsingleton.elim (tmulHom A M (N' m) a (s m x)) 0)
    simpa using h0

/-- If at each step of a chain of ideals some module killed by `J r` maps onto `A / J (r + 1)`
and has no `Tor` with `M` below degree `r + 1`, then `Tor_p(M, N)` vanishes for `p < r` and all
`N` killed by `J r`. -/
theorem torVanishesBelow_of_chain (J : ℕ → Ideal A) (g : ℕ)
    (hstep : ∀ r < g, ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module A X)
      (φ : X →ₗ[A] A ⧸ J (r + 1)), Function.Surjective φ ∧
        (∀ a ∈ J r, ∀ x : X, a • x = 0) ∧ TorVanishesBelow A M (r + 1) X) :
    ∀ r ≤ g, ∀ (N : Type u) [AddCommGroup N] [Module A N],
      (∀ a ∈ J r, ∀ x : N, a • x = 0) → TorVanishesBelow A M r N := by
  intro r hr
  induction r with
  | zero => exact fun N _ _ _ => ⟨fun h => absurd h (lt_irrefl 0), fun n h => by omega⟩
  | succ r ih =>
    intro N _ _ hN
    obtain ⟨X, _, _, φ, hφ, hX, hXtor⟩ := hstep r hr
    let e : N → (A ⧸ J (r + 1)) →ₗ[A] N := fun x =>
      Submodule.liftQ (J (r + 1)) (LinearMap.toSpanSingleton A N x) fun a ha => hN a ha x
    let π : (N →₀ X) →ₗ[A] N := Finsupp.lsum ℕ fun x => e x ∘ₗ φ
    have hπ : Function.Surjective π := fun x => by
      obtain ⟨y, hy⟩ := hφ (Submodule.Quotient.mk 1)
      refine ⟨Finsupp.single x y, ?_⟩
      simp [π, e, hy]
      exact one_smul A x
    refine TorVanishesBelow.of_shortExact (i := (LinearMap.ker π).subtype) Subtype.val_injective
      (LinearMap.exact_subtype_ker_map π) hπ (ih (by omega) _ fun a ha x => ?_) (hXtor.finsupp N)
    refine Subtype.ext (Finsupp.ext fun y => ?_)
    simp [hX a ha]

/-! ### Modules induced along a bimodule -/

section Tensor

variable {B : Type u} [Ring B] {X : Type u} [AddCommGroup X] [Module A X] [Module Bᵐᵒᵖ X]
  [SMulCommClass A Bᵐᵒᵖ X] [Module.Projective A X] [Module.Projective Bᵐᵒᵖ X]

attribute [local instance] tensorLeftModule tensorRightModule

/-- A module induced along a bimodule `X` with `M ⊗ X = 0`, projective on both sides, has no
`Tor` with `M` in any degree. -/
theorem torVanishesBelow_tensor (hMX : Subsingleton (BalancedTensorProduct A M X)) (r : ℕ)
    (N : Type u) [AddCommGroup N] [Module B N] :
    TorVanishesBelow A M r (BalancedTensorProduct B X N) := by
  refine ⟨fun _ => ?_, fun n _ => ?_⟩
  · have : Subsingleton (BalancedTensorProduct B (BalancedTensorProduct A M X) N) :=
      subsingleton_of_forall_eq 0 fun z => by
        induction z using tmul_induction with
        | zero => rfl
        | add a b ha hb => rw [ha, hb, add_zero]
        | tmul a x =>
          rw [Subsingleton.elim a 0, map_zero, AddMonoidHom.zero_apply]
    exact (tensorAssoc A B M X N).toEquiv.symm.subsingleton
  · refine (torVanishes_tensor_iff n).1 ?_
    have : Subsingleton (BalancedTensorProduct A M X) := hMX
    have : Module.Projective Bᵐᵒᵖ (BalancedTensorProduct A M X) :=
      Module.Projective.of_free
    exact isTorAcyclic_of_projective_left n

end Tensor

/-- With projective dimension at most `q` on the left and no `Tor` below degree `q`, only `Tor_q`
can be nonzero. -/
theorem TorVanishesBelow.concentrated {q : ℕ} (h : TorVanishesBelow A M q N)
    (hd : CategoryTheory.HasProjectiveDimensionLT (ModuleCat.of A N) (q + 1)) :
    (∀ n, n + 1 ≠ q → TorVanishes A M n N) ∧
      (0 < q → Subsingleton (BalancedTensorProduct A M N)) :=
  ⟨fun n hn => (Nat.lt_or_gt_of_ne hn).elim (h.2 n) fun hlt =>
    torVanishes_of_hasProjectiveDimensionLT N hd M n (Nat.lt_succ_iff.1 hlt), h.1⟩

/-- If `A / J` is semisimple and has projective dimension at most `q`, a module killed by `J`
whose `Tor` with `M` vanishes below degree `q` has it only in degree `q`. -/
theorem TorVanishesBelow.concentrated_of_isSemisimpleRing {q : ℕ} (J : Ideal A) [J.IsTwoSided]
    [IsSemisimpleRing (A ⧸ J)]
    (hJ : CategoryTheory.HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ J)) (q + 1))
    (hN : ∀ a ∈ J, ∀ x : N, a • x = 0) (h : TorVanishesBelow A M q N) :
    (∀ n, n + 1 ≠ q → TorVanishes A M n N) ∧
      (0 < q → Subsingleton (BalancedTensorProduct A M N)) := by
  have htor : Module.IsTorsionBySet A N J := fun x a => hN a.1 a.2 x
  let : Module (A ⧸ J) N := htor.module
  have : IsScalarTower A (A ⧸ J) N := htor.isScalarTower
  have : Module.Projective (A ⧸ J) N := Module.projective_of_isSemisimpleRing _ _
  exact h.concentrated (hasProjectiveDimensionLT_of_projective_quotient J (q + 1) hJ N)

end FloerLinks.Webster

end
