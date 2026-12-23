import Canon.Lemmas.Alexander.Module
import Canon.Other.Proofs.KnotPolynomial.AlexanderModule
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The Alexander modules of groups

`Canon.AlexanderModule t` is made from a group `G` and an element `t`: the abelianised commutator
subgroup, on which the variable acts as conjugation by `t`.  The official `Alexander.Module φ` is
made from a group and a surjection `φ` onto the integers: the abelianised kernel of `φ`, on which
the variable acts as conjugation by an element over `1`.

For the groups of the sources, those of knots, the kernel of `φ` is the commutator subgroup and `t`
is a meridian, over `1`.  Then the two modules are one.  For any other `G` and `t` the module of `t`
is the official module of another group: the semidirect product of the commutator subgroup and the
integers, the generator acting as conjugation by `t`.

## Main results

* `Published3.Links.AlexanderModule.exists_linearEquiv`: the modules agree when the kernel of `φ` is
  the commutator subgroup and `t` lies over `1`.
* `Published3.Links.AlexanderModule.exists_linearEquiv_semidirectProduct`: every
  `Canon.AlexanderModule t` is an official Alexander module.
-/

open scoped LaurentPolynomial
open LaurentPolynomial

namespace Published3.Links.AlexanderModule

variable {G : Type*} [Group G]

/-- The class of an element of the commutator subgroup in the Alexander module of `t`. -/
def mk (t : G) (c : commutator G) : Canon.AlexanderModule t :=
  show Canon.AlexanderModule.Carrier G from Additive.ofMul (Abelianization.of c)

/-- The powers of the variable act on the Alexander module of `t` as conjugation by the powers of
`t`. -/
theorem T_smul_mk (t : G) (n : ℤ) (c : commutator G) :
    (T n : ℤ[T;T⁻¹]) • mk t c = mk t (MulAut.conjNormal (t ^ n) c) := by
  change (AddMonoidAlgebra.lift ℤ (AddMonoid.End (Canon.AlexanderModule.Carrier G)) ℤ
    (Canon.AlexanderModule.conjAction.comp (zpowersHom G t))) (AddMonoidAlgebra.single n 1)
    (Additive.ofMul (Abelianization.of c)) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- The official Alexander module of a surjection `φ` of a group `H` onto the integers is the module
of an element `t` of a group `G` as soon as the kernel of `φ` is isomorphic to the commutator
subgroup of `G`, conjugation by some `s` over `1` going to conjugation by `t`. -/
theorem exists_linearEquiv_of_mulEquiv {H : Type*} [Group H] (φ : H →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (t : G) (e : φ.ker ≃* commutator G) (s : H)
    (hs : φ s = Multiplicative.ofAdd 1)
    (he : ∀ k, e (MulAut.conjNormal s k) = MulAut.conjNormal t (e k)) :
    ∃ f : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t,
      ∀ k, f (Alexander.Module.mk φ hφ k) = mk t (e k) := by
  have h1 : MulAut.congr e (MulAut.conjNormal s) = MulAut.conjNormal t :=
    MulEquiv.ext fun c => (he (e.symm c)).trans (congrArg _ (e.apply_symm_apply c))
  have hn : ∀ (n : ℤ) (k : φ.ker),
      e (MulAut.conjNormal (s ^ n) k) = MulAut.conjNormal (t ^ n) (e k) := by
    intro n k
    have h2 : MulAut.congr e (MulAut.conjNormal (s ^ n)) = MulAut.conjNormal (t ^ n) := by
      rw [map_zpow, map_zpow, map_zpow, h1]
    rw [← h2]
    exact congrArg (fun x => e (MulAut.conjNormal (s ^ n) x)) (e.symm_apply_apply k).symm
  let g : Alexander.Module φ hφ ≃+ Canon.AlexanderModule t :=
    show Additive (Abelianization φ.ker) ≃+ Additive (Abelianization (commutator G)) from
      MulEquiv.toAdditive e.abelianizationCongr
  refine ⟨⟨⟨⟨g, g.map_add⟩, fun p x => ?_⟩, g.symm, g.left_inv, g.right_inv⟩, fun k => rfl⟩
  refine Alexander.Module.map_smul_of_T φ hφ (RingHom.id _) g.toAddMonoidHom (fun n k => ?_) p x
  have h := Alexander.T_smul_mk φ hφ (s ^ n) k
  rw [map_zpow, hs, show (Multiplicative.ofAdd (1 : ℤ) ^ n).toAdd = n by simp] at h
  rw [h]
  exact (congrArg (mk t) (hn n k)).trans (T_smul_mk t n (e k)).symm

/-- **The Alexander modules agree.**  Let `φ` be a surjection of `G` onto the integers whose kernel
is the commutator subgroup, and `t` an element over `1`, such as a meridian of a knot group.  Then
the official module of `φ` is the module of `t`: the class of an element of the kernel goes to the
class of the same element. -/
theorem exists_linearEquiv (φ : G →* Multiplicative ℤ) (hφ : Function.Surjective φ)
    (hker : φ.ker = commutator G) (t : G) (ht : φ t = Multiplicative.ofAdd 1) :
    ∃ f : Alexander.Module φ hφ ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t,
      ∀ k : φ.ker, f (Alexander.Module.mk φ hφ k) = mk t ⟨k, hker ▸ k.2⟩ :=
  exists_linearEquiv_of_mulEquiv φ hφ t (MulEquiv.subgroupCongr hker) t ht fun _ => rfl

/-- The action of the integers on the commutator subgroup of `G` in which the generator acts as
conjugation by `t`. -/
abbrev conjHom (t : G) : Multiplicative ℤ →* MulAut (commutator G) :=
  (MulAut.conjNormal (H := commutator G)).comp (zpowersHom G t)

/-- **Every Alexander module of a group with a chosen element is official.**  The module of an
element `t` of any group `G` is the official module of the semidirect product of the commutator
subgroup and the integers, in which the generator acts as conjugation by `t`, with its projection
onto the integers. -/
theorem exists_linearEquiv_semidirectProduct (t : G) :
    ∃ f : Alexander.Module (SemidirectProduct.rightHom (φ := conjHom t))
        SemidirectProduct.rightHom_surjective ≃ₗ[ℤ[T;T⁻¹]] Canon.AlexanderModule t,
      ∀ c : commutator G, f (Alexander.Module.mk _ _ ⟨SemidirectProduct.inl c, rfl⟩) = mk t c := by
  let e : (SemidirectProduct.rightHom (φ := conjHom t)).ker ≃* commutator G :=
    { toFun := fun k => k.1.left
      invFun := fun c => ⟨SemidirectProduct.inl c, rfl⟩
      left_inv := fun k => Subtype.ext (SemidirectProduct.ext rfl k.2.symm)
      right_inv := fun c => rfl
      map_mul' := fun k l => by
        have hk : k.1.right = 1 := k.2
        simp [SemidirectProduct.mul_left, hk] }
  have hc : ∀ c : commutator G, MulAut.conjNormal
      (SemidirectProduct.inr (φ := conjHom t) (Multiplicative.ofAdd 1)) (e.symm c) =
        e.symm (MulAut.conjNormal t c) := fun c => by
    have ht : conjHom t (Multiplicative.ofAdd 1) = MulAut.conjNormal t :=
      congrArg MulAut.conjNormal (zpow_one t)
    have h := SemidirectProduct.inl_aut (φ := conjHom t) (Multiplicative.ofAdd 1) c
    rw [ht, map_inv] at h
    exact Subtype.ext h.symm
  obtain ⟨f, hf⟩ := exists_linearEquiv_of_mulEquiv _ SemidirectProduct.rightHom_surjective t e
    (SemidirectProduct.inr (Multiplicative.ofAdd 1)) rfl fun k => by
      obtain ⟨c, rfl⟩ := e.symm.surjective k
      rw [hc, e.apply_symm_apply, e.apply_symm_apply]
  exact ⟨f, fun c => hf ⟨SemidirectProduct.inl c, rfl⟩⟩

end Published3.Links.AlexanderModule
