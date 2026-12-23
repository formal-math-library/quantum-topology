import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Dimension
import Canon.Lemmas.FurtherNotions.FermionTwist.Fibre.Values

/-!
# Spinors as elements of the algebra of an object

## Main definitions

* `FurtherNotions.EndValues.spinor I`: the spinors on an object as elements of its algebra.

## Main results

* `FurtherNotions.EndValues.IsGlued.spinor_mul`, `FurtherNotions.EndValues.IsGlued.mul_spinor`: the products
  with spinors are the actions of boundary values.
-/

noncomputable section

namespace FurtherNotions.EndValues

open LinearMap (BilinForm)
open Module (Dual)

variable {K : Type*} [Field K] [NeZero (2 : K)] {A₀ A₁ A₂ H₁ H₂ H I' N : Type*} [AddCommGroup A₀]
  [Module K A₀] [AddCommGroup A₁] [Module K A₁] [AddCommGroup A₂] [Module K A₂] [AddCommGroup H₁]
  [Module K H₁] [AddCommGroup H₂] [Module K H₂] [AddCommGroup H] [Module K H] [AddCommGroup I']
  [Module K I'] [AddCommGroup N] [Module K N] {b₀ : BilinForm K A₀} {b₁ : BilinForm K A₁}
  {b₂ : BilinForm K A₂} {E₁ : EndValues b₁ b₀ H₁} {E₂ : EndValues b₂ b₁ H₂} {E : EndValues b₂ b₀ H}

omit [NeZero (2 : K)] in
theorem endsForm_left (a : A₂) : endsForm b₂ b₀ (a, 0) = b₂ a a :=
  (congrArg (b₂ a a + -·) (LinearMap.map_zero₂ b₀ 0)).trans (by rw [neg_zero, add_zero])

/-- Boundary values of spinors give the functional zero. -/
theorem pair_eq_zero_iff {a : A₂ × A₀} :
    E.filling.pair a = 0 ↔ ∃ x, E.outgoing x = a.1 ∧ E.incoming x = a.2 := by
  rw [E.exists_iff]
  refine LinearMap.ext_iff.trans (forall_congr' fun x => ?_)
  rw [pair_filling, LinearMap.zero_apply, mul_eq_zero_iff_left two_ne_zero, sub_eq_zero]

/-- The spinors without boundary values. -/
theorem isKernel [FiniteDimensional K H] {c : N →ₗ[K] H} (hc : Function.Injective c)
    (hc' : LinearMap.range c = LinearMap.ker E.outgoing ⊓ LinearMap.ker E.incoming) :
    E.filling.IsKernel (Dual.eval K H ∘ₗ c) where
  injective := (Module.bijective_dual_eval K H).1.comp hc
  mem_range d hd := by
    obtain ⟨x, rfl⟩ := (Module.bijective_dual_eval K H).2 d
    have hx (a : A₂ × A₀) : b₂ a.1 (E.outgoing x) = b₀ a.2 (E.incoming x) := by
      have h := (pair_filling E a x).symm.trans (hd a)
      rwa [mul_eq_zero_iff_left two_ne_zero, sub_eq_zero] at h
    have hx' : x ∈ LinearMap.range c := hc' ▸
      ⟨E.nondegenerate_outgoing.2 _ fun a => (hx (a, 0)).trans (LinearMap.map_zero₂ b₀ _),
        E.nondegenerate_incoming.2 _ fun a => (hx (0, a)).symm.trans (LinearMap.map_zero₂ b₂ _)⟩
    obtain ⟨n, rfl⟩ := hx'
    exact ⟨n, rfl⟩
  apply_pair n a := by
    have h : c n ∈ LinearMap.ker E.outgoing ⊓ LinearMap.ker E.incoming := hc' ▸ ⟨n, rfl⟩
    refine (pair_filling E a (c n)).trans ?_
    rw [show E.outgoing (c n) = 0 from h.1, show E.incoming (c n) = 0 from h.2, map_zero, map_zero,
      sub_self, mul_zero]

variable {I : EndValues b₁ b₁ I'}

variable (I) in
/-- The spinors on an object as elements of its algebra. -/
def spinor : A₁ →ₗ[K] Fock I.filling :=
  (Fock.act I.filling ∘ₗ .inl K A₁ A₁).flip (Fock.one _)

theorem parity_spinor (a : A₁) : Fock.parity _ (I.spinor a) = -I.spinor a :=
  (Fock.parity_act I.filling (a, 0) _).trans (congrArg (-Fock.act I.filling (a, 0) ·)
    (Fock.parity_one _))

/-- The values at the two ends of the identity bordism agree. -/
theorem act_one (hI : I.outgoing = I.incoming) (a : A₁) :
    Fock.act I.filling (0, a) (Fock.one _) = -I.spinor a := by
  rw [eq_neg_iff_add_eq_zero, ← Fock.act_one (I.pair_diagonal hI a), spinor, LinearMap.flip_apply,
    LinearMap.comp_apply, ← LinearMap.add_apply, ← map_add]
  exact congrArg (Fock.act I.filling · _) (Prod.ext (zero_add a) (add_zero a))

section Maps

variable {A J' : Type*} [AddCommGroup A] [Module K A] [AddCommGroup J'] [Module K J']
  {b : BilinForm K A} {J : EndValues b b J'} [FiniteDimensional K I']

theorem Hom.IsIso.move_spinor {f : Hom I J} (h : f.IsIso) (a : A₁) :
    f.move (I.spinor a) = J.spinor (f.outgoing a) := by
  have e := h.isIso.reduction.map_act (x := ((a, 0), (f.outgoing a, 0)))
    (h.isIso.mem_rel.2 (Prod.ext rfl (map_zero f.incoming).symm)) (Fock.one _)
  rw [Reduction.map_one] at e
  exact (LinearMap.congr_fun (Fock.move_eq h.isIso) _).trans e

variable {A' L' : Type*} [AddCommGroup A'] [Module K A'] [AddCommGroup L'] [Module K L']
  {b' : BilinForm K A'} {L : EndValues b' b' L'} {p : Hom L I} {p' : Hom L J}
  [FiniteDimensional K J']

/-- A spinor on a disjoint union of objects is the sum of its restrictions. -/
theorem Hom.IsUnion.spinor_eq (h : p.IsUnion p') {a : A'} {a₁ : A₁} {a₂ : A}
    (h₁ : p.outgoing a = a₁) (h₂ : p'.outgoing a = a₂) :
    L.spinor a = h.mul (I.spinor a₁) (Fock.one _) + h.mul (Fock.one _) (J.spinor a₂) := by
  subst h₁ h₂
  have e : h.mul (Fock.one _) (Fock.one _) = Fock.one _ := by
    refine (h.isComposite.mul_apply _ _).trans ?_
    rw [Fock.one, Fock.one, Fock.wedge_mk, map_one, map_one, _root_.mul_one]
    exact h.isComposite.reduction.map_one
  have e' := h.act_mul a 0 (Fock.one _) (Fock.one _)
  rw [e, map_zero, map_zero, Fock.parity_one] at e'
  exact e'

end Maps

namespace IsGlued

variable [FiniteDimensional K H₁] [FiniteDimensional K H₂]

/-- Values at the outgoing end act on the first factor. -/
theorem act_mul_left {r₂ : H →ₗ[K] H₂} {r₁ : H →ₗ[K] H₁} (h : IsGlued E₂ E₁ E r₂ r₁) (a : A₂)
    (x y) : h.mul (Fock.act _ (a, 0) x) y = Fock.act _ (a, 0) (h.mul x y) := by
  have e := h.act_mul a 0 0 x y
  rw [show ((0 : A₁), (0 : A₀)) = 0 from rfl, map_zero, LinearMap.zero_apply, map_zero,
    add_zero] at e
  exact e.symm

variable [FiniteDimensional K I'] (hI : I.outgoing = I.incoming)

include hI

theorem spinor_mul {k₂ : H₁ →ₗ[K] I'} {k₁ : H₁ →ₗ[K] H₁} (k : IsGlued I E₁ E₁ k₂ k₁)
    (hk : k₁ = .id) (a : A₁) (x) : k.mul (I.spinor a) x = Fock.act _ (a, 0) x := by
  have h := k.act_mul_left a (Fock.one _) x
  rwa [k.one_mul hI hk] at h

theorem mul_spinor {l₂ : H₂ →ₗ[K] H₂} {l₁ : H₂ →ₗ[K] I'} (l : IsGlued E₂ I E₂ l₂ l₁)
    (hl : l₂ = .id) (a : A₁) (x) : l.mul x (I.spinor a) = -Fock.act _ (0, a) (Fock.parity _ x) := by
  have h := l.act_mul 0 0 a (Fock.parity _ x) (Fock.one _)
  rw [l.mul_one hI hl, show ((0 : A₂), (0 : A₁)) = 0 from rfl, map_zero, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply, zero_add, Fock.parity_parity, act_one hI, map_neg] at h
  rw [h, neg_neg]

omit [NeZero (2 : K)] [FiniteDimensional K H₁] [FiniteDimensional K H₂]
  [FiniteDimensional K I'] hI in
/-- A spinor on an object is determined by its values. -/
theorem injective_outgoing {l₂ : H₂ →ₗ[K] H₂} {l₁ : H₂ →ₗ[K] I'} (l : IsGlued E₂ I E₂ l₂ l₁)
    (hl : l₂ = .id) : Function.Injective I.outgoing := by
  subst hl
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := l.existsUnique 0 x (hx.symm ▸ map_zero _)
  exact h.symm.trans (map_zero _)

end IsGlued

/-- The vacua generate the Fock space as a bimodule. -/
theorem eq_top_of_vacuum_mem [FiniteDimensional K N] {κ : N →ₗ[K] Dual K (Dual K H)}
    (hκ : E.filling.IsKernel κ) {k : ℕ} (hk : Module.finrank K N = k)
    {U : Submodule K (Fock E.filling)} (h : ∀ d, Fock.vacuum hκ hk d ∈ U)
    (h₂ : ∀ a, ∀ x ∈ U, Fock.act _ (a, 0) x ∈ U)
    (h₀ : ∀ a, ∀ x ∈ U, Fock.act _ (0, a) (Fock.parity _ x) ∈ U) : U = ⊤ := by
  have e (v : A₂ × A₀) (x) : Fock.act E.filling v x = Fock.act _ (v.1, 0) x +
      Fock.act _ (0, v.2) x := by
    rw [← LinearMap.add_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hU : U ⊓ U.comap (Fock.parity _) = ⊤ := by
    refine Fock.eq_top_of_vacuum_mem hκ hk (fun v x hx => ⟨?_, ?_⟩) fun d => ⟨h d, ?_⟩
    · have h := h₀ v.2 _ hx.2
      rw [Fock.parity_parity] at h
      exact e v x ▸ add_mem (h₂ _ _ hx.1) h
    · refine Submodule.mem_comap.2 ?_
      rw [Fock.parity_act, e]
      exact neg_mem (add_mem (h₂ _ _ hx.2) (h₀ _ _ hx.1))
    · exact Submodule.mem_comap.2 (Fock.parity_vacuum hκ hk d ▸ zsmul_mem (h d) _)
  exact top_unique (hU ▸ inf_le_left)

section Object

variable [FiniteDimensional K I'] (hI : I.outgoing = I.incoming)

include hI

/-- The spinors generate the algebra of an object. -/
theorem eq_top_of_one_mem (hI' : Function.Injective I.outgoing)
    {U : Submodule K (Fock I.filling)} (h : Fock.one _ ∈ U)
    (h₁ : ∀ a, ∀ x ∈ U, Fock.act _ (a, 0) x ∈ U)
    (h₀ : ∀ a, ∀ x ∈ U, Fock.act _ (0, a) (Fock.parity _ x) ∈ U) : U = ⊤ := by
  have hκ := I.isKernel (c := (0 : PUnit.{1} →ₗ[K] I')) (fun _ _ _ => rfl) (by
    rw [← hI, inf_idem, LinearMap.range_zero, LinearMap.ker_eq_bot.2 hI'])
  exact eq_top_of_vacuum_mem hκ (Module.finrank_zero_of_subsingleton (R := K))
    (fun d => Submodule.smul_mem _ _ (by
      rw [ExteriorAlgebra.ιMulti_zero_apply]
      exact h)) h₁ h₀

/-- The algebra of an object is at least as large as the Clifford algebra of its spinors. -/
theorem two_pow_le_finrank : 2 ^ Module.finrank K A₁ ≤ Module.finrank K (Fock I.filling) := by
  refine (Nat.pow_le_pow_right two_pos ?_).trans (Fock.two_pow_le_finrank I.filling)
  refine LinearMap.finrank_le_finrank_of_injective (f := I.filling.pair.rangeRestrict ∘ₗ
    .inl K A₁ A₁) ((injective_iff_map_eq_zero _).2 fun a h => ?_)
  obtain ⟨x, hx, h₀⟩ := pair_eq_zero_iff.1 (congrArg Subtype.val h)
  rw [← hI] at h₀
  exact hx.symm.trans h₀

end Object

end FurtherNotions.EndValues

end
