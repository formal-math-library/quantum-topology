/-
Invariant primitives of two-cocycles on tuples of points of a free action.
-/
import Canon.Lemmas.Homology.EquivariantComparison
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-!
# Invariant primitives

A group acts freely on a set `H` and on a set `B` of points at infinity, and `u` is an invariant
function of triples in `H` with a point of `B`, for each point of `B` a cocycle. It has an invariant
primitive if at each point of `B` either the stabiliser is cyclic of infinite order or trivial, or
`u` vanishes on the triples of a non-empty set that is carried along: the second cohomology of an
infinite cyclic group is zero.

## Main results

* `EquivariantChain.exists_invariant_primitive`.
-/

namespace EquivariantChain

variable {G H B A : Type*} [Group G] [MulAction G H] [MulAction G B] [AddCommGroup A]

/-- For an element whose powers act freely, every function is a difference. -/
theorem exists_smul_eq_add {γ : G} (hγ : ∀ (n : ℤ) (e : H), γ ^ n • e = e → n = 0) (t : H → A) :
    ∃ s : H → A, ∀ e, s (γ • e) = s e + t e := by
  let τ : Equiv.Perm (H × A) :=
    { toFun := fun x => (γ • x.1, x.2 + t x.1)
      invFun := fun x => (γ⁻¹ • x.1, x.2 - t (γ⁻¹ • x.1))
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  let a₁ : MulAction (Multiplicative ℤ) H :=
    MulAction.compHom H (zpowersHom (Equiv.Perm H) (MulAction.toPermHom G H γ))
  let a₂ : MulAction (Multiplicative ℤ) (H × A) :=
    MulAction.compHom (H × A) (zpowersHom (Equiv.Perm (H × A)) τ)
  have h₁ : ∀ (n : ℤ) (e : H), (Multiplicative.ofAdd n : Multiplicative ℤ) • e = γ ^ n • e :=
    fun n e => by
      show ((MulAction.toPermHom G H γ) ^ n) e = _
      rw [← map_zpow]
      rfl
  have h₂ : ∀ x : H × A, (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) • x = τ x := fun x => by
    show (τ ^ (1 : ℤ)) x = _
    rw [zpow_one]
  have h₃ : ∀ (n : ℤ) (x : H × A), ((τ ^ n) x).1 = (MulAction.toPermHom G H γ ^ n) x.1 := fun n => by
    induction n using Int.induction_on with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun x => by rw [zpow_add_one, zpow_add_one]; exact ih (τ x)
    | pred n ih => exact fun x => by rw [zpow_sub_one, zpow_sub_one]; exact ih (τ⁻¹ x)
  obtain ⟨f, hf, hf'⟩ := exists_equivariant_section (G := Multiplicative ℤ) (X := H) (Y := H × A)
    (fun e x => x.1 = e) (fun n e x h => (h₃ n.toAdd x).trans (congrArg _ h)) fun e => ⟨(e, 0), rfl, fun n hn => by
      have : n.toAdd = 0 := hγ _ e ((h₁ n.toAdd e).symm.trans hn)
      rw [show n = 1 from this, one_smul]⟩
  refine ⟨fun e => (f e).2, fun e => ?_⟩
  have := hf (Multiplicative.ofAdd 1) e
  rw [h₁, zpow_one, h₂] at this
  refine (congrArg Prod.snd this).trans ?_
  show (f e).2 + t (f e).1 = _
  rw [hf']

/-- **Invariant primitives.** -/
theorem exists_invariant_primitive [Nonempty H] (hfree : ∀ (g : G) (e : H), g • e = e → g = 1)
    (ball : B → Set H) (hball : ∀ (g : G) x e, e ∈ ball x → g • e ∈ ball (g • x))
    (hstab : ∀ x : B, (ball x).Nonempty ∨ ∃ γ : G, γ • x = x ∧ (γ = 1 ∨ ¬ IsOfFinOrder γ) ∧
      ∀ g : G, g • x = x → g ∈ Subgroup.zpowers γ)
    (u : H → H → H → B → A)
    (hu : ∀ (g : G) a b c x, u (g • a) (g • b) (g • c) (g • x) = u a b c x)
    (hδ : ∀ a b c d x, u b c d x - u a c d x + u a b d x - u a b c x = 0)
    (hzero : ∀ a b c x, a ∈ ball x → b ∈ ball x → c ∈ ball x → u a b c x = 0) :
    ∃ w : H → H → B → A, (∀ (g : G) a b x, w (g • a) (g • b) (g • x) = w a b x) ∧
      ∀ a b c x, u a b c x = w b c x - w a c x + w a b x := by
  let act : MulAction G (H → H → A) :=
    { smul := fun g w a b => w (g⁻¹ • a) (g⁻¹ • b)
      one_smul := fun w => by
        funext a b
        show w ((1 : G)⁻¹ • a) ((1 : G)⁻¹ • b) = _
        simp
      mul_smul := fun g g' w => by
        funext a b
        show w ((g * g')⁻¹ • a) ((g * g')⁻¹ • b) = w (g'⁻¹ • g⁻¹ • a) (g'⁻¹ • g⁻¹ • b)
        simp [mul_smul] }
  have hact : ∀ (g : G) (w : H → H → A) a b, (g • w) a b = w (g⁻¹ • a) (g⁻¹ • b) :=
    fun _ _ _ _ => rfl
  have hu' : ∀ (g : G) a b c x, u a b c (g • x) = u (g⁻¹ • a) (g⁻¹ • b) (g⁻¹ • c) x :=
    fun g a b c x => by
      rw [← hu g (g⁻¹ • a), smul_inv_smul, smul_inv_smul, smul_inv_smul]
  suffices h : ∀ x, ∃ w : H → H → A, (∀ a b c, u a b c x = w b c - w a c + w a b) ∧
      ∀ g : G, g • x = x → g • w = w by
    obtain ⟨w, hw, hw'⟩ := exists_equivariant_section (G := G) (X := B) (Y := H → H → A)
      (fun x w => ∀ a b c, u a b c x = w b c - w a c + w a b)
      (fun g x w h a b c => by rw [hu', h]; rfl) h
    refine ⟨fun a b x => w x a b, fun g a b x => ?_, fun a b c x => hw' x a b c⟩
    show w (g • x) (g • a) (g • b) = _
    rw [hw, hact, inv_smul_smul, inv_smul_smul]
  intro x
  rcases hstab x with ⟨q, hq⟩ | ⟨γ, hγx, hγ, hcyc⟩
  · -- push the points into the ball
    obtain ⟨φ, hφ, hφ'⟩ := exists_equivariant_section (G := MulAction.stabilizer G x) (X := H)
      (Y := H) (fun _ f => f ∈ ball x)
      (fun g _ f h => by
        have := hball g.1 x f h
        rwa [show g.1 • x = x from g.2] at this)
      fun e => ⟨q, hq, fun g hg => by
        rw [show g = 1 from Subtype.ext (hfree g.1 e hg), one_smul]⟩
    refine ⟨fun a b => u (φ a) a b x - u (φ a) (φ b) b x, fun a b c => ?_, fun g hg => ?_⟩
    · have h₁ := hδ (φ a) a b c x
      have h₂ := hδ (φ a) (φ b) b c x
      have h₃ := hδ (φ a) (φ b) (φ c) c x
      rw [hzero _ _ _ x (hφ' a) (hφ' b) (hφ' c)] at h₃
      beta_reduce
      linear_combination (norm := abel) h₁ - h₂ + h₃
    · have hg' : g⁻¹ • x = x := inv_smul_eq_iff.2 hg.symm
      have hφg : ∀ a, φ (g⁻¹ • a) = g⁻¹ • φ a := fun a => hφ ⟨g⁻¹, hg'⟩ a
      funext a b
      rw [hact]
      simp only [hφg]
      conv_lhs => rw [← hg']
      rw [hu, hu]
  · obtain ⟨q⟩ := ‹Nonempty H›
    rcases hγ with rfl | hγ
    · refine ⟨fun a b => u q a b x, fun a b c => ?_, fun g hg => ?_⟩
      · linear_combination (norm := abel) hδ q a b c x
      · rw [show g = 1 by simpa using hcyc g hg, one_smul]
    · obtain ⟨s, hs⟩ := exists_smul_eq_add (γ := γ) (fun n e he => by
        by_contra hn
        exact hγ (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, hfree _ e he⟩))
        fun e => u (γ⁻¹ • q) q e x
      refine ⟨fun a b => u q a b x - (s b - s a), fun a b c => ?_, fun g hg => ?_⟩
      · beta_reduce
        linear_combination (norm := abel) hδ q a b c x
      · have hmem : γ⁻¹ ∈ MulAction.stabilizer G fun a b => u q a b x - (s b - s a) := by
          show γ⁻¹ • (fun a b => u q a b x - (s b - s a)) = _
          funext a b
          rw [hact, inv_inv, hs, hs]
          have h₁ := hδ (γ⁻¹ • q) q a b x
          have h₂ := hu' γ q (γ • a) (γ • b) x
          rw [hγx, inv_smul_smul, inv_smul_smul] at h₂
          rw [h₂]
          linear_combination (norm := abel) -h₁
        exact (Subgroup.zpowers_le.2 (inv_mem_iff.1 hmem)) (hcyc g hg)

end EquivariantChain
