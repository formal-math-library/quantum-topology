import Canon.Lemmas.Goldman.Symplectic.RelatorDifferential
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Abel

/-!
# The duality of the cup product on the cocycles of a surface group

For a representation of a group with elements `a i`, `b i` whose product of commutators is `1` and
an invariant nondegenerate symmetric form, a cocycle whose cup products against all cocycles vanish
on the fundamental chain is a coboundary on the `a i`, `b i`.

## Main results

* `Goldman.handleSum`: evaluation on the fundamental chain, written handle by handle.
* `Goldman.handleSum_cup`: the cup product of two cocycles there, in the values of the second one.
* `Goldman.exists_coboundary_of_handleSum_cup_eq_zero`: the radical consists of coboundaries.
-/

open scoped commutatorElement

namespace Goldman

section Chain

variable {Γ : Type*} [Group Γ] {g : ℕ} (a b : Fin g → Γ) {M : Type*} [AddCommGroup M]

/-- The value of a function of two group elements on the chain of the relator
`⁅a₀, b₀⁆ ⋯ ⁅a_{g-1}, b_{g-1}⁆`. -/
def handleSum (c : Γ → Γ → M) : M :=
  ∑ i : Fin g,
    (c (commutatorPrefix a b i) (a i) + c (commutatorPrefix a b i * a i) (b i) +
      c (commutatorPrefix a b i * a i * b i) (a i)⁻¹ +
      c (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)⁻¹ -
      c (a i) (a i)⁻¹ - c (b i) (b i)⁻¹)

end Chain

section Pairing

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]
  {Γ : Type*} [Group Γ] (ρ : Representation k Γ V) {g : ℕ} {a b : Fin g → Γ}

/-- A cocycle in its left-translated form `x ↦ (ρ x)⁻¹ (u x)`. -/
def leftTranslated (u : Γ → V) (x : Γ) : V := ρ x⁻¹ (u x)

variable {ρ} {u v : Γ → V}

/-- The left-translated cocycle at a product. -/
theorem leftTranslated_mul (hu : ∀ x y, u (x * y) = u x + ρ x (u y)) (x y : Γ) :
    leftTranslated ρ u (x * y) = ρ y⁻¹ (leftTranslated ρ u x) + leftTranslated ρ u y := by
  simp [leftTranslated, hu, map_mul]

variable {B : LinearMap.BilinForm k V} (hB : ∀ (w : Γ) (x y : V), B (ρ w x) (ρ w y) = B x y)

include hB in
/-- The cup product of two cocycles on the fundamental chain. -/
theorem handleSum_cup (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    (hv : ∀ x y, v (x * y) = v x + ρ x (v y)) :
    handleSum a b (fun x y => B (u x) (ρ x (v y))) = ∑ i : Fin g,
      (B (leftTranslated ρ u (commutatorPrefix a b i) -
          leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) (v (a i)) +
        B (leftTranslated ρ u (commutatorPrefix a b i * a i) -
          leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆)) (v (b i))) := by
  have h1 : ∀ x y, B (u x) (ρ x y) = B (leftTranslated ρ u x) y := fun x y => by
    rw [leftTranslated, apply_left_eq hB, inv_inv]
  have h2 : ∀ x y, B (u x) (ρ x (v y⁻¹)) - B (u y) (ρ y (v y⁻¹)) =
      -B (leftTranslated ρ u (x * y⁻¹)) (v y) := fun x y => by
    have hl : leftTranslated ρ u (x * y⁻¹) = ρ y (leftTranslated ρ u x) - u y := by
      rw [leftTranslated_mul hu]
      simp [leftTranslated, cocycle_inv hu, sub_eq_add_neg]
    rw [hl, cocycle_inv hv, map_sub, LinearMap.sub_apply, apply_left_eq hB y, h1]
    simp
    abel
  refine Finset.sum_congr rfl fun i _ => ?_
  have ea := h2 (commutatorPrefix a b i * a i * b i) (a i)
  have eb := h2 (commutatorPrefix a b i * a i * b i * (a i)⁻¹) (b i)
  rw [show commutatorPrefix a b i * a i * b i * (a i)⁻¹ =
    commutatorPrefix a b i * (a i * b i * (a i)⁻¹) by simp [mul_assoc]] at ea eb ⊢
  rw [show commutatorPrefix a b i * (a i * b i * (a i)⁻¹) * (b i)⁻¹ =
    commutatorPrefix a b i * ⁅a i, b i⁆ by simp [commutatorElement_def, mul_assoc]] at eb
  rw [sub_eq_iff_eq_add] at ea eb
  simp only [map_sub, LinearMap.sub_apply, h1 (commutatorPrefix a b i),
    h1 (commutatorPrefix a b i * a i)]
  rw [ea, eb]
  abel

/-- A cocycle whose coefficients against all the values in each handle vanish is zero on the
generators. -/
theorem eq_zero_of_handle_coefficients_eq_zero (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    (ha : ∀ i : Fin g, leftTranslated ρ u (commutatorPrefix a b i) =
      leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹)))
    (hb : ∀ i : Fin g, leftTranslated ρ u (commutatorPrefix a b i * a i) =
      leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆)) (i : Fin g) :
    u (a i) = 0 ∧ u (b i) = 0 := by
  have step : ∀ i : Fin g, u (commutatorPrefix a b i) = 0 → u (a i) = 0 ∧ u (b i) = 0 := by
    intro i hC
    have hC' : leftTranslated ρ u (commutatorPrefix a b i) = 0 := by simp [leftTranslated, hC]
    have hshift : ∀ x, leftTranslated ρ u (commutatorPrefix a b i * x) =
        leftTranslated ρ u x := fun x => by rw [leftTranslated_mul hu, hC', map_zero, zero_add]
    have h1 := ha i
    have h2 := hb i
    rw [hC', hshift] at h1
    rw [hshift, hshift] at h2
    have h3 : u (a i * b i * (a i)⁻¹) = 0 := by
      have h := congrArg (ρ (a i * b i * (a i)⁻¹)) h1
      simpa [leftTranslated, ← Module.End.mul_apply, ← map_mul, mul_assoc] using h.symm
    rw [leftTranslated, leftTranslated, commutatorElement_def,
      hu (a i * b i * (a i)⁻¹) (b i)⁻¹, h3, zero_add, cocycle_inv hu, map_neg, map_neg] at h2
    simp only [← Module.End.mul_apply, ← map_mul] at h2
    rw [show (a i * b i * (a i)⁻¹ * (b i)⁻¹)⁻¹ * (a i * b i * (a i)⁻¹ * (b i)⁻¹) = (1 : Γ) by
      group, map_one, Module.End.one_apply] at h2
    have h4 : u (a i) = -ρ (a i) (u (b i)) := by
      simpa [← Module.End.mul_apply, ← map_mul] using congrArg (ρ (a i)) h2
    have h5 : u (a i) = 0 := by
      rw [hu, hu, cocycle_inv hu, map_neg, ← Module.End.mul_apply, ← map_mul,
        show u (a i) + ρ (a i) (u (b i)) = 0 by rw [h4]; simp, zero_add, neg_eq_zero] at h3
      simpa [← Module.End.mul_apply, ← map_mul, mul_assoc] using
        congrArg (ρ (a i * b i * (a i)⁻¹)⁻¹) h3
    exact ⟨h5, by simpa [h5] using h2.symm⟩
  have hC : ∀ n, n ≤ g → u (commutatorPrefix a b n) = 0 := by
    intro n hn
    induction n with
    | zero => simp [cocycle_one hu]
    | succ n ih =>
      obtain ⟨hua, hub⟩ := step ⟨n, hn⟩ (ih (Nat.le_of_succ_le hn))
      rw [commutatorPrefix_succ a b ⟨n, hn⟩]
      simp [commutatorElement_def, hu, cocycle_inv hu, hua, hub, ih (Nat.le_of_succ_le hn)]
  exact step i (hC i i.2.le)

include hB in
/-- A cocycle whose cup product on the fundamental chain vanishes against all values allowed for
cocycles is a coboundary on the generators. -/
theorem exists_coboundary_of_handleSum_cup_eq_zero [FiniteDimensional k V] (hn : B.Nondegenerate)
    (hs : ∀ x y, B x y = B y x) (hu : ∀ x y, u (x * y) = u x + ρ x (u y))
    (h : ∀ ξ, relatorDifferential ρ a b ξ = 0 → ∑ i : Fin g,
      (B (leftTranslated ρ u (commutatorPrefix a b i) -
          leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) (ξ.1 i) +
        B (leftTranslated ρ u (commutatorPrefix a b i * a i) -
          leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆)) (ξ.2 i)) = 0) :
    ∃ z : V, ∀ i, u (a i) = ρ (a i) z - z ∧ u (b i) = ρ (b i) z - z := by
  let f : Module.Dual k ((Fin g → V) × (Fin g → V)) := ∑ i : Fin g,
    (B (leftTranslated ρ u (commutatorPrefix a b i) -
        leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))) ∘ₗ
      LinearMap.proj i ∘ₗ LinearMap.fst k _ _ +
      B (leftTranslated ρ u (commutatorPrefix a b i * a i) -
        leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆)) ∘ₗ
      LinearMap.proj i ∘ₗ LinearMap.snd k _ _)
  have hf : f ∈ LinearMap.range (relatorDifferential ρ a b).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro ξ hξ
    simpa [f] using h ξ hξ
  obtain ⟨φ, hφ⟩ := hf
  obtain ⟨z, hz⟩ := (B.toDual hn).surjective φ
  have hcoeff : ∀ ξ : (Fin g → V) × (Fin g → V), f ξ = ∑ i : Fin g,
      (B (ρ (commutatorPrefix a b i)⁻¹ z -
          ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))⁻¹ z) (ξ.1 i) +
        B (ρ (commutatorPrefix a b i * a i)⁻¹ z -
          ρ (commutatorPrefix a b i * ⁅a i, b i⁆)⁻¹ z) (ξ.2 i)) := fun ξ => by
    rw [← hφ, LinearMap.dualMap_apply, ← hz, LinearMap.BilinForm.toDual_def, hs,
      relatorDifferential_adjoint hB]
    exact Finset.sum_congr rfl fun i _ => by rw [hs (ξ.1 i), hs (ξ.2 i)]
  let w : Γ → V := fun x => u x + (ρ x z - z)
  have hw : ∀ x y, w (x * y) = w x + ρ x (w y) := fun x y => by
    simp only [w, hu, map_mul, Module.End.mul_apply, map_add, map_sub]
    abel
  have hwl : ∀ x, leftTranslated ρ w x = leftTranslated ρ u x + z - ρ x⁻¹ z := fun x => by
    simp [w, leftTranslated, add_sub_assoc]
  refine ⟨-z, fun i => ?_⟩
  have h0 := eq_zero_of_handle_coefficients_eq_zero (a := a) (b := b) hw (fun i => ?_)
    (fun i => ?_) i
  · simp only [w] at h0
    rw [map_neg, map_neg, sub_neg_eq_add]
    exact ⟨by rw [eq_neg_of_add_eq_zero_left h0.1]; abel,
      by rw [eq_neg_of_add_eq_zero_left h0.2]; abel⟩
  · have e : leftTranslated ρ u (commutatorPrefix a b i) -
          leftTranslated ρ u (commutatorPrefix a b i * (a i * b i * (a i)⁻¹)) =
        ρ (commutatorPrefix a b i)⁻¹ z -
          ρ (commutatorPrefix a b i * (a i * b i * (a i)⁻¹))⁻¹ z :=
      sub_eq_zero.1 (hn.1 _ fun x => by
      have e := hcoeff (Pi.single i x, 0)
      simp only [f, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply] at e
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          fun hi => absurd (Finset.mem_univ i) hi,
        Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          fun hi => absurd (Finset.mem_univ i) hi] at e
      simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, add_zero] at e
      rw [map_sub B, LinearMap.sub_apply, e, sub_self])
    rw [hwl, hwl]
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    rw [add_right_comm, e]
    abel
  · have e : leftTranslated ρ u (commutatorPrefix a b i * a i) -
          leftTranslated ρ u (commutatorPrefix a b i * ⁅a i, b i⁆) =
        ρ (commutatorPrefix a b i * a i)⁻¹ z -
          ρ (commutatorPrefix a b i * ⁅a i, b i⁆)⁻¹ z :=
      sub_eq_zero.1 (hn.1 _ fun x => by
      have e := hcoeff (0, Pi.single i x)
      simp only [f, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply] at e
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          fun hi => absurd (Finset.mem_univ i) hi,
        Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
          fun hi => absurd (Finset.mem_univ i) hi] at e
      simp only [Pi.single_eq_same, Pi.zero_apply, map_zero, zero_add] at e
      rw [map_sub B, LinearMap.sub_apply, e, sub_self])
    rw [hwl, hwl]
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    rw [add_right_comm, e]
    abel

end Pairing

end Goldman
