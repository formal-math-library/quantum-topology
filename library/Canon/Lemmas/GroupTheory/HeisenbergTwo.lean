/-
The Heisenberg group of order eight and lifting of pairs of characters modulo two.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Tactic.Ring

/-!
# Lifting two characters to the Heisenberg group

Two characters `φ`, `ψ` of a group `G` with values in `ZMod 2` together lift to the Heisenberg
group of order eight exactly when their cup product vanishes.  For a group presented by a product
of commutators `[x i, y i]` this happens exactly when `∑ i, φ (x i) ψ (y i) + φ (y i) ψ (x i)`
vanishes.

## Main definitions and results

* `HeisenbergTwo`: the Heisenberg group over `ZMod 2`.
* `HeisenbergTwo.Lifts φ ψ`: the pair of characters lifts.
* `HeisenbergTwo.lifts_iff_sum_eq_zero`: the criterion on a group with one relator that is a
  product of commutators.
-/

/-- The Heisenberg group over the field with two elements. -/
@[ext]
structure HeisenbergTwo where
  /-- The first coordinate of the quotient by the centre. -/
  left : ZMod 2
  /-- The second coordinate of the quotient by the centre. -/
  right : ZMod 2
  /-- The central coordinate. -/
  centre : ZMod 2
  deriving DecidableEq

namespace HeisenbergTwo

instance : Mul HeisenbergTwo :=
  ⟨fun p q => ⟨p.left + q.left, p.right + q.right, p.centre + q.centre + p.left * q.right⟩⟩

instance : One HeisenbergTwo := ⟨⟨0, 0, 0⟩⟩

instance : Inv HeisenbergTwo :=
  ⟨fun p => ⟨-p.left, -p.right, -p.centre + p.left * p.right⟩⟩

/-- The product in coordinates. -/
theorem mul_def (p q : HeisenbergTwo) :
    p * q = ⟨p.left + q.left, p.right + q.right, p.centre + q.centre + p.left * q.right⟩ := rfl

/-- The unit in coordinates. -/
theorem one_def : (1 : HeisenbergTwo) = ⟨0, 0, 0⟩ := rfl

/-- The inverse in coordinates. -/
theorem inv_def (p : HeisenbergTwo) :
    p⁻¹ = ⟨-p.left, -p.right, -p.centre + p.left * p.right⟩ := rfl

instance : Group HeisenbergTwo where
  mul_assoc p q r := by
    ext <;> simp only [mul_def] <;> ring
  one_mul p := by
    ext <;> simp [mul_def, one_def]
  mul_one p := by
    ext <;> simp [mul_def, one_def]
  inv_mul_cancel p := by
    ext
    · simp [mul_def, one_def, inv_def, CharTwo.add_self_eq_zero]
    · simp [mul_def, one_def, inv_def, CharTwo.add_self_eq_zero]
    · simp only [mul_def, one_def, inv_def, CharTwo.neg_eq]
      rw [add_right_comm _ p.centre]
      simp [CharTwo.add_self_eq_zero, add_assoc]

/-- The commutator lies in the centre, with the determinant of the two images. -/
theorem commutator_eq (p q : HeisenbergTwo) :
    p * q * p⁻¹ * q⁻¹ = ⟨0, 0, p.left * q.right + p.right * q.left⟩ := by
  ext <;> simp only [mul_def, inv_def] <;> ring_nf
  simp [mul_comm, CharTwo.sub_eq_add]

/-- A product of central elements adds the central coordinates. -/
theorem prod_central : ∀ l : List (ZMod 2),
    (l.map fun c => (⟨0, 0, c⟩ : HeisenbergTwo)).prod = ⟨0, 0, l.sum⟩
  | [] => rfl
  | c :: l => by
    rw [List.map_cons, List.prod_cons, prod_central l, mul_def, List.sum_cons]
    simp

variable {G H : Type*} [Group G] [Group H]

/-- Two characters modulo two lift to the Heisenberg group. -/
def Lifts (φ ψ : G → ZMod 2) : Prop :=
  ∃ θ : G →* HeisenbergTwo, ∀ a, (θ a).left = φ a ∧ (θ a).right = ψ a

/-- A lift pulls back along a homomorphism. -/
theorem Lifts.comp {φ ψ : G → ZMod 2} (h : Lifts φ ψ) (f : H →* G) :
    Lifts (fun a => φ (f a)) fun a => ψ (f a) := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ.comp f, fun a => hθ _⟩

/-- **The cup product of two characters of a group with one relator.**  If the group is presented
on `x i`, `y i` by the product of the commutators `[x i, y i]`, the pair lifts exactly when the
sum of the determinants vanishes. -/
theorem lifts_iff_sum_eq_zero {g : ℕ} {r : FreeGroup (Fin g ⊕ Fin g)}
    (hr : r = (List.ofFn fun i : Fin g =>
      FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
        (FreeGroup.of (Sum.inr i))⁻¹).prod)
    (e : G ≃* PresentedGroup {r}) (φ ψ : G →* Multiplicative (ZMod 2)) :
    Lifts (fun a => Multiplicative.toAdd (φ a)) (fun a => Multiplicative.toAdd (ψ a)) ↔
      ∑ i, (Multiplicative.toAdd (φ (e.symm (.of (Sum.inl i)))) *
          Multiplicative.toAdd (ψ (e.symm (.of (Sum.inr i)))) +
        Multiplicative.toAdd (ψ (e.symm (.of (Sum.inl i)))) *
          Multiplicative.toAdd (φ (e.symm (.of (Sum.inr i))))) = 0 := by
  set α : Fin g ⊕ Fin g → ZMod 2 := fun s => Multiplicative.toAdd (φ (e.symm (.of s)))
  set β : Fin g ⊕ Fin g → ZMod 2 := fun s => Multiplicative.toAdd (ψ (e.symm (.of s)))
  -- the value of any choice of lifts of the generators on the relator
  have key : ∀ f : Fin g ⊕ Fin g → HeisenbergTwo,
      (∀ s, (f s).left = α s ∧ (f s).right = β s) → FreeGroup.lift f r =
        ⟨0, 0, ∑ i, (α (.inl i) * β (.inr i) + β (.inl i) * α (.inr i))⟩ := by
    intro f hf
    rw [hr, map_list_prod, List.map_ofFn, ← List.sum_ofFn, ← prod_central, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun i => ?_)
    simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of, commutator_eq, hf]
  constructor
  · rintro ⟨θ, hθ⟩
    have h1 := key (fun s => θ (e.symm (.of s))) fun s => hθ _
    have h2 : FreeGroup.lift (fun s => θ (e.symm (.of s))) =
        (θ.comp e.symm.toMonoidHom).comp (PresentedGroup.mk {r}) := by
      refine FreeGroup.ext_hom _ _ fun s => ?_
      simp [PresentedGroup.of]
    have h3 : (PresentedGroup.mk {r}) r = 1 :=
      PresentedGroup.mk_eq_one_iff.2 (Subgroup.subset_normalClosure rfl)
    rw [h2, MonoidHom.comp_apply, h3, map_one, one_def, HeisenbergTwo.mk.injEq] at h1
    exact h1.2.2.symm
  · intro h
    let f : Fin g ⊕ Fin g → HeisenbergTwo := fun s => ⟨α s, β s, 0⟩
    have hrel : ∀ w ∈ ({r} : Set (FreeGroup (Fin g ⊕ Fin g))), FreeGroup.lift f w = 1 := by
      intro w hw
      rw [Set.mem_singleton_iff.1 hw, key f fun s => ⟨rfl, rfl⟩]
      change (⟨0, 0, _⟩ : HeisenbergTwo) = ⟨0, 0, 0⟩
      rw [show ∑ i, (α (.inl i) * β (.inr i) + β (.inl i) * α (.inr i)) = 0 from h]
    let θ := (PresentedGroup.toGroup hrel).comp e.toMonoidHom
    let pl : HeisenbergTwo →* Multiplicative (ZMod 2) :=
      ⟨⟨fun p => Multiplicative.ofAdd p.left, rfl⟩, fun _ _ => rfl⟩
    let pr : HeisenbergTwo →* Multiplicative (ZMod 2) :=
      ⟨⟨fun p => Multiplicative.ofAdd p.right, rfl⟩, fun _ _ => rfl⟩
    have hl : (pl.comp θ).comp e.symm.toMonoidHom = φ.comp e.symm.toMonoidHom :=
      PresentedGroup.ext fun s => by simp [θ, pl, f, α]
    have hrr : (pr.comp θ).comp e.symm.toMonoidHom = ψ.comp e.symm.toMonoidHom :=
      PresentedGroup.ext fun s => by simp [θ, pr, f, β]
    refine ⟨θ, fun a => ⟨?_, ?_⟩⟩
    · simpa [pl] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hl (e a))
    · simpa [pr] using congrArg Multiplicative.toAdd (DFunLike.congr_fun hrr (e a))

end HeisenbergTwo
