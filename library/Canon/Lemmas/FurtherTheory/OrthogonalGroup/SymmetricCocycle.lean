/-
Symmetric 2-cocycles with values in a divisible group are coboundaries.
-/
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Tactic.LinearCombination

/-!
# Symmetric 2-cocycles

* `FurtherTheory.exists_cochain_of_symmetric`: a symmetric 2-cocycle of a commutative group with
  values in a divisible group is a coboundary, since the extension that it gives is commutative
  and splits.
-/

namespace FurtherTheory

/-- A pair of a value and a group element: an element of the extension given by a 2-cocycle. -/
@[ext]
structure CocyclePair (A G : Type*) where
  /-- The value. -/
  value : A
  /-- The group element. -/
  point : G

/-- The commutative extension given by a symmetric 2-cocycle. -/
@[instance_reducible]
def CocyclePair.addCommGroup {A G : Type*} [AddCommGroup A] [CommGroup G] {s : G → G → A}
    (hs : ∀ a b c, s a b + s (a * b) c = s b c + s a (b * c)) (hc : ∀ a b, s a b = s b a) :
    AddCommGroup (CocyclePair A G) :=
  letI : Add (CocyclePair A G) :=
    ⟨fun p q => ⟨p.value + q.value + s p.point q.point, p.point * q.point⟩⟩
  letI : Zero (CocyclePair A G) := ⟨⟨-s 1 1, 1⟩⟩
  letI : Neg (CocyclePair A G) :=
    ⟨fun p => ⟨-p.value - s p.point⁻¹ p.point - s 1 1, p.point⁻¹⟩⟩
  { AddGroup.ofLeftAxioms
      (fun p q r : CocyclePair A G => CocyclePair.ext (by
        change p.value + q.value + s p.point q.point + r.value + s (p.point * q.point) r.point =
          p.value + (q.value + r.value + s q.point r.point) + s p.point (q.point * r.point)
        linear_combination (norm := abel) hs p.point q.point r.point) (mul_assoc _ _ _))
      (fun p => CocyclePair.ext (by
        have h : s 1 1 = s 1 p.point := by simpa using hs 1 1 p.point
        change -s 1 1 + p.value + s 1 p.point = p.value
        rw [h]
        abel) (one_mul _))
      (fun p => CocyclePair.ext (by
        change -p.value - s p.point⁻¹ p.point - s 1 1 + p.value + s p.point⁻¹ p.point = -s 1 1
        abel) (inv_mul_cancel _)) with
    add_comm := fun p q => CocyclePair.ext (by
      change p.value + q.value + s p.point q.point = q.value + p.value + s q.point p.point
      rw [hc, add_comm p.value]) (mul_comm _ _) }

/-- A symmetric 2-cocycle of a commutative group with values in a divisible group is a
coboundary. -/
theorem exists_cochain_of_symmetric {A G : Type*} [CommGroup A] [CommGroup G]
    (hdiv : ∀ (x : A) (n : ℕ), n ≠ 0 → ∃ y, y ^ n = x) {s : G → G → A}
    (hs : ∀ a b c, s a b * s (a * b) c = s b c * s a (b * c)) (hc : ∀ a b, s a b = s b a) :
    ∃ t : G → A, ∀ a b, t a * t b = s a b * t (a * b) := by
  have h1 : ∀ a, s 1 a = s 1 1 := fun a => by simpa using (hs 1 1 a).symm
  let σ : G → G → Additive A := fun a b => Additive.ofMul (s a b)
  let _ : AddCommGroup (CocyclePair (Additive A) G) :=
    CocyclePair.addCommGroup (s := σ) (fun a b c => congrArg Additive.ofMul (hs a b c))
      fun a b => congrArg Additive.ofMul (hc a b)
  let _ : DivisibleBy (Additive A) ℕ :=
    divisibleByOfSMulRightSurj _ _ fun {n} hn x => hdiv x.toMul n hn
  let _ : DivisibleBy (Additive A) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  let i : Additive A →+ CocyclePair (Additive A) G :=
    AddMonoidHom.mk' (fun u => ⟨u - σ 1 1, 1⟩) fun u v => CocyclePair.ext (by
      change u + v - σ 1 1 = u - σ 1 1 + (v - σ 1 1) + σ 1 1
      abel) (mul_one 1).symm
  have hi : Function.Injective i := fun u v h => sub_left_injective (congrArg CocyclePair.value h)
  obtain ⟨r, hr⟩ := (Module.Baer.of_divisible (Additive A)).extension_property_addMonoidHom i hi
    (AddMonoidHom.id _)
  refine ⟨fun a => (r ⟨0, a⟩).toMul, fun a b => Additive.ofMul.injective ?_⟩
  have h : (⟨0, a⟩ : CocyclePair (Additive A) G) + ⟨0, b⟩ = i (σ a b) + ⟨0, a * b⟩ :=
    CocyclePair.ext (by
      change 0 + 0 + σ a b = σ a b - σ 1 1 + 0 + σ 1 (a * b)
      rw [show σ 1 (a * b) = σ 1 1 from congrArg Additive.ofMul (h1 _)]
      abel) (one_mul _).symm
  have := congrArg r h
  rw [map_add, map_add, show r (i (σ a b)) = σ a b from DFunLike.congr_fun hr _] at this
  exact this

end FurtherTheory
